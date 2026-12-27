import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s34837 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178809) (lf 129754989428784) (lf 57349)) (node (lf 15100747921) (lf 98965710602256) (lf 15100747921) (lf 15100747921)) (node (lf 15503843527) (lf 9371900844932887904296) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 1044957720505810986) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760605869319544422404) (lf 3195235) (lf 8707908152260916215888) (lf 79791760605869319544422404)) (node (lf 57728185999369) (lf 112160387203096) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886822541) (lf 139651802185806) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735147) (lf 1062977070374420584) (lf 8523735147) (lf 8523735147))) (node (node (lf 43432789794823) (lf 116559171977244) (lf 43432789794823) (lf 43432789794823)) (node (lf 64325255864371) (lf 13825064988) (lf 64325255864371) (lf 64325255864371)) (node (lf 696403) (lf 8265069198701746569292) (lf 696403) (lf 696403)) (node (lf 8389615723) (lf 801717702841499660) (lf 8389615723) (lf 8389615723))) (node (node (lf 1677910023) (lf 864793393975787578) (lf 1677910023) (lf 1677910023)) (node (lf 139100906021045) (lf 112160789856286) (lf 139100906021045) (lf 139100906021045)) (node (lf 6241820749) (lf 1071972719321268238) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 1098992666072973332) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3506497) (lf 882803388063350834) (lf 1335435)) (node (lf 1351717) (lf 7379562399781945344016) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 1144013272942362676) (lf 128106595147973) (lf 128106595147973)) (node (lf 1071984270166769830) (lf 130856044576816) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 110511187435657) (lf 3228021) (lf 110511187435657) (lf 110511187435657)) (node (lf 102815948431499) (lf 9297996766251510611992) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912858300615) (lf 9298113875234985246772) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449944113) (lf 801715503818244104) (lf 7449944113) (lf 7449944113))) (node (node (lf 927828394321764486) (lf 918841536971112478) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 134152566751396) (lf 1008908577555300380) (lf 134152566751396) (lf 134152566751396)) (node (lf 729171) (lf 950350789967396872) (lf 729171) (lf 729171)) (node (lf 1711436586065756252) (lf 1071960074803331084) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 48932092846101) (lf 1144024267454660680) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115691405471) (lf 9371783745845017919518) (lf 106115691405471) (lf 106115691405471)) (node (lf 778271) (lf 129756532932628) (lf 778271) (lf 778271)) (node (lf 3178773) (lf 801730897383931940) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074084997) (lf 3244363) (lf 130854501072952) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 927825091356753944) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7181295691) (lf 113261777895476) (lf 7181295691) (lf 7181295691)) (node (lf 7449960523) (lf 122609505796152) (lf 7449960523) (lf 7449960523))) (node (node (lf 10403029131) (lf 3408255) (lf 10403029131) (lf 10403029131)) (node (lf 130303739076749) (lf 9298113859841822457880) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465229) (lf 9371873833230728282170) (lf 5436465229) (lf 5436465229)) (node (lf 1126034063570387122) (lf 7674611221371986198536) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 10035389090457605734408) (lf 12080021539) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11511056563710483300376) (lf 927853678659469340) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 5973385289) (lf 1071972718918615048) (lf 5973385289) (lf 5973385289)) (node (lf 14093884496544365527102) (lf 936838887815544852) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10671579275) (lf 7084234350616960499728) (lf 10671579275) (lf 10671579275)) (node (lf 12953575613) (lf 11544100904) (lf 12953575613) (lf 12953575613)) (node (lf 876647) (lf 950373881590972452) (lf 876647) (lf 876647)) (node (lf 3408159) (lf 103365233475622) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134610055) (lf 3424599) (lf 1062957276816310340) (lf 10134610055)) (node (lf 57727112241189) (lf 6641584554839210524696) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344237589254090412032012) (lf 116561118134336) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315693645) (lf 134154580099188) (lf 7315693645) (lf 7315693645))) (node (node (lf 9887797112474035109892) (lf 864774695835664408) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11289920812058490978322) (lf 810740295393411100) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 6510223377) (lf 9371864829330008408128) (lf 6510223377) (lf 6510223377)) (node (lf 16980549845) (lf 936852085713534984) (lf 16980549845) (lf 16980549845))) (node (node (lf 945853788618670227) (lf 14228676692) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 105015911276699) (lf 6862945487022662680606) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810587) (lf 1004393985898496014) (lf 1810587) (lf 1810587)) (node (lf 139654889996480) (lf 1098976173398310932) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 10551960982613777399822) (lf 6862900443329807499280) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907840344261) (lf 7822257249148155150376) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 1004417077253636134) (lf 1990851) (lf 1990851)) (node (lf 3195179) (lf 97860293378096) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 1044939574134423600) (lf 155659)) (node (lf 123155906756752) (lf 112159850332176) (lf 123155906756752) (lf 123155906756752)) (node (lf 1646665) (lf 12886310976) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 116010422517808) (lf 15369543845) (lf 15369543845))) (node (node (lf 92918464454791) (lf 3342697) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447385737) (lf 138548666662936) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707800064226900869260) (lf 138553498501216) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773485263) (lf 1071986468652433516) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9961593097067841052678) (lf 138546786885660) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 31339638464533) (lf 17046683676) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728659) (lf 9372081009808703979598) (lf 1728659) (lf 1728659)) (node (lf 16980599027) (lf 103363488645132) (lf 16980599027) (lf 16980599027))) (node (node (lf 10671562903) (lf 900827140743299136) (lf 10671562903) (lf 10671562903)) (node (lf 139100905971885) (lf 138549069316126) (lf 139100905971885) (lf 139100905971885)) (node (lf 6241755165) (lf 116009617113108) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 1099008059235991572) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3195205) (lf 1071960077353467954) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 9371810759746200797200) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128106595147913) (lf 954873083708735560) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282128667113555558440) (lf 116011094655026) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7379382255801213173892) (lf 3449251) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053944578930204834) (lf 7600923333064909127704) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 131405532717255) (lf 7379562422871689527354) (lf 131405532717255) (lf 131405532717255)) (node (lf 7315529777) (lf 1071931485487005704) (lf 7315529777) (lf 7315529777))) (node (node (lf 26939175854093) (lf 1134996726899245086) (lf 26939175854093) (lf 26939175854093)) (node (lf 12819161239) (lf 918839882200645660) (lf 12819161239) (lf 12819161239)) (node (lf 778263) (lf 122604673695752) (lf 778263) (lf 778263)) (node (lf 16980599021) (lf 1071934784022118414) (lf 16980599021) (lf 16980599021))) (node (node (lf 10330573028832560988180) (lf 1144026468625399884) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 17114325179) (lf 7822284265248361283614) (lf 17114325179) (lf 17114325179)) (node (lf 1826975) (lf 950350791846445092) (lf 1826975) (lf 1826975)) (node (lf 3375385) (lf 936838887815708708) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 1098992666072973368) (lf 13221798021)) (node (lf 1324080283297005574) (lf 774706007527112728) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 13758980235) (lf 139650057355316) (lf 13758980235) (lf 13758980235)) (node (lf 16846266603) (lf 130856044576824) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476787339) (lf 107212987195422) (lf 11476787339) (lf 11476787339)) (node (lf 1062944631225090188) (lf 9372080980121890029592) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523123217) (lf 9298167921729048674362) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727329300565) (lf 936823494652854280) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 9731956873) (lf 12482723875) (lf 9731956873) (lf 9731956873)) (node (lf 67623924949035) (lf 1144026463994478620) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973286937) (lf 950352989259120652) (lf 5973286937) (lf 5973286937)) (node (lf 17114816703) (lf 1098971775351734292) (lf 17114816703) (lf 17114816703))) (node (node (lf 837756402512576650) (lf 756683904920027152) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 565315) (lf 105564391079976) (lf 565315) (lf 565315)) (node (lf 942147) (lf 1062965521542905892) (lf 942147) (lf 942147)) (node (lf 3178789) (lf 9002812839971183280166) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 1071971073140834384) (lf 13356032135)) (node (lf 31338833174537) (lf 11543969816) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306155323595) (lf 112163608428616) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639725) (lf 1071972722542493758) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112711552835723) (lf 1135014318682636312) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308936883) (lf 927833887449874460) (lf 16308936883) (lf 16308936883)) (node (lf 123709085573321) (lf 9371873836529263165504) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443416757) (lf 7674701293364533772296) (lf 16443416757) (lf 16443416757))) (node (node (lf 29139004497941) (lf 16912449571) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816351084699) (lf 9371702681051725103134) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728715) (lf 116008006647822) (lf 1728715) (lf 1728715)) (node (lf 3227907) (lf 129749620293652) (lf 3227907) (lf 3227907))) (node (node (lf 10671579279) (lf 9371657637358869921808) (lf 10671579279) (lf 10671579279)) (node (lf 125908377247941) (lf 7527136365566029725736) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 1071972720931880998) (lf 7047258149) (lf 7047258149)) (node (lf 3326251) (lf 1071954575231434800) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 1071964470836232240) (lf 1204357)) (node (lf 303139) (lf 139647641436176) (lf 303139) (lf 303139)) (node (lf 57729259970569) (lf 14228488276) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 14966816816) (lf 7986798631) (lf 7986798631))) (node (node (lf 110512261111943) (lf 3375473) (lf 110512261111943) (lf 110512261111943)) (node (lf 127554691580040) (lf 8264952076524132401176) (lf 127554691580040) (lf 127554691580040)) (node (lf 1695823) (lf 7527109350565335220276) (lf 1695823) (lf 1695823)) (node (lf 131407344877774) (lf 846753704886501384) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 113809185431687) (lf 139648916504604) (lf 113809185431687) (lf 113809185431687)) (node (lf 11363716797751741415444) (lf 927840484519739420) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 102762974726248130400632900) (lf 116009886015530) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114816747) (lf 801717703244398604) (lf 17114816747) (lf 17114816747))) (node (node (lf 1237139) (lf 954870336271843392) (lf 1237139) (lf 1237139)) (node (lf 1564735) (lf 7822230222052832739358) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 116010422517780) (lf 16980386013) (lf 16980386013)) (node (lf 3211535) (lf 7674593222366639472676) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 8781695112063214223410) (lf 4630585349)) (node (lf 125905692598437) (lf 9371864802941729341456) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107132035209) (lf 1008922876307046484) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241449) (lf 1062965522482430002) (lf 15638241449) (lf 15638241449))) (node (node (lf 7379454317793767399556) (lf 3391869) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 103915460059301) (lf 9371810764144247308312) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092566125297862) (lf 9298023806540972556346) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1657385142991847472) (lf 846766899026231304) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 44533509398543) (lf 13087604776) (lf 44533509398543) (lf 44533509398543)) (node (lf 12752044182) (lf 1135012667535654940) (lf 12752044182) (lf 12752044182)) (node (lf 103367511432038938879508502) (lf 116011094310920) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980484285) (lf 1062952875682791438) (lf 16980484285) (lf 16980484285))) (node (node (lf 10268885128) (lf 1135030264486920288) (lf 10268885128) (lf 10268885128)) (node (lf 1581121) (lf 8265060166213724373022) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348696) (lf 122606552743972) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522841) (lf 936852087592583204) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617319431) (lf 3457359) (lf 1099008059235991608) (lf 2617319431)) (node (lf 11342766215) (lf 7084261376612771282968) (lf 11342766215) (lf 11342766215)) (node (lf 1679437) (lf 113262180548666) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 122608701374532) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 878288798956634136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737416572945) (lf 900806791724777500) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750395977) (lf 7600959383852160712768) (lf 53331750395977) (lf 53331750395977)) (node (lf 13724904574675183108148) (lf 9002812823478508863496) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 114908697043081) (lf 12885450816) (lf 114908697043081) (lf 114908697043081)) (node (lf 94905178124557991190806554) (lf 1144027563506122780) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1007691) (lf 122608164110348) (lf 1007691) (lf 1007691)) (node (lf 2089213) (lf 114354578391060) (lf 2089213) (lf 2089213))) (node (node (lf 1279072873654468628) (lf 864770297587531792) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1663171) (lf 116559507521576) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 950352991003951142) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 1044938478783889446) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40133852209159) (lf 3375457) (lf 1071986466303623276) (lf 40133852209159)) (node (lf 26940786647049) (lf 927836091439497240) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886871693) (lf 113263388508236) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 1071972722945146948) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918813498284261508) (lf 286748) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824083) (lf 1409052) (lf 12550824083) (lf 12550824083)) (node (lf 114912724066449) (lf 9298167925027583557696) (lf 114912724066449) (lf 114912724066449)) (node (lf 9298262528114529304756) (lf 8707800026287440527368) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 46731190509573) (lf 17047249022) (lf 46731190509573) (lf 46731190509573)) (node (lf 9224227824150620029082) (lf 918828892587393054) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1663131) (lf 1004407180038225934) (lf 1663131) (lf 1663131)) (node (lf 3293443) (lf 114361826410516) (lf 3293443) (lf 3293443))) (node (node (lf 105014031999119) (lf 7527028265980833103888) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412634141899923931268) (lf 9371810772940340330536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 116009885696042) (lf 7852564549) (lf 7852564549)) (node (lf 3309873) (lf 127550328602672) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1062977062656868400) (lf 1204359)) (node (lf 1351843) (lf 7527109330774125920272) (lf 1351843) (lf 1351843)) (node (lf 99135754491495030974873608) (lf 900818893063913524) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638257831) (lf 116012436029488) (lf 15638257831) (lf 15638257831))) (node (node (lf 92919001325701) (lf 3482023) (lf 92919001325701) (lf 92919001325701)) (node (lf 1342130966965346338) (lf 7527109335172172431384) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 100948774286038799349235726) (lf 9371846808334429126708) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449976937) (lf 846754804398145544) (lf 7449976937) (lf 7449976937))) (node (node (lf 711647915559436422) (lf 878300893987373086) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702859460773) (lf 1144013269854748700) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269653364932) (lf 116007603699720) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9372081034555501134010) (lf 882808890453426188) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1253401) (lf 1135014321366990912) (lf 1253401) (lf 1253401)) (node (lf 69823216705567) (lf 7527109338470707314718) (lf 69823216705567) (lf 69823216705567)) (node (lf 1135030266232471756) (lf 116011630624788) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3408145) (lf 103365099257892) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483200005) (lf 3457353) (lf 107764756545592) (lf 2483200005)) (node (lf 125906229502117) (lf 10200776728) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044949476249747592) (lf 102266661453876) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1925227) (lf 14966816824) (lf 1925227) (lf 1925227))) (node (node (lf 5033271307) (lf 3506557) (lf 5033271307) (lf 5033271307)) (node (lf 130304812884139) (lf 9298077831044803428376) (lf 130304812884139) (lf 130304812884139)) (node (lf 8781650092016033906830) (lf 8265060181606887161914) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332403) (lf 747672308692598792) (lf 8255332403) (lf 8255332403))) (node (node (lf 44533509398537) (lf 102266124582947) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339638497305) (lf 954873077803057180) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826967) (lf 1004417075240370184) (lf 1826967) (lf 1826967)) (node (lf 2089087) (lf 90163174998036) (lf 2089087) (lf 2089087))) (node (node (lf 2080595987) (lf 684626310076760080) (lf 2080595987) (lf 2080595987)) (node (lf 175926223028272) (lf 9298113863140357341214) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843409) (lf 116011094540324) (lf 1843409) (lf 1843409)) (node (lf 3473693) (lf 1098981674178215972) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597689991) (lf 3391829) (lf 1071961177536184382) (lf 9597689991)) (node (lf 1384489) (lf 7822131139562495524888) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 139650460008506) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 129756533588076) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42333143965709) (lf 837753097467224088) (lf 42333143965709) (lf 42333143965709)) (node (lf 1369129474381381648) (lf 1008893184392282140) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 5436448785) (lf 9371846814931498893376) (lf 5436448785) (lf 5436448785)) (node (lf 16443662517) (lf 1062924286098341896) (lf 16443662517) (lf 16443662517))) (node (node (lf 1543675923) (lf 13691805772) (lf 1543675923) (lf 1543675923)) (node (lf 103916399648939) (lf 1135030259721961500) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827037) (lf 1004417075508805644) (lf 1827037) (lf 1827037)) (node (lf 2072801) (lf 134148203610132) (lf 2072801) (lf 2072801))) (node (node (lf 1302559) (lf 1143993478645252112) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 7822230227550390878248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 122606687027238) (lf 1892547) (lf 1892547)) (node (lf 3227943) (lf 1098971775351849002) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40134926016521) (lf 3490145) (lf 8781695118660283990078) (lf 40134926016521)) (node (lf 57727112224777) (lf 98966247473176) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306960662733) (lf 139651667968076) (lf 130306960662733) (lf 130306960662733)) (node (lf 1067481769849749676) (lf 1071972723750453328) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1171471) (lf 107215269134364) (lf 1171471) (lf 1171471)) (node (lf 8929061900174174208146) (lf 12482723868) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1008921229322190992) (lf 8265060189303468556360) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1999080) (lf 639588116121894924) (lf 1999080) (lf 1999080))) (node (node (lf 83418980840616371656237060) (lf 1144013272338382900) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 106115557187765) (lf 98966650126366) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510321749) (lf 1044951121556996110) (lf 6510321749) (lf 6510321749)) (node (lf 3514795) (lf 1098982770468175892) (lf 3514795) (lf 3514795))) (node (node (lf 15100797081) (lf 9371702673355143708688) (lf 15100797081) (lf 15100797081)) (node (lf 5302198343) (lf 8265069178910537269288) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 1004410480452206634) (lf 16443580645) (lf 16443580645)) (node (lf 3277107) (lf 104466221613104) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 90117) (lf 3211577) (lf 130854501072944) (lf 90117)) (node (lf 15101075609) (lf 102264245534736) (lf 15101075609) (lf 15101075609)) (node (lf 13893165191) (lf 9371954888128416448552) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 1062965521945559082) (lf 15906676901) (lf 15906676901))) (node (node (lf 79791760605869320014209030) (lf 3228003) (lf 8781695128555888640080) (lf 79791760605869320014209030)) (node (lf 92919941079177) (lf 113259898847256) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306960629901) (lf 123159530176596) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735143) (lf 1071984268823871592) (lf 8523735143) (lf 8523735143))) (node (node (lf 9961376916589078724614) (lf 116561319460892) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 29140480991253) (lf 14227767324) (lf 29140480991253) (lf 29140480991253)) (node (lf 1745107) (lf 9298167931624653324364) (lf 1745107) (lf 1745107)) (node (lf 8389615675) (lf 76969572204556) (lf 8389615675) (lf 8389615675))) (node (node (lf 2080563219) (lf 864793387533336634) (lf 2080563219) (lf 2080563219)) (node (lf 139100906021037) (lf 113260301500446) (lf 139100906021037) (lf 139100906021037)) (node (lf 8389369941) (lf 1071979316391034894) (lf 8389369941) (lf 8389369941)) (node (lf 3326217) (lf 1062977062656868372) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3522881) (lf 1062947375842525234) (lf 1597579)) (node (lf 10773132748219717271556) (lf 7600923328666862616592) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 110514274869385) (lf 900822191598796858) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 130856849883184) (lf 1908841) (lf 1908841))) (node (node (lf 110512261177481) (lf 3277173) (lf 110512261177481) (lf 110512261177481)) (node (lf 129205167038635) (lf 9371783742546483036184) (lf 129205167038635) (lf 129205167038635)) (node (lf 131405666967751) (lf 9371900851529957670964) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449747505) (lf 74770548949000) (lf 7449747505) (lf 7449747505))) (node (node (lf 927828394254614662) (lf 954870333990141982) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134153036538020) (lf 1135009369000722460) (lf 134153036538020) (lf 134153036538020)) (node (lf 729159) (lf 950352988990685192) (lf 729159) (lf 729159)) (node (lf 1711436586065690716) (lf 846770197963816974) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 48932092846089) (lf 1144024269602144328) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953575583) (lf 7379562407478526738462) (lf 12953575583) (lf 12953575583)) (node (lf 1843423) (lf 129757338238996) (lf 1843423) (lf 1843423)) (node (lf 3227925) (lf 846774597486788644) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221568645) (lf 3342667) (lf 134153036005432) (lf 13221568645)) (node (lf 8412526037914533249156) (lf 954846689523630104) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99740291179273090748661770) (lf 116560312827956) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960491) (lf 127557509644344) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884109) (lf 9371900836136794882072) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523155985) (lf 8265096210403906191418) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007157) (lf 74770549178376) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 12080930868) (lf 79724190736521) (lf 79724190736521)) (node (lf 1531963) (lf 954875276826345500) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 1098994316682887176) (lf 5973385241) (lf 5973385241)) (node (lf 14093884494345342271550) (lf 1098968476816801812) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12550660251) (lf 9297843639466133225488) (lf 12550660251) (lf 12550660251)) (node (lf 1581247) (lf 954857690277511208) (lf 1581247) (lf 1581247)) (node (lf 942183) (lf 1004417077119418404) (lf 942183) (lf 942183)) (node (lf 3473695) (lf 936839987327270950) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3473751) (lf 1071964476071067716) (lf 11208351879)) (node (lf 31339370061863) (lf 7527028270378879615000) (lf 31339370061863) (lf 31339370061863)) (node (lf 100344827939109294114947084) (lf 123158187999296) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501005) (lf 1004417078864248894) (lf 8389501005) (lf 8389501005))) (node (node (lf 9887797112474236461060) (lf 878307490654584856) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 92487031319405306755432466) (lf 837761893560287260) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912858317001) (lf 7822347334334842257472) (lf 114912858317001) (lf 114912858317001)) (node (lf 16980549813) (lf 1044938476770623496) (lf 16980549813) (lf 16980549813))) (node (node (lf 15944596496403) (lf 15033172003) (lf 15944596496403) (lf 15944596496403)) (node (lf 138001528610995) (lf 7084306415907579953182) (lf 138001528610995) (lf 138001528610995)) (node (lf 1827019) (lf 950352989393338382) (lf 1827019) (lf 1827019)) (node (lf 3162371) (lf 12616925204) (lf 3162371) (lf 3162371))) (node (node (lf 10551960982613777367054) (lf 7526983229984559317008) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 112713432342661) (lf 8264979106917989695528) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 1044951123167608870) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244331) (lf 103366038798384) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 1071961172301299760) (lf 77978150488493595035746308)) (node (lf 123158188507288) (lf 116557896908816) (lf 123158188507288) (lf 123158188507288)) (node (lf 40136939708425) (lf 13423181896) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 14160429104) (lf 1892455) (lf 1892455))) (node (node (lf 110510650499207) (lf 3309933) (lf 110510650499207) (lf 110510650499207)) (node (lf 92919873962120) (lf 139648178307096) (lf 92919873962120) (lf 92919873962120)) (node (lf 8707854109071898132620) (lf 139653010145376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773452495) (lf 1099009165123027054) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 87420906365067) (lf 138549404860444) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325255864357) (lf 864790088797028380) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 9298167936022699835476) (lf 1744981) (lf 1744981)) (node (lf 16980599019) (lf 882782497342357516) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268893319) (lf 918839888039215168) (lf 10268893319) (lf 10268893319)) (node (lf 1135012671898730676) (lf 139648580960286) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 8389369885) (lf 116009885581332) (lf 8389369885) (lf 8389369885)) (node (lf 3293453) (lf 747687701318516772) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 3227973) (lf 9002893911361545863218) (lf 872488965)) (node (lf 10773348927598900822020) (lf 7527172381168909221904) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128107132035269) (lf 1144024268058640456) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 950367285460631602) (lf 15638257865) (lf 15638257865))) (node (node (lf 7379454313395251101828) (lf 3187075) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053936882281627786) (lf 7822284261949826400280) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 113813078204559) (lf 7527136375461634375738) (lf 113813078204559) (lf 113813078204559)) (node (lf 7047094321) (lf 1098953083653881864) (lf 7047094321) (lf 7047094321))) (node (node (lf 44531361898509) (lf 1134993975838007326) (lf 44531361898509) (lf 44531361898509)) (node (lf 12752142502) (lf 927847081589604380) (lf 12752142502) (lf 12752142502)) (node (lf 974919) (lf 950357387037261832) (lf 974919) (lf 974919)) (node (lf 16980598973) (lf 882808890587643918) (lf 16980598973) (lf 16980598973))) (node (node (lf 10330573028832560988168) (lf 1008919579315667022) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 140200551866527) (lf 8265006123018195828766) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843297) (lf 1004393987374891044) (lf 1843297) (lf 1843297)) (node (lf 3408153) (lf 1044925280483213348) (lf 3408153) (lf 3408153)))) (node (node (node (lf 882795696314450053) (lf 3490125) (lf 1062977062656868408) (lf 882795696314450053)) (node (lf 1324114368224616482) (lf 86871619387416) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 15772278987) (lf 105565599039546) (lf 15772278987) (lf 15772278987)) (node (lf 15906726091) (lf 134154579509304) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 13087408144) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763674252) (lf 10603446300) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510223439) (lf 9371954898024021098554) (lf 6510223439) (lf 6510223439)) (node (lf 68727329300533) (lf 1044909887320358920) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 114908697059465) (lf 12483584058) (lf 114908697059465) (lf 114908697059465)) (node (lf 11585104751532957909018) (lf 954876376337989660) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 761931) (lf 122604942131212) (lf 761931) (lf 761931)) (node (lf 17114718399) (lf 97859890708500) (lf 17114718399) (lf 17114718399))) (node (node (lf 15944730714125) (lf 9663905808) (lf 15944730714125) (lf 15944730714125)) (node (lf 614467) (lf 109962437656616) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 1071972720797663268) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 103365233541158) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3490139) (lf 1098992670905106512) (lf 7305658333200028598407)) (node (lf 57728185999399) (lf 810742501127651352) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912724082829) (lf 116561655005256) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307900154029) (lf 950373883738456132) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95117487743109) (lf 1144021517937393688) (lf 95117487743109) (lf 95117487743109)) (node (lf 102816485367955) (lf 954855485616750620) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912858284177) (lf 8265096213702441074752) (lf 114912858284177) (lf 114912858284177)) (node (lf 139104664461493) (lf 8707718961494147710984) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46731190542357) (lf 16912769148) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260109995) (lf 11544018974) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056403) (lf 122605076414478) (lf 2056403) (lf 2056403)) (node (lf 3252619) (lf 130849266139156) (lf 3252619) (lf 3252619))) (node (node (lf 12819095707) (lf 92368640737296) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289221) (lf 7822284270745919422504) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 1098994318696153126) (lf 7852630117) (lf 7852630117)) (node (lf 3178801) (lf 1098976173398310960) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335429) (lf 3162431) (lf 1044949469739221040) (lf 1335429)) (node (lf 319523) (lf 6862999522521609830416) (lf 319523) (lf 319523)) (node (lf 57729796874249) (lf 15033794656) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 116011227922480) (lf 6912794663) (lf 6912794663))) (node (node (lf 84122371432581) (lf 3408241) (lf 84122371432581) (lf 84122371432581)) (node (lf 127554691563656) (lf 9371756720948718764056) (lf 127554691563656) (lf 127554691563656)) (node (lf 61028331806795) (lf 7822257255745224917044) (lf 61028331806795) (lf 61028331806795)) (node (lf 139654017663182) (lf 7674476113383164837896) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 113810124972175) (lf 139651063988252) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915996995749) (lf 954862082686615580) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762089264516544363790356) (lf 130856044576863) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114816699) (lf 9002812825677532119052) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671546503) (lf 1008911880586788928) (lf 10671546503) (lf 10671546503)) (node (lf 35738356244511) (lf 9371756724247253647390) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832804045) (lf 14160429076) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 8560036937906308562980) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409392645) (lf 3375433) (lf 8781713126461723738162) (lf 1409392645)) (node (lf 99517145063557) (lf 9372080975723843518480) (lf 99517145063557) (lf 99517145063557)) (node (lf 1044949476249747652) (lf 1144030865128407124) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 128108474212521) (lf 1071972721737187378) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 8265042148516679974936) (lf 95119232770189) (lf 95119232770189)) (node (lf 8191291231262545068174) (lf 9371810782835944980538) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1657384043480219696) (lf 7674584199774221926408) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 26939175837705) (lf 864783498371137576) (lf 26939175837705) (lf 26939175837705)) (node (lf 104465551376534) (lf 1144019866924613660) (lf 104465551376534) (lf 104465551376534)) (node (lf 1728711) (lf 122608164077576) (lf 1728711) (lf 1728711)) (node (lf 16980353213) (lf 8781532962685419290638) (lf 16980353213) (lf 16980353213))) (node (node (lf 1269787) (lf 1144037463741677664) (lf 1269787) (lf 1269787)) (node (lf 35738356228145) (lf 9371864810638310735902) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457348688) (lf 950357388916310052) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375389) (lf 1044938478649671716) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543626759) (lf 3490127) (lf 882809993186279486) (lf 1543626759)) (node (lf 15503532199) (lf 7379409281792660979736) (lf 15503532199) (lf 15503532199)) (node (lf 59928551710789) (lf 116560715481146) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 116012436914256) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 756688304778575896) (lf 1155085) (lf 1155085)) (node (lf 4362477609) (lf 918821190502694940) (lf 4362477609) (lf 4362477609)) (node (lf 5436448841) (lf 7822320312737077985344) (lf 5436448841) (lf 5436448841)) (node (lf 13724936101521842143284) (lf 103363220275208) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 14026940557) (lf 13087801408) (lf 14026940557) (lf 14026940557)) (node (lf 105016045559987) (lf 1008922871206674460) (lf 105016045559987) (lf 105016045559987)) (node (lf 614427) (lf 1004407179904008204) (lf 614427) (lf 614427)) (node (lf 17114833089) (lf 127550328537108) (lf 17114833089) (lf 17114833089))) (node (node (lf 1279072873654468620) (lf 927820693310242832) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1613893) (lf 123156577386536) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 122606686961702) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 1062952877293404198) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40134925950983) (lf 3408225) (lf 1099009163579523182) (lf 40134925950983)) (node (lf 57727649128485) (lf 954857689203769368) (lf 57727649128485) (lf 57727649128485)) (node (lf 121510062301381) (lf 116561923440716) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127393965) (lf 1062963868517163088) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828891648401546) (lf 1335324) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16308986035) (lf 112161729380380) (lf 16308986035) (lf 16308986035)) (node (lf 123709085556881) (lf 9371954901322555981888) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800691) (lf 8781587002582412951560) (lf 8523800691) (lf 8523800691))) (node (node (lf 46732801187861) (lf 878304193998700596) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150619963546) (lf 954857689606422558) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056347) (lf 1004410478573158414) (lf 2056347) (lf 2056347)) (node (lf 3318163) (lf 129754989428756) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140077751713934) (lf 7600815242275805528080) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670170696942895236) (lf 9371846801737359360040) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 116011094589482) (lf 7852564517) (lf 7852564517)) (node (lf 3162419) (lf 129749620293680) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1071984262045827120) (lf 1335431)) (node (lf 1368227) (lf 7600896307069098344464) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485877768) (lf 918833291573428276) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911047) (lf 127557509644336) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187370117) (lf 3506545) (lf 110511187370117) (lf 110511187370117)) (node (lf 1342130965958639626) (lf 7600896311467144855576) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100949364644900102929465358) (lf 9371864822732938641460) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449976913) (lf 7674485120582419595272) (lf 7449976913) (lf 7449976913))) (node (node (lf 7600770206283894702214) (lf 837759151492251678) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103366241173668) (lf 864793387331960860) (lf 103366241173668) (lf 103366241173668)) (node (lf 120960574963908) (lf 122604673466376) (lf 120960574963908) (lf 120960574963908)) (node (lf 2072701) (lf 936852085981970444) (lf 2072701) (lf 2072701))) (node (node (lf 31337759301653) (lf 1144021520621748288) (lf 31337759301653) (lf 31337759301653)) (node (lf 1432179870104240158) (lf 7600896314765679738910) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 794719) (lf 116012436029460) (lf 794719) (lf 794719)) (node (lf 3440913) (lf 936838887815643172) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630683653) (lf 3490121) (lf 114361826410552) (lf 4630683653)) (node (lf 125905692565637) (lf 864774695634042904) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044949476249731208) (lf 105565196386356) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449976939) (lf 116011630624824) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885804043) (lf 3539325) (lf 2885804043) (lf 2885804043)) (node (lf 130303739125901) (lf 9371864807339775852568) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712209) (lf 9298077849736501100602) (lf 1712209) (lf 1712209)) (node (lf 16846332147) (lf 846767998537875464) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035389073414974177288) (lf 107215270019136) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 35737953443865) (lf 1008916274136809500) (lf 35737953443865) (lf 35737953443865)) (node (lf 1630359) (lf 1044951121154342920) (lf 1630359) (lf 1630359)) (node (lf 69826975227967) (lf 801730896981164052) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 2080595979) (lf 5829855753602429288464) (lf 2080595979) (lf 2080595979)) (node (lf 1441187619047669808) (lf 9371900839435329765406) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 843877) (lf 122608164306980) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 9002947946860493013028) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134560903) (lf 3424597) (lf 1098982775300456510) (lf 10134560903)) (node (lf 26940786663461) (lf 9297870665461944008728) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162573) (lf 109964048269376) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 129757338894444) (lf 1941613) (lf 1941613))) (node (node (lf 9887580933094851559428) (lf 878304192119652376) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466419) (lf 1134993975837704220) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 7600977398250670227520) (lf 6510223433) (lf 6510223433)) (node (lf 139104664576181) (lf 1098953083654176776) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3422724115) (lf 13826023502) (lf 3422724115) (lf 3422724115)) (node (lf 103916399648923) (lf 1144037459110920220) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810643) (lf 1062972117002059788) (lf 1810643) (lf 1810643)) (node (lf 2072769) (lf 97860293378068) (lf 2072769) (lf 2072769))) (node (node (lf 34636696838159) (lf 6198817656675055681552) (lf 34636696838159) (lf 34636696838159)) (node (lf 97926681115941660810297348) (lf 9371756729744811786280) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 116011094556710) (lf 1990891) (lf 1990891)) (node (lf 3260711) (lf 936852087995236394) (lf 3260711) (lf 3260711)))) (node (node (node (lf 40134926082057) (lf 3514795) (lf 8707800059272789360708) (lf 40134926082057)) (node (lf 31339370061833) (lf 102264782405656) (lf 31339370061833) (lf 31339370061833)) (node (lf 121510062301325) (lf 116562057658446) (lf 121510062301325) (lf 121510062301325)) (node (lf 1135037413930401964) (lf 1071979320820219984) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 17043571204107) (lf 112155286593564) (lf 17043571204107) (lf 17043571204107)) (node (lf 1482805) (lf 12885426204) (lf 1482805) (lf 1482805)) (node (lf 1008921229322158224) (lf 9371864833728054919240) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056315) (lf 846754804666581004) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 1144013269854871604) (lf 1237015) (lf 1237015)) (node (lf 106115557187757) (lf 102265185058846) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510321741) (lf 1044957718626762766) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 1098986069003108372) (lf 3178761) (lf 3178761))) (node (node (lf 12953313425) (lf 11543904272) (lf 12953313425) (lf 12953313425)) (node (lf 13893181639) (lf 9371873823335123632168) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 950373881993625642) (lf 15638241477) (lf 15638241477)) (node (lf 3309875) (lf 107764756545584) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 90119) (lf 3227961) (lf 134153036005424) (lf 90119)) (node (lf 15101075601) (lf 105562780467216) (lf 15101075601) (lf 15101075601)) (node (lf 15503777927) (lf 12081004596) (lf 15503777927) (lf 15503777927)) (node (lf 16443547845) (lf 1071972721200316458) (lf 16443547845) (lf 16443547845))) (node (node (lf 79791760605869320014209028) (lf 3309923) (lf 8781713142954398154832) (lf 79791760605869320014209028)) (node (lf 128104447402149) (lf 116558433779736) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898132676) (lf 138552693194836) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735119) (lf 1099005866588143720) (lf 8523735119) (lf 8523735119))) (node (node (lf 9961593089371192508422) (lf 123156241842204) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 64324987412517) (lf 15033171996) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728707) (lf 9371954907919625748556) (lf 1728707) (lf 1728707)) (node (lf 8523833403) (lf 1098955282677137420) (lf 8523833403) (lf 8523833403))) (node (node (lf 2080563207) (lf 1008908582051905594) (lf 2080563207) (lf 2080563207)) (node (lf 106115557138605) (lf 116558836432926) (lf 106115557138605) (lf 106115557138605)) (node (lf 6241820701) (lf 1098994317085540366) (lf 6241820701) (lf 6241820701)) (node (lf 3178765) (lf 1071984262045827092) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3547567) (lf 1098976173398360114) (lf 1597587)) (node (lf 10773348927599102173218) (lf 8265006115321614434320) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 128107132035271) (lf 1008908582655885370) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047258185) (lf 134154579509296) (lf 7047258185) (lf 7047258185))) (node (node (lf 110512261243017) (lf 3342709) (lf 110512261243017) (lf 110512261243017)) (node (lf 129204227498123) (lf 7379562404179991855128) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912858267791) (lf 9371954894725486215220) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315726417) (lf 103363219980296) (lf 7315726417) (lf 7315726417))) (node (node (lf 1187857) (lf 1008913529518686238) (lf 1187857) (lf 1187857)) (node (lf 12819259559) (lf 1144016568389681180) (lf 12819259559) (lf 12819259559)) (node (lf 974937) (lf 1004396184519131144) (lf 974937) (lf 974937)) (node (lf 1711436585663037532) (lf 103363622862862) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10330428896601853558792) (lf 1135019269370642508) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17114341567) (lf 7527136360068471586846) (lf 17114341567) (lf 17114341567)) (node (lf 1827023) (lf 130856044576788) (lf 1827023) (lf 1827023)) (node (lf 3277077) (lf 9002812838871671652388) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074117765) (lf 3375437) (lf 1098986069003108408) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 1008889885857382424) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893214411) (lf 123157382692916) (lf 13893214411) (lf 13893214411)) (node (lf 7181262891) (lf 127558314950712) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 846771849111306380) (lf 9298167903037351002136) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412361) (lf 9298113878533520130106) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727329415253) (lf 103363220209672) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9731956877) (lf 12080144436) (lf 9731956877) (lf 9731956877)) (node (lf 34638576115755) (lf 1008918473160097820) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288969) (lf 116007872135180) (lf 6510288969) (lf 6510288969)) (node (lf 115457101795695841518534718) (lf 801734195516096532) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12550627475) (lf 9371630615761105649680) (lf 12550627475) (lf 12550627475)) (node (lf 1581245) (lf 98967321215016) (lf 1581245) (lf 1581245)) (node (lf 942187) (lf 1044951123033391140) (lf 942187) (lf 942187)) (node (lf 3490079) (lf 1044926379994775590) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3490135) (lf 1044949475376562256) (lf 13355835527)) (node (lf 26940786663433) (lf 7822176175558769311768) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114897932) (lf 138551351017536) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429788191944845590604) (lf 1062965523287736382) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 95117487743115) (lf 918841536568459288) (lf 95117487743115) (lf 95117487743115)) (node (lf 12550840499) (lf 864783491727163420) (lf 12550840499) (lf 12550840499)) (node (lf 123709085573325) (lf 8265069192104676802624) (lf 123709085573325) (lf 123709085573325)) (node (lf 16443547861) (lf 1062952875280138248) (lf 16443547861) (lf 16443547861))) (node (node (lf 46731190509587) (lf 15033172035) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015911211163) (lf 7527028273677414498334) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056415) (lf 122605076348942) (lf 2056415) (lf 2056415)) (node (lf 3187075) (lf 107756703383572) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572064459407374) (lf 7600770206279531741200) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125908377215173) (lf 9297996775047603634216) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 1062965521677123622) (lf 1876069) (lf 1876069)) (node (lf 3260715) (lf 1044932977064558640) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1106053) (lf 3473723) (lf 936856480001851440) (lf 1106053)) (node (lf 123158188507280) (lf 123154966773776) (lf 123158188507280) (lf 123158188507280)) (node (lf 57729796874309) (lf 13691617356) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 14965735472) (lf 7047274535) (lf 7047274535))) (node (node (lf 92919001325703) (lf 3342701) (lf 92919001325703) (lf 92919001325703)) (node (lf 127554691580068) (lf 7379508360984463310872) (lf 127554691580068) (lf 127554691580068)) (node (lf 8707854107422429315212) (lf 139654889193596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144045712696983758) (lf 5239505895649074839560) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 113809185431691) (lf 138546787147804) (lf 113809185431691) (lf 113809185431691)) (node (lf 64325255864341) (lf 900818886352863260) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327672045589) (lf 9371954912317672259668) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980598971) (lf 936825693676109836) (lf 16980598971) (lf 16980598971))) (node (node (lf 1253527) (lf 918841539252813888) (lf 1253527) (lf 1253527)) (node (lf 1135012671898730668) (lf 6862999530218191224862) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 15101305045) (lf 122606955347988) (lf 15101305045) (lf 15101305045)) (node (lf 3326221) (lf 747687701855387684) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 9002947954557074407474) (lf 1409359877)) (node (lf 99517413531813) (lf 8265042144118633463824) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455598217) (lf 954875282731991116) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257833) (lf 950373882530496562) (lf 15638257833) (lf 15638257833))) (node (node (lf 7379454317793297612932) (lf 3219847) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8633913990596238000266) (lf 8265006119719660945432) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405532717199) (lf 7600923351756606799930) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657385143260479568) (lf 6125057697579801018376) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 26939175854089) (lf 1135014319085289502) (lf 26939175854089) (lf 26939175854089)) (node (lf 12752142486) (lf 954868679756480540) (lf 12752142486) (lf 12752142486)) (node (lf 581655) (lf 116007603994632) (lf 581655) (lf 581655)) (node (lf 16980549869) (lf 936852086116188174) (lf 16980549869) (lf 16980549869))) (node (node (lf 10330573028832560971784) (lf 1008922877850550356) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 17114325151) (lf 9298023791147809767454) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 950352990869733412) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424537) (lf 1098968476816965668) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3359055) (lf 1071984262045827128) (lf 1105927)) (node (lf 10847144904496058220550) (lf 6641539518842936737816) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893197963) (lf 109963645616186) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 122608298721342) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476885643) (lf 878307490117713936) (lf 11476885643) (lf 11476885643)) (node (lf 8707709974640019669132) (lf 810734797835190300) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412305) (lf 9372080998813587701818) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727329169461) (lf 801715504221143048) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14026940559) (lf 13087752250) (lf 14026940559) (lf 14026940559)) (node (lf 11585104751532957843482) (lf 1008919572671741980) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1007709) (lf 122604942196748) (lf 1007709) (lf 1007709)) (node (lf 140204578824383) (lf 3758489620) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1279038238836817932) (lf 810727101253779472) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1614019) (lf 112161460944936) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 1071979317867429924) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 936839987327336486) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3539291) (lf 1062977068025610344) (lf 1122313)) (node (lf 57727112241161) (lf 900814493675225112) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886871749) (lf 123158724870216) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 1044951125180874820) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112711552868493) (lf 107212987154460) (lf 112711552868493) (lf 112711552868493)) (node (lf 133603213615283) (lf 1008898681950502940) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709085573265) (lf 9298113881832055013440) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104664330421) (lf 7674728314962298044424) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46732801155093) (lf 16913031292) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010609527555859234970) (lf 810742501530304542) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1728667) (lf 116011094360078) (lf 1728667) (lf 1728667)) (node (lf 3260675) (lf 134148203675668) (lf 3260675) (lf 3260675))) (node (node (lf 10671546511) (lf 6862945479326081286160) (lf 10671546511) (lf 10671546511)) (node (lf 8412670172896167502018) (lf 8265006128515753967656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 116009885630506) (lf 7315693637) (lf 7315693637)) (node (lf 3211569) (lf 12616925232) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597573) (lf 3211583) (lf 1062963868517138480) (lf 1597573)) (node (lf 352291) (lf 9371756716550672252944) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877828) (lf 16912842876) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 122608297689136) (lf 16040927463) (lf 16040927463))) (node (node (lf 92918464454789) (lf 3441009) (lf 92918464454789) (lf 92918464454789)) (node (lf 1400875) (lf 7084387477402337886232) (lf 1400875) (lf 1400875)) (node (lf 61028331806735) (lf 9371783757939645825076) (lf 61028331806735) (lf 61028331806735)) (node (lf 139654017630414) (lf 6124958618387998687240) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 113810124955787) (lf 10940039198) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702859460787) (lf 1008905279020367900) (lf 134702859460787) (lf 134702859460787)) (node (lf 102762974726248130400632852) (lf 950337595827666952) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315707) (lf 936825693676175372) (lf 16846315707) (lf 16846315707))) (node (node (lf 1302679) (lf 1008913531800387648) (lf 1302679) (lf 1302679)) (node (lf 69823350956091) (lf 7084387480700872769566) (lf 69823350956091) (lf 69823350956091)) (node (lf 16980353237) (lf 14161510420) (lf 16980353237) (lf 16980353237)) (node (lf 3293455) (lf 801730896981262372) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483134469) (lf 3408201) (lf 9003074055346641010738) (lf 2483134469)) (node (lf 125906229469349) (lf 711652306021744664) (lf 125906229469349) (lf 125906229469349)) (node (lf 936859236700815496) (lf 1144037462198173792) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638012073) (lf 1098994319501459506) (lf 15638012073) (lf 15638012073))) (node (node (lf 1006739467) (lf 3441021) (lf 1006739467) (lf 1006739467)) (node (lf 130303739125925) (lf 9371846792941266337816) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125297806) (lf 9298059835337991585850) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679219) (lf 8560027915313891016712) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361882121) (lf 918841537642201128) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953542185) (lf 918844280247222300) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728663) (lf 950367282642059272) (lf 1728663) (lf 1728663)) (node (lf 139104664527037) (lf 8781587005880947834894) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 2080612379) (lf 1144052854756982908) (lf 2080612379) (lf 2080612379)) (node (lf 1441187619047669808) (lf 9298086841542593069086) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457315920) (lf 116009483042852) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391773) (lf 1062952877159186468) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617368583) (lf 3539279) (lf 936853188714823742) (lf 2617368583)) (node (lf 15503515783) (lf 7526983234382605828120) (lf 15503515783) (lf 15503515783)) (node (lf 42336231399437) (lf 123157785346106) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250155) (lf 127557510332520) (lf 16846250155) (lf 16846250155))) (node (node (lf 15944059559947) (lf 13087473688) (lf 15944059559947) (lf 15944059559947)) (node (lf 3288670225) (lf 927828389891653660) (lf 3288670225) (lf 3288670225)) (node (lf 6510223437) (lf 8265042170506912530496) (lf 6510223437) (lf 6510223437)) (node (lf 16980549875) (lf 936823494652919816) (lf 16980549875) (lf 16980549875))) (node (node (lf 14026940553) (lf 13423370312) (lf 14026940553) (lf 14026940553)) (node (lf 105016045559979) (lf 1135023662652096540) (lf 105016045559979) (lf 105016045559979)) (node (lf 1007643) (lf 1004410478438940684) (lf 1007643) (lf 1007643)) (node (lf 2089185) (lf 129749620228116) (lf 2089185) (lf 2089185))) (node (node (lf 10478164980977407000588) (lf 1008885487810871312) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 46734412161093) (lf 138549740404776) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 950357389050527782) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 801734195918815274) (lf 3162407) (lf 3162407)))) (node (node (node (lf 22541666230281) (lf 3440993) (lf 8707746012778725933118) (lf 22541666230281)) (node (lf 31338833158153) (lf 1008900884732313624) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306155323589) (lf 123158993305676) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930598604) (lf 1062965524495695952) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 918828891447050372) (lf 548892) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308920467) (lf 139649520484380) (lf 16308920467) (lf 16308920467)) (node (lf 123709085524113) (lf 9372081002112122585152) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523800679) (lf 9002947931467330224136) (lf 8523800679) (lf 8523800679))) (node (node (lf 83418980840614172431630340) (lf 954870335466537012) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224218816401005428890) (lf 1135001674701570078) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956932425629850) (lf 950373880114577422) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326211) (lf 130854501072916) (lf 3326211) (lf 3326211))) (node (node (lf 10671562897) (lf 8264898028930557345808) (lf 10671562897) (lf 10671562897)) (node (lf 8412670172895966150788) (lf 8265060171711282511912) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 122608164356138) (lf 6778560549) (lf 6778560549)) (node (lf 3195187) (lf 130849266139184) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 1071986461069115440) (lf 1597575)) (node (lf 1400995) (lf 9297996761853464100880) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485861384) (lf 954862088592457780) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 127558314950704) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261111941) (lf 3539313) (lf 110512261111941) (lf 110512261111941)) (node (lf 10994736881380117200906) (lf 7822257240352062128152) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100949364644900102929432590) (lf 7822347327737772490804) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976881) (lf 8781289765007005958152) (lf 7449976881) (lf 7449976881))) (node (node (lf 927820697673220230) (lf 878304192522305566) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1098981675319574692) (lf 900822184887795740) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134155184283858) (lf 950349690455752712) (lf 134155184283858) (lf 134155184283858)) (node (lf 14020088513050675347548) (lf 1044938477039058956) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 31337759301641) (lf 1008916280780783688) (lf 31337759301641) (lf 31337759301641)) (node (lf 1432213955031851066) (lf 7822257243650597011486) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 778319) (lf 127557509644308) (lf 778319) (lf 778319)) (node (lf 3457297) (lf 1044925280483147812) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630814725) (lf 3539273) (lf 127555966140472) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 900803493189877784) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663051) (lf 109963242962996) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 114354779979832) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033287691) (lf 3359103) (lf 5033287691) (lf 5033287691)) (node (lf 103915460010125) (lf 9371873814539030609944) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523156041) (lf 9371864826031473524794) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662515) (lf 7674593206973476683784) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389090457605750796) (lf 139649520787582) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1405158271937314856) (lf 1135017065582231580) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 122059885166742) (lf 1062965519663857672) (lf 122059885166742) (lf 122059885166742)) (node (lf 14093884496544902529118) (lf 90163711868948) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3959676955) (lf 774702708455309328) (lf 3959676955) (lf 3959676955)) (node (lf 175926222979120) (lf 9371954882630858309662) (lf 175926222979120) (lf 175926222979120)) (node (lf 876645) (lf 950363985986175012) (lf 876645) (lf 876645)) (node (lf 3522845) (lf 846770199574429734) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3473749) (lf 936856487249707076) (lf 11208302727)) (node (lf 31338833174565) (lf 9371657641756916432920) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551661581) (lf 112163071557696) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389501035) (lf 130856045215854) (lf 8389501035) (lf 8389501035))) (node (node (lf 9887797105876965343236) (lf 864774695634100248) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11289668610479358230546) (lf 1144001175226662940) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 53331750363153) (lf 8265060184905422045248) (lf 53331750363153) (lf 53331750363153)) (node (lf 134706483601589) (lf 855787292420718600) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12013723795) (lf 14227767331) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393267) (lf 1144052852273938460) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810635) (lf 116008006352910) (lf 1810635) (lf 1810635)) (node (lf 16980385985) (lf 103366038798356) (lf 16980385985) (lf 16980385985))) (node (node (lf 10551960965571011592206) (lf 86871082516496) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681115943859833552900) (lf 7084387486198430908456) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 122608164323366) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 1044938479052324906) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79790579942186610048679940) (lf 3539297) (lf 8781587035567761784900) (lf 79790579942186610048679940)) (node (lf 57728186064937) (lf 105563317338136) (lf 57728186064937) (lf 57728186064937)) (node (lf 130306155323533) (lf 123159127523406) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413527748780) (lf 1098994321514725456) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 17043571204103) (lf 112155286855708) (lf 17043571204103) (lf 17043571204103)) (node (lf 31339638579237) (lf 13422362652) (lf 31339638579237) (lf 31339638579237)) (node (lf 1008921229187940496) (lf 8265069196502723313736) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523849851) (lf 7674485122781442850828) (lf 8523849851) (lf 8523849851))) (node (node (lf 1677910035) (lf 1144021519816441908) (lf 1677910035) (lf 1677910035)) (node (lf 139101174472891) (lf 105563719991326) (lf 139101174472891) (lf 139101174472891)) (node (lf 8389402717) (lf 1062965520066510862) (lf 8389402717) (lf 8389402717)) (node (lf 3211529) (lf 1062963868517138452) (lf 3211529) (lf 3211529))) (node (node (lf 15100797073) (lf 837764098355052560) (lf 15100797073) (lf 15100797073)) (node (lf 15503794375) (lf 8265096200508301541416) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 1004417077522071594) (lf 15638241445) (lf 15638241445)) (node (lf 3326259) (lf 114361826410544) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 155655) (lf 3277113) (lf 936853181466918960) (lf 155655)) (node (lf 105563720712336) (lf 109960827043856) (lf 105563720712336) (lf 105563720712336)) (node (lf 8486430125394151096454) (lf 12483657786) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 1098994318964588586) (lf 16443547813) (lf 16443547813))) (node (node (lf 84122371432583) (lf 3342691) (lf 8781713156148537688168) (lf 84122371432583)) (node (lf 128104447402121) (lf 123155503644696) (lf 128104447402121) (lf 128104447402121)) (node (lf 8117504253868195217548) (lf 139652204838996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438291535) (lf 1071986467847127148) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9961593097067841052682) (lf 123158389325852) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 64324987412501) (lf 16912449564) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990867) (lf 9372081008709192351820) (lf 1990867) (lf 1990867)) (node (lf 17114833147) (lf 846767998806310924) (lf 17114833147) (lf 17114833147))) (node (node (lf 10268893331) (lf 1135014320964337722) (lf 10268893331) (lf 10268893331)) (node (lf 139101174472885) (lf 123155906297886) (lf 139101174472885) (lf 139101174472885)) (node (lf 8389369933) (lf 116009482878996) (lf 8389369933) (lf 8389369933)) (node (lf 3195149) (lf 1071986461069115412) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 855787295239290930) (lf 7158066364012550996100)) (node (lf 10773348921001831055364) (lf 9298023783451228373008) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912455614601) (lf 1144016571477246010) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047028777) (lf 116010422566962) (lf 7047028777) (lf 7047028777))) (node (node (lf 6198790635083801870468) (lf 3252619) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 837764100167843978) (lf 7527136356769936703512) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 131405666967695) (lf 9372080995515052818484) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315726385) (lf 936823494652624904) (lf 7315726385) (lf 7315726385))) (node (node (lf 9346855575561) (lf 1134993975837745182) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819259543) (lf 900825483422728220) (lf 12819259543) (lf 12819259543)) (node (lf 729111) (lf 116007603929096) (lf 729111) (lf 729111)) (node (lf 16980599029) (lf 936826793187737614) (lf 16980599029) (lf 16980599029))) (node (node (lf 10330573011789929414664) (lf 1144026466477916236) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819325087) (lf 7600923336363444011038) (lf 12819325087) (lf 12819325087)) (node (lf 2089183) (lf 134154579509268) (lf 2089183) (lf 2089183)) (node (lf 3293461) (lf 103365099323428) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 1071971067906097208) (lf 13221601413)) (node (lf 1368103) (lf 1143997876691763224) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 138550545711156) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 129756532932664) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403045515) (lf 3539327) (lf 10403045515) (lf 10403045515)) (node (lf 1062952877763674276) (lf 9371954879332323426328) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5436465225) (lf 9371900854828492554298) (lf 5436465225) (lf 5436465225)) (node (lf 68727329415221) (lf 882780298319101960) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 114908697059469) (lf 13087703092) (lf 114908697059469) (lf 114908697059469)) (node (lf 32439015923739) (lf 1135019264605519900) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510288921) (lf 1004392886252634124) (lf 6510288921) (lf 6510288921)) (node (lf 17114816751) (lf 93462246801428) (lf 17114816751) (lf 17114816751))) (node (node (lf 12550627467) (lf 711647907975233552) (lf 12550627467) (lf 12550627467)) (node (lf 1597507) (lf 102265856147496) (lf 1597507) (lf 1597507)) (node (lf 876611) (lf 1044957720103157796) (lf 876611) (lf 876611)) (node (lf 3522847) (lf 1062940778772693030) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 1062963873886077008) (lf 11208417415)) (node (lf 57727649128487) (lf 9371702677753190219800) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724082885) (lf 139650862661696) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639757) (lf 1062972120357503038) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112709673787531) (lf 1008913529116033048) (lf 112709673787531) (lf 112709673787531)) (node (lf 12148170899) (lf 900812289282998300) (lf 12148170899) (lf 12148170899)) (node (lf 114912858316945) (lf 9298086860234290741312) (lf 114912858316945) (lf 114912858316945)) (node (lf 16443547829) (lf 1071960074534895624) (lf 16443547829) (lf 16443547829))) (node (node (lf 15944596496389) (lf 15033983072) (lf 15944596496389) (lf 15944596496389)) (node (lf 138001528610987) (lf 7600815249972386922526) (lf 138001528610987) (lf 138001528610987)) (node (lf 1826971) (lf 950357387439915022) (lf 1826971) (lf 1826971)) (node (lf 3219847) (lf 114354578456596) (lf 3219847) (lf 3219847))) (node (node (lf 10671579287) (lf 9297870661063897497616) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853765) (lf 9371783751342576058408) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 1062972118746890278) (lf 7047258181) (lf 7047258181)) (node (lf 3309867) (lf 1062947375842476080) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 1044942872669356080) (lf 1138821)) (node (lf 123158188458128) (lf 138548129792016) (lf 123158188458128) (lf 123158188458128)) (node (lf 44535120437257) (lf 13825835086) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 14161510448) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187370119) (lf 3285391) (lf 110511187370119) (lf 110511187370119)) (node (lf 1044928033423917192) (lf 7822230218754297856024) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854109071898083468) (lf 7379535397975390371892) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139654017663206) (lf 630578717843881992) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 87420906365063) (lf 138551552344092) (lf 87420906365063) (lf 87420906365063)) (node (lf 64324987297813) (lf 918833285130780700) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 9372081013107238862932) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114816755) (lf 1062926485121531916) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671546515) (lf 927847087293972544) (lf 10671546515) (lf 10671546515)) (node (lf 1135012671898681516) (lf 7527082316872943042590) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15101305037) (lf 14160363540) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 846768000416923684) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 8707908135768241799218) (lf 2483101701)) (node (lf 95119098552453) (lf 9371846788543219826704) (lf 95119098552453) (lf 95119098552453)) (node (lf 128106595131529) (lf 1144026467081896012) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241481) (lf 1044951123972915250) (lf 15638241481) (lf 15638241481))) (node (node (lf 7379454317793767399558) (lf 3375485) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1053944578863022218) (lf 9298023787849274884120) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405532684431) (lf 7822284280641524072506) (lf 131405532684431) (lf 131405532684431)) (node (lf 1657385143260282928) (lf 738665108900970504) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 44531361898505) (lf 1144021518340046878) (lf 44531361898505) (lf 44531361898505)) (node (lf 11946737814) (lf 1008911876090232860) (lf 11946737814) (lf 11946737814)) (node (lf 974871) (lf 122604673761288) (lf 974871) (lf 974871)) (node (lf 16980549821) (lf 1044938477173276686) (lf 16980549821) (lf 16980549821))) (node (node (lf 10268893321) (lf 1144030866671910996) (lf 10268893321) (lf 10268893321)) (node (lf 1144019871287689374) (lf 9371810767442782191646) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 12986944728738600517712) (lf 1004396186398179364) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490073) (lf 855787294299766820) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1006706695) (lf 3408207) (lf 1071986461069115448) (lf 1006706695)) (node (lf 10847144904496058220550) (lf 6862900447727854010392) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8634004080183119200394) (lf 112162668904506) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846282987) (lf 116011631607876) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624500363) (lf 89620398440472) (lf 13624500363) (lf 13624500363)) (node (lf 1062952877763625100) (lf 864777994168942620) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465169) (lf 7527172407557188288576) (lf 5436465169) (lf 5436465169)) (node (lf 13724936101522781798452) (lf 7674647250169005228040) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9731940489) (lf 12886237248) (lf 9731940489) (lf 9731940489)) (node (lf 11585104749883086422042) (lf 1135020364117164060) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 761883) (lf 116011094343692) (lf 761883) (lf 761883)) (node (lf 1148555359906676926) (lf 12616859668) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10478164980977407000588) (lf 837748699420655632) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630403) (lf 113260972589096) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 1098994318561935396) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 1044926379994841126) (lf 3260709) (lf 3260709)))) (node (node (node (lf 22541666164743) (lf 3318163) (lf 1071984267280367720) (lf 22541666164743)) (node (lf 31339370061861) (lf 918828892184739864) (lf 31339370061861) (lf 31339370061861)) (node (lf 112713566560397) (lf 139651399532616) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 1062965523690389572) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552835717) (lf 92369915805724) (lf 112711552835717) (lf 112711552835717)) (node (lf 133602810945683) (lf 1144006672784883740) (lf 133602810945683) (lf 133602810945683)) (node (lf 123709085556937) (lf 9371900858127027437632) (lf 123709085556937) (lf 123709085556937)) (node (lf 134705544077493) (lf 8560226073697495678984) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 29139004465157) (lf 17046986878) (lf 29139004465157) (lf 29139004465157)) (node (lf 9224227824150620029098) (lf 837764099294576670) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056395) (lf 122608164126734) (lf 2056395) (lf 2056395)) (node (lf 3285391) (lf 104466221613076) (lf 3285391) (lf 3285391))) (node (node (lf 12819095695) (lf 7084306408210998558736) (lf 12819095695) (lf 12819095695)) (node (lf 7822338331541218279556) (lf 9298023796645367906344) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 950357389318963242) (lf 7315693605) (lf 7315693605)) (node (lf 3244337) (lf 114354578456624) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1071971067906097200) (lf 1138823)) (node (lf 417827) (lf 7084387473004291375120) (lf 417827) (lf 417827)) (node (lf 99135164195684672269221896) (lf 17047060606) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 116011630624816) (lf 15638257863) (lf 15638257863))) (node (node (lf 110510650499205) (lf 3457393) (lf 110510650499205) (lf 110510650499205)) (node (lf 1342104577679573002) (lf 7379535382582227583000) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 100949364644900102929465414) (lf 8265006135112823734324) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144045712696983758) (lf 639585917098639368) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 113810124955783) (lf 13087522846) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702322573477) (lf 1135006070465789980) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206597) (lf 1004380791356112904) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846250171) (lf 1098955282677432332) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237127) (lf 1135012670153392192) (lf 1237127) (lf 1237127)) (node (lf 69823350956063) (lf 7379535385880762466334) (lf 69823350956063) (lf 69823350956063)) (node (lf 16980353229) (lf 116011227922452) (lf 16980353229) (lf 16980353229)) (node (lf 3375377) (lf 90163711967268) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630618117) (lf 3424585) (lf 104466221613112) (lf 4630618117)) (node (lf 99517413499013) (lf 756688302966538264) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044945627757707400) (lf 1144052855360962684) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1049465172316979368) (lf 14161510456) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2885787659) (lf 3473789) (lf 2885787659) (lf 2885787659)) (node (lf 103915460059277) (lf 8265060162915189489688) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781650092566125265038) (lf 9371846811632964010042) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986896947) (lf 747672308155727880) (lf 7986896947) (lf 7986896947))) (node (node (lf 44533509398541) (lf 954870334661230632) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737953542169) (lf 927851479636181020) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827015) (lf 950373879711924232) (lf 1827015) (lf 1827015)) (node (lf 9335178535360133824700) (lf 8781695092272004923406) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3959660571) (lf 1144052856904466556) (lf 3959660571) (lf 3959660571)) (node (lf 175926223028280) (lf 8265096195010743402526) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843421) (lf 122606552809508) (lf 1843421) (lf 1843421)) (node (lf 3440925) (lf 1071960076413943844) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764852231) (lf 3375445) (lf 1044939579771912254) (lf 4764852231)) (node (lf 1035920284480454790) (lf 7600770210677578252312) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928820162629) (lf 138550948364346) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 127558315638888) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944059559941) (lf 878300893584719896) (lf 15944059559941) (lf 15944059559941)) (node (lf 4362477585) (lf 954849988058529820) (lf 4362477585) (lf 4362477585)) (node (lf 53331750395921) (lf 9298059838636526469184) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662549) (lf 1044909887320424456) (lf 16443662549) (lf 16443662549))) (node (node (lf 936828446616682632) (lf 13691543628) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105016045559963) (lf 1144030862041055260) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608356753915930) (lf 950373879980359692) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089153) (lf 130849266073620) (lf 2089153) (lf 2089153))) (node (node (lf 1279072873654419468) (lf 1134986279256293392) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 55530505183301) (lf 139649252048936) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990887) (lf 116009617260582) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 9002812842170206535722) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40133852274697) (lf 3473761) (lf 8781587032269226901566) (lf 40133852274697)) (node (lf 57728185999397) (lf 1144008873553674264) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912724033677) (lf 138552156323916) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930598572) (lf 1062972121565462608) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 918828891648401540) (lf 1597468) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 133603213598867) (lf 12080021532) (lf 133603213598867) (lf 133603213598867)) (node (lf 1008921229322191048) (lf 7600977402648716738632) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007273) (lf 6124958620587021942796) (lf 2007273) (lf 2007273))) (node (node (lf 83418980840616371454885892) (lf 1144013269854748707) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9224227823600260169882) (lf 1144008873956327454) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810525) (lf 1004417075643023374) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 134153036005396) (lf 3350935) (lf 3350935))) (node (node (lf 12953313433) (lf 9297915697060171284496) (lf 12953313433) (lf 12953313433)) (node (lf 1630279) (lf 9371864816135868874792) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 950367284923760682) (lf 15906709733) (lf 15906709733)) (node (lf 3227955) (lf 134148203675696) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 103366038847538) (lf 1204363)) (node (lf 1466531) (lf 9371783738148436525072) (lf 1466531) (lf 1466531)) (node (lf 114912455614661) (lf 1008905284121002036) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 129756532932656) (lf 15503777959) (lf 15503777959))) (node (node (lf 92919001391241) (lf 3178869) (lf 92919001391241) (lf 92919001391241)) (node (lf 10994736881380117200906) (lf 8264979098121896673304) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100949364644899552838074382) (lf 8265096207105371308084) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449944145) (lf 74770012078088) (lf 7449944145) (lf 7449944145))) (node (node (lf 927828394321764490) (lf 878307491057238046) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 134153036538034) (lf 918836583665713180) (lf 134153036538034) (lf 134153036538034)) (node (lf 134154714497220) (lf 1004392885984198664) (lf 134154714497220) (lf 134154714497220)) (node (lf 1711436586065756268) (lf 1062952875548573708) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 31337759285257) (lf 1135017070347386952) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575611) (lf 9297996769550045495326) (lf 12953575611) (lf 12953575611)) (node (lf 1040479) (lf 127558314950676) (lf 1040479) (lf 1040479)) (node (lf 3522833) (lf 1062939679261065252) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9463472261) (lf 3162443) (lf 129754989428792) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 918817891967795224) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5302231115) (lf 112162266251316) (lf 5302231115) (lf 5302231115)) (node (lf 7315742763) (lf 116012436029496) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884133) (lf 8265096191712208519192) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750412365) (lf 9298086856935755857978) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846315699) (lf 8560036922513145774088) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389090457605750792) (lf 139651064365182) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1405154423310975000) (lf 1144024264971190300) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6510288981) (lf 1062972116733624328) (lf 6510288981) (lf 6510288981)) (node (lf 14093884496544902398014) (lf 103365099159572) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671579283) (lf 83572547584016) (lf 10671579283) (lf 10671579283)) (node (lf 12953575613) (lf 9372080983420424912926) (lf 12953575613) (lf 12953575613)) (node (lf 942181) (lf 950367284521107492) (lf 942181) (lf 942181)) (node (lf 3359007) (lf 91263223595046) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3490133) (lf 1044942878306795588) (lf 13355786375)) (node (lf 22542605918217) (lf 92369177608216) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947140) (lf 113262583201856) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501029) (lf 130856850522222) (lf 8389501029) (lf 8389501029))) (node (node (lf 9887797112474236461066) (lf 864780748853870616) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11289920815357093109794) (lf 11274616860) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 5436416017) (lf 9298077853035035983936) (lf 5436416017) (lf 5436416017)) (node (lf 16980549861) (lf 882808890184990728) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013756563) (lf 14227767363) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276715) (lf 92369580261406) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056413) (lf 1004392886386851854) (lf 2056413) (lf 2056413)) (node (lf 1843393) (lf 1062947375842476052) (lf 1843393) (lf 1843393))) (node (node (lf 10551960982613777399830) (lf 6641539514444890226704) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111747322053) (lf 7600896320263237877800) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 1004410480183771174) (lf 1925283) (lf 1925283)) (node (lf 3162411) (lf 1062952877561839658) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79791760605864921497911300) (lf 3162467) (lf 8781695121958818873412) (lf 79791760605864921497911300)) (node (lf 57727649128457) (lf 109961363914776) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306960629957) (lf 138552290541646) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 1062977069569114216) (lf 1957999) (lf 1957999))) (node (node (lf 43432789811215) (lf 113260637044764) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339638579221) (lf 13690830876) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728595) (lf 9372081006510169096264) (lf 1728595) (lf 1728595)) (node (lf 8389615731) (lf 8781289767206029213708) (lf 8389615731) (lf 8389615731))) (node (node (lf 2080579607) (lf 864793387331960867) (lf 2080579607) (lf 2080579607)) (node (lf 103916399665325) (lf 109961766567966) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510321693) (lf 1062972117136277518) (lf 6510321693) (lf 6510321693)) (node (lf 3227913) (lf 1071971067906097172) (lf 3227913) (lf 3227913))) (node (node (lf 12953264273) (lf 1144008873016803344) (lf 12953264273) (lf 12953264273)) (node (lf 13490512007) (lf 9298113868637915480104) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 1044951123436044330) (lf 16443613413) (lf 16443613413)) (node (lf 3424565) (lf 127555966140464) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p34837 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xecc7748ee106aa444410c82a90c9a44e21bed1111d9244941be8ee922220864153839f18110df688887a704b208641be87650faa24ec75e821304960924307805521a924ee89d80c3019224ea89dc7a7050a3bbc8888ec904321a9c87b8ef092773a4c888893b1d91449606180c91d2624ee0ab8e9b025227ea1bec7eb22761e9c892823522223b2410c837d127644f4778908b0d4e194c77782ad0c2a178c176828507220caa89ec7a7224a08d488882190c9a0ab433b83811dc144ee3d382591d92030c0648e931d36448609482d886fb0df489091398ca6422a890d11122410df63d39125046a444410c864d055a19dc1be8ee0a24b44448925137838a0dc289ac615223144c610982dea253180c33b51279d260a747648e9b02ae04a45005125853a3012890c21905550fd61e6848107e944761e485f10a1e0f72885c47f08da15d23d3c7a71dc11fce45587f2a21315bc24550fb8fee229c3f150f980ca14f2776c3cd07e92f0e034853c9147185431b47a78f4e3bd476482191a6e3a9c76a88a3008a0af412090df0bfa3bb4777850f04fa147c5e148a39d26442486f8eed0f4e3bd42f890f91d4e143c14e83131d9e1ad487d90f91d4e0c4c767815b0f4e3bd435a8217053a1fcc170482d8d6a1dbe416876f11461b42884d0f91d4e00cc1898ecf0f4e3bd435a8217053a0ac415f823704720e147608ef10c7e02dc2f5829b0fbe1d943c2889f2212114422e8eed079a0fd428586d0a2133b2406e82d7220f0b545e450f99d9244743d38ef522563bb42f883c9043208fc12182b1057a0afc0148ec11d263bc47538215016e18fc22e850f05360f743ef88ab104d43660318256a12322b43f647a78c0e08643d390f8853b436414e91288f4f442c893429d85f60a7410c910704863a9c0228e93005243648958eed07921e9c2f88ee105620afc7608ef1212202dc22e829b21d6435a883c6032211436614e82fb043208fc3019124853b1e9c14e834305f6441c76a91211d9e44c410c90d8a20f3b548839133a2163bc2883d10722633bd41868ea6a20f441c764512f895e14f2446c7771119443645587d48f4f08547609111042e3b3c10a910d1d810a7617d87a704320a74301910b047d0a7617d87a722563bb41e482191de2449c77a85eb212244948888ec12212090c01480451d263a9c05b845d21ae43ac14e51099de23b242fe9108a25b3a4c15e8ee0a25708640248609048519962f583c9006e11741ee86cd0cc9449677882fb0432437c11e8eed008a449474950919de20bec10c86390c7e3b04888909104791e9e3d38ecf22423b52894cee11dea0afc893cef11d921a9c37b8eeea24b122422e8c0c8fb31dac3ec48878b961ddc4435123808a0912890c2ff1d4d447e1e78065095e186c20347a78f4e3a9a88ec5fd0c063bbc88dc6a71de1436e86d8ec0853318fc14c51198e961a3a324c6750c92192c2ba51178c8e1a3a88ac5e3004e09540139113832e0cc23d3c7a71d824434888c2b11dc1443e00f82a105f1443617d8219221a173c2e88ee106b20be400f82aca21b0bec10c8245001e004486d82f90bb60ab2885c2bf1dc11e9e3d38ed51d920c347708ef5057e3bc4883d107050a44263538eeea20f1bdc14847a79daa0c3477087a71de9441605b82968f4f096417d8ec90432181c35e8245002200540148045009243847498eed06a602dc1e48ee9052e1f7c3f087650ece1f5c8828ebd050a3b5477783b30bce302486b86a706fa11443d351058792092c2dd860b0c1e435c2f18ef308ba191c77851038fae440645687e0a1ff003400782570baa0aaa87ec34521db43b476750fb8eca227c36850f9847e0c6477050f78c9a0aaa16ec15b05b91fe63b787f8a1eb1fcc4558800a1e743ac3c250f1879a012430483f0a1df0f34024860907e51e9e33d8ef08ee705d43b987a6a1db0c4c77050eb91561f7a874c5f10a1e1b42873c7d7115a1fd2872c217091f001c1704489891e1574244488b8cca0384445878b90de1e2a871c7891057229c41550e18d7a0be286fc2190092182412047cd914e1f3286ec5ef007208aa86dc3591dc1436630386bd05f2004412250d78f0a209c070817307b9220e3b588830b95435674d8ef321a7032433ec653055519ee33d85cf0cf9434610a80550499048645f87be823f047c00b8120a19f0144306824ca19b033c2ba50cb819615d2864c0c90c9a0aba41cc8991071431e2d190c58a0614f2861c5a309ca111425950a18b4a4282860c4210a7942fe3298690a17b42d434650bb86ea42e638b87150bc542de33681f30382009a85ac6510c9e15d2859c873216322cc42c50af83820342856c85b11521eda855c57f039e16bc854c7b5214f22cc43948538b4e14f23bcc77910a514a629785290e7d42962d283fb088a138c25950a38b4613a4850c3fb096d427e1fd85a309d212ca84ec70d0e6d426e38986bf05f1426675b8ec304d63b2a34ac653055d1a4e34a85d50d25425e2d081bd0e0a078484ac73f21271f1443d88c486df06dc1a5436d86de15cc1b65091801e0aaa336c18f037e07ca333c6670cda178a337c2d709b2036409e46698cd219bc2f1508f8d3e1a6c836508d8b3614fc2bc85b088c315ec26b8460a1173bcc778869d1d9103162cd84e10a8e16d2060c0c1018a15d2844c211044d) (ReplayFast.packedGroup 6 0x46560db81d0a32707448c8ceef0f55463e0da817f1276077a058c17f22b902be057800d0161463633f86b0a317149c2d851899f320c247f651878db21b9c2f1518582d644ee280913aa3070b941b651818e061c828bfc2e506e145ee2cf917aa2fb22fc43851478b3e451a8bdc5b110e222fc8a3c7bf117a451a8a6c59f229945262c59148a297150c280914aa2f342341db917790f245d643d8820a2d715e48b5517390e245c645f88bca2df06548b6c2e5065945ae0b6914ea2d321c48465149872e45228b3c5470b61459639f88bd117e20641db514d8afa34dc8a688b10a4a22cc43985b0a2c70fec21c5161a14e1c828afc8b3116145762d08393037a077a8adc8b510b614528acc8732119455e42f887b11721c828aac41d10b321648a9c8b31069454639090a72119216e454885aa29f140429f8515216642328a6c59f0dfa34dc39f88b1116623028a5c5150352216445987aaa293167c37e8d37116222cc3e088c1228f077c297873ea277145442d88a90f6e0742853d0a71161448e172838ea1b7140c37290b50bc5424636187208dab1b5436f85e2a11721ec3e24ef5a1520742777c8b30f693ba6270806d027d3b061db8ebd8f7e3a6e45f88189a7306341964d378dfa1c8249dc1d10f7e200e45f87b2844f00f411347f58b260f7c28d47d580fe1f54455877a8fc3194c34747df8bb6177c0af82f88f5f177c2ea805d04ad1e9e43d87ae849b1fcc3e440f7853a200c145913b1daa3acc764826f01ee3ba41d98d391dc103de4018ebd01ee44ec3fa87c911563b5414e8eb31d9209bc3ef8ec10f4e3bcc1458bc10fc23a6c3ea8211127634e416386471a6e093430591189a6f1f8474d8ed5053a3acc764826f10060a2c3ef8bc101ee44ec75e87f50f9222ac76087a71de624ec69c82c5017e1f2c45687ed05b204940268ef48fbf1f843ef8e9a8fc3200c75e913b0fea1f2445587d51daa0a747598ec904de08443f080551d82093469b860f0c1a3ba47798eef1d27194c89a480390060c9477448039daa3b241d9913b053a3acc13787f50f9622b4401833c9a732f045e28385179134de76a8ec9076644ec14e8eb304de1f7c74d8d3701863a4c09487f508e20b6269bc0f7043e1a54157864d21151f7e07b821f0192432434a908a88e342443e540f781ee436a14cc60f224503de77080f71dd23b2414e8eb31daa0ecc1a1826f042234dc69c835d06b644ec3fa87c90f9622ac45687df0fda441414c82d91d263bc40928471058603ca3faced5053a3acc764826f0fe9451630e868ea28703342ba40f786a63b82079c0f3001e03da8a0c18903611fd614e8eb304221fd4111513f8c9a0aa289ec731071944ee76a829d1d660c2475351398c8644b23f0c05504221f8412685bb0b820894767912c8fc308443ea87d7115622b43e487e1044a16f4896513380c214f2898c6150d1d44b605d829aa24f163428e51258c6a1be2891c21104ba092a88dc0c9055544461e4845d07b9435622880dc9deb07bc08c4ecfa1d61f22417c86f105d120e88687c888e311c42418574914b0ffc01348018792143c1ed47f5853a3acc01c8ea68f4f183c32188008f0f02d409480da86fb187c29e429d9dc21e9c14e837d050a3bbc76482bf22351dde3bb88a4853b3b8414e8c050f4e0df43b3c2850ecb0c6437c448f838e0714013437d86fa3af476082150f4e096414885fd091e1e1c767824b0fae1d9c3f087f51dc21d941be8ec1042a0a7410c8ea702b60b842e286b505363bd405b831922463a4a3b2c37d1d821d948884787891e0df475e8ec1042a1e9c12c824b0fae1d9c3f087871dc20af415f8e931de202dc31f829a8f0f0a743c38ee0900308543ea87df049a001414d4787862630123b5c8ad0f0d123e3b5837d1d82123c3b2c0b72259123e3d3876b045a08bc75e860f1de617041be8ec1042a0964247829b1d9e1f7c3f087650ece1fac3eb8249009a015474d90d510023ba286ad0d50f4e096414e8ec90432251c01382f112760b6461d812507460462400c37d1d8208543d382590b820a6c3ef876510023b5414e8ec921cf0ecc19e476b8f4e0a743b5823318091dae2e187a7052217f41be8ebd1d82085412c829d0432091477083131d9e3a9c247815b000a439a247c37d1d7a3b0410a87a704b20a742e085c305361f843f187670ed61f5c3fb848f049144461be8ec1042a0a6c31f9132a1fb1f8c3ec90d0a1ab3b543d390d501660df475e8ec1042a096414e90fd1d9e3b8415f8ef10c7e0a6c3f087e30ece1dac3eb87f7049609242e1848ea1fb43548888ee10f4e02cc1be8ebd1d82085412c82bf1de218fc87e51118f4e43541168ebd053a3b243078ef31dc20af4893911106f60d4c61d83b31dd144467649111076624ec7745111853a0f1461d50ed8bb61a3a86ac0b306fa3af47608215053a301486a8343052e1f8c3b587f72222170c89890eca22302cc1be8ec1042a43541a182970fc21d9c3eb8ebd0f4e096412550d586fa02cc75e8ec1042a1e9c12c90d51de6190c30790fd85361f843b387d7049543563d3837d053a301475e8ec1042a096486a8e9b00aa3b8418c83131d4e3bd4767815b0d6a439e17090e704911d8e3b1800aa1ab0df4760829d180a301c87e8ee9127630241df8ee092770ec40f7874b075d0df676a8ec906fa)) (q (ReplayFast.packedGroup 6 0xe9c615c195065930962878e2490f31b3443c48378b164652411c6cd104514663588519106d308645c884b90f6212a43cc5010b1621e260cc85f117129be8a98846927f17f431b493d831a06c243cc72102e6456a42cc859082920f62cd91669047162c89d45b18b3616c23dad19303491eb6222858f09ca12121dac75107691ade2d0817f03bd0eee2c2816b232908fe10c823e876b2f041dd8c090f6a1adc1da833b0eb229d21dacc090f6a2f041dd88230d6e21e438283950eb229d416983b522ca2074297852511521eb4537482390461ade603883d06761adc53b483d8b3620f453b82d323da459a43cc75918691ed63da87591825208e3ac8c248f6b15fc60483bb178247ac19a8c07036e3064615882323de1adc49f893d18660b4c0c6908d0df221cc43c862b116621ec3da882103a60ee40698391072606c41968b7703ea10bc21882e923f6199c24446b78b361ada411c59b18421ade1698705072a1adc1dc852510461cfc41288c698571b8c7208c210a7e1ada60ccc09077647ac5e08335180e15fc2cd8c190d6e30ac61082d309b6189c2d6818d0dc647bc439887910ea30cc459887b11521ed44108837232a0ee41c981b116ee01b42d4841b083a0fdc2878e250a79485e38587090bc547ae60483bb1782301c41e82d3077a208443d8879211a47aa90ac5610ae61cda905c8a9106d144e280816b232a42b428951eb8a3a30ca614c549035520f61ca883c983314fc2a28c2923de306241ec7050d6e14948b247b18f62105c412883ca3c721f48ca87bd904a1ef245ec8bf0b3e22f439f46b7836e15fc2cd8705072a16c4438887310f222fc459887b101222f43da882106960d3439f8741232a074c905821702b61adc32180b7053643ec17047f7914e1fda8e1c57f0e0a45ee0db8399212b45ec29385252129467635684970cb646728d4c5a907f613ac8d44c1f87aa107260ec5010a2529c606c81d287771d641dd4a6d9dde206a44ac81907711e6e41b88a90f351efe1fc841a8a3322a444a43bb94da2f04604851914e229d419d817f183a1efc45f88190ea230d41cb83ba983b06d42d081df072e1d4461a4a6fa38629ba538cbc114da302428c8a710ea230748fb8c20983b2f045388397241a47dc5354a71a42a29c42a3875114ed29c690a83350afe06d43a88a7702fe478a28cca6d18122f0428c8a7123ee307a538ca71066a06d43a88c35072e482c760881b0a5e22cc8b287b523e914666048a6d178247ac29f85450a3247dc28e8c1c9c831b8c3708c1c8a330cd490a818d0ea230ac61985030dc216548d185190df230bc21590c109aa39028f5ca6d18122f048f58c0523ef0e048fb51eb8afe168419a85b110f20b4c8f5513b82e644ea90ac57f036a16841cb918b2415484e0b981d0a4230c1c0e84771801621bc3b8520f875247e2906c57f036a46d62d091b4a3df1bb48f7520b866a0eda33ec21d0cf948262fb85e2835305fc0d45207872e0eda902c1c7240711242ba51fb93fe036461747999dde1e62536c75914d9217e43d885e8f3f20943cf484d917e213287fc4cf09b2303c2228c0ca1ef1c341c0917e835b087487b41a5835a149c0d24a6d96d643fc1c08a6d180947d62aa854d03a129c60b98a6f8a3a30c2536cc131782302419a859b0afe0e9c8ef91fb041e044c16983bd104221ec43c91670b66423453884bf098a29cc53791f514d947ee1d3819523be16a40fa832d0662087c5e091fb21b2382c1be5201835247fe8d8881c8a3b140c28e51a38a06468a8fec0d9098604f23fac5030fe947ee16889fa912f226444b51f985ca34e2869d0d3235543fe87f8b6aa3ef0b94371831ea3eb140c370859523451476370851ca1ff0e9c38681c306e60dc410f91df05e243fc8f9c195066143fe064806321fe43642ec8026a3e3150c8e151ef8a0614721ddc2d3077542667e28281213147b643c91eb90f620841de51e982d60742760c5a11d813af61c9817f076e3af48ae51e7a2be206a8f2c58b23c705a48dd91910351434e38983a90386434c8ef51e1873242562cf9094a2cb167c8b251df8b5206540e181f2a3bb06dc8dd51db8a760cb28ecc4450ae9475e2b8848ca2e7166c2be86fd22e547563dd887b1171452e0bf914aa12b42540ef51d38abe15841b84e9b9d360ee28e8c3a922d9473e0498087004d47363819156901722cc40551cb8a020f5428851c9904a208a8e3c8c310a3226442851c580ee06aa8e1c16b035145ce39f91730b61434e8698372a3830b9418f51bf861a069a2d6c54509b616b28dec5070ae903060608026a37705a40e851b98a5a069a8a3c077034d08fe2fe823e900706d437e839903a2200c8a3451d8b2a14728b3c57f22cd46de16d832ca317206441088bf10f61efc43c918b03bd449e2819126a36b459c0bf887d03be1f1e41287c6a36715fc2a39167035221d48d8c8a90f593b0676081de916322cc4588722a35f206441088bf10f61efc43c81df0a9e16c274dce9b1179228645388a0a2fb45f43df51ad894e1a428bac7110e1e178a28fc5030a3d1f163e29175077146ae2d3871307561d3a8d4c1130965469e28185930a394696281851ca3470f7c28c51a189ce1114243519f8afa166c40c8871115e0ee42d986a90e45467621e848ca337034c0e951998a0614628cbc87b10f1) (q (ReplayFast.packedGroup 6 0x178a977c2e525db1c4c1b852a181fe4a8424d52eb8aa6118a974c0ff03b94b9e41583d8a52706f49494a7594ea29cc2a38c3094eb150c29f8a748d1720c43e946898d161a242f152e58c020fc2971c1b503bd4b86203853ca5bf1c0c40b52dd8d9a05cc7bb52db80b2047296cc65b07a612328fed1fd0d3a118a96bc60507d920461a5881111754b56224848ca5a74b14968d0a90b614b3e8cb85b0a59b1c4c3a752cb87f612c2964c87324933bbc8af9248a58f154423152c5836a0742961c4b92583053425852bf9172465c2d9408d811a4af60c581b0a57710fc40b52b9808e0fba95bc57109154ad62bc853f09a20f5453752b38222009a927d24f0a294ac61f9860109154abe93f87368c7b18f440b52ad85e61b02955c53b03611dd63ba800aa55318c42f152a78c123bb2952c85110ed4a8e342849d093614b4950c55303b94a7e8b8884d0dfa1a1439e852b09394a7602e828ca5373bbc0e752998ade1cda94bc6150d2145561ea858122aa307294ac67f0e794a4e1cc86b6a523011c1f8528f98321c72946c497238e1cf2945d13f05254a26905841aa373107420d850f23714a1e23185510e394a162c1816d0d9a1452941c195075a0cb2940c52d035549fe2b7848ca4fb16e410743e58dca0f948cc527b875a1d3a93cc0f903e549de23188490f7149d631a863107e149ce02c80a8a4e3485c2ba526f8dfa1cf2936c043007e1222935c4470bc549a63499046a4cf0ba436052658aa21cf2931c5550e7d498604e83e708691c5e0e182e523be0dc41b6871722350dae1b58574a4bf070c0f9523f832248fa33ec0c90cf9197e32f871ca4bb1b0c8d244ada16a12b4227525b87f612ca24cc5510931496602183eea4af111c2ba510f832e443a92ac17f036a0772859d0b30a21494e2bf85b1036a21c409081dca3df028c31a91eea4a33074927d0b110e616c242ec3d5183a117c424885c94df307485888730b5d21662c083d510b230723bcc4970d5a1de444d4415882a29bc22f524d831e009a925c6fd0e7d49268fa8720a48f198c3575245916a1c82921c06d034d490631186f8a47f0b9c0b0523d8c0a0fc291dc67f247311142585237887e126291ac553093148ce0c78160a46342d4348522f8ee221a2916c0f7053a0c72915c5fb07e148a634c8496a44f162c8c0522582920254454511384a2444a911c6630d59488602486090489487621f8496a3773bbc44751b38afe48728d7c2e50655467637c83d30c4610523b4c76901b9463e32d848aa31711a42ba51858c6a10ea3b4c7690f11454602c805f0965453e361871ca27f010c28d513b832e44b602f853ca2231b0c32d871ca21f064401351058982198c86ec45f092e213442250db8b3a467286bc6d721b5433e1e490d6a16f161489d50ab8afa4542401c58b1005425e2cd91b2917f166c8d748b38b42463a456c585230922ae2cd918a905b0c0441648a98b5242da453c59b215522662bc914e911f162c8dd48898732425a113c5f5044d22162c58d369103087489f487f842644b243dc5ed222121be010910e85bb085c16e486d84da433a433c2152209209610890dc83c316840f04249842609222dac59b0b690b8610b82e085bf085c16f42e3842e0b8a125c21304950a6e10a829a852f085414b429f842a0a7a1ecc3c907b10f6e1e483da87bb0f241ee422584220892115c211045512662ce84988a2b140428a45118a0214422d9c59b0b651cfe2cf873e83cb16840f241dd8b4207720f1c5a103c51d062cf87408e7b167c39e47458b3e1d1224fc59d093d12762ce849c892f167424b449b8b3a126a114c2110451088e108822290232094408486590f6219241fc87b107d1eee43d87ba907721ec41d4769914e1da23d1c8a70f451dfe453877e900b229c4024863915a219a414c8ad10511f2e45687ca90932264424479d91321e72421c8a910851ffe45487fe90c322cc43048479166211a40bc8bf10c5202645f88088eeb205c3ba486b902e2222418c81710611e5643787948f0321bc3c04807911e201a3d2c88f0f49172e45585ca888722ac221476391561d8a409c8ab10251e3e455878e8b9721fc2e54869910a172a433c8810b95155e436855690cb21ac2ab486390ce155a430c8690aad14c6431853090872184298483f90ca14c2221c83f0885210642084428eeb210c221400b8eea002a3b6c76d00151da63b4800aa3c31c140de91e0a43f1834127c213049d16b62cd85ac83bf16840ef521d8a8e16be2cd85aea347164c8d147438b3e1d0a88ec03b223944e610a9138a237087488d50d984364362864c21d2191438610f90e0a437187485f509b843e426a34ac21d0d29091610c82448487086412143ed879a0fb21f9c3cd07e51b0628386c082c314240b042418432090211ec21904790a9e10e82a684af086c12b451b8a06146a227c3d1089d0fbe1e683ee87e30f341f844b38b4a12ca203c3cf080d0abe10e82ae8553087415442ad843a0ab2155c21d055512d62d284b48963169425844b78b4a12da25cc5a509711d3e2d3874e9d670a7475942f9843e0be28efc3a723bd19b62d4866ca4330f8c24341f38b5207ca8fdc3fd0a7947be1fd84eb087147ae222848aa32700fc05351678b4a0fec29e515b8d861be28a9c30d061e3e9a720c80b0f813896214853c986b) (ReplayFast.packedGroup 6 0x158c2d185390b5215641c282bf06260c64105820d1ab605848d280a1010e05240aa83f301a235642458d55004e115c49a49db8b4614e42d489db070a27224edc8891aa127260d8820a91130af470889f31112299c11682c113f2276c15e85670aca168c2d489f101da08344e4875b036a15fc4fb86fd25ea42544f6839106e527c62d285a316ca27c427c85a50b52047c6bb4b6582a605146bf86a91aed27e62d285a717f627e40a980ed028a2f7c5fb49db8b4a16a45b389db02a603b40a28b6517bf12fc6bb4a67911227cc11685a50b462fe44fa815301da05145fa84c11aed22264f9822d0b4a168c69f8bdf037a299c1cc870503c21f1c463888917f24c363428740911306f41cc81e1024221c44448525180713842da4a67837a16942d385a30a72300c5fd84cd14ce21c443e81210f3e077409d817f00da4c32533c5a70b46300c97d8c010b6a151c53393718dd24dc2986c1b114cd4bee29f92fa97bf0af411685670aca169c5ef8de717cd2f7e15e822d0ace15942d18bdf1bce2f8a5efc2bd058208b42b3856517be0e441b98bc697bf16942b38565261a14bc0f1812110e24e7c6f38bdea73f149426685b4a61b16947448bdf099a4e7c5f2857d0dfa4c342d9539f8aca15649cec6e30e6d3a262b385651bcf0b941ba4d3f8b5208b45af49f3845a27cc0a789eb0b4a16a45af80ff179d27ce4f980bb058216942d3939b076234fc092883105b218e42e0863f0c861fbc74487d921a2379c30e86969a7f27cc9cd83b101760b0411682fb0b4616a44f5812d1a5e34fc31f829b0fc62014104819906814e6e2d185a9041614e40d849f3857a37d24f8c5a50b4627d44f984bf13e14e662d385a30b524e62418c83105b14e665eb8b5f17a6470c56f53978b4a169c34953958c3a43629c9c389271d4e4601a8222a71f169c2d18760a71b16942d48fb98192391603181229b8f371c7228e0d04e636da70ec3091f71371e6e38e1d04ee36c26e3c26f04fa371a8d6c6470c3a46b2880c42d21e120c6880829a8f0720c43c1538b816e0a6a9c4c1690672425a9c3c4cb09354d7e01f814326bd3e5618482ff1f2933de26a8cf6a70b13042638cf899ef132c26d8cf6a707191c33a53818b2a1b848cc537f822a42ba938c59724e14df621785fb00860fca9b8d1a726e2147a9abc54526ad4dee2a285b4a5df0dfc977537789961a149bb873d0a4a14ac2d79379a54a125a9bbc8c3118a21448cb84970a4616ba9bac2a9055e030c16753738c621be29b8c18d26df1be40d8936d808617ec21783f0a6d7193430182b50cf103d6159804501e94da60a78155090d3d6e15782c49d6b3d6c7d58f9304d23ad27adcf5b04ba09d475f4f5b9dae097c7e74eb7912e21da757c5950b2e3bb2756ceaf04e6099c13f8eac9d5f3abc13c82611d6d3abe7ad8eae935711f427c499d933a131c4d550258f3e21f27d2c0d902813e8685481d29ec3194c1544f5b84da3e2a79dd30723b9075e0eb8f5b1f4a0c3479d4f5b86160c247b041d7a04a3d6c1878fa0839b07342a781d6a6cf126c2a585aea6cb15ec2d75363822e04540135361808e4d7e05f80f0a6bb012428d535b8bb2177434853598b9e1a429abc57d0b5d4a6e94d87c0a6ab154424b53538abe15841b953518cda064c0f988a90ae2100c25941938a76064c259934f889a009a9a6c4d901b23c329a5c0470a35025604a8089004d4d2605f811ca68f151c2d853458ade12129a1c5e92112120c1274e419c820d2a9a0c6cd1131493e2bc924ea67f1a2c1ec5233837e48ca005c0d700154cf6439883ca677129c27c5339807e03c299bc4bf266b10fc24d524d8d0a1d0a914c19324992176269843f24522172999c65b0e454cc60da86b6a65f198c3818722889f113c2ba514b8b06452a8abd1570a294cb6388874ea6571f343c451cd8a86160c36691cd25094ca616290c9059d4c9e3038244a64b15342d85323884a14f2990c6170a794c7e2bc8514a63b134c8aa4ab38a7e150c2a08ab2a6370f5460e4c19983234da98cc00f055506b615d81aca62f0a8c2f15101a2021fb298ac1b70b16074a989c4e10b654b162bf92c4a62305a484b530fa36247c2986c8bd10e14c2e3dd880ea2b33bbc8ac4ef580da0a4a61bc4d701b2229a611d15f0f812dd617982e50de12dbe00780a887370e6c3af8c0894eb205c3d949fda2be1c82005c0d901aa0f64418800a92730f248b885850a0206dc38281cf102e1cf401b80b908aa24e2441c0c9004d2106441884092731a143408774873730243ad839a8e2f0e8c1bc8716873730445348ef514ea2bc41cd8c1290c71bf443c439b981220f4439886303f63054604883d10e6218c2c2816b2162145460e85f107921b0c43a91b11dde21c48b88837250a1b145b7893913fa1d5c61b86fd16ea0e6c0d34b7580ea01dc5e0912518452dbe1d18195065a0b9460248638b0a05ac85885150d863bbc5ba8837250a2dbc5b6881586f247021cdc52f22e61cf4341868110c620541cd51298c9a44a277acc1115e23bd45344c37986e20dc6134ef5982605ac2c281b51dea20f2984c837260f42a441e530587a215d2981c079027d4c060bd832ca5ff0f4c24352fd90fa1e7c09f52fb8af216ba97cc6cd23014bde30a85f90bc543de0e190f6a5eb06f41cc870521294bce2ff92f18c8e)))) (q (q (ReplayFast.packedGroup 6 0xdd20d6c0c30359354e32c85e290db084c436424d849a0b8a4fbc05d014d17962f283b113ee0ec42d185a9041535462fe8045048127de2d185390b5235aa444c14f041917966a888890bca0ec46a989f71ae1354e2d285a91aa6052408f4d5387624e6a6a8c5e5076235bc6bb939a9a9b1ad41714d4b84e62f02498c1bd0d6d179649883b113ee1792579c5fd15e527de2d385a30b5236bc3b045e5876217946a5860313ee00242d185a9273601046e382409a9738e407c8d51016a0ec44fb812500120bec2d285a30b5236ec708803504de2f049c887d10f160374228820b013e055c149863509ed2bce1448041048117961d885e4926324c46a98d4d0766352a498caf3111322246e68381126137361d8938e95e70ec47268af3271d371e04f820a95e727dc004873115e64e6a6e1cdc30fa12bce73385a30b52082c2b1855902aa027c731848b076a116c5794dc38f0201f26dbc07f1b631e043e84daf87020eba6d5c43f0dfa4dda6d1c0e9004d360e21880aa9aef05244fb4d6b841a053c0d84d65a1f60b82238c63f053500262d485a708e20e141bf83af001214e45b38313065935866468d338d0a31fa697c685160124c62d385a9126231641cb8b7a9263169c2d48393072a2e2a238c00908e238444988e389a532b2c58492f515f1347e2b3856522fd345e30c8d7296cf371c68f8d171c1a097413a8b669a3f371c12c8db11b6e098c13d8dab056e347a68bc25904b609bc1388dd9056e34ba5b3c2591b8e374c15b8d2894cf017412b493184c63772238c2591c2238e413d827d1a66395c15bc05d0533186412b400980120f0c498400992620ec45b3800901a60bec533822d058a4e5c15b8471053236ea238c4711c450a665b3893114ce00241d8822d01a60b149cb82b705f64e443e587ed0f92443414c91211c210ade06482b6853335ac6b28d7705320b646b08133050e345a533cb670ace15948bf8a669aff049c027807c88e337346c1939108e2448215bc5a50b524e3415b828a9af704941044d779aca35ec3508d82926335fc5b3800901a624c41628daf1b4635dc444c8891c2136be2d385a906be0eba6d1cb670012034c49882c5059e2f246bf89530c9a087c2d185a913ee082c04f828b052617dc30c82e90bc5367e90d828e9b1b15146694d7f96ce00240698931059e2d8418e4d7796ce39325fcd32b01b52d862d385a30e5a1d824fbc5a30b520832498cb6116ce159c2b2893113ee0dca498cb6112620b9429c832e926315944988b61054608b411c821905ca1b045fc8d7384ae00742f14bf98c321be2498cb61045a08645b385670aca0c5c1ba82a10ace14e40b085a30b52082c10681b11262473a12ac255065d2d861168b6116ce2fe47264b638af24bd25b0c5a70b522d842d385a91ae62d8c1cc8bf09ae7169c2d48393072a2da26afcc4b16fa0e646334d5b875e0cb26acc58b0e0645ea6aac05113f1351e02e8d258c3a095a68dc0bb05352fe62d385a9075d00260048b6787120e149c747ef80a2093a2f2c5650b4e168c2ac939d0ec1002600493971cbd0aee092811e856f01640914009856e38446a88009057617946998b6702a21fba5b3ce11056e354400485e51a6638446a88009057616942d1869d0d421fbc27d84311d0122261d98e388bcb0aec2f287ef8d461a7473b45e585f600bc11187d10f02030c15d85e508121fbc4448125028e01fc34e804f1afd22262d285a309f11fbe01785a50b5203b4444807f0d3a013402787ee911300bc2d285a30b5204b4104819901021a7402687ef823635fa2f2c5a50b46349407684fa80130bec15b8e111aa21fbc44482c70bca1f243e8910d21d620bc3c0800916ce17d401e8bf91a36351c2078d5508fa34926aac5a50b5237f43219139053635dc059800513f239146f04d478b4a16a41ec84511a4a351c092812d027235dc05f811b009a018c4fc8de09a8f01fc35180051bfa34fe321829a9a4b16942d184f69a3701b42d285370b4610d423e815309f12fe62d28df50c8644e414d80b31ade34cc0a192da96cf2fe43218df88013179402384810c020fc468d86a10011179617d82230bca0892004c601008e12041f88d250c860bec3e487cf21d61e9414d800300122d9a68dc2fb0d423494321802f1a363b3c1114d1b85f600bc11187d10f021a8468d8d259c0210ac3518dfc9a371024023829b0166001403f8bfb824a03c25fcc5a50b5237e489c829b1ae602cc00289f91c8a377a004c04709020fd41f8850b001234942178e008013168c2d4829b016600240ba819901e2049416c8bdf8762082a2f2c5e90bea1794014802f0072394424083f116cf346c2178d9e8fdf1fbc3f587cd21d6088c1128003007216f42f78da305760a6c6c64b6580aa27e24fbc5a70b5227da5b0cbdd16c20e5c5f349ab80aa093a15bc8891a8e0adc4d593931b75299e9cc8bc693570ec41c28daf0b4a168c2d48db1058e4e5c6e6864314ce047c6af80bb106204c44d58dc294cf190c2d285a9024a039441882d9000a02ec3f78d5f0fb2048c0318dab13f3183c12749f79d120eba4f9c66b0bc50ade44482b71a8d27c602a921e856f0adc6dd49ed8b4a169c32986150d2d24d606486949113222415982b11aa1222644489351aa1276e0da857f039d24d64ed8889045a08e411b82190ace) (ReplayFast.packedGroup 6 0x3bb2a4bc02f0bde08a2a42d485076d5256128806aa91f136ca47549391560ee2a48c4db0b69523e438937aa59f4b3c410548d87260e5c592548b8b2e03b43399456a9130e5c5845487a2ee4232199c21f04360ccaa42c81b29073bbc8fa54819d6e1ac2a3fc8ab076d51f63619126a8f705c4917547984ca3552a3bc21f043a0db2a3ac16d161951ce77792c4a8e30ea4966833324360ddaa37c6010bfe466242ac8550f8e0772a36c44b096151ae8ea8722a8d31b0c28f5467a60e4c52a32d12b091941062c19040a267019489951b58afa46d2a31c059004d502e1dc8a6d03a532ee65a940b197551863618ddea72707149c952b1a562121aa2fc2d7141d51762c481d0a57311dc95c489f85a62f522e5c5cb113d516e16d834a9bbb139c6ee545998fe03fc5075447837a398a3b9c15b0ee50fa61f4919882b305640ad9446a8af1114273848aa8ab0b5c9d95453a3920ee2a28c2d70771513e150837485c70b8c2df822a8ee71dcc3fd544d872650fa458c8b11035512e0318118a80f117ca03871c8f8b1f140ef54498cc6162c06c84d903a64eae3dc87bd109222ec9d552efa5de0aac1bb54479c824572a22c5330ae9510e0768488a31f1114273918f0e3d51062c19180a87f1c0c9d98720a87b0b5c07f9246a8770e4c61c54398afa16c29bcc3f9098a4de2a1bc4a30a7950d62c387230aa2117aa19d1d503a550c616b89bea85f2b7c16889caa85b447c29e542b89822d3aa14c2d3077949de06c927714e1509e57b942582d629e291bc4bf246d508e89f81b0a8430ea4966541f8c020fb2a0ec18d283702940d854198dd61b6c2f154178b724032a0aca9d282229caa09c2d7077950461728ddea65f0e4c997540f87f613a421a48a5879e2292a06c2a321754a1e423915f250d3cd62dc8f34a8170f54662540990c21f02a03c3d30d8640a2820c16d2081501637e87031965500e361831ea7d708b49f5540190da01443ea53ff85a62f4a9fec3b71d82206c2aa88b0a7f74fec01350a189d642829fdd10f04a20224088840300d54fe602293c8a03f3e9c80f83031ec520464089180a7ef15a425c53db8b9a4f6a7d0c5e10bba0f447d04e898bb20f3c2ee83d11d114fd605f805902314fce216842b05264a9e02492a686a30fbc1f690f1008617ec1494217842a085c1a853f1845a0c8a9f7d127247a37329f6c25700ce0cb2067c0cf055d4fae044825105154fa610c821d05894f9e10f82f122294f9616d834ea7c708b4167522b885648aa9f0c6010c9619d29efc60304854f763268674a7b7175433a53d980b2029a9ebc2c10cf50646195833103220be2825cff320961a8482753d5864e14f29e9c5d10bb619d296fc5a125bd4f461ff8438a567043495953cf85420dca9e6c65b05954f2e1298290a793181c12153c799160e6462a53c5880612e29e1c5a507f643129e0d0a723014efe11b82cea53b37e4116929d01514ef61fd8ddca777017405550b389a20f5485985aea77312d425c83fb09f94ede9c1932d0ce94ed610c831aa65f161c99793b3a3ce0ee29d8c00d001e04628b1c4e922c54ebe1698bc0a75b0e5c760855522c94eae39192c78a9a4b1a9d4c401218d4e9e331871ea74b16e47fe53a38b72419a9d0c5b91fdd4e7e2dc903a9cff387c73f86a11d0d4e76116828aa7370ab42e78244a73303940758026a7270bac9c6c18702c14e1610f821b065d240e28382f9065d24062fd8eec8cc314042c08860810b240448180268107020c000808487af134c33083d708bd4b7e0de92de925324a44968026a6ff13ac92d531b8b024c6a6b9c21b1ae5345e10d8d16a6eb161c9974a718b1229c298ec541263945562a0915490b3150442c50ab8d9a42aa9aac4cb270938761868e1ca5df0ea497744438796110a8a4c1b522914d3e2d39156a65711349bf40f5818603d296dc0c9054d43de1d390f6a50b150c94242278422089a43dc03710f529be29f857914dd4b4e16d834f052a0b2c18982c8a5531a149aa8740a2f705cc8bd528f8dfa0e5c84a4e638696203c405908b1182398a923c7c503c1477625b84b508064d3a8bfc5ad09b621dc44b86b29bc30b9411a82331bc1441626283f9092d12b62ba80cb0959437621f90dc9c7310fc2c3910488cb135c2328e3925f521e6411855510f145f60e185a90e1a165c2ba517b8af214fc96951578a0a0f3c29e50fb8e0a4dda841d055076640ea840c4b909ed41063669156a05316348cc4eb587a217741e785d909da3ad27dbc3cd07a2163c27984849f431c642ba4f43a102404c34e90829d6b1a3c2584ead83ae3db417e8f429d131a3c25c4e818d0a25c273bcead1d69399e1e683cf086d398e0de8e5f8732395e39f8e518a5e077a1b2c3650ae939369ba82c69c73212443b4e23879a0f3c05084349c2315e47d092fa9c1b14141e78e01831a14f26fed1b3215247726fcc22d052537d6814904105fa3eda6f0c32b04a2094c24790b906e1377e1bf822d06393776086844d096521761fc85890a920f540b58c1d10b2215c426885c9bb3160c94785149ba713649234dcd8b1a146a456c62d25511c962a188ac8e3f1c7c2a687249b7736ec6074dc78b6645f40f04dbb81fe27ea6d7c7c7118e1d021fac0470c020fd26bbc0090bca30226b8c00d001e048a6b7c96b12da178a6b5c21f043a)) (q (ReplayFast.packedGroup 6 0x3b02605cc132b2230143aa8c170ebe30243ac8c150b6e16e4578858b18162dac1cb91492a2a1b0c8d28c10981730240fe916f13f60e348a982d71ffa3fe426784df21fe07bc607909f181556463aa8c170ebe30243ac8c150b72168c17d8af1071e162c0b4954516d607f40ca89fb05ae383c7fe853d099e137c60783fb181545be1d3916ea2a70e54603508fa2a6423c832869920cd454e834906f0d4a41c2821cf6322a6410aac7c027091e4f3a909c585242556362f190b90db2562e17686c0a1eb0cfc87a9550a5d70d6417c484b8b1603648df88b90f76212c97581d2ab1321348b8921d2b0f14ac39e55858542009aac1c4d50b654d962e686190de21be2853d0a726c9398e38281bd0732398a984c16926110dbe381836ea59f4b3c1dc45cb866e172c3685581a44e55fe16d86c3064105663818393037a4524401858b1cc6397c0ac83072aa21ad445787fd237e1ddc2f586d0aafb0b94a305257a4ae178aabdc4e5297d55e60348256aaef0cd4a1448118e062042931d52710e122fe40c88bf115645c42929262aaeb151426d86b31136465ca485573866e151c8bb83b6aae31dc43f3556f872e1d0c44a556d8a6a06c29f7c58d227e4fbaab5c0e901de009a932c4bf26ca49944385569a8ee1c4c1b99113091d43f687e887e849b16f42e2824d0455559e3a58692aacb186486c4d538a0a141c2b4856b1aa55406a80874eaac717ec1f94d1b8c7e346aab0c457081e0f62aafc42b07d91dbe287876f10010b8e3f187cd0fee0b8aaaec7310ced556e31f829eaab3005c00780aaaaaf0ad45795555802e003c053555382b605d2aa8c6b505c1553e2f9830f007208a26d8c0311b6201faaa6c0bb227204143ca87e6aa97097411455498b7241daaa3c1950e9e15cc0f95545872e22ca8e2c5492389550e02c93489aa30af46a855418032007c08e553f8d0a549a5a1c5790af615fc5a1553d8432086c1454db19b62089a9efc2c70e6e427438582ae9a0716242c58d02a04b44ac12185fd086d371e0da8dc6827b4aec812813c8fdf44343f987ef0b860b823c1c5e70822020c3c183d8847b4f7c165823caa7742a441b5539808254de2fe8242aa6b013c015812700fd21b62f3886d07b220a43eb553381920abaa98c5270a5a106aa97c1c30e2646ac33e8372aa5b1524296819d083537861cf8de0aa57098c125552990e220248db834a917b1bf41cb81b50f8a0ee429788bcaa4f21348b88854a1270e5c37e874121261adaa92c5832a29548e2c5915f28fa4602a90c8af28fa489aa8fd08d214e489aa8ec51b0de14e6e18982b106b2547417c801f273553fe05a80dca96b017414180ac9f573e5c7d582671f193cf679e83071f594b861be92e0a95f05a445952bb8af6135c2d952658b3a15ec95d51fda69603bc1cd51c78a06141c37844dd89ba52ba42ac49d093614ac9324745899a4a8443894ff2969127e0f181e10a5a14bc2a98555093e471c3a244c3887e130c07f858901b206d40ee88550f821f0c423879d23f95476008800f06b20ac415685db05f1433e2f6845d219d546e0da87c4a3db0b5c8f69312aa330e5c19b83b6aa2f0cac2eb93ecaa2b05ac4595513837a0e4c0f054f9872e53e2a88c18d27095406317862b22e953e68b8812129f14a86426812125414d9e3e1936710a2148c24e54b58b6616d42a59500a7c315f42d943e98dca0fa298fc53f263d4e360e2938ca63714fca5a528f88da4f8232bc5412635033e32b80ce9273167c49c51b98a9246e26f0c2191bc1433e01b90ce832715f4947418f831e064a42ec4c110b9543e86b91a2aa1b111c32c53c18afa4f04a1c550b862e542635e86f0a52b0fdc2959295097152de2be94b69cbf06f48b881210e0a397aa83c3970d0a1d0aa82c61d0fc1540e1cb8c86aa03149c42a54ff8a9e16ca42ac0ff10aa126aa29d45310f953f69be804307e653ee30286f8a9f307840f185550a5153de31594f587fa10caa79c4cb0b6527f64fe881a917b22f440c4743824245c43a087430aaa3942992c6070de122fe1cb8819104222fc8b89197264a14a2a78c2cb27be0b12a77c12b0b6553b61a98330a9d717fc37854e9915a1be29f3c2f327cd46fe37e87229e4f46fc0d54efd9dfa04cc79346cf8b961b3aa73c7430a564aa2a72c40109654f1622293c4a95b136ca5654e3915a0a4aa70d18726e5537e426812101fe53760f181e1246b14b491a54db82fe078aa6cc5472871535e2709177a2ee16d2a6ac603045a19e2a69c17b03614ef627593bca9a308b418d54cf982e08b45eb54cd88920342982c4e1141533462829304944328842668cd0a997136c2708a20a993186c3484a23891a122422284fa898b13742628a22a98f0ebc19854c5831a356aa61c57d1a6d4e36178938ca76b087c9da54c1811e06c2a5fc445096952f63398736a9771c0ca5cc57d287252de8538722a96b15e42885445888a511425c54b380da06c28ecc5a523b10fae1f5851aa54703fc95152a181fe4a84296849ca963111427192caa95f01dc09f51bd8bc642e48de53678f860484428887126cd05861788160a5a315fc96889daa95b132c66840c18a6a062c06054ab880214f2a54c6230d59529e3428b2aa94b05ac28a54a382d64b12a50c38927e1527e22a8660a93b46c40d4549b89b6135466754998c02) (q (ReplayFast.packedGroup 6 0x5322474c99511f207d448f818d1ab25322473c1590ebe254a42ec913135e21744d148e5ac3226420e4c755133505660ac88e703923e843ac88e88393239c492815912b63e8438d85a306861414012802321e623942c781c9135943ce2c395f70eaa23aa84ac7030b164c5441b8723006602dc494c0dd21e611c2473c1591252239c7d0c92507620d0c2f08505004a0f3c700909493633bbc8ca49ad8eaa3e82497c69d0e4524a64ad8925135a26c41e68929125a4e04491908d10e245c48558751125d42ae1ca8920925324944d689b121564d3c0bd915d024221c449450ab87620d0c2f08025212b38342f282f9298926c6381857d236a42ac1c981bd212a22ac4d883b70a4e50e443888731c1a20248af85e506964604180897ca15746d438183cd125e0e548a686c31c1a15642f29199123242ac49151b5879e141470049b18e060e4c8ae8121233d26b60ac88d4925324a4042c57f0af20212494d4f312b524960ac88d5119316a40c49156878f06249a741599362256c1e3839301621f1c46389251166056449088c882b322cc8da81592c3226ba492c3c701621f1c463839312262486382930c878f583c1e348c9879a26bc9c089b68d0f0f344d643c792420f341e38015004a008c00e88c911da24bc49481b70e0a0e549c089230a86161439283bb14ea1ecc3db8eef088220248b8885b10360d2c3a083b70d6a1a1c367c3370d9d2486490960f11da586c49188732c3220f4492492191ee1c0cb0b85830a0217841a185dd0e361c642ce81b707761ecc777881710e610fc41e960f1232248449285e50b1e57824d8d60f136223b43a8892d2c3621cc41e87551249586e1e68eef22be0eec9139469124526c61e683932c3e1d54b0d8085241a26b64d89381135902161e68015004a008c00e80852702243ab0dc0b1024221c4459961aac3f1d548dac1bd072646d405887c122be3bbc1e689070776489ca3489acac3b150c47b83bb1dde21cca1c8966ac3742344835429867650a2b0cc3cd1b99584e3869612ac2f150c82056158dd2147ab09c5a9038633429add35b28413eb61c293e29d5b075c75682ff06063eb2b08c5a322ad54e61449538ac1f16a40ca9156ac1b15ac2b2853ca4f3074c09d81b324f103ce0a980f280031e2c3ca80dd0002040a964c83d02d24b22a85c6072a15582e31f938a81e311dc078560994e231cab03c75f0eb63222a01c2db2805221e1658a688427084c3078886ac0b165c8ec526389961a149315179866e45e2b01c1692b651c2612e8ff08db71b6c38456018e0a511a367d4a52b7617c436744a389461a4aaffc7051d35434e8ef81c328421c4c86955fd8ae21212afdc2f306593f367e692baabf3036495d90a9039945a6ae59168893f133c24f54e78dd2449a891d171109a1a1426794e6a1a7434c33e912306ed127e1cb849eabef130433186fd237e1a14ac488ae893f1a1442a80ff093d212e33184d9109557d625692cc9d373a6c3a055f3872a0ee28a3c549228d57c62d58c0aabdf086c10c828cabdb16148f452e197864b82af5c1b50e493f368548a709f370a1c15b4f919f223fbc7e6825b1f513e46af58f9b04c63e42af5c25d04de3f0aaf4d191034d579e17c832cabcb3f3c1398fbe8b5f077443885270b5d578e278848a985301ec61455e1804600940e48cd0a2ab01ec0b59154abbf01d43da55158b0a54528f2c1b502fe4792aeec3012aa148ae23b922aa52317ec94846d38e361b4aaedc2150176013c3b14801807620023f7c15b0fdd35360ad8d4cabb3143c416887aabaf176c37855d5881202a235fc35d06261afc17c532786324c9aae9c81d241646c4a9891c4aba30cdc98855cf836a15fca4955cd8f160372ae5c3970e853bce779841120f921563e388c70f86214407f868510a914a646087c10e0a14a48ae54dd909e1f04a6e55c9836e54a2345c5f507b61a2c11355c780c60472ae2c20f041a062492f48b38b0a05ac1c988b2ab8748a429e4895872e397c44a55c18e0a1d02931d26325f556fe34e86a71d0556f60da87c5077214bc40c881b22e23bbc8fa873e8e131c2493355bb82d63072adcc397241956de0278181034d3086610872286d70da41b554a58b0a5292922c85b0aaa4912adac169066e56d40e687b71dde46c440d81a502720ef2adac137026a56ce1de91ffa3fe06921eec0d50ec6209c1ee55b18dd2469aad7c58502d6073a3ccc799039929d62cf85850a0206dc1dd870514e9064e0da8192a3ab475444255ad82424b8aad5c389063d56a62cb9444ab4f1f8c402833eab4b50cc69b55a3813206c2ad0c6e92349567e9908636ab3b52cc09f559b813e06c2accc6c32985565e2939438a55f165c33992aea6c311dc9b05595894e1a4aac9c21f04360caa868c1c30e260eac1b9487fa21a43ac86885c110fd3cde79b8f3308223a72ac8c5f70ce943d618090f4a9934d3c4cd534d843e08741bb51538a0e0be2065c0cb023938062d38e00a25b062c8964dbb8a7a42d4a6440c1830e0302605cc13181629a410081f904062dac57895911b761d6460a89fb15e230248a980f90b1616e40da82d7117a4d34a058c172af604ac3a59006a69b2bc44fd8c0d01e64d326ddcc0916d627ec6dd9153836a454aac8cc0916d60e5c3aa8c16a2a70b5c92350ff872e06d437e91650a5e) (ReplayFast.packedGroup 6 0x17744b3896d002a1a5c465895509b64d5c43b889710e6457c423808507a20f3c22893750cc619d44a68961133612e433f86ad0d5e3aa420881551c453aa633194349c470f3c04283d10972254c3a58eb507663b624cdc085094e50824b0c085079a0f441e784b3096241ec33f81490d5a104477848cb810a0f44275937f1c4603e446a854702fe494c47b4697802a17642ee808507a20f3c3ab868f258235ba26ec663237d005604283d10bba0f3c2ec86971dae00544ac84fd09623ae434740158d2e3bac2ec85dd1dae3b6c07c8f010d1e259c4658955131221f43cf88f710ea46c490588732162138400a801d09ba266c46a80a9136601dc4b0816b1b8e3aa435091b889bb13740fb88d49e031d5c34b4eeb8d2e008c00e81191db71d5c6b74ed78d2e02141e883cf00460074b078119097235bc85289591d731d4c4b686631d71266e04285a51c19251e2c99198823702141e883cf0bb2174c2ee896709621a3c1e6896d133623dc2b0859312c214fc43c811b128d3afe04284e70cc6256275cc67f1196259c270857d1d7e21dc44b86af0eae3ae275fc5b312cd3ae64a982d711953ad61e6907507a202141e784b326fe255420881551dd5051e05f8147094e571a45fc397117d21b61d5952e806300c4436478380621e0a48cc03d123135fe0158d7e839314fc0e44ead8b1646fa345c03d0d153aae0c683309d13150cadd4e818bda5582473c57b11cd240e28489029cf70ad48944d4d860e3532733c14726c137f60a193f49b8f150ca5248018be220026d5c0412969340e2bf8d029adf3a2404249b79d6a02121f4c59307d126b6ac9911480170f2400549a5899e4a8a4cfc71328e111962bd8464932b1694a224991a7e60d42481c535120526362c192f893131514a48497d850e299a09ec4d7027921262c488490aa61544a358a709093162406c846324ee21242aa88b70e45256e16b87c50772149ca6b4923837a15f4a4949218e2a4ab2040c19f010124662fa933f044d23b63a5959487d7164c1f5476f8be21dba475c8eb11da426413e827b1d7d23b64758eb91f7e09fc7e748eb91d623b413282671dad23b64758ec304da3fc2475c26304d609a4765470991d61c247d5826304d63e72475c8eb2bca09bc13b8fc491d73e347c5827d1f251c2612d82610e1123a62e795d691cb40b47c082ff2091238e76d8eab05fe3b42466cf031e0a0c0478045bba11216ec4d5485d8f1e1e123b4c409080d19862bf8dc68b3b02d4080876881af161406b8171039d16462bf92c8839305ac927411b87521c4c17285dd00464bba042d60f122e021442e811b11d2072208dc0850ebe021408d858f10ba256c4c684c110ba021408d858d132223e40da895b0b3a16444cc86fd0b1e263421f86611182213c342921d0a5649ba08dc73910ba0214b07895b0bba008c2ec801d11d21a3434288e30236233407f84cf1e69238e2d188e51c1a238a472c3cd07a20f3c25d84c1098e2634476898891c71a1447288e311f205ac4ce48e98ebe021242ec919010a168c70683b12c1e256c47482070bba174c42e89a91f6e26b43ac899490bb23ac260892109ea586442e492188a223ac2ee85d30eb226dc33a89130cc624847be491992b6127c465895b072e0214b08817b12320e5c97188f692331a141e683d1079e1f0c3e38851118e49343a0852b0dfa4aa425d84c1098e1d644d2899f0b1e23b69b4843483c306d40f048e98eaa021242ac4cf10a905660ac83bc8bc3161cafb4085810a259a0acd30f10390216b07808512b205644a6935b12b6245c2f084bf0af616cc43889532a0e25c2464c0a1036117864b885e10ba617742ec895b099a1d6c6b7481590fa1e7c09d47458b561d82266c57b1b55021604288cb12b602142d58815119223a4476874512263a04266474591da256c342874491db232448b48e98eae083240ad60f010a16ac1044085810a05644a64085810a38342ac818d079a0f446fe408592b616ac042881511ee53cc4398eef136606d44b089a311a91efe31387be902b25f4733897d11da23a40ff88d11366151c491887902d6493c48c86c31029399e2d583cd07a2082c706818d0ab237f69b481b093670f344d7c5930a3525f62ee85d912fa1a448d5497d83f616ac1e8850522fa1d82490c169124225f24d6c3cd07a213cc2c784868b5f46ec43944cd8afe06d426680ff26ce4a842d749a38afe47a24cec5b91efd266e2428487132b03b433b492da60e0eea492c58b106e1ef445d9180923f0eb4aa348e98eb624b2473c53f21651a1e3e388c7120d056634388e712b623a40ac8085123e23ac4d98913099646cc6fe887312fa3bbc49088370eb626da490c3cd02d658544d7491f8eae05620ebcead03ae0c041828f3c82b323a40ac899b0d0e056447188e7132a23e441e88731dde457c48f87511331247e1e68837244e05ac361851f132123a648f88e9073206f435b87c7118e24844ad490787322482474c8d50d0f23a447386870d2f583c106468791d2239c4ad85dd0a0a0f3c2ec86871c02383434b892509f6241c265899c924b029431a8e66920f3a0473d4687878617742f085d90ba606346b98330810b0214483858b0b0a1a1a474c8e702b207fc47440858afa021248fd60f122d23a64ca83cd11d226649c089910af2583c48f92f5031a))))) (q (q (q (ReplayFast.packedGroup 6 0xa1c6ff833f1bee10346fd80f381e60d4201cc1751bda08842818d23007237fc149819b0343102420884131bee4ae46fd419b805e066c13782230fa21e040408dd10d4205dc70293951ac500e6691802f04de066c0408dd104461f444178781007205dc6b18d8b0342067c12741a18436362c30c80f31c0617bc73381471bee354c1ed85f90a1e381a0bbc04f025a01fa01ccd8b1a4600bc0cd826f04461f443c080811ba200e429a819f036214c46fb840f1bf605dc0968d63028e3814079869d1c0503ce161847d01e505de2078dfb02a626f41c2927c82eb37b4137819b010237442818d49006a088c3e8878b0f0206841148d23026605dc20481751bee17ec1f684511b1603740cf800500f905d601a819b04461f443c0878b0f9e1e946c5819f00fa001400380dd07aa05d20bbc13302ee020a114c6191a920884281828726fa2f046fb82c90bee18dc2048431123211646fd41a19a9200d40cd8ded04de088c3e88781105e1e2c0408dd1043615a42ad8dff03420f141148d8b0c5237dc39a87d3223a2464703840d0e5e37ec0aa85b9041a20e42468612907316e42b585690a0e141429985ff09f61d8434484b903de1d3a3e9c45108b237ec0aa86128e6b37dc6ff803504461f4441784090d4224644008e0508a211747038e030d171cd42ff93828c530cfc21686118d5637ea19fc0430a060fcc3008350845337fc6f68d49006a08842818d23052604cc6a5807d01060b240028409082203746fb8451283d06866ff8ded034205dc69141a1833235240408dd1043615b42b485050a06142402e81a1045237dc021802701a205249398a0b085a04dc6fd42299a9200d40cd826f04461f4441780811ba2140c345887b081a380c6fd8155141604a46b191ad067d06866c58199006a066c13782230fa21e2c01c816b0f0e358c0a481a1008637dc2878e07062a08a219fc6a11c0908a629a832d03de4ec20d0c035033609bc11187d10f161e1c6b180811ba2017410d85050a12009c93980b301b6038435081371c0a37ec21691ad1bee117470140399b1600e46f6826f033602046e881a11a461844281828717b205ac57040398342348c6c580390336140c6f6826f0c224df46fb85f504521f3c403833e8c2716e427e46119bda37fc37c817906a31a9c70141a19b16066c0408dd10436141c28285030a6a01b413a819f0362298454781a11c0e553c28787d11bee1e0437c86190bf637b429885e30c223524099808314d6102433583508c2308841648a6a8a63140c023956324561024127cdfb0272020a0d0c19b0a6a01b40d88d8b033e09d453080390102374411081791c06525c3e8882f0f0206846a4824f1ac6013c03e812d1bd9093e701806d043615ac2b485050a12018c05f8027008e37dc7408dfb028e1964283850529c506860bc80d30342181439791c6834337dc0cd8d49044215a42ad8e03091a11741648c1a83370c246c541798e6a33e2040c2471c46020417d82fd120637cc1a98dee810309742818e6f0fa21e0404085f50bde17a46fb8e031bfe0fd49be8d491a4600d402887d300fa05de0cf8d8a810302046a48e6f0f921fcc886825d02ee348c028824882ef092c12485c3000e01541708d631bde087c70e40819cde02046fb803d0fa21f3c3d287c9221a388c12e88cb1be601b44178d1109fe362c754886b1c0e4474287862901b211640bc817703360684003824f243e184c30885311072106c4004ea9848e355629a832e90d7141c2848353062a0be2314c503223a143c22c8a0b02aa37ea040c0811a92355471185030c5221ac691937d085a49646ff83f308ea17342e78e030d3244647024d558086232e691886b9b1601446aa87d3826637b2314c0811a9200d412e8dfb0c52010c6918d8b00a204d46aa46299bf635243e9886b0fa21e042b485030ab6232c6ff860d0c52102495883ee9197140c9be95631a46102402888ca81031f4c43587d10f02097428180471d6a37ec7548dff26fa558c6918409005e01440408d8a9d6b011c281922b08ee37fc1f7860d081218a2754c50307ea1a947014e6f9cde17cc2f48e070dee37fa737d54b0072362a711c535048e0cc270ec03f0a0a142405f94629b8736540cf8d309a4334840cf8d889aab097c0178309033e370caa54cf98bfe471a516c5cd0b9e1a3a515c45b1cdd266e05f944a803b0074011811892e3254c1a981d692db15048e5496792ce136426a8a2c92cf28ac2708cf892c306d492344ab8b4a14cc255857492b315a4258495599422e4458988bd1945254e8218e1d1e7e0c2c7bb494d8032007c08c4917944613f247bc40925c923563218d5522060a6a1b2c36706c9232e09a807e8d2f1d8437b87368cc30b5c50645d3a96e16d208dc1c325d9005608d87550029046e0428015079e0f442ee85d90d1e16e42584015810a0f442ee83cf0bb2259c00a869712a6046c3478d6f12e212c407c811309d6245c4aa94f9291d046e3a8896d0d2e254c00a85d30bba259c04283d1079e046c48b8113235212e425989550cfe12ec2738ebf0a8a4d5c4ac867510e621d443b884722be46c444b93750d5a1abc4a681c303ea0eac75481f311aa3ad4208817b076606aa08dc69712a600544b3808507a20f3c465895509b625844ac84e7023612cc47b894d01f20e4c33049618ba6) (ReplayFast.packedGroup 6 0x299a026c2fb03420c6428682db0a6a0d14196861d068e0d241a18629009a0854015819f009e0efc09480b70e96533c1d7874103b223040818eef0f221dac3c3945d01b9085605b8d431a321ad4019815b05c21fec3fe87f90f161ddc3f28787053605ac2de86d0809b0c6405b821505f6096413e827b0676095c6a18d191a76003402686b50066056c2fe824105c20e143fd89510ee118a6534822d070a297c1698a7c8a1b04a41a28343016e140c6d28e691d1600cc35a850d05361f8c3f388a10f16037422892a721d239c2286c63f1d0e0afc1e0913c89ff0c6414b8179049a06841a28347069202dc27f85030ece18a46898da51cd23a2c0ad95dd0ff21f94238829b1d0e19141df81ef057e30245b58c112a261434a044629863218a49ca476786320b6c05b82151aba36046c2803302b61874aee87f90fca1d9c238829b04a218e416f47679aba14d412b8a67009a06c468a876d04f6067c469476383de082a39ac7db0fca0a7ea9585c1271505e614b80b705f634fc3f187f70fb20a7c39a8d8902f2056caa8473584c6171e307824a853f02dc69f87e70cfe1cd414f8239046e1d8c30c85c68ec7086405b8295042a141c28285030bc6354c33582bf29323654727803302b60f243b8804d04ad0a7e39a80b71a7e1f9c3f182951782437c13e827b053e2bcc6988d35063201cc6a1429f816e085417d8d9d1caa39b4019815b06320a7c7424735850a171e37c831905c71a8472a4297816e085417d824d1b6a0a5c69f87e30fce364c71b803302b60c6472582e3050a1a8472142e3853e38ec86f82bf0d3a391a14fc6b50fee0f248728770852f02dc10a82fb1b2638dc724803302b60c6430e8e4b0ece095c02695510ff61fe43b887e50b8e0a6a126c2db1aa908fe07986f8834302dc0d0824d1b6a364c71b8319047e392a126c1a1016e0bec01a824d02b6364a126c24d05c60a7a0d0c0b705f60a5c0d082dc85bf141c282821b0c3a095c2f18235064217fc6e4429785f602dc14b87c9033636546c383190342369c35a82fb05bd18a614286f8852f43ac14b423f9a9a06863fc87e5052d066e01a826f044505e66ed8deb063236a2039c06f00e60a1429a86291c1d01ce037819b007202dc10a8535036217c401b83c905f6140c6938e0b1c1e363c0cf83130a1e2994704815b105a554c40087a100e61d8a0bac0d30ab60f4c2b4848d0a06143c5398c2d033e1174723406f83360f4c06985690a06156c037848d047e05d469e845d034234f422e80d3007202dc16583131a3205e4695417581a600e42818535026605d4165831303621e0c13d87351b42143c0cf8a648e6b00dc05b87348f4b43ac2384783816e391c6c98e2708ba05e6287817882eb034c2ad83d30ad212342818bc104f6364c0ba8e46847f01bc01c819b006e02dc11686d3026608fc723873588ba24a211fc19b00de08b436985030a6a08fc287819f036229ca11fc0390bfa0a1411686d304b208642838505047e18542f186391b1201449c587e30fb20922369c0d30ab60f4c2b4848d0a0634f422e81a1985a143c68c406f8072066c05b82190a0614d4079806f04b20a1411681a1047e143c0d88a73033e34846a0860f1a7e0d463f187d9049508fe1428259007202dc6d28d1911aa36220d0cd2d1c9223546eb406f833600e410c80f300de365415f8d931a3209ec5e0406f806e0f2405b85030a6a143c0d881a106260afc5398bc100de0cec1cd406f842a34b47138e4900de056cab88d3e834314d40d885031c6e34c46e1827b14c9066e2f88039016e0bec10c8289033608fc07983510a1e1cd422884591cba394c69f843103421f8c9ed88a10da51cd605b911d104e43ac69f8e5c86a3066c6ca4245881218da11fc19b15e6034c165419b862614d41978289056d05e62f8911d104e20b487584711c8d00e628180391b5a37cc0bc819b15e654e49be82bd057e0c641898df71a92380c7038df11b1637bc2f895d8833700e46d68df30df2141c281860706321cbc37841799be2348c6f980391b5a14d46c581b1033e08fc6ff824502f2352402282bd0a62066c9938a8d061a381a0bcc245047e37fc01c8dad1be637b40bc9221057e0d420bccded1a4604cc122823f1bfe37cc6c5819f0a6a06c413d85331bee10dc3c1841108ba2a34701830d02f2381a122c23f007236b43b28df2847f348c01c8dad1be6362c0cf8535036237b413d82190ad2141c28285030ab617f41228d490e6a0a1430c8a650bc608fc18c8e070a1e37dc95390ef21be10ac335848a847f35246f980391b5a15a42ad823f22560afc6fb848d1c06117453147359ba201440158ded026609ec6f9819f00fa1dec39a87a51bde0bfc3f747a58a0e142429a94ed05f11cd66f6827b1be600e46d682fb06261fbc6f74245807236b42fe8df30a6a011415e8d51048a0a14314c313065d18460b58aa08a63140c2998437087211dc95343db881243ba19fc6070df1093e2dc933a8453102405741a18bee18da079c61501e500e601c8df08337140c0d041758a1e11746164031882200c201cc0391be503ce28385050bee4bc2040c6470d2100e66f681750072053c0408dd1007e01741378503033603cc6ff828726fa2f040558df7058610c448c8e0308ae37ea079c0f30c21066e0408dd100ba00fc0a784090156)) (q (ReplayFast.packedGroup 6 0x8fa039c053009a00e4329821d0a0e1414039861d0bc608e430391c11ec101ce029804d0072194c10e85070a0a020c2f18235047217f40398bc08107376c30a80730c16014c02680390ca6020c33e8bc11b2a00cc6b68297016a04a44d587d729aa1dac86a4083809a00e415a829680e7098c13e8de280a7013401c821d01a6020c0298323059e05e4305861d05f601cc0cd8db880e71f24886952b1bb5014e026803901060dfc02980730ca614d40e5828d226a0cc20e5c08306fe013401c805300e6194c10e85070a0a18749b985e280e701cc30e8257002e1a52039c6530a6a0cc489a86f880a70c546aa804d007208743298073062a020c1bf893505720cf417d861d0d2a02cc16f80531afa1a9c6bc405383361f443c58535065a00e4329821d0a0a141c2f1860502520374125805700a6093471540579b4211746cc405383361f443c58787025203743e487f30f1e08441c8867f0396056c16e82e10b921ae43b8834d00ae014c406880f10a2422c90e81df020d0b7e6e486a71b89020e02680390a6a020c070823f865a0d547b040e186b23d82041c04d00720c6c1728f6080e7141c28292f680df0dfc604404d809a01bc0398083062a087c11f408385f601bc02680e100e60c4c041829501a60b241a282df07660d1a16fc0b71b7a399416f819a868b0a5406982c9043e15b42b485050a120c941e088ed1812034416b93af051602544fd407381a60384037829505f601cc19182c51b72066c3e490eb2c16396432385ff0e5a19da039c04d062e020c14a8e61068a01cc72743458a064a9c877847508560a5e72c86a71ca9038602680e11c6e0c4c6da40e1809a087c03780e11c6e0c5411f8e4681c300d405b82fb0bde0b7c1154083809a0bec0708313062a0a5c19e86f9068a020c71f86a91c8d0d166e486a91b81020e05b819b04de1f243e890eb0f161e0423880b70a06368473a813701ba092c269937d010634f219ec0350066361a14bc04d01c20c5410f823f00dd093e28185332932507c021843881c3038472986a91cb1092e22c8a2a8343391c22d8e3e81c3394c026806f043e03cc3558e54809b01bc0268d911c5200cc05b8295034236cc19e87d10f16092c3c380e101b6359c2288125026e093c716424b80660a5405b81a11b660cf43e8878b0a0614cc12582971c5a04dc06e845108b638c4a4c941f0026010c0798438867b0bec0cd8e26852f092c14a80b703420bec14b833d0c8e18049c183890cf10cf66d98e31104a0b7e3d287c8852f36cc01980b7052a034c2288475059238c441287d1078a1e2c60482d701b9092e14a80b7034236cc01982fb1c5617d411587c90fa21e2c4178781049638d4713826f049a246406e8409024a04dc0948e2d1ace129c2dc84fa849b114422e868b1c61092e1e480330a06143c88e80d908b2282c7168155029a34ac6b382712bb6058c6bf41a18632389c71a81a11c5601ce03986f8834300cc28192a721de114420481a101ba1e243bf824b1a5609ec041c19f0105092e281937d085a38bc3558e2c834304dc0998e2d085a34aa037c04d016e0684125806f062638cc6ea824d1c4d01be0268e290496068418b80b7052a140c6ed8e5d1cc238dc131829711aa3954698806f26fa393a125c1a1016e0bec1258dcb1b6a36a4126cd3f04c6183c1a8424b806a092c3e4819b05be088a125c0b7221a43ac69f8e491bd209bc9c585c10495068602680b705f606846ca8d911b4a364c1898d3f068a361a0d0c04d049a02dc17d81a1067a0efc18a8e8b1c960d246e743bf816e397471b8db9069334fc1a2cecf03350cf618b83131cc10686026824d04360a5428385050a060a7c0d083131caa186414285fd00de354c2f18e4f254e19ac86f41a1809a0a7c3618033049a02dc17d8323068a34fc3f187cd100a20ac19e81a11b690cf6192829501a60bec0cd8dc50c3236f41d98347067a0b221a3c3c518110cf62fb8503067a096413d8d1d26fa36fc31b840910010d1610d80b70a0e14147248dcb1d06066c30c87c921d60a6c31c863f0bc617dc743429f8d86490214bc6a11cb9093605b829505f638cc7148d3f0fc61f34713819b1b6609343508e2e849b0c6471a821b0c320a142fe806f1aa638ac15f90de834317cc115404d83420d141268d971b2a0134110834305b602dc14a80d305f6364c190819b0f9244348758d3f1b4a0a7c6c4821b0c3a05e41a3424d809a00d405b82fb02b6093469f87e30f9a1fdc11585bf05c1093614b824c85bf096c6eb429785be056c02682fb1c920a5c30e825904e2299c6964297816e0a5c9c842df82b6013405b82fb03360a5e3e490eb0fe60a6c2e282e082f3141c28292f2809b0bec14b804d1b0e056c0bc8da90e6a1fe417085c50b864e2c881952a82f301346c38033052e0b6c19081a1068a36f46dc8343016e0bec28181791b9634fc3f187e70efe1e8c3c582df1a3a04cc13d819f01060374aa9840908a20f5496b8dbe85bf1a847cd8dc482f30c8414a80d30dee05e402e82df068f0b241e0872f07190b7e32d864705bd05e66e2827d1b0e14d468e81b10526067c52f404d852e0b6c14a80d30a0e141429a821902f20934026831f1cba181c30e85e3042a191c0d88dc3110d013614b8179049a068417d8535063213fc286861d042a06c402642158506) (q (ReplayFast.packedGroup 6 0x3fe4154c2d7140105e6383871307620e2c82c820b041e247c0a68ff90d464152012c7070e260ec41c58179068e087c84d802502ba1c3c38887130ad6169c3a482a903223dbc186830920b63ebc3038344868f1c1c38983b1071605e43a3874905524164813830120b61bdc82b86a11ff10d161be85e2867b0df4148423f906e4c2c1b7417582ea3f42115c16d148905e619e83910e0e1c4c1d8838b0e1e1c442b98179068a06540f9833303220cb4129909b004a1d548ba88ad041e08ac0a68747211d05e619e83910e0e1c4c1d8838b0e2205e411f909b003e0044126866d0eaa083c157814529e22bc211fc33d07220ec4615823e82f305e41a2c3b1067a08fa0bcc755072215cc0ca81f3067a05e4383871307620e2c388820f2a660514196909b002253c41a28c132612301a1a2d4f114d10cf6389870f07220634199870707620e2c38885730ad6169c70682df1c02064469c81b103ea07cc1be909b0bc608ac17185f90e8e5504252908e85c70b8c37c43198df206c4171d53912a50b7e389870f031a15ac2d38755032206c4106837d013e299a16ec3cd0a350ab63729372855727f4a0942118b161bec2af915f24ba1c820d0d12b0c0e54720bcc1a1042205e4389870707620e2c3a3870717121c4c62b8393036a00544b5870f0e221bec3a4903720b20cdc5448755115a063464490572a521a7c2bf85b283430844389870707620e2c5c4870717aa0cd40d0839305531d2481b42a79362206a126c3b1047f1d5410542118e261c1c1d8838b0e1e1c442b98195075a07cc10885ab2a6608fc1078113028a0214153824d047a0044af3424d8e0e1c3c388824c854f0b1460a424d86660cc412985e304560b2c60a423f8e261c441d68573032a07cca9983330e0e0ec41c5870f049a0cc41968253213600942f1822b0362085411f424d8ad6169c198824b80c60df412b423f858e3052115c6030bfe254a108c1790e261c1c1d8838b0e0e32240fc8a89066e05a47b141a18e0e1c4c62b419b901220620bcc707160d05d613c8f8e81c314248a940b3866a3fb2039d2e10661015e728924a80a71a74756404d85f6013401c805300e6038419e817504461f443c58179016606841aa83c10336302496d805705ae037405a822a80af05e4026803903420d540cd823f016608440aa956d08a2140c15382a918222bc4534800f0b9e05ac7768056842302cc0298210847f066caf88451034205e40cd807317820f0405980530a6a083ca0d8613042108d60f7814d0419066e02980b303420bec03980e1067a05d411187c9221a066c7438e7f0dee0c8419285c71bc9066e0bc81a10782014c05982110b7208d417d807301c20cf40ba82230fa220bc2b585030a6a56fc34e86f71b4a3a2c0cd911d1ce249ec9be89c8846b05e41c481a1078202cc02987610b720846108869d0d5239e2108ce870d4639d20d0c0b300a6068402980b305f601cc070833d02ea088c3e7880721ce0842115cd7d0d3a3602108ce470d3a39220e5c53506590686732869d1cd102ce0bc804d0072193415c911b009a00e40bc82b903420d64070833d05f601cc0ba82230fa21e2c398864d0f921fcc15583430166072c09480dd08a219ea0e5cd5d05ba359a0d0c04d007205e415c888082f3014c0bc80e10dee0c8a0cdc50308a2117473885fb2abd05d6070805302ea03840cd80530395066e070804d007236e42fb864d057255720bacdcb0d423712070c17501c2014c0bcc2e31cb905d63b280e180e6013401c850701c20ac49cd8bc1050a3552070c0e100a6396434e8e5c81c3013401c936b08a239ec0d086192aae01cc02985030e621cb46ed8d311b2a39747308133005651e402887d70fba20a43c0911d02f101ce039825b04c636d4039826704ca098c02680391a5a38dc1588af31c8501ce03980e11bca014c34e8de881c303840398259009a00e432682b50c06090400782ad1cf60e046ed40e180e636a41378dd680e70964029804d00720bec28180e1006605d40cd95650c3201cc108826f04e234b49be8e47104a1a743e88d811ce21e2c05a812908ba0372108c61900e6072e6e5869d1b9101ce10e85070a0a01ca0cdc175033609bc1398e428337371413e8db482eb066c10a804d0072066c0d08259039605d46988d430562437c3698d3482eb072c02680390336068407082590a6a09ec71b82b121be392c0d881751c75072e18c8d3104f638da0d0c21d0a0e141432686030bc5066e30c819b04f609fc721419b8c32066c69d827d1a59066e12c804d0072173402082410562186472a8259009a00e42e6804104820ac413e8e3681c3038430c8d9d04fa364a070c2fb009a00e407082151a3209ec6c940e184b2087428385050a060cf46c3827304e2367468c95650c324df46ae8d99016a04a42fa822b0fa21e2c06e805700e71934904405380e6014c6c9407380a6013401c80730cfa24d41bf8e368107099c4f8407380e60cf402982fb010636d46b4825b00aa088c3e4910d0491020e0418073067a014c026803905f6140c71b82b906fe36d46b48dd71c8e02d4094861d104a1a543e880170f16095c06e8451034211744c88e3a8107014c02680391c6e0384041417980fe0f6c7274073809a00e4029850702f238da029c053009a00e4283807302f30ac49cd80838a6a) (ReplayFast.packedGroup 6 0xb4c5e8495b8e0620f4439915f0afe1c8c32d8eef036e074c069887110124b4a2e5ca85107a21c443e9171239231844ae895f190e0e5485585cb28a231ec642895b18211d4e1cd81b70afe25cc3a98a85190a0d2441e8703188621c443988091dde457c98a87210e46034c361865b18220e14969831e82b721c443988091dde457c0ad4973950a321c38291c3170a06541d1883d10e6457c777887110120d2462181b70afe1d6c1968c85262a1c8c069865b25a630421cdc39b160524a62d581d904190e6e1cd8c52882f0eb469c818905be1d3c33f86b10c461be4870866d01f256721cdc39b082e24a44b9497581de4efa4b9c18d0afe31845c291df03ea282c16b80f909c225cc98947f787061fda4b9c87d0f3e56724a8c6c30ecd24a620b892907350cfe2fe833e8633457c18c492992a2483c8fb892892a306340ec85ab12a250841d483310c3a08344b6c92f12d7299c0d8495192a2310a4add48b1415254663081b50afe321c45f83972aee256c5e88a0b125f027c49e492998c2064e64381931909105e1cd841703fe282c0c6839f22da15fc3ad83c509c216cc439915f1886321418ccd370d860c621cdcb0318a60e6c54285ab125e24a48ef916f041e03e4089883d10e221cc4268eef18c2310c6428c7b02d20cdc44784cb246a425a494c39b125124be2d5892923be43dc1078113029a310c6308c7b02d20cdc2658f66925316ac10546c78996549a1cdcc530eb62a1463986c722de105c0fd91df032a0ec4494837b073524a62a380f914160e7c1988c85287221c42bf8c43260a05a4964929f0d863dc463d895309c636ac63580771d491b1e3638903873e564c172837906da45b4172801518220a8488786cb846e0c6a363ca850eb618ee6218b85107a21cc77781b5111e3212312c477059d105e3ab8c8687bb1a149c3418187561c4c0e1853b0a6657d492f4167a826207c3ce881d23620b5c03b8903238a06940a084170c4a05f40c0816707b917ae16b945282b706dc1b7858b244e20dc98a921102b506a60bf83970dfa546436386cb066e206440d881d22ca3b0409095cb22be46c429286f5037206eca6d91bf1e4e06a431d804f005a48ba2e5c6fd0afa151c8a6943922e621c4439887d0de61bd48b8915f23921d048df83b70bd618ec2e5490380ee574c1de48ed84f23b4a194c32925c121169ae928a8f7f1a1437e85870cc610fcac48845115e501a255c54900f61efa065c58f23b1019603285330aea12ac06548d7810a16946684677882219da46ac3cf07a212c404248d385d644da465d319048116062c0896c91434f1c5c348879fda3d3c17f8fe29103301c6028af114d20d24605487ba84e310a435c86b1e8e3f641838fd490d721ac7a482ff1fad21ae18683011e8920e61cc9514905f191c898482d8e0a06f41cc8e41252520a61be93210e11209e41388291e9a0c0c7f0482986120bf47a548279f2e3e5479c4825860236ca411c139025a3bf21d2c3a51d5520563138c1e901b138497e80c4900320041954805a35e508417288018c3a4fb23fec37d14cd1fe62eb90ec8fef1c343f9c59729791fbe0db88108fcb062ca6047db89e219cc24447d38ce6165c51147a58afa4dd426a92be8f4743d49e0460b89b2198c305470189aa488a31ec7010c7a1c8a3d0c189036201b404d808f027e0ee407c839111511e1e3c381b08f23205497d4787831208323c1c50f0e391dde2c584d901b2198c3058a708ee715fc3b8d1e321191db60de839328fd1d9e2c592488ecb05cc9098735a15a195a20bc549241646c4940841682370eac08d470f80b2129c0a586d08da70c5c9e446d18192047235ccc6f072e2dfa345c5e904f2422233ec4d5148919ee6d0845b1b3519de13686768cf3165c245467780565002177c2ef0d8118a62c991d88c27164c8f54161891e443c0b044d189a2136c63444d189a2135c503460b8aa6155461084628bdf06dca2445c9ab2e077a2e3c3c5206d16fe0db858b2866489a286c7b30a4e56b21edc1690672577a1e0c0ed09150efe3c280dc832313840c842df8eae0092108c4d5214e4dd20c8c58b0b66084443940258e921d5428685bf0e0e1c4c1c583c1077e0f6c0db858b004a1c3c2b585a72a2206347068e0105be06440fa81b10c3e0b8c8ba86c30dca460445c91970f76484c6759313141517169ba909482eb05d475d45c38a7e208a2e0c253066116fe3aa83db0a1a0f041df802518c64c2453e45bd84224cf228dd159134514360128c3a8a0b51bc33a44ff8b1629c433180d927550f6e01287570e26312a1e0c757004a2bea1dfc707004a1d5c63243818bf617e48cc43498afe3cea0bcc01101550096383802502f2311a1a3d15f125d0b7634d86a327661c8a0adc15b00661dccaa841798e2600940bc8391068e157c3aa95930692235c4b982dd2c3a25d21a4c0250e260d241a8d43b16f10d261c8870f0e2606443aa8347076215cc0ca81f3041e044c0a4870f0e2215ac2d3837d25c2178c86c91250c0e538a1a3c0250e0e1c4c1d8838b0e1e15cc2b585a7031a380469c819105be4aac84d837d03ea07cc0088747068e507486c43478b4e383438787112a2215ac0c6837d1c0201a40558407115a129415483459ffe3ff434f900282f31d543a48747076205e416f81f5004a1c1c38983b10716)))) (q (q (ReplayFast.packedGroup 6 0x6242d38c1f07720e44388824b84960cc260fd45f14060eb469c8be585b617124fac4e12b39247e8af8c1e804b0d4402583b1123e08343308751004a0ec41c58c4502e63d3a012c3ad0ea20ec4012874f2a22198428595c513ea434a5e5ce531caa1a9472c49f5875a34e40c4833113ea1d44a888bcb06b227c449e941d16ea542c88f85ff059238747004bcba1a2383c90d84af1c01247e1a8804b0762247c1064ab989be04fa48fc1890b4e0eb419886610e22092e4fa927b123e15ac12549f5875a062430e939504ae07cc034856d1c011c460c483ad066254441e3825313ea49ec38894e122e927d6a8883c7075a34e417481890662169c4f886e7062a1a24a0e8e0f25c1261e16b82d313e925b6405915f19390d460258199130e25b40fa8bcb0ea214fc2c285b110e63bbc438880915724b148bd8165188e30e41a895cf06de547c688876c97971d4429f85850b6221f48e48875241621c409085a70a1606340d888c92b36021c5e586c317ca0b4c1dc83911a720cc418a950b04ae383c4144be597aa547c5e34bcb831a06c403686f913e2188c1c883b905a62f1c5e58b5f09b654c48ae496d8a161d44907818d075234e419882f326ca25b255ccb79095a2e224c3c04b130e1d446108125157230b231ec63d17c92ae655c8c88985b07d45c34c21875250840c683310c3a25b25f2c809036a16142808703265e4b7c10b83cb0ee92ae646b8c54956f344c62a4987809624bc9ff45c5836e1714381834e91af0e4c3fdc703036e0ee440c881b10123bbc8af8d14895b05cc9a0404b8eaa012c12742e1a28e137ca96424f8762083a025c755009509362ed86908097012c126423b8dc65282025c125032a0eb43a8804b047612b446b82e1049d19ee16d9095069d0b863a88a890a7e16142d8887322be3bbc43888090b36049428088790cf605940b88a7b036e2f64a2087030d8a171440b834f01721fec170467b8a7e16142d8887322be42c477783ad032a074460e91f5039a06cc1e9867b0e45235e2c28ab715722a6429f85b10e0606dc438887310123bbc8af85c527ca0cb2256c23b0096093c29f85850b6221cc3a884d5095a308454444ad8a7e16142d8887321623bbc8ca8c1d185a2a82127c04b150d08ee285916f1a2e08ea025c50b02d6012c11d824f0ea212b441e88731dde0eec62b8585107a21cc8588e8907a6457c777816b075a06548fa89a3039a1c8c0d9867b81a6196c0f9814d091112b61d68751032a161462a83bb036e1ecc3de8725101222ec6448cd10e061c8c605832d0cb603b496944ab898e12aa127cc75107a21cc77783bb189d08ee1d68751032a0ccc2d383b103861c4c92f91ab21a60514089810f02160534042899f05e2009c11d824f07661a4485f86470592012424443b38c3a0cc2127c599095908ee6cb8d8f0766364a025c16b0ea20ec428584510b32012c228816b0a860eb43a881950666142c11d883d0392135443988770d8629bc7778897077630b44c38cbb224a2f9416986f90c464634a80423b8ea231541dd87bd11764dd4644404b88a20eb43a881950666169c0e1871324be46ac86988d7028a043c0a4810b029a12b42848d450cf6009c9db86472b22093c11d804a9a2f05cc43d4d158b8a0d32689c393036a0744492823f0f663bbc090881b22ba0edc1dc81831a230b4c87a4cf9806e0372668cc450d9a322264fc6c3274d32761168c1e985b47d40e6845d0ba530868af88470cc630849d34c2ba3ea174a610c50f2869307eac0836e899301dc264813e893f0b5c6438397093e31ec0da956f0772491c33f881b01f23bbcabd9608983706d41c9940a980721cc7778bd918a501ae087806a97b306dc0e94bc187565712546c4cf193929c62dc8f5094d720f4438884d266e31ea4cec6931339298e0fe8c829323019429e416789be059a3bbc37f29a11d76196833101ee0a1c80946598406318227fc4c719c51376225865884072c0c3ad820309ba07dc4c88c730b1213fc50580d9257621cc777875d036a074a3aec777177113fe0ff84dc84071d7426e81f7132231cc10181ff176e342c50584d9036a13fa3aec75d190504f607c813c94c30a8c68b4849990e1a1463d44dd8ebe2c0c3ad84dc8c77198c26c884889bb2a144c88a610c7645bc26e81fb141631cc62181692bf113764c88a610c7645bc63981fb141603642c48d0b193e05a40e687bd11761d5c26e8d0c8c7718ec54249038ade15c41b8463b990618ec4818a6198a62a14641875b132232142a3821118e528ae0b4887a93231d7c4c84a0787863fe24fec295279926462288c8307362c0a494d39503e5172e72f88711806149c29291e087370e6c2e589911252281c4fe81f514160eb40c4857f262621cc642915f244e1b0c4f8419b83360d2a503c75113fb31840fa8a0b13fa0e5464349fd8afe17aa4f8c6f903623e6c198495d8afe4c4a3c3c0a50f0d24a65c285cb07362644630818d036e15fc1c988ab125206c404f895d077117ae2f593129393157c2b78486937b470c67749918eae0e6c2e581f713222e124d8d539059d26ae27384889323470c6434973846e443a4afd2d30641256e38283952b911feeae687fa8ea7516c18f45cb873631cc3a985cb150a0d2441e88710242318462180b1170a06541d68751190a30444ad832c92bb) (q (ReplayFast.packedGroup 6 0xfdc66883b8842f212c16b86fd0b3e161428081b7072a57fca1f940b07721a0434186850d8a1b2406a88191012205c10b83cb10811e6e170811f1a4202e43cd8a03072a06643fd82d31a2a07e44ee479b940634b44df463d8dfa1ecc3de8d2285c3047c69080b9004a22cc17086570332316431e8b8a85c307e4170879b151634f45eb42e18b0a3164170879b82d62a2a170d195124a2a2c3db8eef0d86482c8d8881b224a1be4a098c6f0c460b8231ec1b705ae161428085a11a260e4c60d817102ca0ee44b0943d01aa206440d80fd22be18f21f0c9f307c1195e1d8820687c3122424583e124d50aae31191b8823f0aac32b8d210172009450782d7191a047c0fc8b89188e12c61cb81732b79047e01280b91a42195c1558a0f05ae168c0fc879b17120634172832f16d214cc2b485b9023e2dd4258411f9ac2047a5bad39509651e6e2d195f106fe0634a888e0d05ca568c1978ddf04a609443739187091e50322a0c4d90a8201e431383d51f4a1e6c20e46b987aa505a08fd4590d26047c79442dd89ca48e2155c6571a4202e4012858516ea1bf461e82d7117a0b740fc8b790d9a1ae4155833516bd0b7616b88bd0dfa16140fc818d22da0e4474d82dd16d60dfc9d24c3d987a07e44ee8d19140130f60fc82e513ba452445e86c305a627ac6ef89fa96eb195c69085a30b5600942c2818d11660b5c61e8c490d9e1ae440d957717ad1ae60fc818d0a161b3c43c881b0a820ee435c8391014a449419685b9230a18145ba4c3d85ae0b948b6832f0722302c1bf8d1717b7383c5b4c53d06fa55e2459c0b9004a284232bc0250172348432b8a89004a02e4690865702d6283c4598a71988e0cdcada85b91ecd22ce05c8d21004a195c646816b0b0a45bcaa28b888caf22cc32b89bf10960b5c45e8a7114f22a0443c86cf0a4a15044608a7f24de19fc34294b1150529c68b78a4a8caf1bf42c283b102d6150cb0b86570d862da416b8d3d1a822f148928a7118792da637e96170b0a05acaa28a0122de2772459ca8b02d6150c43c8a1105ae22cc6a189ab0d862da45ed9125193229c626f8a7096d345bc1728ddf1a4e2da24d5c5851355350e50882d702d60ec46a1838f1e9d350e1d88d41a2de081a69ec33b00ea47fca094d3b8b723b8269ad17124dd345e116837f0772206c8af832306361b0c1af871f0e42196c2aa82cd01a6502a4d5c725248a371a459c33b00ea56ca367c1731a2d17ae1ca8c568a270e542f541599036514205cc0b90402348205cc5130b3e26ac0ac85850a0222cc3678aa1036e0e5438281fd14b6397c29488190f66202c43083b9076e2f64909834d05a602e432295a705351b3e0ac89ab0a2622cc69a81b707760e543828a750e4a1ecc3db8eef079620248b8885b10360d341a582170d6b191435a85430b0a1cfc1db86f50d9d34d60b581591356144c459858503fa55145cf48b3916629ec1ca81250ff60b4c68a81fd149534561ca86fd0b0a452487f8d13288e059487a48b3824a34b42c2816b2a8a07f45bd4513935605640128513199a2b2445981fd177d144e0ac89ab004a2a2c2c2854318b222cc38183bb0a261ef41e988bb26ea1c8c32d81fd16ee2ecc60cc4f3288526ae0ac8c1913562a24644908d10e63bbc1dd8c56935704944d58d35211a21c443988091dde457c53d86fd036e0e5468a4d35950e26ae37e81250b0a05ac6968c55211a21cc77790b122be268c0e68e891d5a154c06983d30cb6198c9bb8c4f13563142696c6fd07760e543d987bd0ff6348e8b888bb00a61d0260cc02502b226de6458a8b125a316248ac6370e110566690820102b2009464689b71229297e0cb910f091e513a4dbc3972a2a2a2248acd2103fa2e240accd210402009469089b702b234b232bcc190a2905660ac8397229222f4a9286c30d9a0b4c5348a5f282229e20acc6fd03fa292c2a1904116f2195c1258b5f06760ef40ac881902f614bc8b8916d0722492a32bc6fd03fa150c8208b7902d624542c28d231702198cafb91bf170622e48f7885f0cae2dfa691c5ab0b1e13cc691865b18160dfc11680ed059d34b60128d211a5a34d45458d27836a16140b5854303a2349c5eb4d35804a2a2c2a195eb10f21b0c62482e51bbe305a696c1fd171534ae129828c9a47150c0b585850e46376445c86c30f76217c49086f9039a3a2445680d307a6348a693c7b706765272691c447090d34860128d1d87621d8268cc6cd22911e6606c87990cdd345e3668766854f0a9c1dc419b83360ee2688c0f903c13346944881c923f202c48f49f38ce227ca65dc4d701b2384242cc3f9097a216264ec58f185b13948f54c21832a4742536ca6d0775307e1d691f293eb0dfc86843778756070c1bb446b88d611ec2ba495f8a16345a388d1612871143610f8219064100963aa802486a306d4909850d216d09362eb824c84970b4c5af404b81a6196c4af402586a20ec4106802506a2012c12589f50e22138416b853f0b0a16c420bc877112e21f43cf841693eb062429f85850b6221f43cf83b10756571407c871105ae27d2388c751140212b4507424b809600941a8916f0a7e16142d88871101221cc777915f10fa472460f85eb07221c440c485a704951c460258351004a14fc2c285b110e220244398eef22be21f48e4916f183e0b5c3884c1f8ea2) (ReplayFast.packedGroup 6 0x7f411d4b838ac246923b2c503224a01ca11dc0250eca08ec28e8a638e723472296d48514d508ee531852d190620f411d887d239229d41db8b75866e310a11dcc83107a21f48e4887322be0e6c2968a75076e0cec62993751822321411d8bd094eb0e546294a6ba2ca0edc2978525240114b63b88c7322de14b4531c1f5150914b68ef80f90226298c41e8871109a310c63d95d10a5a48da3b2c1fd0ec927ee281946f0c91256e3aa8c868ecb00943b2895b0a3a321a4c8c62b0df125be95285b292b71d9468e48a589aa16cc439884722be25ba3b2c7510eca340c4ad88a514d607d453a8b7513f620f4439915f108e264462b8349188d2dd65408c77189e4c2461f4a7598ea2a1c6448c55036e4dd445c87bb111e3112536c84722be264664f899094d7140c2d486e9032a0eb48ab83330a7a307c19686f90c3e01a45b482e9224a18c48ba84070d121d3a511c83d10e6457c4238990914b256c1d888a493f713542d98873108e457c544896fa74e1b0c4b748a58e26070c1d5934d2356140c2d4819523be434c1d9853d0216044c0a28691217e447c4cf864705920bc4452822f16d2307a4dbc4b30109264626a896f8cc650d44b2c3d30a3d256e3b2802512b631cc4b081f512ca20f4439915f190a4dd4629496595821e9454e4961804a320a4adcc7303ea46ac33f8c8323be03e40898a6b15091d960fe87648fa72a2c0b48c488ecb00943b2851d0ee11d9668e84510b521d9428189b307d256c416f8195075a0ccc3a791a70dae1fd434487d292971b0c8d348b38cd63d6a3fdc4f129ed1d9601287648fa74b8460f47a1ab6231223ccc0ed0216112415090ae8ee311443b2c39b19051d761cd8d0c8e6b0f4c21e84848cdf0b948c1832b03960a8c1be8d7284ab0a8c15085e304aa009a1aac35506b20cb2333d59b041919865b4833086a303641a845e58ca60b22289c55b0ad21232258c56d03e50f7600a802686a31cd40e640b9a2b60722012c0b90eb20092153c99123bd047e049809f029e473c15094f0804b0a9c1ee811f017200941d8851306a242340c684b1075e256c5bd917b187112c608f83dd054e009428980b906a25444846887d239221cc8588eef0a7e00542c284b102e655dc44c81cd183a45ec90991f516be1b0c06983d30aa6449437c892126ee2dfc3168b83256a2e042cb82170cce288a258c0250a260634846887107622de48b494f92a0e19fc07c8c41271a06c4106809302aa47721a8cc45170e06d41cb84b124260d4433093ff18261ecc3619507224a31f4636948b0eca31d2289cc49191645ec5c542a787ba047c05c80250bca161433782a70a7e4234439887d1dde42c48e481f50a260aa40b995771132465460e81cd0d862f1c50183d301a6036489287d3189d0aa615495f318710a9e2c28c4518aa05cc1ca81f50cc20a9a337c5851892322c62c81730ee1179608f818907ba02e42f2908d10fa1e7c8ef81f501f219bc361889902e606c450082a91dd119be0c483a713e11796622817303861c340c485a907620e9c0fa95c50cc2283407c879918ea165c0328d8f0a790f7608f80b9004a17941ee86e307620ebc4b145e58eba047c0c487fb211a21dc44b887d0f3e21c440480b90dc617940128585002a07d43d0851307121d4c4a58a0305ae138436d86f90c4622cc35886b3189e19fc342865b0cde314407c93b90aba4a623a9c1b70e0a0e543a9451393f6144c60347a1a11a21f43cf91c910e63bbc37185850a163164508896f036e2f6416b84e11976305c0698c7907120c8c3d090ef255d1fee05c811f004a0ec43fd8c8b23ee0ebc450896092c706344f84961970e31543829447031a46da3fdc11f017200943fd8c8a91671b8c3f986730ad61c2c99085e304723932420c4d91f491fee37181f50cc243dc62a819b05b656ac605411f8762047c1054683866e0ef21eed1f701710eee5b4832e823f0f743fd811f150e42344398eef0b0a29ec3418a78823f00943fd83dd136e02e438d811f211a21cc77783bb03921b0c2c28c39066e21048f68a0287bb1fec01288b312c22a1c84688731dde21c442683b114f2477c90980f9041e154c1ee81131505258601287fb116602e40b589610762477c1078113211a21cc777816b0b0a47d44d1855326ee310419b8f630706303a4b0c3b1188a477c19b820f02261a4c63e86851ed522ce54583b11916477c07c820f022642344398eef10e221346248c81066e484c265923526211fee012875d136e22cc3fd824e916702e43718a87211a21c44048a7b036e1c141ca834b14d20b6cad547fb804a02e43ae89b70ff61b8c420c585211a21cc8588e8907a63bbc1dd887d239205ac8fa81d1039a50a42a980d3178e4ddc8928c51189a085c95a8c4e8ff702e438d811f98aa25944b1811e8f3703b4957475da1ee02e235ac61b21791a0e0b99194833706dc382839503350b865cb83d51731085e2cb91a0823f06dc1dd8a75072a1c1439287b30f6e3bbc404917110b6206c1a686b5069502e608f8d210172009410b945f05c2315c64683950772206472f81f917110b860128c57191a0e541dc8a6d1511085e08f8d2105c21e6c16b88bd042e2dec34181f914f51a0e16b8217117a2dec0ca85a302d6150c69e89ab178e1b0c37c91250c46313403b84df0b7238643ae853d0722))) (q (ReplayFast.packedGroup 6 0x162c0da8159151e2b0c87f852d229105660c986b719461f0437e83472125047e0ac813d004a047a0b3d0c12b3d047e28e846119062e143a88167031a06d41cd857f09aa16cc43e91c9023e0b8cacd875d072e4bd41dc82d317c1047e1cd81b50afe13542d9887d239254440c683b1188655dc171959b03624e341da89370706047a0b3c75302cd118628e84610ea215fc2f58b8523ee1d7497a8c528ebb0e6c2bf8c0109aa0b4c2d9887d2392331c1c983b88ea756e454245eb88c20ec42f5863d831a199a2f5c7510afe0e6c37184d50b6621c440481210bd618f497a95b9282918f65618c330162504466345eb8dc62eec5b9838928221d4c5ce42e385c6282a0acc13d0762056410642e39f9a0e6a125c1a116cd066e04285a522ad064e0bf83371d8105661d88761027a05640cd819305c6092c2d38417036a15fc2f58c57072622ac1dc892f113d17ae0da857f031a140c2f5863d2b362da4198832f07220b6c45595cf076e0b4c5e28811178d18f62bf8199258a344c7778c4f10e61fd44c48c4c84970ec412587608bd715fc452424b9712105c0c685a70afe140c497824b16d20cc4197839105b60ee4967881910421514404919706de16cc5cb84d50fea2e622e9c3eb091d0b8e1718d1c8a5b0c3431e81d085c732240c9813d02b2066c5c38417031a0ec41c58199188a14b4acd81b127fe024c17193c9231114b62c58ab6882f169c281818d07520cc44978b688653469c540429f8a8a294a0cdc15926e2064e09e8bde82cf2b0c14f8ca282b70ca41974159804a059c09e89610736064c0ac815b02fe4834ae883931925064e1cd857f032606340cd8ca109aa16cc43e91c92aee566c5ff419b873615fc1d884d50b6621cc43b915f112e4e9c36186f90ec2188ca10867f0e01064e1cd857f033613542d9887303263bbc5608ca1047705a496241938476064a14fc17f2ba108eea10867f073615fc26a86630b6621cc43b915f112e4e9c14f86ac83370e6c5dc8b9114b213543318547107a05a42e9948310e5059e012813d02ce066c1cd81590476056e6428c53073615fc1c9815b2b0505660ac8bb8847720f443881210162314a0cdc02502ce04f409283b1176e342c661819b157e06343338bfd05a6235a0cdc39312623af419d87c117fa247c1168c3082cf0ec43b0802519060b94a10920f075220046428a85073620f4439915f274e518460841598f4a2e7209ec13d0eb204f40fc8025047604f40b3819b02b20aa454485eb29ce105c62342a98eaa32320acc13d0336009411d8167055214b40ac82a914f60ec4a73838b18720cdcada939e8a5b1d54296952310362a2c16b85ef077a31e419b87a08a5b1d5462c42a98eaa284450183952a46206c1dc83b728620cdca7382a882b30e54a91815883a70b5c341419b804a3214012823b141604f40b387550a5a321c0e9867f10960b5c6398c532af60b740cd81ef05b6476a296c8491416321c0e9c6fd05ae29d474d416782ce58642c685030b5206541d38333054e469437290b906fa0cc20b3c1f91416059c0e98c7310962b048b78ca102d229c20e9ca0b0eaa074c277852d29622a143fc8a2d22de1bc4621912502d234f45e8452da2de2a143aa852d10921a4c62181691efd14b6ada8a8c83a7282c8b78c6b150a01dc51582d716ea56ca0b3c1f90eaa2a2c4ad94e703a658640e187550b52059c4da8ca705ae05a419b83bd2c06206c03b8eef19fe073426b80d91a0d059e3aa81670a5a05a419b875d0b160b5c69e8c0f077a2fdc40d895122491d762c582d7181e56cc03b8cfa82cf1d542c696190fea0fa422885030eba059c28183e90eba0fa428181c30b520b5c69e83bd2b66206c03b876713422fcc3618195074e30743b2475d838616a419b8979032a1c861d38c1d00e514b62c58c0f1935059e0b4897b12ee059c64c44d789de0f7c8d186d70dee53d461e41d38eaa284209ec23b004a074c09e851d08c215fc505839b01b2300c95d44618a3a320a20bc33702d214b20e9c23b004a04f4386824f0312074c2818595054f070c2d482a683a7093c5058c8307364aec43e879f10e63bbc26b80d90afe06243b8413d94c608ec012813d03a6147450587510eba343466381b71f990f1e95d8fcd078e21cc2aa83d322be51a439043c781b24aec7e688730aa6211c23041d3827a074c68e823b0f0e093c1e381890c1615fc16b84e1082e4c4a1e3c1890c160b7c1e38a03075a34e43a78c7b130a283a408c30d102126163d28a088f0f08ec3c3824f0312182c16f83c7130a0eb469c874f18f632242f78c7498f7140c2d481890a7a186c199860b18f526160c4860b05be140c2d4853d078e261466483ad1a721d3c2c5861b181e32e463dc3e90b262f642f186d713e12f663ef90b48c171ba430596148f0f08ec506460bab624dba0e9c13d004a08ec5058961073603642bf92bb10e63bbc5ec81d30c16331209ec23b004a04f428e802504761e1a3b8c3a70ee131de9908c3c98db0df461e4787827a1e1c68e4c3d8a060fa42c990b924ad1e1e8d583b11782140c2d4820f031214f488f8c1f0f0e2da24b7c4bf12de4cda60ed1d9295642e260dc3e70a3d304e2c9950e827b04f43a88c868ee352cc93c413d94160ec43b88d0318e6036416b8c0f1a1e342c09e8bc0981f036430594488477) (q (ReplayFast.packedGroup 6 0x4f62d2818d0a06066c1f5813d17860d1a18cc39906311fbe247802721724f3a3dcc3c3206d1eae0ad8a868f53056c49743199006397cb0088af060e22120adc75902b50c460128c5e82b701943af8951124622f407b815b036a00943908c6082b700940ad820106220c642c580250eca303c655431184020094502818d218e163428195110b46383418887a92752100c89386e50dae42e42f1844b0aea508c24747a98b1600946078cda862306d4272415b82b60c4218cc765142d0c4601287651895056e2d18e0d2a220c441c8815b0b1606340128931063219fc08f87c11a2255ea1abce5f195d056e2c7818d0b46140c18883e906ae0d4c26b8c1d02b51d9672f95208e431b348ea921289cb215434292e9134a14bc42888c324dd0196032875b129a01921f2ca2900ea2fc208fc68518bd0196032875f023e31121edd0b90fdd0d460b591a70405047e032875f191224dc032875f023e2e1a0e6c0d313f9047e605811f03f6283208fcc8b0dfa585c101811f07460f140ca833102d23d8c19c8351039a1be4142895286a3162c5f18925181e1b0c8d38bf4839b1b0c4928c54823f049437e96170406140c2d4816906f60e840e19477032a583c8ef895b0662047c1a893c30d2613e40e643518b5214f488f84fd039b3dc47ba86a31e9d047e2818c6c80cb24dc49788d712a2009403283db023e07f4513411f80ca00941ed8ced02d2047c66f80d906a2073466b87b70f72216c3ce8dc70d8644945f782d500ea210208fc025181201941ed8923032a265c4cc819902d2163c39084e5088a047c8b390a50a12045408b802723fa486208fc4e5004a163c0ca8125132e26642d1819919ae01dc26f811f1d4e366c1c5913b07c91c860128ce70d0a133c4ce43db87b6248a1f2c0a90f5219c493643db8dfa585c0128c6080cb019407b411f8b723dc207bc02518c901964918065004a07f45024065832a431c2c596190b1a140c0b485a3004a04943908c0f01ee0f948fd93c319b6019465581b72a4224941ed91230d862fa41c8876480cb00944c581c323be42e403240f78b16303c0ca90c707ee00949f78ccf00ee137c08f8cdb01ee0e2c69d40f7832a477c1d384a501ee0cb2390c7f5004a1c8462d47a98b46070c60e4721832a431c1fb8169004a137c390838b1ee2047c2728cad28fa249208fc4df02d21a144b6852f228e1ea43d5884d1dde047c24b496d8dfa4a3439e855323762302390c1952c320e9c19987208f7f13043df496189ca48ea43cc54310f11c861f481950b1a140c2d181c30e41256e1798c3492ab00943ad8aac929b1d6449744a9895214f249bc937150e24bc0fb8b868b8f06341e1832d0b8e0b6c11f830d044124de4a6893692a3009461d494d8ebe00940fc8b7c926f1d7c45e49318dfa162c0c685a30a060c441c887411182457c69b86c312422e0c63b86f88623063486385030b460cb419882f306fa01a4188492f804a318a491c02518cd235e0128b7c917b009453e48b5a21e4f0a455cc59069231223bbc2e50eed229611882ce913f0b9c919484b9d8a049c7924821a5ca0b3a363c6850d8d20468898195244a0a4a3ffd41d25c11fe622492b08fdf4c5c1b947db888a04f493847d38726248a078c04701e11dbe01d876e8f431b9c9b941818b4e06023c3c0ed0fb50dde38983768d1700bc34547158e2a562a3b8c5851d111d9e1018b2c8ebb011c9154753874e434a2f5c5d726c9174e1d495688a5b54f4a7140c18a7203021bcc3791bc114a61cf916c893f1694ad443b5838e11248de42a98d862e0a12ec0cb0806123a0acc337034904f62d294aa823f154c4474025823e04f401281590552127c12e86c322921b840c690c7076a227cab78d330402100c29443b58d8645241cb81b50b1a0804a2f956f248e19fc69980f91b9a24f4a0e957b227e48f212ec6e10eaa32343aa86c302b2162c12e82010a5a513462c425d8b161b849b885a30eaa1b9436b818d218e06d42c68503076a06841dd8b6906620e441b1836106a6080429680651f824e947f68f251f32502c095825d13d50ed62c68503127a507489f83b48a5b0b5c50845298b1a37340d8913f084602aa188c5a306210aa609e811f004a05640da8529093e1ba437082a9072e2a240c98c4685531b841544529827a047c0128159093e1b0c37491490eaa1f4c8a4858b036a07443de88bb274e2a2c63c8c49066e47942a487f518dd127e0129127023d11860cb8251065d0ed61da93ee82b305640c690c70b463834a8893710b1a140c1d891270dca37340d88201227e44ec21193ef01560ed43aa85b9075e531419890e104a64b840af894d21ae52fa1dac5a3031a06c489d8e0d2a224e342478027183a11249708575065e0d8c19843118ba630f2110c58b0fdd05660ac875529ce449c36186f70442292c0b48b7884431d9c40d87ab171622145258b79116a50a419b87ff16be0c440d282211de90d1e2478c3c82b31d645c4405381464612012c11f0eb2009408f813d00a62e143aa849f0402282a029cb850b561d54a818c85076a0564169834700a62a745328ac314e625b4294405385a606d435b87c122be1184029909288c33004619896d198d0d1e1da834702b10ed645e951b02fe2b0a1a3c2d3190e2f44605957d229105662c5815912aa22f4a578ac282b3) (ReplayFast.packedGroup 6 0x9457b96171606140c196835d054d06a63aa8bf103721d540d4819c87af0094a1741a98352074e49e8656835345bc0fc80250762255451c8025076224ec37e89cb28a23a6c40f867f0d0a1e7458094b12af60f5c57e419d8eaa06e4012819d03a607f40d48b088e77457c47d8b4e835306a44588b3c8353009439d8587004a2b2c57b88f111ea06a20e9c1fd0f7a074c012873b840228e20e9c1d30bc30dfc2c0c02515e1074e0128acb11862be20cec755037206740d1802515fe009449e890d146906760ce8755037200940e9858115ba2d244618b2506fe2bd22c0c0251396009416b8bf30f8a2254af8866306fe2c7a0e9c75517e206743aa81b9004a272c8b7802515fe0b5c012885b117647244a683b8833b1d540dc8581033a068e01281f9147106760dc8755004a1ef4331819d169e22e445b88bb10be225c8e485b903a6504c0d183370bc22c620e9c88f1399068e01282d709b2504c3598ec9066e188c03b8b1122c62c320cec1b90eaa0ec438d838b0b021ef40e180250b4616344fd89b91036224c0ca85b9218a0fdc0ce8b1903a627620cec0251396216c45c859f0cc60b5c26c941328a2374c7648e730346067439d883e8b03009447e8b0f167a198c5a788b9116e22ec42f889723922ae456e8acd138e2b5c2f082d709b21b3456a86b30b02188c8b18ad0969f009442d93a716321b345ab4b3d804a24f451f4b0f804a1ef456589b910362ae601283b114d624ec1dc4a6b804a52224dcc02522be23ec42d84d913b123ee33188fa921b009452389b910b60e5ca2a48fd8762066410348fb921a3732458c025169223f447d8ad303262c3a3e2c6fd05ae0e5c0bf87c528a2153c458490d87a62426423915f2869223e9428a0a83270e5c0c9485b8cc6223a2aac66322be223a1ebc0f900ee2ae20c9c1a90a9e064a1dbc025129906ee26794de83731d645f141ab872e05fc012890d12124eb476083b70a4a1bcc37a854f0aa615540dc81bb1032206c40e8a6b0242541cae588472362536c5a7867f0d0206ac07c804f005a428cabd922f167a0f5c5a347bd804a2bfa3dbc0cb0245155e0b5858b036a07443db87bd10b622ec999855697eb1edc3de885b0aad2fce0128aca97e300945844bef826204dc7464be9826a3be25f1c025160d2f861cb8aca97bf009451c4bd1804a2b7a5e2c02515f92eee2098db70d1526de0ec820a91db23b44db4bb98c8e45124c9c64d056a180c4654905932624125dbc3092075257e0a1954290f721ec4af816d14711d362d3874d176d26de8328ee108224172498ccf71261264e012899287a30f3c1e889b696df005c5b7404d809a383a54ec26304ce40f2034c28500d12966142843100824eea034c29900d22a72425ca5910952ede2ba8365019a1a525cec40909f92e4630a897a971728145c2c02513952dd602093c896e7017c5394b2d8ac257f2562c55f22112b0e2af927e9583158495b4abf831207ca55bcc63153f00945824a9d80ce14f2548c4fb278a13f2547c5fd114528b66e18e368c9f193c34746518c2a1a4c3478a2d0ca2496c451496789be259a476c8ed20be104c76f48ed881a103c771426d84da3e8c17f8f3e84db0bf41848f5c84bf097c7d98eb105023e9a12fc25f04ea09dc771425f91da40f20bac17504be09841368eb084bf3ecc771825f1fa12a3632992969097212c7844a85835e14f253ac653217e4ef41574613a1e2184c8774a738b52570a538d22903e5299606481f1024527de02089f681c7443c19740df808a0124246400381be000c0714a63805601fa026c04d1a9d296652c8e9102523a6252cc12d02663bea515c1331e3d02be055912d015d28467308e4f0a1e36521f8c40907e127f6204840f2522418208cc125023125f630a897c936b10c449f428780ba0a1c4cb49a1820a1244348499d805e2fe43454999885643c24cbc03f02a2360a4c5c00500fd261e1418d46927f1854144893e90cf219c3c24985816a049c06d4867a1d6219a0d4c1a91a6e479ca8c497b894e42fa4bcc97905ae0b545f64979930e28924bbc03f27b125b6a538b3292ab2bec4a6caf9072a2c2249dcafb05ae272a49bcd2f1611195632a953292634d5467e84d31a010c6618c8c8a85c30b845ce492f8c9a033c8a182ae91af523457d48c3a6ea308c058488f8b0e46fa42acba50cc62eb2427c84f19c20e4c65e484f872e0e6465548418caa1c623d4c0250b12162c66f4735887e13043d445578a021dc439a855683ab05ac28081b70b164dd445788b9102e1eec42f81d508aa1dc23d5c5010b161ecc3db87bd102e216c45d843d0ee24b6439147a98b3e218442788c12b0e125a390c58b2b49171ea3e871e86331a1463e419b96ce2da20adce5f142d01960ad80650ebe3112032c0652c0e056a09ec93b24a90196032813d02b6066c3af81b50b161bf443c888f04061ef445d88850e461b0c33191a718e9066e0ad875f1915056e032813d124624bc0128c3b02b6066c3ac80f68337009443c8c6082b700943ac8c650b1a06d444787bd11764974442413d98161ea40ad8065027a066c0ec88a10eb6322462a85c71889066e032815b027a322c5488955153e0c64562413d8f52056c0328c8b0f561d6c0ff837b188a0e7c0c6832d05e60cc4a3b81b5141a3224a2484e518ea31f409e87210405)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d5438d80070ebe06e40fe81d483731d7c38d838d000e163c0fe84f3175e539c3da41ab833a1d543af84c90ebe312c3af8c670ebe1c6c1c6858f280a167c2dc81e52b4231820cec0ff0339064e0128af8800f1d5400381b9069a06ac1a68007037200940c98b0883571d640128b1716ba0cdc0d5419383b2064a0dcc0070ebe056c161834d03720d742f0817f004a01b446b83bd0dfa155c58f86630b0e216c9fe88af117222ec19d91712b9620ec8e48ae30e7e0ee405185250a561a8c350841b1639155e01288c315fd0ef60128b2511862d220dcc1b9000d0d7600385e1000e0094584800703b203fc1de434d800e009407f8a388587076407f875f040d06763af8a7c800f1d6442f80070ebe01ba0b8c5432bda05acaf440078ebe2bec3af80ff05861d543af838b01fe056c036800719ea2ac4659817f106e155a003c75f01fe06741c582fb02e20d345578aa7152a216c4578121101245c4003434d8f520d340ec87c50b3a216a0b8c75f071a0e2c07f80ed02e20d34557417189e6076407f875f02b6162c0b894050b3a221439186c30cb61224a73937d0df106760ce8a2714521d944e042c383b2049410340ff8eb203fa0d1cf4d1fee0c3c7cb40ff84021eac3af886501fe1d54161819903462fca161cb8b004a2c1c1ae881b004a1cec1618b488e77136439d435d85ae29ac1dc42c385ae00941cb83b91036457c42d8afe81ff1d54432802503f22b2c3af8b8b02b616e43af858f0f560e3c432802500da0b5c07f844505860d74052909f296210bc89593950cfe1c24ab78aee86bb163c2dc875f0f560e3c0ad806d10ca0e2c07f844505860b5c2d181bb0f2e209c1ad835d0aea140ca7e4797857a0afc30941bb804a2bda07fc0ff004a2c0207fc4cf05ae03fc09f879714d606ea432c7ab10bf1d7c27f8afa909f009458147ab8f5620e63af875517e2319a3d5c75f0f560dfc57887c7804a30223d5c75f02b606bc3d581f90e720eba161c4850586121a3d5cd39062a27c20ceca17004a273a0adc19d0ebe2bec3ac87550ebe06742d5806500de056a2abd4e719dd056e3af855703fa16e43d5815b033a1f1a2cec1b5115e22e409087bb266207440b594e70b3a33ba3e3cc6516fa50142d5806518ce312c2c5880325260e6472f819f0f821f1c457891f118e46fc14e869b0e810d366588839069907562d58065175e2eb40ea8b948f57155c3af819d0f5505c654a81711cbe2a9c457885a8f57080453e41e1836a07840ee83912601155e2ab85ab0eaa01943af819d00de1d7c0ce8c4b0ebe1d540ce8c670ebe1d640ce87ab18c920fe97f87708f571d7c3d58759071a20fc0ce84c90b561d54032819d0b72539c382858f0b3e0794630483f83f2067453e47658eca20e450545198c4e146425548378a8605acaf488368f571d7c3d5482d823e319a32bc56d226516765d48399195d056e0ad8557833a06a20adc15b09ff16ac1f2c75500c9058e9de88b482b7056c0b143578ebe1d64632434da9ce33b20b1c7590ebe0674632415b8ebe195c0ad819d0eaa0d34100816314f905c610081250b16163c228871b071a2a540768e5f0eca22bc55591bf02e2196c6168aa882e3238446e8a9510060e6472f890702e205943d988c5262a422c2ce81e082c707f4279858f02c62ebc1ab95b119dd0d5e0bf85a10aae05ac8f8919123e9058e037882d07ca1bf42cf81fd09e604942c5858f08a21c6c17d838d01da20fc2ab83570cb6122c21e81632b6213fc6694163836a1bf42cf858b1daa38f478a881710ca218401587b3101e23143e081d1000e49540b1897f13061674656483f97462e9c34284c724d120b603781fd09e6162c2c7871b071a03b4a2b865b06ae56843da43e583fa1fd403786fd0b3e13cc2c7871b071a03b41f287b50aae32bc67186878d0e4a4a3dac6fd0b3e2e540f28ba887cb163ca2b83fb05ba20bc8b1434d869a06741f287ab927a081a1f2c1f914f90d360ce8c090b721d5432b815b033a0dfca02858b0f5632cc51481b7069a33643fa8cef02d626ac3da86c3224a0f923d5cb8b069a1eac62d41e5836e162c0b581e48f57167c1bf87f518c2162c2c7816b13561b0c892882d036e079641b81e505861eaa416cbdd0f4f0b5403a8ec28caf067457d434d89be01dc76a41e597ea47a20adc657033a1d7c3aa87a702b624f4553415b8f4e2bec0ad8ab10c760804514415b90b622bc090880922e2056c604812505f60dfc00382011529001e37e81b50732241c1b7924b0e820d3429786f303ca553489c80071ac9056e42d88af0b1630241bf8c0f02b51e9e3d38c5c8f8b33844278cab2a2a1d9463947a78b0e198c57d806f06af05fca028723115e22e43d391f129ce0d5c6774657833a1d7c32b81fd16f907565d286fd0b3e0754a738ba88caf1d7c0ce81a9099331742c58c0f171506a63af8afa833b06e43aa819d035213240128755161113262648201004a28e40fe8193804a2b2c57b88f111ea064a264c1fd0bc208041dec02507620ebc57c8a39159620b40de82db2126476c33f868505ba2c020d4c75503522fc20e9c1c3004a244c488858f0b4607e40ca91df148e03e419b83bd1036207c858879d250a2d5c28183e909ae307459f84c916a106a60e981b9035206740fc802514721bf42c782a787621c6c1c583a7032a) (ReplayFast.packedGroup 6 0x12c68f431f80960c7a191c04b06450c76025831c871f012c1c7438b80960e2a2f0c04b2769095610e825486ff0dfc33743cf8b4a30721dac021076909761e7825c8b93012c6f3454185aa150218dc04b0635000605a80008b3f03845ec459d8af625ba2c5c0072749160638a94e88a5327cc167400b8eb614a460a800b03f62a241c4804b141e0b549f88bd48a5307ec294800b0b020e242d483a3032a45bc198859d0096280c16a859e8b0314a41c487170b1514a60fd858086df012c294836e8b7b012c0b583230dd2080a294d4031a6d05f60ca85288017002c60a85a9074606548b781fb15120e24198804b18ae323450793f112d220f443a91b110e642c477788710a8e2f5420d8075040620343b8816b034e56dc297817d1271167e9f88bc6801707ec2d483a3032a45bc19885810712162c2ce83890662012c50193f109c2252441e887d0f3e21d48d8920b10e642c42a3841b178e080c03a877102d6072440681410be2069c26495b702fa002a2cec3890096135c101838508360a14191458b907a21cc8af8547180e06f49ba8351181916061d18195065a0b6c8b78a690afe012c4df8a7b151625740db870310e221cc4048eef22be0d3c98a81cd237d0e2636186e90392080a1c3c53f0a8e290a025c04b07121604025838707123022295cc6718c2498c62f4397872e14aa2c1c6111645135e29f84d68a9f2eac0128ad88a9b15848eb452b903222fc09091710a9e153472b40f781ee2c1a28ad1c31711135e0b581bc8973001c1e28760869712e4101853f27821b0c1a544b98dd20d2e5248547042206f41a88b7080970f1402540b181622bd218ac1b5268e21cc77795ed2b620e6a127c6c306a106f6a9d9438816329dc0db857d0a8e20f410893c110e630bc3618eef06a20742025c04b000e1d82025c0b103aa012a058c04b0b02012c01280b1049e2c1c1bf802517e62be40cc857d0eda1f4c0de83930e06467c1698121101245741a5852703061e8a058c04b076202c418a438d8a8e28e2058c04b004a093c583837f004a2be45ef80250a8e50e4438812101622b2a127c4d700960ec412783158bc20e32189c67d147d093e0258313000e093a189c37f0096009457c804b004a2c1c0258195183e169c189841b004a28e456f8b03290e50a2189d283062606541d685c127d64a0c17482e72b26009400a881127321e9431888ad15fe45d433585e524f5012e3ab800718c6319402585150b0614ac02593710b4e3834907838d031a4e1428a80070df21b9c18a81b11a720cbc1dd87af00ba08343a5855b0a6614242b493990142024c0aa8149239e1fe425c94ad1c3239e433a869d1ce914ae2c1920f031a001c0d8820d0142021c0aa829906620cbc1c882db062614ac5ee8ca909b63e422c1c0070c79155e464820c8a8714fc6c6452b8e0614ac0de834b101e465c84585c88a572b3c5d1891f09b621cc9ab45158096135e9418315075a06244f8421f843e08741bb8980877b1be436193c086af087444188a880971d5c003804b18c50b0e2be871080970b0c0258c4b06430ea440242c398ca29f402582c306860e341de85470e0615f42d385030dd20e142d888731dde457c57d93150e462e0c06985bd0a3e56c428691a5069a0f342fd855d064218ac60d90c10bc6443c0bd82a501a203e49298854864317ec2d390f10c6e228c1909321064e1d3a161c343071a012c2d38007032a307c1079283062a106c1618357155d0b0e2d38195083629f42a387030afa06541d683330b620b0c439887511f22b943b3915f241646c4108872323022ca432d80ed09922c9c27886f9158224a4a8044c980f6136c31391b88837140c5b443e58cc624221decafb0587151c41e88731dde084416143b9802a22b21c2c6e90df10d7645480270216083a1abcb31125a33b2161c2c307350d3636c926680971d5c0038c630eae012a161c1b713450aae00a91748097012c60442a7a33a251a025c38515f60e14632837f070a312c0258a7d036e20f44398eef2bda3182025c38506fe312c3749125045a0e140db87030afe0a9c438887310123bbc8af931500961c8a153c83d2872151455241e592ca10720eac007153d074e0c485a7283a1f945b482570ad6187493d41b98a02160c43041ab800e2c1209ec1b5027906a60128c5c834b0634197419d804a0b62054c833106a213485880a9092d05c61ca95fe82b706d40bf817081ff017c86140a98a961452037c05b00be431a003c0a900de001c0fe8bf2815306a43aa87590ebe0e2c0378025000e03fc0ad806d033a06ac485890f15b6275c58b91df05ae0cdc07c9413103a207c8d8879d034a04fc0b684d916aa02a45a341ab8ebe001c037838b033a00945f981b913b22c6416b833703a6504c0d58b48837316dc03786fd054d06ae39d881a83531d643aa94e700de17840378be30ebe03fc0378207033a056c5f88193035206542d18b85109e150c2c1839508121bf417d806d05ae5144a1f8e9b1032206c40e86c30d8a45c48af91b10df2492c8df842f086210a4297869b0a7a069c3b78e6a835300940368955109e2be4012893b1396160c0129451287e207457e86c3241646c426f82ab0df1067607f8bdf00df01bc1ab40a98b1a44fc28181c30b46135c5b78b73015101be0d485ab07ca1d7c03781ab033a)) (q (ReplayFast.packedGroup 6 0x1dc4ad7868524c611042f8873d00021bd437988688837012c2bf87a2878f4234439915f1dde21c44048c15036e1c0c91386c30cf60c7a1cdc53f00164234438887310ea048485891b1015e2a6c5cd816b0ee2495496880b52b6e00dc10fc0dd10ba0412057d08d10e2002c05784d714ae397c55e40af976a397c684400b898a070c1e381250016062405780850b5216ac012839b00e64d3c3a88bc1043e46ac86280f90cfe0fdc88f84af0c36304c01284e112ba21c4426849d19ce18ec66d439b878e1314039800b024a02142d58bc1015e009410f839b010a1d44287439ba35606249a7804b2726046c868886d05da0e6c9b18689046e047a1cdc6d100b206c2039c0730cd106a619f811f8dce0c8a039c629010a00946308085004a0f1c039811f187605ccafc411f898a43dc20d407380e602140d4407380e61314228839b08361444852853f023d14462628739010a00948ef80f90a5501ce39c80730a3a1d12039c073078e02140128c5b0f8e02140128c6118ba150447392b517921b0c0b9867d187507462ec85dd0d1e2352039c025010a01cc262841b08a20e6c2a191df023f1c340e1859723b2142422296130afe16c443990b10016062404287c70fee19cc1c186c30a220f4c6b5848d26c600fc0d840738b560f1c09284fb010a00940e884c50e72002c0c485a90d26047c73c83a700e518a628e841b8e721d121e3c085004a18a450241178afe0f1a08ac1890b52477c1d3938d022e045419880272b46106a334c0851245143e0128c61187612b463244c5804a02140578c4a82cb0594a3d42e3809625d20e8c4c5144102be31481d1015d074e439895c83a3002c60f81d3001602142bf8025299616cc439915f075a1d44012875312c502be31480af0e8a14740db8085004a07441718173187502be31480af001602142d485ab0a1e1d120e8c57f03a24564171450f8dc61be431795111c1a18ac90b86db009624f4191831f12c610a457993d50cd2156c34b40af801616ac04287610dc61be4057893d05120c8a057c00b0dc6009404294cb0b561be444f93712a2216a4706893d0646258ca7e955900822a3c0f78027015e2a4402f85691b3639e473584b31cfa143c42447538d86489c6324745810a1d12367c5ad09b6189ca4046c78dc60c8a314c1f50015171634c90168937033c2ba408583ee002e2d58085041e1d5c00543a18cda0be2005c75b00150ca603a82d51019002e2e2800b19190ab61d0837b28ee583c156400b893617140058329188e20f460a887123be03e43638c7f022e04541948195002a0e841bd9477065a0ab417883310406009c0e486c312a608bc14c86f88b8b126c19485c50c521b3c0b4859110f257e43618203234e26a44d382ad185d1b3e314800b189118a62e2849b065218a40b4859110f257e43618203234e00544ab82ad181918a6314800b002a250c60282ad86f6140c1d081c30b520654198895b08360df415646298652002c1018c0506f6138441e887302d6457c438857f23be03e43638c41237e3dc42538f4f0d3a3dd22e2c329107a21cc8af8eef010a002c2bf85c5142a05a42c8887923ea1c8c3618203234e198c51845c58652171443c8203010a164436191a7107a21cc8af885b14111716042800b14010ab615683da89370ca42e28349093618a4666859110f218ec3618203234e32f2314c5c506520d2462b85c5065221e410185910d8620f4439915f10b60d248d38c4e8b8b0e8c0058c4700160ca40ca832d05b620f4439915f1dde21c4404857f11020f140e68c3889370ca441e887322be02140058a010692287c50e859110f2216c3618203234e28621aec5030c510ca63ab875b1512126c1ae84ad04062574439915f0c762a2c44286c306510f9e20d833086bb02144df433382e61dca188c8091dde457c2e240858fa6477c089808502920514087814d01f216ac0fd81c300160c4416f927b0cfe0eb40ca83330f8a16a43a8899f0ea60bc4179835d0d9e1f94862911f07ce10ec37b851e8fcb20f443990b1010a19fc01287e50b3a0e6c43c877119be0f4c24483b313e51f960128ce710f2338a367c02515522abc26593e110e221cc42686cf093a2aac1fb90c48f8b002c0fd89508937002c53c431183f61f143a2883d10e2213401287d323be03e40a681130d2620b418884cb266a1b1c24d8e7919c210f48be47d3801607ec3e2802518760d2462547c5804a07ec53e400b801643dc0058c210f891ed602593e28f5743c4410400b8fa6002c012851d0f56312a0b3c5fb02cd1eae3d587510f6a002c371804b004a319c0128c610e0a20f443990b11dde06dc2bf859b004a1404ad7877110c2034c1e98455255e31723e9c00b004a1ed462587ab0016009463281b7107a21cc8af8871101215fc3819467244e034c36187230cb64b4c18f452981da14a23e2c00b0e891ed600588bc8f5700940058c0885d30ba419647a984660c8a3d1c7a3244d0dbe405915f06dd1e8e0e6834f8d860b6c18f41cd836e4c543818723039a0d3a005c75700151e5e285887a8edf001c9d143d1800e4e7a0c7c3d1031d1db61e893508ecb012c916473f824a259a39dc04b00c91c5e01589848e23018453246cb832e5252362c04b0d9519f602593f08cdf0a0c4fb4143828625da31ec04b2305184602592ea8bcb) (q (ReplayFast.packedGroup 6 0x2ad40b2c54501b3252c9e040af80162e845df817914b9002600480af2386087a057c0092386315c00480d901aa470c0da859302ca1fd405741658afe16b4439915f01aa56648d240af82ca323a004c0b1001602bc4f08b9f03fe03b400580d50b26293c2a3883d10ea482c0c18b8d0dd2468c5cb84db0011060e0058a4f107a21cc8af86fd0afe03f48df85530cb64ddca2b8b9a80131ba41f58009123a246c15383f707f243145cd8ddd221d02be0c1800b015d06165b3819b105224520c1c00b17120354005857f01b21fd40bc8a4d14a615142d681bd278221c44398307062105e62a381bd049e4f0207dc3df23461fec27886d707c102c607d8c2701f627fc60a81ff016103ee07d91c3180d059654b8cb501fb16bc41e40fb80162daa06cd5b101a9035e00c817881ab1d6c02b4001840612b40004057840600048bd8203000212b4080400186f2311c3ab839d062a095c0dc839f06f2000410181b501b20634248853f0afe16c443a887322be3bbc4389171024214042cd89451282312461f86fd00ae111406a80f901fa03ec0ed929510861bd437992c5098a05944b1865d229d035629f857f0b6221c40da859b0a021bf440b80d909c221cc77780d722e2494c2978185030649bc32083bd01aa1dd21ded4b30f210e760008379062a06d43ab8c4109ca312218ac37906290366270853f0afe16c4439884701b2198c963853f0afe16c4439915f01b2198c2328783186d0de612b80b903710d2e37b867c86670b5498141b98372311c19981b918710cce19991c303720de2199c1b9040614fc2bf85b110e6457c777825700160ccc38193150e462db4069865b031a06c41e289b1077906e60dc8c5703720e241a5439bac1a1d3a1c4d1c30eae32320dcc34b0372095a0e6c04b0646444416341b984061d5c0e68c07031a06d42bf853f0b6221cc85885e122be21c48b881210b36316437e805703720e441988d3905ce0024706818d009606c44b1805d0d860c5c98d871d08a6196c62782cf05c6368a0e6c18d0096080c29f857f0b6221cc8af8eef10e22024a8f86c3077a0c7c19181b105b60734579434b80162e240058b6b040614fc2bf85b110e6457c77788711012002c20d8b7a84af16ac0058d7b00031d6c1018257036a0d2c00085c3141d00061a5800114010de63ab8c4882c303ac072816127310d2e12b820322f6080c12b800103fe4234439942528e5095e3ad82030002040400584ad16f1078602588d283970104191419790ee225c920870081730e7c8fc4001840602e484680010bc221c4090875700960b941cf91af06da078418d916d01f20cfc0cb8d6f06f2095c2ea834b119502e6000804b0406002c172839f2b260db48b691f906360e241cf82e5039617948d7806901710e264688a4906970a844b9433380162e342568b9e862b002c5bc410180162e22000c757040600040808333062a06d41a58c950b861d6c666434b840614fc3ad820303fe284c4318a1c862b040400082030a7e002c5c68ba110c60c52199c1010002080c199908d10e63bbca518a7a8667002c84688732162293c5c69285062b1d6c5cf41018002080c080831523860ccc0ff8a14862b04040008203001607fc19989de85c317ac12b41018002080c08091c3066622ac54941018406002c1998b7880030004080821f83fe280a0e4c00b16f504063ad8001040604040ff8a332a3e4234361887110e60c7c4048eef22be2f92080c0010016470c057c1ff13b900063ad8203015e315c101800b000202bc8468875236221cc8588eef10e20484080853f0a0215fc2cd81c917422a8c0da817f24aa05ac3b895af034e03e48fa80d300da205c0ab845509ce32f20e4c203020200040578c07211a21d48d88873216221c409084910a7e14042bf859b0dfa29ec0b58771039206d492a92d1102e56dc05a803708aa087a0e4c00b211a21cc85885e114f61dc41e9816b10ea46c42d2853f123a072422882e107f64ef42758435012e01b40458027034e14240bd853c8393002c8468873216229ec3b883d30dfa457c2bf8b9909ce03b49998488815f002c057908d10e63bbc0e4800b0a2902be18a908d015e02c218ac00b238642341a580af90e221cc4048eef22be106a000c2030a7e002c057908d10e621dc8588897062a000425f839b173e2a842c18ccd036a0e243b88685114e117492086ac8737002c84688731dde14fc28084cd17422a8c0da816b23ea499218ac00b211a21cc858853f0b360e6c54d8cc1173632fc0b58771036a1bf426a88a708aa06e2057c2030a7e140400581b7015e0004846926510e61c143818eef03932efca518ac88203280c00581011386279c51983992419040600584d7137635644e2400184060404627908d078e21c443988091dde457c20d80011a0d0406101800b0afe07241ce810106290e76005908d10e642c47778871024200945d08aa3036a483492a87712b5e00dca7f878510260e72080c6fd211a21cc8af8eef10e245c42bf86850996498c9bb926f017a154c1e584410dea1bcc262851b00162364527810110d21e2c0b289db19f229ba262c6c90cbd0c565cf831515410726005857f211a21c443988091dde457c1e3841b00022efc18a8ac88003423443990b11dde21c48b881b7001615fc8e1870514b6249c49593770392) (ReplayFast.packedGroup 6 0x2408081f70eae22840e682a88173084405c916f041108460808757018a08441bc820884230e7c3ab837b03ee00740dc817d831a17048898d3905e205f4a3b821105261be404c86e50fdd084637b896283a7074c2de8a8683cb1c0c0db822d00963eb416380d3052a16fc98a86c30f660c7440493e483a708fcabf8924839b08b433e831b0d860b6c1108c54830722940e940c5960a272c3ab81e5054e06541d1810122260cb40fb857d0b82564c584801514721bf406288732162457c108822d05d20b9c33e86c30e3a0734331835703062bfa108ca390a8e2be411b93c10422080c36191a715fd0a9e4e58b0515962c242e58af883cb1d5c08081e522de07dc1568203160a4234125c873216208de57b9285147107961048b0506f60e7c889801d031a170469c82f102fa51dc2be89cb065221cc8af8b090dfa079436186f70e3a0a4c32d80992b0a0b1a0f2c39f12c505f6a3b8231045e1fba080c17d17aa1d7c080817d046d04060f2817d02020e7c153410197a604045af423783ca02145e941e595be05f61e2875f02f906f61a79226830727cc171417d83060e8c0ca81e5010a16a41f38237040605f4506837f02d601d41d18195066207dc1c08e9e82fb02143ab817c830708240f281830eae06f44508237140d06f61cf91f900c9060e10481e5001203540c1818d073e065c0de83e70ab2092a1c0c05d0f5e19bcaaa91931eb50d761ae8c1e86ff02140fb8a8682fb05f40324379810a01920f2c75f03c90ca627093e083cb07945828209074616a40ca89cb066228e419480f903e615b45b441e586f207940fb89cb15960dfc1c08b0686ff06341c483c306fe0cc21c4c39915f10e060c6839f160a0cc427093e110e2048442689a5160216945ed437f9c2a384c5b443798eae2c220bcc39f032e0b940bc435da8424e548ef4351958e02c452e434980123222199c4df06650c563ab806486233894acf42d98e26123c1b94001977e2ef40008adc8553002403242a780122f4a12bc00b00c9093e2b88561090e0b042424241896612d420087e0846f0b54506421f89a228320f2c2d51395076e23a862483a32d243318b5c8373015c03240238046005c007801f0371066e26584e113a505862be8b068203002406a8161020206d40cd401d803a35ba0cdc1ff031a0dec281819703a20f9c0de85590b4a0cc40d0819b13d62f5c2728bce83a306342d38b69074906f60cb83e70ab215942b386f906620dcc1c08a60832f0bcca8b41618eae02c600585ab041206f406a800902020dec1cf8191222651dc0b081970d861b5c37281d30cb607442bf86fd0e3a22e48cb883d28724f842a284cb14fe02c454141d3a8ee0b2c16782a1054608bc2f1910f0b81065e28f91a7224a4dcc8788196837b16ac00581bd0411072635286a91ffd06f600480d5020206440de81c903a306d454580fd189107262bf86fd212222e48cb883d28724f842a284d514fe1fd454041bd873e0dec49091a50a3e469c37c91d326a644ac2fd82f110de0a8c0cb80eb1359060e02586e92b420c8c18f83c303064d4a0dcd4772b1d065e16282cf054619d20c8cd6f029a07420c1c36905da1ba4286804b046e08e415991a70a3e1eac1e6899107b505e618d863d054217940259477046e08e4887837e822f12140d684868203002406a80bd873e0b9419585e50a061ba41c28069063902c627583fb24c2058a004c757001101c626a87011d6e4f82004c0b118ae01c400480b101aa02f465e811703fe287a05ec009189e02f40ff84d1020102f60c680d50a0607fc8b384cd022e286a038c071016207240da80bd154603f464a40bd801202c40e481b500e202f40b2c4d502034f842aa8872817b324407e8a9880e302c462c81010162072406a9371001616ac104800901aa313c9b88a7b024a0e14374883d10ee225c43a920b10e6211c2a3817f24a615fc311802509aa198c26686b3189a05940f282d900e21fac3c78105017a02d4231410181aa002405881c926e2313c00585ab041203543748c1b0a1a4dc408088db02c6133454d41018a8e20f40bf925301f21ba426681970cfe428462840b18202470c0588c8c82cb01ec0f24101820202c600480b102ca06dc7e691c318f1059600480b1238605940c181790f4a07fc51841838a8e0d241088c9a82cb470c38181b701aa15fc3749371070a05940bcc7a5157502c600480b1036e3f340058b80816300240bc8183069202c400581910a8a08445c04191801606440ff89e88323063406a850300162dfc0ff916713c613344f2418380162e3c4ef82110a8e07fc526417981aa1ba438181b70afe4dc41c280b102cb151c41e9467037a21c443980d30b7a20248af851f063e17f439190f10092196c89292d3048102c600587a514a900263ab8008815f06d42bf86fd29861c8416188af1172149c090919729de0772004c0af18ae03543fa80d5015e02c40048c59036a1bf42728c4d032231442a2835d05520b0a057c0af071202c60058b7b00162e24057c00901aa074c8af894b244d00263ab800918b2002405780b103fe28ca058c0d50fea07fc0b28a2e815f002405880d5015e06d40bc8ccd143e2a8c076854702fe20f407e925310ea325407c91b10dd2468c4a38351196e069c036807b02ae2f9c23a87b482f3323406a87f502f2)))) (q (q (ReplayFast.packedGroup 6 0x2d1a161c01505b10ae6398823e855b0bec0324027802a14e429a8061091e432c01342a9a95a33542638ce4853f0df4197423f802a08fc2ff829f00020e3c15f82050dae0aa432385e30c2a1874384828d01710aa600080070ec20004a10838a847f0a7c000838f057e0e2c0038971234e147c300823e853f005425c804b05be00041c58205053e0d4c15486f9055a1d3a14fc2b91a72000414f84b885730004003820b002a12e4000838f05720e2c025820506ee0aa437c91ab055b17dc30a86471242178a154c5ff2a110a7e1d4838a84970cac1298800847f4edc3b0423b847636d472583051c4d08ee11d88251b9d08ee17e830b1c6908de00087608443385c6128d8e843f087c1109023060e4142110c21f061a0bfc81a421f9f123d7c1808f68840b081401288f2840b00044a741ffa7d200220fdc2c7001107763fb800883a717349ac41b98abe4d120d5c015043a220a0d0c95115ed00060008008812b02543e041978dfa36ba0acc16d02b106461658008830b2d0c2d94183859a00220bcc397240d00266058af1004a0024604405780ae02120b7c18d0aad05a666e8025168905960128b4082c3132c26a8c70820324cc01288ee81cf087498b40bd81ce112433c40b997a22f22058c0af2026406434d901a815f02bc352869f203902be2e29014810b3d0c35186a9210d015e35086ab210900263ad8001182a002438d8057016100762a385451479002600480850161002600e80010162002405781b5180a03f453440af801200740588757000202e2004c01d0eae02c405e871b00120e7c0808001182e1bf460280af110a0b0c34088af0a4a34d2080c6c312c502f60008b6a815f06d42be859b0dfa1c840b280af29860b0c45788b90a4e1484292812122e2465c3dd81dd102e49bc9f092c5016a124c221816f077d02e65b68b77149216440b286c3234e2dc2058c00115e1007628186e9070a00742d483a3032a0cc40348322803b1c6c05e80b880031d6c00e875700021cec058801d820207ec00e40fb81da164c07d410180020dec05cc75700120582058c1ab000300740fd8000812b42c477795af293e1dc2029c1b525364cc2000c095003a081464480b1012a000400e820500a607fc3ab82a9170e340c4508a8726621f048af823f1a0a4dd466540b1812a00741028c89003a081404a8b8700a606d4058801d040a02543ab80011a06040437e8c75017a02e4101831918fa140439a4101803a081404a8757191502e600e839f05ca18f48d791db1206541496140b180a60c5404ac0951712014c00e81ff0012015c04a8a89017a20f44398eef0476311a04ac05300ae1d5c000801d03fe02c404a80b917021ba451140b980a602543ab801d03fe02c400080b9107a21cc8af885b170102e641e88731dde151c0588bb3172613543318169185502560298757003a07fc0d0405380a600741028b0480a72c1c00e8757000207fc51c8b090dfa151ca1c80b915fd000600e820502f23224029810102f202543ab801d040a07fcad888a1003a080c110800082f3040402995b100ad040600e8205160a1d5c0b08095803a1d5c02980ed27d206440bc822d1f5a0b1433582a1063608b417682eb012a538a029c01d01da08140ff875700a60aa40c1821f02022c540e98b2116b62b641018e6307321a1c72f85930f722d344578301231d060e3ab805305520582029c1970eae01940cb8757030a007407693e903fe015c4d985930372151c41e88752362014c6238169073e469436b818313e61704129817b248607da029c01d0eae065c02b8593030a014c4d980ed073e469436186d7046e196c0c141b9951206860588a4a80a70f7c2788052832f00741028b05003a06140ff819714722c1c2a385931366007407693e90afa50e4439915f073e469436186f70dae21140c1865b13e61c742e086fb0046443a0cbc01d03fe080c125908c830b00743ab8205030a0aa4582816182c234a20c2c2db0eae06e41f48593003a26cc28180ed27d20e7c0cb91a50d86068416785290cb60ab4032801d03fe08dc5448c4717aa06140bd9388846f15fc00e820503fe02c411b86fd0e3a22e48cb883d053e50e216dc7570372164c00e81ff01da08141cf8197234a1b0c0d082cf0cb62c1c582857d16121bf438e88b9232e0e34a1c42ad87be1fea0dcc01d040a07fc3ab81b90406092c8468b1515da29145ac8ad90d9a0ce40b6914a8497080c1258b06854f1ba44a3429591660b3a11fc36f18a908de05883510b222e4a110c5850dfa31541b787c111821d0433f831909ce52fc6888b868003080c56395150001087e0e9806502022c848e68b1484231cfc10f42098c5a4f2a0fbc62d052107962b585652642485a0becb190016329200ec75b003904060328a4481ab4d749a582ce8173198ca5b401d8ebe007405c81e4803b007410480b91912002c583401d82020e7c1bd80b903ee1d5c00e817d191202e406a41e586922c1a06ac0d5160d074e0328b5881731d7c05c41179206045c1b641cd81224f42062d0b9091e009c1b882f707b502e606280b9001204040e681d30eae06541d193850b820aa4025822d05d20d2c10886c30dce31542df960f0bc60794069864d058908466fc912503964a720e9c1cd018a02e400481010eae2284154822d03a631520e6c0c50172) (ReplayFast.packedGroup 6 0x8ea119c6c1059908ae2d29436842f11e48c541d583aa3d047dd830d1f5107560ea8f8106163d9a0eac309061e41220b2c4d50996059426a84cb19b505f60038bb119ba05e60bc817d06860ec43a8838a82f30094584817d06860ec41c581d9075e07541c980bd02f2398c18082ff0e5e3de20fbd4ed065d05f60be8025160e0e0c0c9417d87621c6c0be8193000e07dc3b0818d07525084198861d12d507de0be81d9031a0ec4003866682fb07641d88159800e082a093c31327c103ee0128a46817b012c05e8001187502f61d8804b034102a600080b880e7208c77e81271e1901ae1b6806b07b90076004874b043202a400e822f00e6002c0ca911305b6044c580407380e6007411780ed00120864248824d032a17049419113217e0dec16d819102160e2c17883dc816302c4803401d803a01ce3a88008803b03b4004801d083601cc05e8489029a477a05ec2bf056a4342039c3ab0e26070c10c804922560e240f083e9021e06aa00ec0a900162bec054800b160e02a4005801d15be02a42be800b071603b40c880cf0cfe16a416986cf15fa29d4af1855b074900760fa865b0152086400e800b15f10076005801d29762c1a00ec073003902c63529008815307f455b407381f60e1a004c00101621d6405e80b1001201249c08045042e165c0fa807300961cc412b8489091a12ec21e80a909ae0564522822f05d1056612b84c510fa47242688159147a1a0c586415984ae21c443e884d23924414342817c8153118c5978b2b164e25b49bc92fa80e700240fa80bd016201249c08045042e056401280730552118c5568cf319aa3394559816b07f21a140fb8bed095602a436183ea83ef009411982ad192d05660588009017a01249c08045042e07dc0ac8463165e2ccc5958b2725f6498c1fc887101f221348b892a923be25520acc4cd0c4602c40048049008a085c9c080bd07c207d426b822b097e056425cc6e30df10566280821703ee12e45238a4114861a140ac4501961a189c57044b983ee0fac36184b922d62d2c59c8aeb0d0a146225fc049008a085c0fb81f5046614045898a43097e1a0a280c1f725f621f48e4815902fa1a14268ca410d062c420bec17d0d06291a0acd2fb10ea46c443990b110e221342cb86af0cb61234561843d0e6e1b0c98f931b02b251d451e4159a20a10445208159162108ae058800900924e0426680bd16a62cec3138aed03ea08cc522822b162a0cdc7b144cd816200240248045042e4e0405e83e103ee13342688b2f05a608bc57644d18092011410b84d107c207dc2cb84d708c62c9c4b692fb07f24a9486d44d785a608bc05c44d196560b4c1178ae8899b02c42cb9381042e1acc358865b010a2b0c39b86c30dc607d425c8685162229048b58b4a897305f4523916b16ad0f860fb889122e20f845978b5b169a42aca9f8b2101f2477a1f0c89b232e224442692fb16ae2d2c59c86850b5a152c88242e983ee2d3459d8aed010a14620fbc1f7169a131c59d41f789b6132c59b40bd8162002402483da810b2d6c3428b4c801302c404284f10b2e08642d483b507b60f8400480bd0ad2111c1b691fb21821a3402b40b183fa1d82042c085043216a42cb938101620ed407683e1097212342448ac30ad210f4223844906da133439b93c905d20df40aa81f6899b0e0c12b84cd03ea255455b8b03147245e40d044cd88c62c6c5978b33165615e487d44c5803a16d225fc01d22ed12e62cb804b0dc61cdc0dc81531585118e3b3807319d502c61da8462810b43bc0fe87610dc2469a02bc0b100ae1a9c042449383825332247c00b18c511961348fc0863b0cfc373831c878318f4150831480130f0400440d581aa0022073c0e7001103ee07d8008852b0a5400440c5818a0022231cc190011093e127800888ab4ca4004439d873a00220edc1db0011008e011800888a71b1400444438eee0022220c67d0011095612a800888371e64004437b86f600221f5c79b00110de61bc800887d327d400443e1a91600221edc78700110f3ea508008879b4abc00443cba7be00221e3d39d00110c6618c8008878b21bc00443c38cd6002215fc2bf00110b061608008845f08bc00442bd857a00221c1c38300110ace159800881df03bc00442b5856a0022158c2b100110a8e1518008854b0a9400440e981d20022116c22d00110b3e167800885930b2400443bf8ce20022118c231001108e611c8008858b0b1400440e581ca0022075c0eb00110a861508008837b397c73188af03790ef63f98008876b19cc00443a5832a47ea1d1d0b1107d03b60768008845708ac58a439f8ca60b320f2c3150661005600a81e481cf005407340fb802a03ea062c0150189045600a8114873b0054ab54397802a4d8a1abc01506ad0e3e00a858082c700540b140e3802a038a1c6c01514e50e2600a8a70868f00541a34381802a0ed21bfc0150fb5095600a825486f700544f94379802a297a1bbc015079d0dc600a92b286df0054a0c436d802a48a2060c01501810d4600a85d2869f0054ac6434b802a14b21a4c01523790cae00a93fa865300549f34319802a4e6218ac015221d0c1600a848e85fb005434442f7802a485a176c015230d0ba600a86d485cf005486b42e3802a42e216dc01511510b6600a90ba859b00542f142cb95a6134c56842c7a856)) (q (ReplayFast.packedGroup 6 0x1f8c3f387e921d620ac3bf878b111a00cc0d18ea31eda3d3401581330cca03747b2845108b626647b341a3817a0aa410f82b110d618fc15e817d016e012ca9c84bf04420c04750827b005604cc0d1422191c600ac09980dd08a2116c22e88e513323dea019c0bd056221ac15e817d016e0aa410f804b2a72433c0198221097e0c3417f8ed1205609ec099819f225601f414280511f91088605e82bd02fa00cc154821f056221ac31f80b7009654e411088e31fee411409980dd08a2116c4cc88e4844300cc05b804b2a7202f41838fe120423b34895813304b2068e06d8025106105f623288cc81eb075c05e40d7800217ec2fc85f70bfa174431186310c5e001c07a817d06ba1d8439581950b52147c05e81d70096001c16581a306662bac1fa8ae7036207d426d80d707ae075417c8611044213f41ad846b05910d763a8835d07150cce05e81a306662b9a0d1c33505a6068a199c007041e02f40eb804b07ea28dc26d957303aa0e440a683a0859702f40038b2f15ca2c9c3b385790b5a21d443e920b23621e7c1658a3b099245aa165cb2715ca065405e81d7009606c40fa89d101ae0ccc17c80f912e2497a0bec0bd000e05640c681b1041a05540a781d509120b2c0bc949b165d03d628f80bd000e00942908159031a06c4106806d02aa053c0ea848901ea526c0be8173263a3352290c04b04ae0d7428cc751057d0e868ef83a0857303ac15c45158eaa1a4a25fc4bf061a0bfc7f544bf9eb20c047a5446588ca3c4c17f8f1688cb0c341838f1088af0d4c96640cd819a43321facbed004a2bb21f5c2c5125e0b3a1cfc0051b610c6610c821d03f50c0e59484c116550a6614c80e0852f1c9c38c426d80ca2cba0f9c20d097e2fb2018d06d006241820e6c26d203d03de76284651fd903d663984d319a501ae329864703f501367148db90606365201cc039009a44ac28180f500d600e4281804d039a4a9c076912b009600041f5820c80d700e4281806b26fa01340e682b3254e086423b912b0096000402486091c1e34c407b8ddb04ca02e207bc509073e18646a987550ca101ae01c81cd0566140c95382190a120e7407680010c1215b429a85311c3a017404790a500d603dc10341cd8072140c95385690ab6578c245842d09de000414b406b8a661492026c04d0e3600e428186090a0e08b43789124809b00e428192a70ad214d42ad804d000e000415e82a92bc6122c21681f2809b01ac37b806b0072140c95382190ad2142418c804d076a19e41ce81cd0dc64fe2026c0390a060c6402683f51795013603580390c12141c281804d0de10c6601c80010a064a9c27784f1085a0a5e29a81f38362083a07bd56703e503d61fa804c80d7140c01c92a70ad60ef401dc00101ed00e601c851500d500e6035804b0812086418c80f50072146470e82c1052e10c46ca8e4f1ada3964729803b0bda346c22b92e70fc50a5e160829681eb01ac07a804c86330c6429986f7086d0c6603583190a2b012c70743198a3201ac0258a110a2a054c10c85090a660c6421a45158a06282c0358503000208b429040f58a2a03d2292c6211aa50c6604583188a430b5416b8bea8a3301ac026c04b0099080e000820e80d701ac0208203014a1462101c0010a6601aca9c843302aa49f2035c533086e1bdc29a81b100d6140c5088a2d04050a662b6856b074e0dca068c2d315f501ae29984370bfa10d4290800700020ac40358243001a001c2998435086e15b429a81b10416083c0a681f301a20a6419740d186a60382035c001043215b42b485090a6614d411782850362082c107806b029a0342290c001008a14cc29084370c6a4092290c5332a7210cc0a885210462029437c91c70eb2083a290c0450a330cfc12145158a2a13c400084ef041a15a42ad8519091a141c15483b50a061484a758e0f127600940058cf1192e4b7467545218002083411683ea8a37002c49d45198432142429a839d298214621f5ce0f07ae25e41f5800b05aa2b9228cc0010a2a13bc278820e8a2b15a42ad84850582121a101c20315560094521451192a606820cdc5110336133c5a6451183362752287d4cd07b906ee0dd8b0a812b06d404a93308a1b0cec61441a180020682280c57b2b05135eac981e48957134457d423d847a0b1220dc62d1a5508fe11f80bc873f086c255437f843a0e7a12ec5a506fd04ae299825c80e701cc14e841b02563a5a268c02517c22c2215cc22f059d01ce03982b8899b1b7489344c5876a122225fc00b15c912ae05f806307b9118e02887d528f110f618283748837106c411829c8837208c5f7439f8c2a0e7a18dc2e506350fae512800b13a10f86012912081ff016407f43a580020f840c6804b074a106c000800707d6083220dcb7503610fae0c68355055206c41f4c14f05910f86397838a87630e0c3b043a58dee0004003820d0416027c02582930c0e1cbc1c58761238e105c70083a92a12476a187c30f074a3fcc7f382ff1ea90e961d283b105fe3d5c34c8f5287633fc434c8ff4874b3fa434c8fe4861f0c3c34e86a71f0a40c417f904c861f412c18782ff1f061a847c3430fa05e1a84819430b84ae2bea056c40901590ba6155874e857f00041c5412f8266036a095c13102563a3a039c12f00e50ae677e813917d10ab65fc908885530ae405e423b81c2) (q (ReplayFast.packedGroup 6 0x17ec7768163252100b60ae831e8057001c10d861504223cc402a8125005a054c78f8191016a194c015877b0f1e2682015c007005a054c78f81551dca00ac800826504223cc402a812500fa067681f819f1ee505de3be87810ed61fc40ce8716805b001c10d8615063208440168157059e0644a9c893f0bfa194c1a78a74805b001c833821b04223cc48008125029e3b9413280ed047e095c7da82b31fbe21fc3bd8177005a3dca12bc26500aa00bc03f877b0efa44343e585ba847f001c4fe423b900e0d0210dc00720da08ec772900102aa086a11dc0072002084479880830fba1e543c0826700aa049403682211e3e055c16780b52a6a19dc6bf8103081241840cc81d921e213cc0e04221800e054c10dc6ab20cd08460a6800720ce051478f821b20c211640a48ee5081e12241088001032203241679001063231d46348c5d09961a8c21d82d318e241c42fe8bcd022224d430a8e930572031210fc00720ce1a8c8004211800e05140c881491dca0b3c83390011cb2396c0fe821f0422184c11086a320e10886064812300c250b2108c0071e3e419c8308489081e11641088b34843f001c0fe81491dca051478f802b032240040928409043610d4a0783fd1f7242fc7e9907104ca118a10dc007028a064406482cf20ce400418c80490c121a8c025907120da18543298935217e44d408880c4842300940008cce841709ec81f41f784c640fa0eac153059d07260a782ce8383000410541a398fa130463a4101843657bc38481008337001c1674179800e0642097c0b7005604ba0b7d10b293103460688ade82cb00d415640098416002410741598bae174417b83bc824f00bc5dd410985d60f72083c107000a042208ac2611f8d02f673f95bf1c361a647104099839241943538ffc80c7400483686a120e1012e35286ab200100ce191801d8a22001e0008007009600741054029855e1a54996401d803a05bc8ef82be803b0654019800702de1d842d4804b017a0afc0e191ab0552083c0a68149022600740148ab717c60e1ca1c8873216228e405e9285160500a633f80f9000e05bc02580290a0643146dd942d07ee15dc2c9843b07a602645ac80631699026604c8115058e16ca08ad4d9024d0266438884d1602132c24e401da356083c089867f01f216a40ac8b31165e2cac2a3857d0b3a16c45948873003a42c410f92850c3643143b340639c7205a2025c0630066012a031c0290335012e57d8179159600a437c816f057e30d4025820503ea06240fb811511d2542c8ef806305e20e9cafd835505520b840b2839701320d2a0b2c06302c904561d381890b52140c1f381150ffd066e1d286f882df1cbc01486f882db1e5c58141599476002c55640f598c6002c57d40dd813e4ce206bc15d064e426c3a74085860244aa014c001034603d404286350c5a00a400080d7040a001c06e838b271e08fc3b0835906a6115c0ac925f223e14f428382fd2226087c0b2d3490591037607a80850dee00a400087310e661cac0ac838301ba16a429e86350c5a08140b2808d036207d4203809902da057c0e083dc82db02f400385752c0a128410881d482cb16a41c180dd0c6a059424d804b0fbe07041574165844216a406e8205059203ac1f4814502a60a2c97083250ed90566003866702b103d637b802901e9037605e804b0475021606b800100521bdc06e82bf0e661cac3a8816f017a012c003851d03ae03840d1826d0b52095c1889321036218dc8b390c1264607540cd83db02ca0c4c5a9808502da3dac19b830284db000401486f701ba068c02580bd03ae038415f851d01ae001c0ac81b1041a4df40a7831102aa232426285a5126207520d1c195031a05620b7c0bd0096185445181d701c209b415881a3032a05ba158c0bd03ae012c2cf85a902dd09b602580bd03ae03843ef816f0d1a06548b3416f800e05bc0ac40dd8002037400383b081bb1bdc01480bd01ba25c496640dd80020d7406e421f822642fc0a282c881bb1d2c00086f712c60562014c04b2a7224f41368001000e082c2d4802900960374a9b80110d7e003c89582bd055254e400080d7000e06541ae87610e660e0c07082f90a7a4c842ed8637084a055c0f4821e84db0004110c007041d087e24484350a6e0fec22740dd80520af415482b10002001c142822f01ba18d437b87610e661cac1c1822104160e0c10f42218096038414295390b52065429e83312556012ca9c8205000e46948778221094609b417a8917001213dc995832a8443001c107876302ad087e0c694c683471a342d284a90ae9037600080dd0e960a140038c1f0662063410540dd8052115c28c4033804a001c2474029857a0aa415880bd04420afc38d872f02fa087c43580b701ba009428e802908e21f8c3f390eb0efe1e2c01981a2805302f415e817d0552087c158886b016e18fc17f802905960c0631a90ee85ff00dc17f4029817a0aa410f82b110d618fc15e817d016e012c895953700520b2c17fc5ed08ba222a165d0451eca0c1c810426d840a001c31a83b92a1a137427b40dd84420afc3a8800100960c2c11082bf0e5e03740258001000e1d4428e826d05962b3c5998b630ecd0b2e05e81b705962ea484690a924250b2e05e917b137908861a186f701bb0af415482b1009654e405e817d043e21ac05b863f2ab6) (ReplayFast.packedGroup 6 0xc62026c00700990e5e00383ea81ef001c07b406b800e01aa1c5c00708790e1e00383cc8707001c1de42c3800e0b0a0ffc00703fd035600380d4852b001c14a40c5800e031208bc007022d0de6003845483b7001c0ed4023800e008a1bac0071539097e003825e86e7001c425435d800e48521adc00706f10d66003890286ab001c443423d800e08f2059c0070165046e003811a86a7001c34b4351800e43421a5c00706a10d0600383ca8667001c84e432d800e51da195c0071ad50c9e0038df4864b001c8414313800e474a16cc00705b10c2e0038f068613001c78e4307800e3f42181c0071f650c06003906a85ff001c78c42e1800e3caa167c00720710b2e0039052858f001c7fd42c5800e417a15fc0070e6d0af60038f2c8573001c83142b7800e41a2158c00720050ab60038ee68553001c839428b800e41ba143c0071e410a16003905884ff001c7ba4275800e3d3a138c0071c1d09be0038ff884db001c82a4263800e3dc212dc00706e5095e0038edc848f001c771423f800e3ffa11dc0072079088e00390048443001c7e0421f800e3e6210dc0071ff908460038f1a841f001c748420b800e3ec20fdc0071dc107de0038fca83e7001c81d41d5800e3c220e6c0071d8907260038f2e833f001c1ba419d800e3f6a0c8c0071e45060e0038fbc82ef001c7ee4175800e3a620a8c0071fd9051e0038ed28287001c792413b800e0732098c6c7020504b60039064824f1114a724103800e07ec00381a10e5a254a078c007017e11f40fd40bf800e0b1205dc00712a502e61db8d5e80cf411c82686a5209d018e202853d00ce188202ac0071f62001c5db404ba6fa56c49b640458e26195201ec315065900c61d58388805700040818007008a41c40158e592002000402580b900623cc40968ee5007a26d4836820f207e06bc13e82d703e6029411584fa807b001c80080311e6204a478f81fb01863ed40968ee500564ce4003900100623cc40948f1f009602e4000802b08ee4184107803d207e06647b9830904de088c16b823b0f9d00c6003804520e2012c05c802b094e4cec27d8451081200c47da81fb059e01545c8870f08ee05d40314031800e012c800804520e200c43878ee5056628aa018c007009600ac022907101724cec0c88477028e3f4c2538451017600c44af8ee48177001c025802b008a41c405c933b08f6129c27d80011cb2396c30a8425041a07a40f68853217902e60bb804b800e02e48009067026e3c7c0988f3102723b9401f802b26be114416a804b09be41b46fe81f924e6050c217828920c224647da40b9800e419c00084e1156d018e48c906080ab001c30e814712f6060a022c007200203c400380550cfe02e40228fd3050a018a022c007024e3b948008151025a3cc4022800109761dbc11a4045800e40040938ee5048e01540a881331e3e04b479880bf008a135a05cc001017602e2093c001000e015433f819f000e04ec02c8127032219fc4cb80628277001c0938055200200ac09d8fd314b21a84836413b800e3cc47ef86430176183c87e4127800e04ec0938fd28277001c02a867f005629640314127800e01541598f1f200219fc09d87d70ed606747988129016a049c0cfc28900c506760038055008219fc015805900c60a246c1413b800e4004307952b207d049e00380bb00aa00ac4f7802501b6000c01b84512202418205dc0072002096405d8ee5207e09f4131906d056e3f4a05dc0070416400202ac0071f6a015410f812701763b9402c82cf000e09644cb906d04ee40fa05dc0070175049e003819d1fa60154167821f1f6a19fc09380071cce418401580011716034c25d80f91dca04ec4af935f0f3a129422882dd10ee24644c48ab6833b001c80080550056087c167899b000212ec015876f0a362ada093c007059e400410f8fb528f2120c093417789761dba0b1c00703f50546015807d80022e2a02ac007200203c40038f3120020154772812d1f6a09c4017804f033605440cc807d0efa1f2c0934151800e3cc480080551dca04b4015819d137d049e003868b044e41b43ae906080ab001c800805501e31a8c8334055800e066c0fd80c320023cc47da802b024e3f4c02a825b13f21f5c3e5822701e24182093c007033619fc1438062820700ac5c540bb84ea40fa015c15102ee00ac14581270057001c0cf815104b20844798802b20e205dc7e98b650fba1e5402a812502063f7c05d8105092a058a0cfc00702ee3f4c0a88259039105de0038151200200ac83886a300c6419c14281d482a3001c0158063000e40040bb8fd303ee001c0cf8ee5200200ac83886a320ce05440e4c2cf020606420cfc007200209940544177800e400472c8e5b0c32299c0348ee51f6a09c4054416382a6419a093c0070391040e00382111e620154800802b20e22d943ee87810f2a1a8c83382b302aa001c77282111e62049478f80b51afe00043b78103033226da015c0071cb2396c0158fd3024e01a4003812700563f4c80082111e62049483689871dca013c13f82211e3e055c0c8921b09d6139c8789061082205dc5314127800e40047da82cf02c641b4139800704223cc4092814f02a63b94833804f024d058e003802b1fa607ec16780eb01da486c7da900106320844798812512fa3b94027827102a6419c11f8db120c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc09243ef80860fba08fd2a7023e3bb22bdc3fb09d612da2bcc67f07e909f6273827d02ad0b3e18682ce8abf03b4204455982160f722abc60507e515561ff853c8a53226429486c307a60e1a2a9c3fd0865153e1fd84b68a970fec1cc45378732240421a44b387f612ca092c1252ba902ae09280aa89f304945ce4439824a10e2053c125014d13c609284f8823b049408e4229824a08a2106c1250419080e0928202840f0494103407d89e201f2275c4eb00f9025e04b807c8147028c03e408b811601f2050c0a100f903b6076807c89e713cc03e44e789ce01f2276c4ed00f905360a6807c82a7054c03e414b829601f20aac15500f907f60fe807c8113022403e410f821e01f2088c11100f9044e089807c8217042c03e40e581ca01f2075c0eb00f9053e0a7807c810f021c03e41f583ea01f2049c09300f90436086807c8293052403e45358b0e4a1a194c35f065100e62b480388a6314dc35a4215850608521e0c32d0781056610281588063070c01840958b420252297c5590a5d14a629f853089f70ed429442978d760a5a161c32d058503f600580fc8827156c209400184320002204c3b50cf102ae20480aa8873102427d43ed88120fb21f9c40907e50fbe20483ee873310e41cc443388660e6221ac4350731138e2718398885710ac1cc442d885a0e621efc3df07310f8e1f1839889e313c41cc44eb89d60e6204bc0970731109e21383988847108c1cc442188420e6220fc41f0731028e0518398813b02741cc452d8c660e6225fc62b073110a62148398893718bc1cc4425884a0e62217c42f073110c621883988117022c1cc408f811e0e6204dc09b07310ffe1ff839887fb0ff41cc4457840a0b321adc35b08ad120e24d8025148103ee07d8482895312a401288ce882f12fc01288fe84bb04c412e4313a72e48c208bc313022d090e3a8845481fb14b428e81b50b5608dc012803b0b56090c0d080fd08ba105c106452d804a116a142c4370d260a121ddc66105ea0eea16cc30504a60b6227ac53327ed13be31a839889d31d2c11b44cb873213d403e409f813e01f2032c5ab0eaa539c03244b189de0e6204cc0990055098e95386e1254e01243048eaf234901ce039815782ae01f202ac05504c5007602184b10946147477686050039128e258804309463bb4375832289634a9c251d36d0dc21be221dc7291589104e2b48407090905be024830502dd07a621d839903d2104c2968ec8882710342098ec683d310ec251839883cf079c0f444a3a0263b2c207900e83d307a40f582da894314d42584471898e0642098c219043a04c21d1c4a1099611c2190c4cf09b2152c01284a284870ea4ac9824285eb0b941d7414580fa05140bc424b83de07b4198405382d6161499880530f82034c1d14243a8420b9431e86530496090c190423b89d20e62100c20100f90886020801f05ea038a0fbc1f7044208ec11f40c5865a03122a5c4d9099e2d022a3c29304be02a22a1c6170c2a12da1adc02514690a36146835a807314cc01c90808a830b8c2e445318af24942297c56309ba519209bc137005514b68068411202506465808025087902de05a80b7032110de49b80250a31068e21b839882c305840d1448f891e00945a6452b89be086a294c2f70b2e0afa290d2ab03810e9e899812286eb1d1c11b42b185ae148209cc6a7005504de1d382b10d4e0a2a09ac1cd0a5208fa099c1370266086c09a81d4826704e40998210826f07340fd8137041d0dc60cd85ff0a4d09f61b8807c84d71d3c11b42618c1a09849a1426784ce1aa434d82b084cf086c34e82b684770dd4183422184fa09ac11041f78476054413381f68a53104416342ad855a0ae4208828a8a4f066c9ee80be812302441cc45258a120e321fdc3fb07310a9601482a52a6512568b3839887c312ec26983ea86530a8c1508328871f04a411385f50f9605943f683e085db12540128ad484870bb41c74215808208543fe85cd09ba090a097c867025d12765a88025093904063de84648003000408040b9800202e2004c001001114860009106837700040dd451f8002153a28dc001120905a60008168895700042554519800220b2288c0010ec513f6000895489ef00046ad4235800208d21a9c00106a513760008d7689af00045b044c980024e3a106c001041912fe000898e840f000410344a98002237a251c00119b512860008b2a893b0004674449b80022aa224ac001174d123e0008ce489070004558447180022cba1d7c001075d11960008c5c88c70004631445d800229f222dc00116f9115e0008a5088ab0004633428f9cee0a3c054444f863212040ff443d8002317a203c503007243ba050c0a1073109ee369832e84d309a413d8fc287430e84202c43b07310296052839887eb11141f5d2cb07310d6e38480a8832700040c98c4a81a30004068435786ae003c014434d8cc600aa12ac3c105ca0d9c1a6835b04a90f061e0916c87332f141f54197a5260e640cb43eb8002316a1f4c22d05250f9e2dc81fa81eb000407a403f807e01040cd43db8002133c59543d7800222221e6c18b17850f2e0939117297d0ef60c381b0876f000455b43b180022bea1d3c69d0d3208fa1d2c69300ad05661dc86f8800f001c0ac4345800e0d121d0c00711d9026600380988533001c14c4319800e) (ReplayFast.packedGroup 6 0x1c9c00c807d0eb2165c0088574817b165c1da8569080e1232032c00b0e4e0064271807d0eb20ed400f87510dee004423586930179007e07780e9040a15b42b3815f0a1a0e7200cc00b0b2e0ed410280190ae2057c87081c706d20d8408180df27920c1412881e48033002c00c870d0e161c1c14b401980160064370800b0c0a0fcc02481da8033002c3ac8597076a1b7c00c856901c2123407680ef06520a6410640198ea21d64b0284390032055449e800880330ed4076819a802316a4106400b840a001c0ee82f902ba0e0c2b280e1001614f421286f88017165c1da91a5040a001c0ee82f902ba0044070835d0eb2002c12e83f3070e10e4076400b800206ec008801f0032002c2fe80ba8017002c118860901520e1c07680ab00f2189c123400b87061c2c0ee82af0205000600084ff0015014e2c181908003002c00081ce804b386470f869b1c41000600080250316116c0da820500a605ac0058065040e12c42d1817f03261d5437b84bf0936115438a84e506f6039c0c8816307f60634209853c834b026c0db417f804a062c22d800b0eaa06f422a40d58a7606bc1cc400180160194029816b0316081c04a80a905aa000425885a3031a1be404c81f704e21b641be837a812b02941f44065801616e406a800b02d6014c01281a5013602541fd8065023e10cc0bf81a6812b0254054805305aa0c8410d41a780a6025405482d51c3203540d2800b02d6168c2148a84834b24f406a409581aa014c009800b02d6029411683c70a8e186429681a704820b342668243012a0692121c7a90d7a114a120c0d502d601ac0d283fb28d9069e0b580d5014a002c11d81a580a6062c012845b08ca0644a6984c282ff1364232416b831600940b5845a81ab0354121416b8016073c0b580d5027a002c3aa802508ba11540c695a30f4206f40c9939305ca09540d2846105b105ae06a800b0eaa014c0c585a3004a11740c683bb0152002c26f82d50b72386209ed51109510356029818b0332081a029c025027a014c23240b984ce00aa029c5890016035426580b90b1a04f4029820103160f9c0b586850f7e00ec376902907a6128c0bf865b066609020bfc4c1087e117c86e884707ee224ca54839882d7009422a40b9801608040c580250eaa1d6401d845b08ba1964a92839101720b9422983c081ab0354313805301aa002c100802508ba04f423284bd22aa539c32c40d58152014c1fc813d00160804012845d08ca15242c4843f097a05ac32c858d02fe0c6c06a81a70dde449a0d3c1a700150c6e32d841507a61ba481441a787e237320bfc00b004a02a40b586590b1a04f4116817f029e066c05f864d0eb214120bfc623052505ae0298025027a119425e800b040211740c583f902d60f5442c817f0c4601b41f4413d80161d540058053027a131c27984910d2610dc15b417f804a116c22e817f0a921ec40d3413d8016014c100818b07ce04f4120c193004a116c22e868708a904f61f3813d0016163c07684f300a61244100818b004a09041e983e307be116c22e843708aa19643b888570e860e441e04241886a2724243840507fa15c4223849b02b70cac1a7413d80da002c100818b0016009422d845d02b60c6c32c405380160804012845d0646014a04ac3fb0a6d014e1f3818b0016009422d81910cb213b42c2816b00a603e409e40538016073c005816b004a062c22d845510061bf40c9824107220254232858f088a014a120c2e50c7a0d6412043e78eaa002a191d4e700150c6e1ef8dcc854f029c1cc4243804a11720e7c759007506de04783dc802700840098bfb03fd062e005831b04861d6401d916f032606dc0c585ef0016009422e8465039e1be421782a706461964116816b056209d2121c18b004a090c054845d06360b5403a81cc863707f400542438016062c012822d08ba0a4c27781fd0016137c03b83e6839f009436186e90e4a19620c5c1f9001505ce27786f881fb15742b782be81b3062c2aa400b804a118c07a845b04861194005865901fa064c8e1845501b21d4401d40d981fa064c06c854507be26ba005c02501ea14fc1eb81cf004a118c07a845b0486119429f800b08ba08340da81730342028404984ad0126021c04f820502aa0524244831b049e264c91f850e86370c8c18d86c32a3e064a256c50b07e64df4a7d41cf804a03d412184650a7e142c005845d00760ed40e7820d02aa028404985810b86066a0e7c02508c603d422d81b5211a21cc777857f233505ce84688731dde15fc0b984ad039e00ec06985288b8718241f94243804a118c26a802501ea116c0da84630016117412180a91f9a027c49e4243848601b429fc025001624f422e4243804a03d4106802508c615fc07a85b310e621c422d853f0cb203f40c98a6d1cbe090c01d453f804a118c2bf85b310ea482c29f8815004a002c22e80a11279002e1db800b033207022a7c4bb09be153c26781908b7f081c2ded2ab073116ee1fe83988b6b0d0c1bc42c38e8e0b0c32b825a8b6311d41f8448182c6120405f45af87fe44ec1cc40c381862fea056d13b015916b61fd84eb0869168689986ca8b3712fc2a943d1866e0f4229ac0d30a691646219801d0731143618a855480f701ec4c484db0c4e21d490591b12a6214322c1c4450965160607684c4885f010c9be842f00df)) (q (ReplayFast.packedGroup 6 0x48cc02b83470b3d0486004912b014a13bc2de410f81aa00248958201021e029425884ef03f216fa087c0d50c1201241f991a701aa182402485b907e6002489584070dee0264046858f0dee1b5c10085a304320dec08783dd031a0a7c2e082f906c64812087c4df030e431430d80e082170154245844708ad0356004912b009249d408580092256182402483f1014a06c42dc80d482170024895860900920fc405292a7019200ec203821909de1be43618517036202340bd85390312061c06a83dd046e083425d815305be03340bc865b0c924edc38f81b3072222bc45c8121232e077c9f0851e8193001c131400980124a9c9b880bd0192080c06481c10012182402492a707e20324085899900120e14953410b845a02a416984dd0432086c0b083fb0226063c86240c98012539c9534009821603240048193045a07440b381fd01521d643aa803b021e0b4c0de833b06b6225407d410f88ba116c22a8197021d06f61698150832f065c1fd896082cf03240e88207045a012426e8407032a06ac5b4827a821f117422d8519032e1152085c049045a042c06481c10152137420380ad032a101c5b4816711d5042e11681bd01920704085807d01da13740ab819503ad042e02484dd080e0864087810b03da0f740e281aa83af0124203853d015a108a0b3c40702cd071618b9232837b032410141ab8df2108429e416f8832148c20e40c98c1201240de893d09ba101c2118a84810f079c106405f877a0f72013c179019201ca004c027043201249c9840709ba075c04383dd045a002402f821900920f7426e84072275017e02f80d88237137c084c6272025021e0e380e90542021a013c0270012075c11684dd080e017c03082030b1e481410381c323b215d4237807322660472030c4b10405017e054804b85aa01e40e64027845a0024114842d0092029c02c8583002e086405482d5040e00c421b86930a9e405a004c00903ae137402484070432009c239846709e605542ba81c3060a4af40e0402781da012c0ab400989ba012420382190012009c8998304804f075c9c9804901da1374203910b02f244cc0d54009829a075c26e8049080e08640048561038a0c1401390f88013075c26e8049080e0864885805f00c2002412d838b05d6156417a4009854206ac0f0800903de1eda030c4dd0c12101c10c80610222172415183a526420d3a02fc4dd080e44cc02f4087a21605e202fc4dd080e075c88580ed009205e415081ab05d6078408d87b70a21012e0a484dd080e075c0b780ed02aa021c885804b0092086402f81090542015c1ee874b03c104261c594cd0211017e26e80490c12022c02d805f218a0fca043c0490c1208640e183050116016c02f808707e6431c0e0416f82aa05bc26e804904320794182805b00be43120f2c4dd00960864203804903ae05bc2c981e522160e920f2c4e723b211148a8830482df03b40eb84dd00921824203821907e64df403e808b060a05bc1d28c9d2c0a08da0ebc4dd0092182420382190ae60b8c0e883fd03ae03b403e8ac5056a12fc29e83990292533418a41d783ae182410c82e303a20ff411684dd0092101c25f85af0a7a035415341dd89c2133c24741d783a21c3438984b1046d07463048049037b56c41f941bba26604620dcc2d1017904be010811c8003000409741b780020f6a0b2c00102c905b6000816c81a3000406841b5800212aa0d3c00103a1062e000899c82ff000427e40db8002036a001c001000505ae0008a3882bf00045ab415d80022c2209dc0011605040e0008aca81c30d1409686a1056d02e6030811880cf14941ee40558172185404c401f8c2a02e200cc001003d002e26d848e800f1d643a883b5000e080c07680090335001e02a80070dbe002c3ac87510b2e0ed4102808d01c215a42b1856f0ae2111422483530032165c1da822f07ba061c03340e18a3a165c1da8409090a03bc1ce83f3030e02ee05281b080cf14f402ec53100ad015600080a90376002c3ac87510b2e0ed402e84c5087647ac89583530d2601541d18335086e019a02ec00b076a00649fc912b03720e0a00cc0010376002c3a883b5020602ec37b80572a0a0a32005c001076a002c00c80e103760174054813b16ea1d4437b830f2a0a23aa09dc00102750566313823e809b000402681ba80bb000402e813b8376002c09d40e3886e1a4c193405d800206ec070801900160ed402e84e701c61bdc148921b061d038e02e807d045e0384303801905660a0c070800b0b2e0ed410286e107e64b5407140e7a2820832070c019000e0384159912b070d0386000800b03ae06ea003c205000e0e0c385815881bf469c1f940bd80020ec2031c62705aa08fa00cc01900bb002c00081bb06aa007e16b83b080330ed4076817880230ff4b06400b80161c9c00c807d0eb2018c08180bd01be007c008846b01c203bc35e83c5040a0bc41ce83ff06be0794194805d0bf2068a06fc063076a066a05ec75900c6040c005801907c6181420f842d017a0ca407040bd8d7a040c1e28205071a019649e81c080c700640058597076a081403280bd00c6037c24680e72792107c216856702be43842d0830480c7019405e800b0c0e0064271807d0d7a08142b18467088e0b341fe87510dee1a4c29e81a30c42018c0c680410506029a073c0bd0016) (q (ReplayFast.packedGroup 6 0x24e38981ff00ee0efc96685a708fe11b400480bf0a8e03cc1bf836b0dee1b02016c0ed00ee196c02287550382027c06880a90c4e55d41db400b8e961d543a483910b4e0264049807301da02fc00480d500ee196c02c803b008a188c37b80c9005a03e40918449090e15dc08580d10016064414481c107f206c40bd810329ba078c8af87c30e46214424c410ba2fe0eda016c0ed017e002406a80c9049e01dc0ab94cd00820a24016409381da01dc15a8093014b1bdc019409381da042c03b82b503fe0114052837b0126187c146409381da042c0228621218a3ee40ab81c10df22a14049855701a9029628380a50a79042e3888157035e0702052c5070bae03243b4409981da01dc3a58755297e0264a1090c8813303b403b81ff247210041bd85330a7652fc0868111017e1484020821504420f7202cc3b500ed013607683a702ad011607681ff00ee0efc08583f5021e002424083e308fe11b402285a303fa01643aa8437036a02941d7812906be142412a804c80b301140fe810f0012120408583f5013210dc0da8059014b402c83b80d10d5613bc83c40998eaa01160878009090203b403b83bf03fe039c2d380990ad60114155815707fa028429e81950381026607385a701da01dc087846d08fe0024240810b077e0f0c3a7812101a204a404c80a482530d944974121821e002405184ef0525043e08784ef024203b44e4810b01ce1d3c076812100ee039c2d381ff021e0efc06a86f7025204cc04b8429062200cc1c681f1056a124a099c1ef02ad04a60e080a12556037a090c10f01da035408583f503fe168c2c7848703fa1124064812302ae025c21483150a79043e039810b81da042c2c7810f01aa121c2b88445062603342a9410f82161454076807708da0f8c004810b0b1e4e5c1df83c303fe160c1fd811102920de41cc83050c2a0d22085c0ed00ee0efc0ff810b0b0611141fd8111022604340e080a101be0e64004848107c611fc30a80f3105e0de43a680c4821703b4066810b014610140048d9f0901042e07680a902160024244859b0101042e07680cd017e486c38440e7846e157c00383b50dc603f2070c615010103360e9824d0c2a0dfc04080cd0911037e050843481ab156c2b48486805b07fc11e83dd05de0dec016932080ef01dc24440cd80120b22005c4c70015032689d913302ad030e05a838e817302e480d840d202d02e683f90110d5641f2053c2a10325029670c8e1b0d3e388204cc507097e115a044ce191aea04a46ab408782d20fd4247405b80b60624053408586da02e2023c0090a8d009e0138009085610b42a340278012011c0a981db004d011e02385b900df039c10140478086011a013c19b0c02009c28e83ec808f01bc00481db008d01de004819a80df18042d8405986ce0eba023c19b02c6011c061403d80b20472013c3f1008e149a004c609009200f4013800907e2015627980bd05ae015202ec07702d5015625d858a8013009c25d803d00120324258823b09964a9c3aa803b00aa0b5c2c5405588aa11943df843c804f00f40429127010a009c01e805500921d5437b805d09be05ac03b806f05390176042803d00aa009c10385b70c1201242d180090192101c10c83df0b5e079c324805d032a14f202ec3fb00b9021601e8055004e081c2db86090092168c00480c92256101c10c92a707e613bc042950b264a16bc91986bb03ce480c1ee408580920024895860907e605ca039c0e1068a1aac351828a804f00f42db86090092002489580270512053c05183f107e601cc04285db0131021637c86d708ad01ce01e80270292182402480092256028c1f8807321860a0c14487550d261882039c60900920024895803d004e028c1f983f10112053c14182890eaa07f42db85a3080e086429d86f90dae042c19883af065e0c141b1910a804f00f40048027010a1bdc8934027807a16dc3aa8009225618240248219004e152c1f883f301da3274039840105ba2ee4148407386f61b5c8d24027807a16dc3aa81fd001244ac30485a30192101c10c8087002e03940138073251e031c2ba81b50c92029406685bb05c60ebc14240cd8a76101c19e8768814b00248958609009208641cc83f3014a1b5c104837a81330f0c0854087807a07f4203808700e60b0404c40878b460e9a01ec03d0012032411b403d80921824004912b0432021c01e80cc810f0124004912b0df2021c93a40cd80120324304912b00aa08640e082df0b4e4a0ca8490e1183e094c93d8517037e0b9a052c0490c12037c1f8403d86960a8419483a90079015600480c922560124304840704320354087805508ea11dc2398121014a01f404f83f302f21b5c04681b10a72061c1ee80cd05420b7c42040a5a256119c239847708ea182402480c9080e08340c48219011a06c409981e7014a0b7c35d817908720ddc4204133841a16a40f385748243002406a86f9010f469c042405580aa0024895817301aa0154304804901bd01563048049001244ac02a83f3010a02942de405581aa0154236847f07860b04087804900120324895840704321b5c04683b9046e135c16f85750242021c04f4121843206c40398133052206240c380c704fa391202ac00901aa0154087912b0092182410c812107e6164c36b808d0216115c076839d030e06c410682890b52) (ReplayFast.packedGroup 6 0x27b42c183fb010a09c429e40178016006426f84cf09c2001c22883f5004a153c043811d0b4644ca00ac00704350046003800b0032086a007c007076a00a400f8029000e0ed403b80e90b2e04c400b83410bfa13ea003c00b01c202a402a8007002a10e400784310035003e02a800b01c202a40038015046e169c21c8027001e068c29d853316d223aa007c01100aa002c00a8439001e0384003823708fa0c6407780e907ae109c0d2805b0a12214a00ac00f0016038405481b901de16942718079039a02ac138913a800f003c23e8319002211ec074800700521b8c1a082bf067e063400a401181c2002c030822901520044101406180c2002a070c055001e038401d80d30976002c101820d031206c403683b70afa16cc43e879f00320502070c00f000e11f4074822d08f61b8c1a040d98a82064a06bc2c3032503562218192819f09540c940c5818a064a011c023032503361a1817e81970e040c940c98256064a061c181032502e61a184f6815b0d440c94099865a064a049c5c9032502069c9819280fb0c140c94063a3be064a02cd1ab032501361a187de80970b8c0c94049838e064a022c713032501060e18192807f096c0c9403d86860eba014c4b9000d006e005800f0022080c16a847d063203bc23d81cd00f2126c21284bf046e0aac060827110a50046005804b0961003e008800b003600641df819b046217f4007401b8022138c0e9802900220efc00d85cf2a6605e200dc0270962006c2718029001646ac15d402980220efc0cd800b002208c405482d5005208e40d083bf0a5e009c289854d007a12c4101820d157e0dcc21393d506a900f62dc84388053004411880a90bfa002c03184e2802316e40138011003700a411b40118b72004400d800b040608340208027087200fc01e40418ae61d2455f403f831216a409883b5000e165c1c3848d0ad2111c29e83fd06dd00f60058203087208340c485a9004e00f42b6854d03d614f41e1826b07fa1a4201ec00b041a080c1d68abe8037004400585b9041a16a4271801900360e443a58749075607ac9e284f5093e265410b8193007615dc1b9803d00821be4361943f01e900f601f80aa8037002c101820d0312009c2508abf0ae615341da822b04d500462dc800b040608340c4823500221294253839a802316e411a800b040608340c485a9004e10e40088713004600f2008c5b90016080c21c801b046a08340c482a502f200448d68330807b002c00d811d007a0ffc1cd401b803604ba008c3b504d60044174403d8016047401e83ff01b2068c2ad856901e61232020c289033500b69908244801f0564054400b801e002c27984e700fa12ec0aa8027005a010431380a9045a001c01d80450cb601243508191076e0fe49bd857d10e221cc426915f092e15448a786f88093002c03e800f02aa009c09a4045827204d2020c02d0016009c0a9814d02aa003c273807d0976114409a824706120724162840b000602d402787890f0a1f64875878f008205e40bb865b2272041414d86450ef1010602782b5026e486c1838265049100b60058027029a05540a9800f09ce01f414780f1243600b409a825f0612072418180c3058900b609a86a10559003e00584e7005a196c31184f3097601f41da803b01c2003c1db935710ee225c35684370b4e21cc8af80d101da07fc1e185f708d211e4013862d0772141c17482ab0dee04a410b86c1128e03c41b0813b045a064c4c681a0801f003c01d402d8016009c0768ac309e6139c03e819b02f217f4546802d09ba08b412286170dee0e0c18f826b06be033c246855b27a900b600584e701da009c56184f308a2001c0cd9539034205e454682370dee00b4015869d006309d40a8830d044500b601680d7036249ec0e0402d834205f4001878910560aa415c911d04fd00a61c380178dc6001a007c6b31136465c9ab83b6801703b4005800f00ee005c3498bb9105e0f2c0048149051d005e00780ed002e163c03b846d0c02168c0ff8029297e48e408681490a66100400480bf052a151c326836b05c61bdc119402980e6005c076807703fa08042d1800f008a1bdc014815700864df428180ad051200ca014c6011ae2449c1f9400f8016039c007800b01da01142c781fd090e06d42228693086e11c4aa4400f801603b400b80450912272400785a301aa163c1cb80bf025215c4222835f005210dc349841b01a2029405c4029877e0f0c0ad80e30341005e00580e6801f002c07380ed049e122415a89c9001607f41d7819f05e203b42c784870892093c4e480d5019607f42d181ff009a032402083dc8017002c1d680ed001600a4022800f005a002405f8379052a19b400b819506ad00b62d38713038601dc1df910b0a060fca007c0ed0052003c021804901260a52014c0ed005a02fc02c800b0062003c0148081017e003c8ef8028806303b40ff802d017e272402c874f001600c4152876d019a486c146403180b203b44e4800b03fe008c01880818292024a016c02d00b30eb4005402d81da093c24482b5001607fc0168041029253341c4402d801603b44e4848900b2055c08981ed03fa09ac1d98080801703b4022800b005a055c049819306f2002405e81030726095c136840f0595024e03b83bf0e264b3404981170132093c15a825a813302fc2a382f306fd)))) (q (q (ReplayFast.packedGroup 6 0xe7c0c540218042000c0a482bc8053000c01482b5041500a60aa8020802f0ad410f81ad002e000c786802902aa3a3a014c017035a000c78680271e16104413c8db1009e053477c40178006086c00b85e9056a188c013825f039a04d4163839f02c9005e2f48017016a059413b8150802f000c0a1814b04350046396804a80071aac00180110c9a00a400b82c680530044010c623056a151a008c6a50055000e00880210d4a1aac2f3840d00063c3c1598f9f097602bc31183d3080a022c05180a91a4a0452010c1ad0d56179c20681d50007004422c803707b2438c001401d87f610ca00bc01d0c02006200ac98b02c9001e00a8007039d004e1a6800c800f004c0038017001a136400a82d7045a008431180950a8e539c02e86b90275008611686630e361acc44984410d8614d40254007807a0034331871b002a005c2d182d70056008401886c329d61b949d385030b1a001c01488b7112e374c2c68503040a168c21b818d03f2508c29e840300fa013405c40318062068201ec7550029004e0098015002e168c16b8755008200f4268826e807b02a401e818d0166068404082f50776114c18e856b0ada033c0494041802a07e400b403f8c024a3c00d83ea802f05ac00b88390029005e008803f01520cec00b403f85ae00fc01d8041001a03549ba83952765010601f803b002a068419b9413103642c48af92850082216c006404180761d5402085c702bd00fe3ac8014802f005416b93a0802b0b5c0a8801701520edc270806b0c460a0413b801500ea3aca00ac017015201ac14086270c46080c19a81a1033204f410681890b520edc27082d70136023c00a8061004e109cb0a804510fa1e7c09f80f905b61be454286e309d213d200ac1890c161be4021804500ce1b0c3718873086600ec11b801522be460401f406b8406005c0548335034208340c485a9076e138416b806f00da01ac30581a9008a21f43cf813f028203e40698089150a404c016842880d701b4270806100d6009c2139615008a21f443b879f112e04fc35880f90cfe13d45424017876e01dc270801680ef080c106818900d602ea03ac06b00c2009c1fd81a2800f001c282406b800e13e2033c007023d018600384f08027001c009405d800e0fba02dc0070b210156003853680a7001c131401d800e0072025c00706e1012600385268073001c01c4047800e0372022c0070309010e0038b428083001c0d3403f800e030a014c0070c91009600395908047001c9ed4021800e4f4a00fc00727ad006e00393828033001c33a4015800e1662008c4d90019003e00388f6801b001c080400b817a0cdc0b5400780160064007800d000e0d12007c00b001e0ac4011801b0152080c00a808f1a4a004200ac00d000e046c0054011801e02a4003801500ee0f0c008861b07f61a42008c00d003e0024384400f802a07fc0038077001e006c11b837500464e5c005801103ba137c2c183fb0122027400f80210051008e00d806f0015006e28a858f002a001c22284870012006c2da8007002a32743aa83ca80430efc01080c705fa141c885401b8b1e005464e801b01fe001c2228487008600942578009272e0034011874b17720a32011c58f000e00542228487008603fc00580990052029c011932b0ad62a14020402980ce0462012c3c3077e4e5c00381270796032c3a580c48037001c00a858f088a121c004800d00361874147401b802a32741e187550d1d005600680070016006400a804703d1005600a800b0032006c33f80e901de034c006800700da009426f90130c4e1d540548693028203fc3cf8125113a07e43578119036a57bc09390c3005200fc01e80c8804b00542c7801b001a001c01280090582104c12785530f5a0c4a012c01b01d203bc0068007001601144af84af0866113c0124045803601ac00680070b061a4430e828c804b16940428e1d225d0056005802500320052012c00f099203a4077800d000e002c26f84e103ba0fec2c1854b0a3638740124041840e002a01fc7470c9d00a60068007016100961c681ba803f00340038432803700340038072801b02f4003800d0016005e16b821a801b002c16b8017000e114427084cf09be00340ee808709de160c9ca80f70151003600d800703f2002c26f84cf001a0b5c00b801f01521d54012858307ea4e5407b4025893a2254176401f8016137c277401b802e001c005801b0152007c22e8075028e0ce40d086f70eca137c0db858307ea081c9ca824a803f002c00d80a905aa005c00680070436002c054802505aa001c26784df003e03ec241857902e1009619d87a6803f002c3aa82028037005c277800b09be001c02e81fa802f002c00c800b002e13bc00580a905aa003c264801b045210a410386f7017a02cc13881a10a7a072c02d401b801e132400580a905aa006c21482711509006e00580a905aa005e003852a801b002c00884df099e001c029800b0036005c00884e1000e007c006882f165a0024240400d8092002c0208119001a006c9cb80170e96035a00fd3970c2a001c00f868f105e009485a841302c500962c783b6803f01143a5803e8037004400b800b09be133c00383f5082e153c15d804103de00fc24d84bf0095005e00b80a5000e002415a8488802f029c10e800b0022137c00380ef035a006400b8615217e) (q (ReplayFast.packedGroup 5 0x40a00bc0110226040a009c4b5096e004c2d2801b002e17e407e40178a7617dc01640118002003405e801701520b4c002801101d6039401d81d90b4a1d640e0801909a6007470c86f7040a3fbc19a81a1029e0ef43b283dd079a09a200cc5a507f6028406f805b00aa17ec25f85030b2a1b8410282f7018206aa00bc001039e001400880e503b20704023953d0032023400b4019814a151a008c01903360044019401980020064029803a8033000401d8759000a07640e0801907f6037a00cc1d90382001400c801d0152027c1d0401d801a02f426982d3021100660ec81c1000a17f400c8149013e006e2a18244803307640324017845e017a00ac001039d004e299895880030034331802b001a000426984d909761c6c0098149002a00fc2bd801d0bee006a00ac00d000213040c84013801a004c00084d909a6130438d8015001216b40c84015809217dc2a34013801a000426c871b0982053c009801f0a8e17dc0128029032100060068663005600d400a81b3000a003405e8021020600042c38663040205ac00b84d102ba1adc3e0915f237d005e3aa8000802b003405e80050e36006432685df004600040108103040205ac1e888c301b20682000c00d0cc61c6c0158037000200542fb80250036192c10d800d09aa13041f08c7c8003003405e80370cc600ac38d800100e613a400d83250c02005a000c0bd001a1c6c16b80370cc600ac01080250c9a00e40ce80d109de0edc0e093e10f4a151404f8873297207ec4238001258d00e605e800d05a6134c26a84ef17a500de05e8007001a0054311866300561c6c01e80190c9a18e400d84bb0b0e054c0a680bf046e00e42d38069076e4f840388873108e457c1f28723274e0f242f886ff258e00dc05b80db0f0a1e3487582131a7e060a00ac00d0df21b0c9d388b9232e005201ec00d0cc600ac01ac5ff0c0600ca010c0bd0042001c0fe4021876e1c6c2d58237001a1e9401080ad00b219fc006866300e2000c0154021817a003426a85870cc60b5c98988770f4a225c01040318a020032010c0210d5d00be39c80cd2b8100a600684d309b212ec2ed844b07c212cc00d837f0289008633f8058802f003426984c1003a064200ac501076d001600380bc800700a42f4801704e6001400a86a1035a000c1438211004e0bfc11387c9221a020c185921b09d610440aa820e802b02d40b24005804205540108027029a001400a841105c10056010814d02e900160d680170d4200a41398021004e053401885e909d6486c00a8e8d1d2a00d40b2800504c100562f4868b005e1f443c0801500fe014477b40318c463a747998f371dfe) (ReplayFast.packedGroup 3 0x4e3a88000802301ec05e4001800200ea006c59d0019002e473800c80134ad4006400787aa0032001c0bd000e000401d8751000200640fa81fd003600ec005801d0152000c004822d2702003e00683b7027605b495a40038016000c02b819b02c6053ca82828e8007003400d800b09a604b410d86a1000602fc075814f001e0a3c5dc8ef28017000400d80170076002c32880128017003400c801b09a6005c00884910dee09640fa81f306020af408387930f9a002c17d822d041617cc112400b8016068200dc019002e12cc2b4801b03fe055c04b818f0929006e00c8017096611342b483fb01d608141c640198022))) (q (ReplayFast.packedGroup 2 0x36031819101f20032005c199000f05ac0038103000a07d2004c4eb0005001e00a8007076e004c018887103b205740da84370e85001e00a816b0002000c0139381076e04ec0008003004e001427580090016001c361801701520f3c16781a0802f001400184eb000e262443a920b0976189c0b7806d1279) (q (ReplayFast.packedGroup 1 0xc004802700224e04054800f00021b8c1e7400d801a0edc018887122e2004c21b802f02b9003600b8063076e004c0028113086e003200bc00b0381) (ReplayFast.packedGroup 0 0xa80010016001c00283b7001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34837 : (runProg 6 (evenMask 217) (s34837,get4 s34837 0) p34837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h23 h27 h30 h56 h64 h74 h78 h80 h87 h88 h91 h92 h108 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34837 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3581,(R (R Z7656 u30 30) u88 88),(R u1 Z3 1)⟩,⟨(R u80 Z821 80),(R (R Z4813 u23 23) u87 87),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u107 Z1827 107),Z5407,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2554 113),Z6432,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z165,Z3767,Z7833,Z165⟩,⟨Z1009,(R (R Z4971 u23 23) u87 87),Z1009,Z1009⟩,⟨Z1988,(R (R Z5571 u23 23) u87 87),Z1988,Z1988⟩,⟨(R u56 Z2789 56),Z6676,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z318,(R Z4166 u78 78),Z318,Z318⟩,⟨Z1311,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1311,Z1311⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5818,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u45 Z3113 45),(R Z6906 u74 74),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u43 Z521 43),Z4514,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1552,(R (R Z5227 u23 23) u87 87),Z1552,Z1552⟩,⟨(R u45 Z2334 45),Z6158,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3357,(R Z7281 u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,(R Z7690 u92 92),(R u65 Z29 65)⟩,⟨Z883,Z4859,Z883,Z883⟩,⟨Z1866,(R Z5442 u22 22),Z1866,Z1866⟩,⟨(R Z2626 u123 123),(R Z6482 u88 88),(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨Z185,Z3845,Z185,Z185⟩,⟨Z1076,Z5010,Z1076,Z1076⟩,⟨Z2023,Z5641,Z2023,Z2023⟩,⟨(R u56 Z2847 56),(R Z6753 u74 74),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z351 u87 87),Z4224,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R Z1357 u74 74) u92 92),(R Z5143 u78 78),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u43 Z2210 43),Z5974,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7006 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z581,Z4618,Z581,Z581⟩,⟨Z1601,Z5267,Z1601,Z1601⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6218 u74 74),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3412,(R Z7434 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3665,(R (R Z7738 u30 30) u92 92),(R u65 Z64 65)⟩,⟨Z932,(R Z4914 u78 78),Z932,Z932⟩,⟨(R u45 Z1904 45),(R (R Z5514 u23 23) u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2693 49),(R Z6548 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3882,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1140,Z5045,Z1140,Z1140⟩,⟨(R u56 Z2052 56),Z5737,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z2942 u123 123),Z6812,(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4369 u23 23) u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1439 u60 60),(R Z5165 u78 78),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u43 Z2244 43),Z6018,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3235 u64 64),(R Z7196 u74 74),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4741,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u128 Z1655 128),(R (R (R Z5313 u22 22) u23 23) u87 87),(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u49 Z2495 49),Z6326,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3462,(R (R Z7503 u30 30) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,(R Z7778 u30 30),(R u65 Z125 65)⟩,⟨Z993,Z4939,Z993,Z993⟩,⟨Z1965,(R (R Z5545 u23 23) u87 87),Z1965,Z1965⟩,⟨(R u56 Z2746 56),(R Z6594 u30 30),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R Z272 u22 22),Z4083,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1278 u27 27),(R Z5075 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u56 Z2069 56),Z5767,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u124 Z2984 124),(R Z6850 u30 30),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4400 u23 23) u87 87),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1504,Z5197,Z1504,Z1504⟩,⟨(R u109 Z2317 109),Z6116,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 (R Z3314 u120 120) 128),(R Z7246 u74 74),(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4773,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1769,Z5367,Z1769,Z1769⟩,⟨(R u113 Z2518 113),Z6380,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3519,(R (R Z7633 u88 88) u92 92),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R Z7662 u88 88),(R u1 Z12 1)⟩,⟨(R u80 (R Z825 u78 78) 80),(R (R Z4818 u23 23) u87 87),(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨Z1837,(R (R (R Z5421 u22 22) u23 23) u87 87),Z1837,Z1837⟩,⟨(R u113 Z2558 113),(R Z6450 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z173,Z3800,Z173,Z173⟩,⟨Z1031,(R (R Z4977 u23 23) u87 87),Z1031,Z1031⟩,⟨Z1992,(R (R Z5579 u23 23) u87 87),Z1992,Z1992⟩,⟨Z2827,Z6692,Z2827,Z2827⟩⟩,⟨⟨(R Z325 u23 23),(R Z4181 u78 78),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1321,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1321,Z1321⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5852,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u109 Z3137 109),(R (R Z6973 u30 30) u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u107 Z545 107),Z4556,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1563,(R (R Z5233 u23 23) u87 87),Z1563,Z1563⟩,⟨(R u45 Z2338 45),(R Z6178 u74 74),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3375,(R Z7288 u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R Z7702 u30 30),Z35⟩,⟨Z907,Z4867,Z907,Z907⟩,⟨Z1873,(R Z5475 u22 22),Z1873,Z1873⟩,⟨(R Z2652 u60 60),(R Z6498 u30 30),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z189,Z3861,Z189,Z189⟩,⟨(R Z1090 u87 87),Z5014,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2034,Z5708,Z2034,Z2034⟩,⟨(R u56 Z2856 56),(R Z6761 u74 74),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z356,Z4246,Z356,Z356⟩,⟨(R u91 Z1403 91),(R Z5149 u78 78),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u43 Z2221 43),(R Z5984 u88 88),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u128 Z3186 128),(R Z7115 u88 88),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R Z588 u16 16),Z4648,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u91 Z1611 91),Z5271,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6294,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3432,(R Z7447 u92 92),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R Z7757 u92 92),(R u65 Z71 65)⟩,⟨(R (R Z957 u23 23) u27 27),(R Z4922 u22 22),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u109 Z1925 109),(R (R Z5520 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2712 113),(R Z6558 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3906,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1144 u88 88),Z5056,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2056,Z5745,Z2056,Z2056⟩,⟨Z2963,(R Z6823 u88 88),Z2963,Z2963⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4377 u23 23) u87 87),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1484,(R Z5171 u78 78),Z1484,Z1484⟩,⟨(R u43 Z2251 43),Z6050,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u128 Z3241 128),(R Z7225 u74 74),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4752 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5330 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2502 49),Z6334,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3488,Z7520,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R Z7784 u30 30),(R u65 Z130 65)⟩,⟨Z997,(R (R (R Z4952 u22 22) u23 23) u87 87),Z997,Z997⟩,⟨Z1972,(R (R Z5551 u23 23) u87 87),Z1972,Z1972⟩,⟨Z2769,Z6618,Z2769,Z2769⟩⟩,⟨⟨Z283,Z4116,Z283,Z283⟩,⟨(R u91 Z1284 91),(R Z5081 u78 78),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2080,Z5773,Z2080,Z2080⟩,⟨(R u124 Z2988 124),Z6857,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z471,(R (R Z4413 u23 23) u87 87),Z471,Z471⟩,⟨Z1509,Z5207,Z1509,Z1509⟩,⟨(R u109 Z2322 109),(R Z6130 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3321,(R (R Z7253 u74 74) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u80 Z752 80),Z4783,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1774,Z5374,Z1774,Z1774⟩,⟨(R u49 Z2526 49),Z6390,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3525,(R Z7640 u88 88),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R Z7670 u88 88),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4825 u23 23) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1853,(R (R (R Z5425 u22 22) u23 23) u87 87),Z1853,Z1853⟩,⟨(R u49 Z2590 49),(R (R Z6460 u30 30) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z177,Z3826,Z177,Z177⟩,⟨(R (R Z1040 u88 88) u92 92),Z4986,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1996,Z5600,Z1996,Z1996⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z6722 u30 30),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z333,(R Z4186 u78 78),Z333,Z333⟩,⟨(R Z1333 u30 30),(R Z5120 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2176,Z5903,Z2176,Z2176⟩,⟨(R u109 Z3145 109),(R Z6982 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4568,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1572,Z5241,Z1572,Z1572⟩,⟨(R u109 Z2358 109),(R Z6190 u74 74),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3384,Z7405,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,Z7724,(R u1 Z39 1)⟩,⟨Z922,Z4882,Z922,Z922⟩,⟨Z1882,(R Z5494 u22 22),Z1882,Z1882⟩,⟨(R u124 Z2669 124),Z6518,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z193,Z3874,Z193,Z193⟩,⟨Z1126,Z5020,Z1126,Z1126⟩,⟨Z2043,Z5715,Z2043,Z2043⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z6784 u30 30),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z363,(R (R Z4260 u23 23) u87 87),Z363,Z363⟩,⟨(R (R (R u91 Z1411 91) u92 92) u123 123),(R Z5155 u78 78),(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R (R u91 Z1411 91) u92 92) u123 123)⟩,⟨(R u43 Z2225 43),(R Z5994 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u128 Z3199 128),(R Z7141 u30 30),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R (R (R Z615 u74 74) u92 92) u108 108),Z4704,(R (R (R Z615 u74 74) u92 92) u108 108),(R (R (R Z615 u74 74) u92 92) u108 108)⟩,⟨Z1625,Z5287,Z1625,Z1625⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6304 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3439,(R Z7455 u30 30),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,(R Z7764 u92 92),(R u1 Z91 1)⟩,⟨(R u91 Z970 91),Z4927,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1943,(R (R Z5535 u23 23) u87 87),Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R Z6576 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z244,Z4056,Z244,Z244⟩,⟨Z1218,(R Z5064 u78 78),Z1218,Z1218⟩,⟨Z2060,Z5754,Z2060,Z2060⟩,⟨(R Z2970 u60 60),Z6837,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z392,(R (R Z4383 u23 23) u87 87),Z392,Z392⟩,⟨Z1492,(R Z5177 u78 78),Z1492,Z1492⟩,⟨(R u45 Z2309 45),(R Z6068 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R (R Z7232 u74 74) u88 88),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4758 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5334 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),Z6350,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3495,(R Z7534 u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z150,Z3758,(R Z7791 u30 30),Z150⟩,⟨Z1001,(R Z4959 u22 22),Z1001,Z1001⟩,⟨Z1979,(R (R Z5559 u23 23) u87 87),Z1979,Z1979⟩,⟨Z2779,Z6642,Z2779,Z2779⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4133 u23 23) u78 78) u87 87),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u91 Z1292 91),(R (R (R (R Z5088 u22 22) u23 23) u78 78) u87 87),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2088,Z5781,Z2088,Z2088⟩,⟨Z2997,Z6870,Z2997,Z2997⟩⟩,⟨⟨Z477,(R (R Z4420 u23 23) u87 87),Z477,Z477⟩,⟨Z1515,(R Z5214 u22 22),Z1515,Z1515⟩,⟨(R u109 Z2326 109),Z6140,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3325,(R (R Z7259 u30 30) u74 74),Z3325,Z3325⟩⟩,⟨⟨Z767,Z4791,Z767,Z767⟩,⟨Z1780,Z5381,Z1780,Z1780⟩,⟨(R u49 Z2530 49),(R Z6410 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3550,(R (R Z7647 u88 88) u92 92),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R Z7678 u88 88),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4851,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1860,(R Z5434 u22 22),Z1860,Z1860⟩,⟨(R u113 Z2605 113),(R Z6470 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z181,Z3830,Z181,Z181⟩,⟨(R (R Z1064 u22 22) u23 23),Z5004,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2018,Z5624,Z2018,Z2018⟩,⟨(R u56 Z2841 56),(R Z6739 u30 30),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z347 u87 87),Z4204,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1351,(R Z5126 u78 78),Z1351,Z1351⟩,⟨(R Z2202 u108 108),(R Z5962 u74 74),(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨Z3153,(R Z7002 u30 30),Z3153,Z3153⟩⟩,⟨⟨Z565,Z4584,Z565,Z565⟩,⟨Z1588,Z5260,Z1588,Z1588⟩,⟨(R Z2381 u78 78),(R Z6206 u74 74),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3393,(R (R Z7425 u30 30) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,(R (R Z7734 u30 30) u92 92),(R u1 Z43 1)⟩,⟨Z927,(R (R (R Z4907 u23 23) u78 78) u87 87),Z927,Z927⟩,⟨(R Z1888 u108 108),(R (R Z5510 u23 23) u87 87),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2681,(R (R Z6536 u30 30) u92 92),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z201 1),Z3878,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1130,Z5034,Z1130,Z1130⟩,⟨Z2048,Z5727,Z2048,Z2048⟩,⟨(R u49 Z2911 49),(R Z6796 u92 92),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z372,(R Z4325 u22 22),Z372,Z372⟩,⟨Z1427,(R Z5159 u78 78),Z1427,Z1427⟩,⟨(R u107 Z2237 107),Z6008,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3211,(R (R Z7190 u74 74) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u45 Z631 45),(R Z4733 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5301,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z6314 u30 30),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3455,(R Z7459 u30 30),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R Z7773 u30 30),(R u65 Z115 65)⟩,⟨Z989,Z4931,Z989,Z989⟩,⟨Z1956,(R (R Z5541 u23 23) u87 87),Z1956,Z1956⟩,⟨Z2731,(R Z6586 u30 30),Z2731,Z2731⟩⟩,⟨⟨Z262,Z4077,Z262,Z262⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z5068 u78 78),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u56 Z2065 56),Z5760,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u124 Z2976 124),(R Z6844 u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4392 u23 23) u87 87),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1497,(R Z5185 u78 78),Z1497,Z1497⟩,⟨(R u109 Z2313 109),Z6080,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R (R Z7236 u74 74) u88 88),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨Z724,(R Z4767 u78 78),Z724,Z724⟩,⟨Z1754,Z5346,Z1754,Z1754⟩,⟨(R u113 Z2513 113),(R Z6364 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3501,(R Z7595 u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z160,Z3762,Z7809,Z160⟩,⟨Z1005,(R (R Z4966 u23 23) u87 87),Z1005,Z1005⟩,⟨Z1983,(R (R Z5565 u23 23) u87 87),Z1983,Z1983⟩,⟨(R Z2783 u120 120),Z6662,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z300,(R Z4152 u78 78),Z300,Z300⟩,⟨Z1305,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1305,Z1305⟩,⟨(R Z2099 u120 120),Z5791,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),(R Z6889 u88 88),(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124)⟩⟩,⟨⟨Z485,Z4466,Z485,Z485⟩,⟨Z1546,(R (R Z5222 u23 23) u87 87),Z1546,Z1546⟩,⟨(R u45 Z2330 45),Z6150,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3337,(R Z7270 u74 74),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z810 80),Z4798,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u43 Z1789 43),Z5398,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2550 113),Z6424,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3559,(R (R Z7652 u30 30) u88 88),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3582,(R (R Z7657 u30 30) u88 88),(R u1 Z4 1)⟩,⟨(R u80 Z822 80),(R (R Z4815 u23 23) u87 87),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u107 Z1828 107),Z5411,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2555 113),Z6434,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z166,Z3769,Z7834,Z166⟩,⟨Z1018,(R (R Z4972 u23 23) u87 87),Z1018,Z1018⟩,⟨Z1989,(R (R Z5572 u23 23) u87 87),Z1989,Z1989⟩,⟨(R u56 Z2792 56),Z6678,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4168 u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1315,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5830,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u45 Z3115 45),(R (R Z6907 u74 74) u92 92),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u43 Z525 43),Z4515,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1554,(R (R Z5228 u23 23) u87 87),Z1554,Z1554⟩,⟨(R u45 Z2335 45),Z6160,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3359,(R Z7283 u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R Z7693 u92 92),(R u65 Z30 65)⟩,⟨(R Z904 u22 22),Z4861,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1867,(R Z5455 u22 22),Z1867,Z1867⟩,⟨Z2628,(R Z6484 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z186,Z3847,Z186,Z186⟩,⟨Z1077,Z5011,Z1077,Z1077⟩,⟨Z2028,Z5642,Z2028,Z2028⟩,⟨(R u56 Z2850 56),(R (R Z6754 u74 74) u92 92),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z352 u87 87),Z4232,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1359 u74 74) u92 92),(R Z5146 u78 78),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u43 Z2212 43),Z5978,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7098 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z585,Z4620,Z585,Z585⟩,⟨(R u91 Z1604 91),Z5268,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6220 u74 74),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3415,(R Z7435 u30 30),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,(R (R Z7739 u30 30) u92 92),(R u65 Z65 65)⟩,⟨Z933,(R Z4915 u78 78),Z933,Z933⟩,⟨Z1913,(R (R Z5515 u23 23) u87 87),Z1913,Z1913⟩,⟨(R u49 Z2694 49),(R Z6550 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3884,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1141,Z5046,Z1141,Z1141⟩,⟨Z2053,Z5738,Z2053,Z2053⟩,⟨Z2946,(R (R Z6819 u88 88) u92 92),Z2946,Z2946⟩⟩,⟨⟨Z380,(R (R Z4370 u23 23) u87 87),Z380,Z380⟩,⟨Z1466,(R Z5166 u78 78),Z1466,Z1466⟩,⟨(R u43 Z2246 43),Z6022,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3236 u64 64),(R Z7200 u74 74),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u109 Z660 109),Z4749,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u128 (R u80 Z1661 80) 128),(R Z5321 u22 22),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u49 Z2496 49),Z6328,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3464,(R Z7506 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3721,(R Z7779 u30 30),(R u65 Z126 65)⟩,⟨Z994,Z4944,Z994,Z994⟩,⟨Z1967,(R (R Z5546 u23 23) u87 87),Z1967,Z1967⟩,⟨(R u56 Z2748 56),Z6608,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z273 u22 22),Z4084,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1279,(R Z5077 u78 78),Z1279,Z1279⟩,⟨Z2076,Z5768,Z2076,Z2076⟩,⟨(R u124 Z2985 124),(R Z6851 u30 30),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z460,(R (R Z4401 u23 23) u87 87),Z460,Z460⟩,⟨Z1505,Z5198,Z1505,Z1505⟩,⟨(R u109 Z2319 109),Z6118,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3317,(R (R (R Z7248 u30 30) u74 74) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R Z749 u16 16),Z4776,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1770,Z5368,Z1770,Z1770⟩,⟨(R u113 Z2521 113),Z6382,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3521,(R (R Z7634 u30 30) u88 88),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R Z7664 u88 88),(R u1 Z18 1)⟩,⟨(R u80 (R Z826 u78 78) 80),(R (R Z4820 u23 23) u87 87),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1841,(R (R (R Z5422 u22 22) u23 23) u87 87),Z1841,Z1841⟩,⟨Z2575,(R (R Z6454 u88 88) u92 92),Z2575,Z2575⟩⟩,⟨⟨Z174,Z3816,Z174,Z174⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z4978 u23 23) u87 87),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1993,(R (R Z5580 u23 23) u87 87),Z1993,Z1993⟩,⟨Z2830,Z6702,Z2830,Z2830⟩⟩,⟨⟨Z328,(R Z4182 u78 78),Z328,Z328⟩,⟨Z1322,(R Z5117 u78 78),Z1322,Z1322⟩,⟨Z2155,Z5855,Z2155,Z2155⟩,⟨(R u109 Z3139 109),(R Z6975 u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u107 Z547 107),Z4558,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1568 u78 78),(R (R Z5234 u23 23) u87 87),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u45 Z2339 45),(R Z6182 u74 74),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3378,(R Z7399 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,Z7716,(R u1 Z36 1)⟩,⟨(R Z908 u22 22),Z4868,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1875,(R Z5480 u22 22),Z1875,Z1875⟩,⟨(R u124 Z2662 124),Z6506,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z190,Z3866,Z190,Z190⟩,⟨(R Z1091 u87 87),Z5015,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2035,Z5709,Z2035,Z2035⟩,⟨(R u56 Z2859 56),(R Z6762 u74 74),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z357,Z4247,Z357,Z357⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),(R Z5150 u78 78),(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨(R u43 Z2222 43),Z5986,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u128 Z3188 128),(R Z7138 u30 30),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R Z590 u16 16),Z4656,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1614,Z5272,Z1614,Z1614⟩,⟨Z2435,Z6296,Z2435,Z2435⟩,⟨Z3433,(R Z7448 u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3677,(R Z7759 u92 92),(R Z87 u74 74)⟩,⟨(R (R Z958 u23 23) u27 27),(R (R Z4923 u23 23) u87 87),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u109 Z1930 109),(R (R Z5532 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2713 113),(R Z6562 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3996 u23 23) u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1145 u88 88),(R (R (R Z5059 u23 23) u78 78) u87 87),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u56 Z2057 56),Z5746,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2964,(R Z6824 u88 88),Z2964,Z2964⟩⟩,⟨⟨Z386,(R (R Z4378 u23 23) u87 87),Z386,Z386⟩,⟨(R Z1489 u30 30),(R Z5172 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2299 45),(R Z6056 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 Z3246 128),(R (R Z7227 u74 74) u88 88),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z676,(R (R (R Z4754 u23 23) u78 78) u87 87),Z676,Z676⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5331 u23 23) u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2505 49),Z6338,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3489,(R (R Z7522 u30 30) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3739,(R Z7785 u30 30),Z139⟩,⟨Z998,(R Z4953 u22 22),Z998,Z998⟩,⟨Z1973,(R (R Z5553 u23 23) u87 87),Z1973,Z1973⟩,⟨Z2770,Z6630,Z2770,Z2770⟩⟩,⟨⟨Z285,Z4120,Z285,Z285⟩,⟨Z1286,(R Z5082 u78 78),Z1286,Z1286⟩,⟨Z2082,Z5774,Z2082,Z2082⟩,⟨Z2990,Z6859,Z2990,Z2990⟩⟩,⟨⟨Z472,(R (R Z4414 u23 23) u87 87),Z472,Z472⟩,⟨Z1510,(R (R (R Z5208 u22 22) u23 23) u87 87),Z1510,Z1510⟩,⟨(R u109 Z2323 109),(R Z6132 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3322,(R (R Z7254 u74 74) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u80 Z753 80),(R (R Z4785 u23 23) u87 87),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1775,Z5376,Z1775,Z1775⟩,⟨(R u49 Z2527 49),Z6394,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3545,(R Z7641 u88 88),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3606,(R Z7673 u88 88),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4827,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1856,(R (R (R Z5426 u22 22) u23 23) u87 87),Z1856,Z1856⟩,⟨(R u49 Z2591 49),(R Z6462 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z178,Z3827,Z178,Z178⟩,⟨(R (R Z1041 u88 88) u92 92),Z4990,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1999,Z5602,Z1999,Z1999⟩,⟨(R (R Z2837 u87 87) u120 120),Z6725,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z335,(R Z4188 u78 78),Z335,Z335⟩,⟨Z1338,(R Z5121 u78 78),Z1338,Z1338⟩,⟨Z2177,Z5943,Z2177,Z2177⟩,⟨(R u109 Z3147 109),Z6990,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u107 Z556 107),Z4570,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1575,Z5246,Z1575,Z1575⟩,⟨(R u109 Z2360 109),(R (R Z6194 u74 74) u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3385,Z7406,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3652,Z7727,(R u1 Z40 1)⟩,⟨Z923,Z4903,Z923,Z923⟩,⟨(R Z1884 u108 108),(R Z5498 u22 22),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2670,Z6522,Z2670,Z2670⟩⟩,⟨⟨Z194,Z3875,Z194,Z194⟩,⟨Z1127,Z5024,Z1127,Z1127⟩,⟨Z2044,Z5716,Z2044,Z2044⟩,⟨(R (R u56 Z2866 56) u64 64),Z6787,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z365,Z4274,Z365,Z365⟩,⟨(R (R u91 Z1412 91) u123 123),(R Z5156 u78 78),(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨(R u107 Z2232 107),(R Z5996 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u128 Z3200 128),Z7155,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z618,Z4708,Z618,Z618⟩,⟨Z1630,Z5291,Z1630,Z1630⟩,⟨(R (R Z2459 u16 16) u64 64),Z6306,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3451,(R Z7456 u30 30),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3686,(R Z7769 u30 30),(R u1 Z99 1)⟩,⟨(R u91 Z971 91),Z4928,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1949,(R (R Z5536 u23 23) u87 87),Z1949,Z1949⟩,⟨(R u113 Z2720 113),(R Z6578 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z247,Z4059,Z247,Z247⟩,⟨(R u56 Z1219 56),(R Z5065 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2061 56),Z5755,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R Z2972 u60 60),(R (R Z6839 u30 30) u92 92),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4384 u23 23) u87 87),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1493,(R Z5178 u78 78),Z1493,Z1493⟩,⟨(R u45 Z2310 45),Z6072,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3294 128),(R (R Z7233 u74 74) u88 88),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4761 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1731,(R (R Z5335 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u113 Z2509 113),(R Z6356 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3496,(R Z7535 u30 30),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z151,Z3759,(R Z7794 u30 30),Z151⟩,⟨Z1002,(R Z4960 u22 22),Z1002,Z1002⟩,⟨Z1980,(R (R Z5560 u23 23) u87 87),Z1980,Z1980⟩,⟨Z2780,Z6657,Z2780,Z2780⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4134 u23 23) u78 78) u87 87),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u91 Z1293 91),(R (R Z5094 u22 22) u78 78),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2090,Z5782,Z2090,Z2090⟩,⟨(R u43 Z3011 43),Z6871,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z478,Z4428,Z478,Z478⟩,⟨Z1516,(R Z5216 u22 22),Z1516,Z1516⟩,⟨(R u109 Z2327 109),Z6144,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3326,(R (R Z7261 u30 30) u74 74),Z3326,Z3326⟩⟩,⟨⟨Z776,Z4792,Z776,Z776⟩,⟨Z1781,Z5389,Z1781,Z1781⟩,⟨(R u49 Z2531 49),(R Z6414 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3553,(R (R Z7648 u88 88) u92 92),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R Z7679 u88 88),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4852,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1862,(R Z5435 u22 22),Z1862,Z1862⟩,⟨(R u113 Z2613 113),(R Z6474 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z182,Z3831,Z182,Z182⟩,⟨(R (R Z1065 u22 22) u23 23),Z5005,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2020,Z5631,Z2020,Z2020⟩,⟨(R u56 Z2843 56),Z6742,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z348,Z4210,Z348,Z348⟩,⟨(R (R Z1354 u74 74) u92 92),(R Z5138 u78 78),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R (R Z2203 u74 74) u108 108),(R Z5964 u74 74),(R (R Z2203 u74 74) u108 108),(R (R Z2203 u74 74) u108 108)⟩,⟨Z3158,(R Z7003 u30 30),Z3158,Z3158⟩⟩,⟨⟨Z568,Z4588,Z568,Z568⟩,⟨(R (R Z1593 u23 23) u27 27),Z5261,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6210 u74 74),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3394,(R Z7428 u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3658,(R (R Z7735 u30 30) u92 92),(R u1 Z44 1)⟩,⟨Z928,(R Z4911 u78 78),Z928,Z928⟩,⟨(R Z1889 u108 108),(R (R Z5511 u23 23) u87 87),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u49 Z2682 49),(R Z6542 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3879,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1131,Z5035,Z1131,Z1131⟩,⟨Z2049,Z5730,Z2049,Z2049⟩,⟨(R u113 Z2924 113),(R Z6797 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4332 u22 22),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1430,(R Z5160 u78 78),Z1430,Z1430⟩,⟨(R u107 Z2239 107),Z6010,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3229,(R Z7191 u74 74),Z3229,Z3229⟩⟩,⟨⟨(R u45 Z633 45),Z4734,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5302,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),(R Z6316 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3456,Z7477,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,(R Z7774 u30 30),(R u65 Z116 65)⟩,⟨Z990,Z4935,Z990,Z990⟩,⟨Z1959,(R (R Z5542 u23 23) u87 87),Z1959,Z1959⟩,⟨Z2734,(R Z6588 u30 30),Z2734,Z2734⟩⟩,⟨⟨(R Z268 u22 22),Z4080,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1254,(R Z5071 u78 78),Z1254,Z1254⟩,⟨(R u56 Z2066 56),Z5761,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2979,(R Z6846 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4396 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1498,(R Z5186 u78 78),Z1498,Z1498⟩,⟨(R u109 Z2314 109),Z6088,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R (R Z7238 u74 74) u92 92),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨Z741,Z4768,Z741,Z741⟩,⟨Z1755,Z5351,Z1755,Z1755⟩,⟨(R u113 Z2515 113),(R Z6366 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3503,(R Z7599 u30 30),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z161,Z3763,Z7819,Z161⟩,⟨Z1006,(R (R Z4968 u23 23) u87 87),Z1006,Z1006⟩,⟨Z1984,(R (R Z5566 u23 23) u87 87),Z1984,Z1984⟩,⟨(R Z2784 u120 120),Z6664,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z302,(R Z4157 u78 78),Z302,Z302⟩,⟨Z1307,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1307,Z1307⟩,⟨(R Z2100 u120 120),Z5795,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3105,(R Z6892 u30 30),Z3105,Z3105⟩⟩,⟨⟨Z512,Z4467,Z512,Z512⟩,⟨Z1547,(R (R Z5224 u23 23) u87 87),Z1547,Z1547⟩,⟨(R u45 Z2331 45),Z6152,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3351,(R Z7276 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R u80 Z811 80),(R (R (R Z4799 u22 22) u23 23) u87 87),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u107 Z1815 107),Z5402,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),Z6426,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3560,(R (R Z7653 u30 30) u88 88),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3583,(R (R Z7658 u30 30) u88 88),(R u1 Z8 1)⟩,⟨(R u80 Z823 80),(R (R Z4816 u23 23) u87 87),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u107 Z1830 107),(R (R (R Z5418 u22 22) u23 23) u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2556 113),Z6438,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z167,Z3773,Z7837,Z167⟩,⟨Z1019,(R (R Z4973 u23 23) u87 87),Z1019,Z1019⟩,⟨Z1990,(R (R Z5575 u23 23) u87 87),Z1990,Z1990⟩,⟨(R u56 Z2795 56),Z6682,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4170 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1316,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5831,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u45 Z3121 45),(R Z6915 u74 74),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u43 Z530 43),Z4534,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1556,(R (R Z5229 u23 23) u87 87),Z1556,Z1556⟩,⟨(R u45 Z2336 45),Z6162,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3372,(R Z7284 u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R Z7695 u92 92),(R u65 Z32 65)⟩,⟨(R Z905 u22 22),Z4863,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1869,(R Z5459 u22 22),Z1869,Z1869⟩,⟨(R u56 Z2640 56),(R Z6486 u88 88),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z187,Z3849,Z187,Z187⟩,⟨Z1078,Z5012,Z1078,Z1078⟩,⟨Z2029,Z5646,Z2029,Z2029⟩,⟨(R u56 Z2852 56),(R (R Z6755 u30 30) u74 74),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z353,Z4236,Z353,Z353⟩,⟨(R u91 Z1397 91),(R Z5147 u78 78),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u43 Z2213 43),Z5980,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7109 u30 30) u88 88),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4644,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1605 91),Z5269,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6222 u74 74),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3417,Z7442,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3671,(R Z7752 u92 92),(R u65 Z67 65)⟩,⟨Z934,(R Z4916 u78 78),Z934,Z934⟩,⟨(R u109 Z1918 109),(R (R Z5516 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2700 49),(R Z6552 u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1142 u88 88),Z5049,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2054,Z5741,Z2054,Z2054⟩,⟨Z2952,(R (R Z6820 u30 30) u88 88),Z2952,Z2952⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4371 u23 23) u87 87),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1477,(R Z5167 u78 78),Z1477,Z1477⟩,⟨(R u43 Z2247 43),(R Z6034 u74 74),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3237,(R Z7216 u74 74),Z3237,Z3237⟩⟩,⟨⟨(R u109 Z663 109),Z4750,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u128 (R u80 Z1667 80) 128),(R (R Z5327 u23 23) u87 87),(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,⟨(R u49 Z2499 49),Z6330,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3465,(R Z7507 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,(R Z7782 u30 30),(R u65 Z127 65)⟩,⟨Z995,Z4946,Z995,Z995⟩,⟨Z1969,(R (R Z5549 u23 23) u87 87),Z1969,Z1969⟩,⟨(R Z2759 u22 22),Z6614,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z276,Z4092,Z276,Z276⟩,⟨(R u91 Z1281 91),(R Z5078 u78 78),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2077,Z5769,Z2077,Z2077⟩,⟨(R u124 Z2986 124),(R Z6852 u30 30),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z466,(R (R Z4403 u23 23) u87 87),Z466,Z466⟩,⟨Z1506,Z5200,Z1506,Z1506⟩,⟨(R u109 Z2320 109),(R Z6124 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3318,(R (R Z7250 u74 74) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z750,Z4777,Z750,Z750⟩,⟨Z1771,Z5371,Z1771,Z1771⟩,⟨Z2522,Z6386,Z2522,Z2522⟩,⟨Z3522,(R Z7638 u88 88),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3594,(R Z7667 u88 88),(R u65 Z19 65)⟩,⟨(R u80 (R Z827 u78 78) 80),(R (R Z4821 u23 23) u87 87),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1849,(R (R (R Z5423 u22 22) u23 23) u87 87),Z1849,Z1849⟩,⟨(R u49 Z2579 49),(R (R Z6456 u88 88) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z175,Z3817,Z175,Z175⟩,⟨(R (R Z1037 u88 88) u92 92),Z4982,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1994,(R (R Z5586 u23 23) u87 87),Z1994,Z1994⟩,⟨(R Z2834 u120 120),Z6713,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z330,(R Z4183 u78 78),Z330,Z330⟩,⟨Z1323,(R Z5118 u78 78),Z1323,Z1323⟩,⟨Z2174,Z5856,Z2174,Z2174⟩,⟨(R u109 Z3141 109),(R Z6976 u88 88),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4560,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R Z1569 u78 78),Z5236,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u109 Z2356 109),(R Z6184 u74 74),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3380,(R Z7401 u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,Z7721,(R u1 Z37 1)⟩,⟨Z920,Z4871,Z920,Z920⟩,⟨Z1876,(R Z5482 u22 22),Z1876,Z1876⟩,⟨(R u124 Z2663 124),Z6510,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z191,Z3868,Z191,Z191⟩,⟨Z1093,Z5016,Z1093,Z1093⟩,⟨Z2038,Z5710,Z2038,Z2038⟩,⟨(R (R u56 Z2861 56) u64 64),Z6779,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z359,Z4248,Z359,Z359⟩,⟨(R (R (R u91 Z1409 91) u92 92) u123 123),(R Z5151 u78 78),(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R (R u91 Z1409 91) u92 92) u123 123)⟩,⟨(R u43 Z2223 43),(R Z5990 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u128 Z3195 128),(R Z7139 u30 30),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R Z591 u16 16),Z4676,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u91 Z1617 91),Z5275,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R Z2456 u64 64),Z6298,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3434,(R Z7451 u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3680,(R Z7760 u92 92),Z88⟩,⟨(R Z959 u23 23),Z4924,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1931 109),(R (R Z5533 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),(R Z6572 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4012,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1146,(R Z5060 u78 78),Z1146,Z1146⟩,⟨Z2058,Z5752,Z2058,Z2058⟩,⟨Z2965,(R Z6829 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4380 u23 23) u87 87),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1490 u30 30),(R Z5173 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2300 45),(R Z6064 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3252,(R (R (R Z7228 u74 74) u88 88) u92 92),Z3252,Z3252⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4755 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5332 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),Z6340,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3491,(R Z7525 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3741,(R Z7787 u30 30),Z141⟩,⟨Z999,(R Z4957 u22 22),Z999,Z999⟩,⟨Z1975,(R (R Z5554 u23 23) u87 87),Z1975,Z1975⟩,⟨Z2777,Z6634,Z2777,Z2777⟩⟩,⟨⟨Z289,(R Z4124 u78 78),Z289,Z289⟩,⟨Z1287,(R Z5083 u78 78),Z1287,Z1287⟩,⟨Z2084,Z5777,Z2084,Z2084⟩,⟨Z2991,Z6863,Z2991,Z2991⟩⟩,⟨⟨Z475,(R (R Z4416 u23 23) u87 87),Z475,Z475⟩,⟨Z1513,(R Z5209 u22 22),Z1513,Z1513⟩,⟨(R u109 Z2324 109),(R Z6134 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3323,(R (R Z7255 u74 74) u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u80 Z755 80),Z4788,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1778,Z5377,Z1778,Z1778⟩,⟨(R u49 Z2528 49),(R Z6402 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3546,(R (R (R Z7643 u30 30) u88 88) u92 92),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3608,(R Z7674 u88 88),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4837,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1858,(R (R (R Z5429 u22 22) u23 23) u87 87),Z1858,Z1858⟩,⟨(R u113 Z2602 113),(R Z6464 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z179,Z3828,Z179,Z179⟩,⟨Z1042,Z5002,Z1042,Z1042⟩,⟨Z2006,Z5607,Z2006,Z2006⟩,⟨(R (R Z2838 u87 87) u120 120),Z6734,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z341,(R (R Z4198 u23 23) u87 87),Z341,Z341⟩,⟨Z1340,(R Z5122 u78 78),Z1340,Z1340⟩,⟨Z2178,Z5958,Z2178,Z2178⟩,⟨(R u109 Z3150 109),(R Z6995 u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4572,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1576,Z5258,Z1576,Z1576⟩,⟨(R u109 Z2361 109),(R (R Z6198 u30 30) u74 74),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3388,(R Z7423 u88 88),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3653,Z7728,(R u1 Z41 1)⟩,⟨Z924,(R Z4904 u78 78),Z924,Z924⟩,⟨(R Z1885 u108 108),(R Z5502 u22 22),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u124 Z2674 124),Z6526,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3876,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1128,Z5028,Z1128,Z1128⟩,⟨Z2046,Z5723,Z2046,Z2046⟩,⟨(R u49 Z2902 49),Z6788,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z366,Z4284,Z366,Z366⟩,⟨Z1424,(R Z5157 u78 78),Z1424,Z1424⟩,⟨(R u107 Z2234 107),Z6002,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3202,Z7160,Z3202,Z3202⟩⟩,⟨⟨(R u45 Z622 45),Z4730,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5296,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6310 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3452,(R Z7457 u30 30),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3688,(R Z7770 u30 30),(R u1 Z100 1)⟩,⟨(R u91 Z982 91),Z4929,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1950,(R (R Z5537 u23 23) u87 87),Z1950,Z1950⟩,⟨(R u113 Z2725 113),(R Z6582 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z249,(R (R Z4068 u23 23) u87 87),Z249,Z249⟩,⟨(R u56 Z1220 56),(R Z5066 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2063 56),Z5756,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u124 Z2973 124),(R Z6842 u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z4388 u23 23) u87 87),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1494,(R Z5181 u78 78),Z1494,Z1494⟩,⟨(R u45 Z2311 45),Z6076,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R Z7234 u74 74) u88 88),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4763 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1742,(R (R Z5338 u23 23) u87 87),Z1742,Z1742⟩,⟨(R u113 Z2511 113),Z6358,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3498,(R Z7578 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z158,Z3760,Z7799,Z158⟩,⟨Z1003,(R Z4961 u22 22),Z1003,Z1003⟩,⟨Z1981,(R (R Z5561 u23 23) u87 87),Z1981,Z1981⟩,⟨(R Z2781 u120 120),Z6658,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4135 u23 23) u78 78) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u91 Z1296 91),(R (R Z5101 u22 22) u78 78),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2093,Z5788,Z2093,Z2093⟩,⟨(R u43 Z3016 43),Z6872,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z483,Z4448,Z483,Z483⟩,⟨Z1517,(R Z5220 u22 22),Z1517,Z1517⟩,⟨(R u109 Z2328 109),Z6146,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3327,(R (R Z7262 u30 30) u74 74),Z3327,Z3327⟩⟩,⟨⟨(R u80 Z808 80),Z4794,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1782,Z5392,Z1782,Z1782⟩,⟨(R u49 Z2532 49),(R Z6416 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3555,(R (R Z7649 u88 88) u92 92),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R Z7682 u88 88),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4857,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1863,(R Z5437 u22 22),Z1863,Z1863⟩,⟨(R u113 Z2614 113),(R Z6476 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z183,Z3832,Z183,Z183⟩,⟨(R Z1067 u22 22),Z5006,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2021,Z5632,Z2021,Z2021⟩,⟨(R u56 Z2844 56),Z6745,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z349 u87 87),Z4212,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1355 u92 92),(R Z5139 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R Z2204 u74 74) u108 108),Z5970,(R (R Z2204 u74 74) u108 108),(R (R Z2204 u74 74) u108 108)⟩,⟨(R Z3179 u64 64),(R Z7004 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z573,Z4604,Z573,Z573⟩,⟨(R (R Z1594 u23 23) u27 27),Z5262,(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6214 u74 74),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3395,(R Z7429 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3660,(R (R Z7736 u30 30) u92 92),(R u1 Z45 1)⟩,⟨Z930,(R Z4912 u78 78),Z930,Z930⟩,⟨Z1890,(R (R Z5512 u23 23) u87 87),Z1890,Z1890⟩,⟨(R u49 Z2687 49),(R Z6545 u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3880,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1138,Z5041,Z1138,Z1138⟩,⟨Z2050,Z5731,Z2050,Z2050⟩,⟨(R u113 Z2928 113),Z6800,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4366 u22 22),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1435 u27 27) u60 60),(R Z5163 u78 78),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R (R (R u107 Z2241 107) u108 108) u123 123),Z6014,(R (R (R u107 Z2241 107) u108 108) u123 123),(R (R (R u107 Z2241 107) u108 108) u123 123)⟩,⟨(R Z3232 u64 64),(R (R Z7192 u74 74) u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4736 u22 22),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5306,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2491 49),Z6318,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3458,(R Z7492 u30 30),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3712,(R Z7776 u30 30),(R u65 Z117 65)⟩,⟨Z991,Z4936,Z991,Z991⟩,⟨Z1962,(R (R Z5543 u23 23) u87 87),Z1962,Z1962⟩,⟨(R u56 Z2736 56),(R Z6590 u30 30),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z270 u22 22),Z4081,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1275 u27 27),(R Z5072 u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2067,Z5763,Z2067,Z2067⟩,⟨Z2982,(R Z6848 u30 30),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4397 u23 23) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1499,(R Z5192 u78 78),Z1499,Z1499⟩,⟨(R u109 Z2315 109),(R Z6102 u74 74),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3306 128),(R (R Z7239 u30 30) u74 74),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4770 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1756,Z5363,Z1756,Z1756⟩,⟨(R u113 Z2516 113),(R Z6368 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3505,(R Z7600 u30 30),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z162,Z3764,Z7820,Z162⟩,⟨Z1007,(R (R Z4969 u23 23) u87 87),Z1007,Z1007⟩,⟨Z1985,(R (R Z5567 u23 23) u87 87),Z1985,Z1985⟩,⟨(R Z2786 u120 120),Z6666,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z305,(R Z4159 u78 78),Z305,Z305⟩,⟨Z1309,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1309,Z1309⟩,⟨(R Z2101 u120 120),Z5797,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u45 Z3108 45),Z6895,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u43 Z516 43),Z4468,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1549,(R (R Z5225 u23 23) u87 87),Z1549,Z1549⟩,⟨(R u45 Z2332 45),Z6154,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3352,(R Z7279 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z812 80),(R Z4802 u22 22),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u107 Z1818 107),Z5403,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),Z6428,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3561,(R (R Z7654 u30 30) u88 88),Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3585,(R Z7661 u88 88),(R u1 Z9 1)⟩,⟨(R u80 (R Z824 u78 78) 80),(R (R Z4817 u23 23) u87 87),(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨Z1833,(R (R (R Z5420 u22 22) u23 23) u87 87),Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z6442,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z172,Z3774,Z7843,Z172⟩,⟨Z1025,(R (R Z4974 u23 23) u87 87),Z1025,Z1025⟩,⟨Z1991,(R (R Z5576 u23 23) u87 87),Z1991,Z1991⟩,⟨Z2804,Z6690,Z2804,Z2804⟩⟩,⟨⟨(R Z324 u23 23),(R Z4172 u78 78),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1317,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5837,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u109 Z3134 109),(R Z6950 u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u107 Z542 107),Z4548,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1558,(R (R Z5230 u23 23) u87 87),Z1558,Z1558⟩,⟨(R u45 Z2337 45),(R Z6174 u74 74),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3373,(R Z7287 u74 74),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R Z7697 u30 30),(R u65 Z34 65)⟩,⟨(R Z906 u22 22),Z4866,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1870,(R Z5463 u22 22),Z1870,Z1870⟩,⟨(R u56 Z2647 56),(R Z6494 u92 92),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z188,Z3854,Z188,Z188⟩,⟨(R Z1089 u87 87),Z5013,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2032,Z5652,Z2032,Z2032⟩,⟨(R u56 Z2853 56),(R Z6758 u74 74),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z354,Z4245,Z354,Z354⟩,⟨(R u91 Z1398 91),(R Z5148 u78 78),(R u91 Z1398 91),(R u91 Z1398 91)⟩,⟨(R u43 Z2214 43),(R Z5982 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 Z3185 128),(R Z7112 u88 88),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4646,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u91 Z1610 91),Z5270,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6226 u74 74),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3418,(R (R Z7444 u30 30) u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R Z7756 u92 92),(R u65 Z68 65)⟩,⟨Z936,(R Z4920 u78 78),Z936,Z936⟩,⟨(R u109 Z1924 109),(R (R Z5519 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2708 113),(R Z6554 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3886,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1143 u88 88),Z5050,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u56 Z2055 56),Z5742,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2953,(R Z6822 u88 88),Z2953,Z2953⟩⟩,⟨⟨Z383,(R (R Z4372 u23 23) u87 87),Z383,Z383⟩,⟨Z1483,(R Z5170 u78 78),Z1483,Z1483⟩,⟨(R u43 Z2249 43),Z6044,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u128 Z3239 128),(R (R Z7217 u74 74) u92 92),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4751 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1678,(R (R Z5329 u23 23) u87 87),Z1678,Z1678⟩,⟨(R u49 Z2500 49),Z6332,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3467,(R Z7508 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R Z7783 u30 30),(R u65 Z128 65)⟩,⟨Z996,Z4951,Z996,Z996⟩,⟨Z1970,(R (R Z5550 u23 23) u87 87),Z1970,Z1970⟩,⟨Z2768,Z6616,Z2768,Z2768⟩⟩,⟨⟨Z277,Z4104,Z277,Z277⟩,⟨(R u91 Z1283 91),(R Z5079 u78 78),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2079,Z5772,Z2079,Z2079⟩,⟨(R u124 Z2987 124),(R Z6853 u30 30),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z470,(R (R Z4404 u23 23) u87 87),Z470,Z470⟩,⟨Z1507,Z5201,Z1507,Z1507⟩,⟨(R u109 Z2321 109),Z6126,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3320,(R (R Z7251 u74 74) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u80 Z751 80),Z4782,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1772,Z5372,Z1772,Z1772⟩,⟨(R u49 Z2525 49),Z6388,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3524,(R Z7639 u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R Z7668 u88 88),(R u65 Z20 65)⟩,⟨(R u80 (R Z829 u78 78) 80),(R (R Z4824 u23 23) u87 87),(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,⟨Z1850,(R (R (R Z5424 u22 22) u23 23) u87 87),Z1850,Z1850⟩,⟨(R u49 Z2588 49),(R (R Z6458 u30 30) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z176,Z3823,Z176,Z176⟩,⟨(R Z1038 u88 88),Z4985,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1995,Z5599,Z1995,Z1995⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z6719 u88 88),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z331,(R Z4184 u78 78),Z331,Z331⟩,⟨Z1327,(R Z5119 u78 78),Z1327,Z1327⟩,⟨Z2175,Z5862,Z2175,Z2175⟩,⟨(R u109 Z3143 109),(R Z6978 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u107 Z551 107),Z4562,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1571 u78 78),Z5239,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 Z2357 109),(R (R Z6186 u74 74) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3382,(R Z7402 u30 30),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,Z7723,(R u1 Z38 1)⟩,⟨Z921,Z4875,Z921,Z921⟩,⟨Z1879,(R Z5487 u22 22),Z1879,Z1879⟩,⟨(R u124 Z2668 124),Z6514,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z192,Z3873,Z192,Z192⟩,⟨(R Z1094 u87 87),Z5019,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2041,Z5711,Z2041,Z2041⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z6781 u88 88),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z360,Z4252,Z360,Z360⟩,⟨(R (R (R u91 Z1410 91) u92 92) u123 123),(R Z5152 u78 78),(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R (R u91 Z1410 91) u92 92) u123 123)⟩,⟨(R u43 Z2224 43),(R Z5992 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u128 Z3197 128),(R Z7140 u30 30),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u80 Z596 80),Z4692,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1622 u87 87),Z5276,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R Z2457 u16 16),Z6300,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3437,(R Z7453 u30 30),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3682,(R Z7763 u92 92),(R u1 Z89 1)⟩,⟨(R Z960 u27 27),Z4926,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1939,(R (R Z5534 u23 23) u87 87),Z1939,Z1939⟩,⟨(R u113 Z2718 113),(R Z6574 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4050 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1147 u88 88),(R Z5063 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u56 Z2059 56),Z5753,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R Z2968 u60 60),Z6833,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4382 u23 23) u87 87),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1491 u30 30),(R Z5176 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2301 45),(R Z6066 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3263 u123 123),(R (R (R Z7229 u30 30) u74 74) u88 88),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4757 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5333 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),Z6342,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3493,(R Z7526 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z149,Z3756,(R Z7788 u30 30),Z149⟩,⟨Z1000,(R Z4958 u22 22),Z1000,Z1000⟩,⟨Z1976,(R (R Z5558 u23 23) u87 87),Z1976,Z1976⟩,⟨Z2778,Z6638,Z2778,Z2778⟩⟩,⟨⟨Z292,(R Z4126 u78 78),Z292,Z292⟩,⟨Z1290,(R Z5087 u78 78),Z1290,Z1290⟩,⟨Z2086,Z5778,Z2086,Z2086⟩,⟨Z2992,Z6869,Z2992,Z2992⟩⟩,⟨⟨Z476,(R (R Z4418 u23 23) u87 87),Z476,Z476⟩,⟨Z1514,(R Z5211 u22 22),Z1514,Z1514⟩,⟨(R u109 Z2325 109),(R Z6136 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3324,(R (R Z7257 u30 30) u74 74),Z3324,Z3324⟩⟩,⟨⟨(R u80 Z758 80),Z4789,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1779,Z5380,Z1779,Z1779⟩,⟨(R u49 Z2529 49),Z6406,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3547,(R (R Z7646 u88 88) u92 92),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R Z7675 u88 88),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4849,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1859,(R (R (R Z5430 u22 22) u23 23) u87 87),Z1859,Z1859⟩,⟨(R u113 Z2604 113),(R Z6466 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z180,Z3829,Z180,Z180⟩,⟨(R (R Z1063 u22 22) u23 23),Z5003,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2017,Z5612,Z2017,Z2017⟩,⟨(R Z2839 u87 87),(R Z6736 u88 88),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z344,(R (R Z4200 u23 23) u87 87),Z344,Z344⟩,⟨Z1342,(R Z5125 u78 78),Z1342,Z1342⟩,⟨Z2198,Z5960,Z2198,Z2198⟩,⟨(R u109 Z3151 109),(R Z6999 u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4582,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1582,Z5259,Z1582,Z1582⟩,⟨(R u109 Z2363 109),(R Z6202 u74 74),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3392,(R (R Z7424 u88 88) u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3654,(R (R Z7733 u30 30) u92 92),(R u1 Z42 1)⟩,⟨Z926,(R Z4905 u78 78),Z926,Z926⟩,⟨(R Z1887 u108 108),(R Z5508 u22 22),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R Z2677 u120 120),(R (R Z6534 u30 30) u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u1 Z200 1),Z3877,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1129,Z5031,Z1129,Z1129⟩,⟨Z2047,Z5724,Z2047,Z2047⟩,⟨(R u49 Z2908 49),(R Z6794 u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z369,Z4292,Z369,Z369⟩,⟨Z1425,(R Z5158 u78 78),Z1425,Z1425⟩,⟨(R u107 Z2235 107),Z6006,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3209,Z7164,Z3209,Z3209⟩⟩,⟨⟨(R u45 Z628 45),Z4732,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5298,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6312 u92 92),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3454,(R Z7458 u30 30),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3707,(R Z7771 u30 30),(R u1 Z101 1)⟩,⟨(R Z985 u87 87),Z4930,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1955,(R (R Z5540 u23 23) u87 87),Z1955,Z1955⟩,⟨(R u113 Z2726 113),(R Z6584 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z258,Z4072,Z258,Z258⟩,⟨(R u56 Z1221 56),(R Z5067 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2064,Z5759,Z2064,Z2064⟩,⟨(R u124 Z2975 124),(R Z6843 u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4390 u23 23) u87 87),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1495,(R Z5182 u78 78),Z1495,Z1495⟩,⟨(R u45 Z2312 45),Z6078,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R (R Z7235 u74 74) u88 88),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4766 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1743,(R (R Z5339 u23 23) u87 87),Z1743,Z1743⟩,⟨(R u113 Z2512 113),(R Z6362 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3500,Z7586,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z159,Z3761,Z7805,Z159⟩,⟨Z1004,(R Z4965 u22 22),Z1004,Z1004⟩,⟨Z1982,(R (R Z5564 u23 23) u87 87),Z1982,Z1982⟩,⟨(R Z2782 u120 120),Z6660,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z299 u78 78),(R (R (R Z4136 u23 23) u78 78) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1299,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1299,Z1299⟩,⟨(R Z2096 u120 120),Z5789,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6887,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z484,Z4465,Z484,Z484⟩,⟨Z1518,(R Z5221 u22 22),Z1518,Z1518⟩,⟨Z2329,Z6148,Z2329,Z2329⟩,⟨Z3328,(R (R Z7263 u30 30) u74 74),Z3328,Z3328⟩⟩,⟨⟨(R u80 Z809 80),Z4797,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1784,Z5396,Z1784,Z1784⟩,⟨(R u113 Z2549 113),Z6422,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3557,(R (R Z7650 u88 88) u92 92),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,(R (R Z7688 u30 30) u92 92),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4858,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1864,(R Z5438 u22 22),Z1864,Z1864⟩,⟨(R u113 Z2617 113),(R Z6478 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z184,Z3842,Z184,Z184⟩,⟨(R Z1068 u23 23),Z5007,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2022,Z5638,Z2022,Z2022⟩,⟨(R u56 Z2846 56),(R (R Z6752 u74 74) u88 88),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z350 u87 87),Z4216,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R Z1356 u74 74) u92 92),(R Z5140 u78 78),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R (R Z2205 u74 74) u108 108),Z5972,(R (R Z2205 u74 74) u108 108),(R (R Z2205 u74 74) u108 108)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7005 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z579,Z4616,Z579,Z579⟩,⟨(R u91 Z1599 91),Z5266,(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6216 u74 74),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3399,(R Z7430 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,(R (R Z7737 u30 30) u92 92),(R u65 Z62 65)⟩,⟨Z931,(R Z4913 u78 78),Z931,Z931⟩,⟨(R u45 Z1892 45),(R (R Z5513 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2688 49),(R Z6546 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1139,Z5042,Z1139,Z1139⟩,⟨Z2051,Z5736,Z2051,Z2051⟩,⟨(R u113 Z2937 113),Z6801,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4368 u22 22),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1437 u27 27) u60 60),(R Z5164 u78 78),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u43 Z2243 43),Z6016,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3234 u64 64),(R (R Z7193 u30 30) u74 74),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4737 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u80 Z1654 80),Z5312,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u49 Z2492 49),Z6322,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3460,(R (R Z7502 u88 88) u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3713,(R Z7777 u30 30),(R u65 Z118 65)⟩,⟨Z992,(R (R Z4938 u23 23) u87 87),Z992,Z992⟩,⟨Z1964,(R (R Z5544 u23 23) u87 87),Z1964,Z1964⟩,⟨(R u56 Z2745 56),(R Z6592 u30 30),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R Z271 u22 22),Z4082,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1276 u27 27),(R (R (R Z5074 u23 23) u78 78) u87 87),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u56 Z2068 56),Z5766,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u124 Z2983 124),(R Z6849 u30 30),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4399 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1503,(R (R Z5194 u23 23) u87 87),Z1503,Z1503⟩,⟨(R u109 Z2316 109),Z6112,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R Z7244 u74 74),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4771,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1768,Z5366,Z1768,Z1768⟩,⟨(R u113 Z2517 113),Z6376,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3517,(R Z7601 u30 30),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z164,Z3765,Z7824,Z164⟩,⟨Z1008,(R (R Z4970 u23 23) u87 87),Z1008,Z1008⟩,⟨Z1986,(R (R Z5570 u23 23) u87 87),Z1986,Z1986⟩,⟨Z2787,Z6674,Z2787,Z2787⟩⟩,⟨⟨Z309,(R Z4162 u78 78),Z309,Z309⟩,⟨Z1310,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1310,Z1310⟩,⟨Z2102,Z5816,Z2102,Z2102⟩,⟨(R u45 Z3111 45),Z6898,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u43 Z519 43),Z4513,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1550,(R (R Z5226 u23 23) u87 87),Z1550,Z1550⟩,⟨(R u45 Z2333 45),Z6156,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3353,(R Z7280 u74 74),Z3353,Z3353⟩⟩,⟨⟨(R u80 Z820 80),(R Z4812 u22 22),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u107 Z1819 107),Z5406,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2553 113),Z6430,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3566,(R (R Z7655 u30 30) u88 88),Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34837 ok34837)
