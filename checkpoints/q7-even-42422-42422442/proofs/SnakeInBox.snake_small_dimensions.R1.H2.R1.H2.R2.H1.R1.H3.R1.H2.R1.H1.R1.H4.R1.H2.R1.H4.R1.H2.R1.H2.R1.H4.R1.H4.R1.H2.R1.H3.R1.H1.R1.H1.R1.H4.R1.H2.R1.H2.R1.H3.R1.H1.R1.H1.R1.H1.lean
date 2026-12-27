import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s42161 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 974903) (lf 57349) (lf 57349)) (node (lf 10671579275) (lf 1144021517937393688) (lf 10671579275) (lf 10671579275)) (node (lf 102816351084699) (lf 1144024264971190300) (lf 102816351084699) (lf 102816351084699)) (node (lf 729111) (lf 7674701293364533772296) (lf 729111) (lf 729111))) (node (node (lf 79791760533807327459983364) (lf 17047716032) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3691323431) (lf 105559559266368) (lf 3691323431) (lf 3691323431)) (node (lf 1144019871287689374) (lf 954855486422417448) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 6510321741) (lf 8781587005880947834894) (lf 6510321741) (lf 6510321741))) (node (node (lf 918813498284261508) (lf 3359023) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 95119165653132) (lf 954842292282884112) (lf 95119165653132) (lf 95119165653132)) (node (lf 128107132035271) (lf 9371873836529263165504) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927751) (lf 1044936279760633894) (lf 7449927751) (lf 7449927751))) (node (node (lf 29139004465157) (lf 3490139) (lf 29139004465157) (lf 29139004465157)) (node (lf 828761849185206420) (lf 954849988058529820) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 100949364644899552838074382) (lf 14161674320) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298226494919463764140) (lf 101167015624754) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 1597579) (lf 8523849851) (lf 1597579) (lf 1597579)) (node (lf 10551960982613777399822) (lf 116559171977244) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 68723570860077) (lf 6715371534432717832222) (lf 68723570860077) (lf 68723570860077)) (node (lf 2023647) (lf 7674611223571009454092) (lf 2023647) (lf 2023647))) (node (node (lf 92919001391241) (lf 3547567) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727112241161) (lf 116561319559252) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630403) (lf 9371765743541136310324) (lf 1630403) (lf 1630403)) (node (lf 778271) (lf 828760197903564820) (lf 778271) (lf 778271))) (node (node (lf 87420906365063) (lf 3359035) (lf 87420906365063) (lf 87420906365063)) (node (lf 1360147564766511142) (lf 1143997876691763224) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 8560262142083443769480) (lf 1144027563506270286) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 860233) (lf 936849888971980842) (lf 860233) (lf 860233))) (node (node (lf 954862087250813074) (lf 3457393) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101717107957911) (lf 819749693805658140) (lf 101717107957911) (lf 101717107957911)) (node (lf 53331750412365) (lf 122609506648144) (lf 53331750412365) (lf 53331750412365)) (node (lf 139654017630414) (lf 1062953978012991550) (lf 139654017630414) (lf 139654017630414)))) (node (node (node (lf 10000343173) (lf 16846250171) (lf 10000343173) (lf 10000343173)) (node (lf 10604445840) (lf 92365419511843) (lf 10604445840) (lf 10604445840)) (node (lf 4362592315) (lf 7527136360068471586846) (lf 4362592315) (lf 4362592315)) (node (lf 729113) (lf 1062950676525318156) (lf 729113) (lf 729113))) (node (node (lf 13624254603) (lf 3277077) (lf 13624254603) (lf 13624254603)) (node (lf 1044936279962452104) (lf 837748699420655632) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8412670172896167502018) (lf 837769592691966006) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 7674611236765148987428) (lf 1990887) (lf 1990887))) (node (node (lf 10035389073414974177288) (lf 3227973) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 102816619585683) (lf 810731502253277208) (lf 102816619585683) (lf 102816619585683)) (node (lf 59928551661581) (lf 14161133582) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 13154844740) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268893319) (lf 3375485) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651826838) (lf 954862082686615580) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510223377) (lf 1098994320709419076) (lf 6510223377) (lf 6510223377)) (node (lf 16577880243) (lf 1071971067906097212) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11208302727) (lf 2089087) (lf 11208302727) (lf 11208302727)) (node (lf 88255274378863047984037892) (lf 1144013272338382900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341879) (lf 7379508369780556333096) (lf 8523341879) (lf 8523341879)) (node (lf 1810643) (lf 12349194254) (lf 1810643) (lf 1810643))) (node (node (lf 24740957888517) (lf 3440927) (lf 24740957888517) (lf 24740957888517)) (node (lf 33538124898341) (lf 9297969740255699828752) (lf 33538124898341) (lf 33538124898341)) (node (lf 1646665) (lf 7600959380553625829434) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 936849888569327652) (lf 7852564549) (lf 7852564549))) (node (node (lf 3422724115) (lf 3408207) (lf 3422724115) (lf 3422724115)) (node (lf 33538661720085) (lf 918817893310365720) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510062301325) (lf 1044951123033391140) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389501005) (lf 130854635290686) (lf 8389501005) (lf 8389501005))) (node (node (lf 10268893321) (lf 878307490117713936) (lf 10268893321) (lf 10268893321)) (node (lf 34638710399027) (lf 954865381221548060) (lf 34638710399027) (lf 34638710399027)) (node (lf 102762974726248130400632900) (lf 107761266884616) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104664576181)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577880247) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837756402512576650) (lf 94568939094044) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1126004372998078618) (lf 1135019264605519900) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 581655) (lf 639588116927201292) (lf 581655) (lf 581655))) (node (node (lf 79791760605869320014209028) (lf 3162371) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 100616656707719) (lf 109957605818403) (lf 100616656707719) (lf 100616656707719)) (node (lf 175926223028284) (lf 7084369473998944649260) (lf 175926223028284) (lf 175926223028284)) (node (lf 8389369941) (lf 738671706776043540) (lf 8389369941) (lf 8389369941))) (node (node (lf 918828891648401540) (lf 3506479) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1062944631225090188) (lf 756688302966538264) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912455598217) (lf 1144019866924875840) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 8781587019075087368230) (lf 16577798375) (lf 16577798375))) (node (node (lf 83418980840614172431630340) (lf 3228003) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098977826827436180) (lf 774711497837576220) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 131405666967695) (lf 15839420524) (lf 131405666967695) (lf 131405666967695)) (node (lf 909419) (lf 855781789896507442) (lf 909419) (lf 909419)))) (node (node (node (lf 1089541) (lf 8523833451) (lf 1089541) (lf 1089541)) (node (lf 10671579279) (lf 138549404860444) (lf 10671579279) (lf 10671579279)) (node (lf 35738221912093) (lf 9371702681051725103134) (lf 35738221912093) (lf 35738221912093)) (node (lf 2023575) (lf 9395732492) (lf 2023575) (lf 2023575))) (node (node (lf 6198790635083801870468) (lf 3293449) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 139648916504672) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926681079912863791333380) (lf 7527136372163099492404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 436900847076180048) (lf 101165002358804) (lf 436900847076180048) (lf 436900847076180048))) (node (node (lf 113810124955783) (lf 3244349) (lf 113810124955783) (lf 113810124955783)) (node (lf 1466419) (lf 711652310450946072) (lf 1466419) (lf 1466419)) (node (lf 99740291179273090748661770) (lf 14161084424) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608430249) (lf 1062942977796046890) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1237015) (lf 3178869) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 918828887084204060) (lf 101717107859607) (lf 101717107859607)) (node (lf 5436465225) (lf 116011630624828) (lf 5436465225) (lf 5436465225)) (node (lf 7449944145) (lf 1044942878038360132) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 11074117765) (lf 14020088513050675347548) (lf 11074117765) (lf 11074117765)) (node (lf 303139) (lf 94564442800163) (lf 303139) (lf 303139)) (node (lf 35738356211743) (lf 9298023791147809767454) (lf 35738356211743) (lf 35738356211743)) (node (lf 119311240331416) (lf 1044912086343712780) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 11476885643) (lf 3424537) (lf 11476885643) (lf 11476885643)) (node (lf 7181131819) (lf 927820693310242832) (lf 7181131819) (lf 7181131819)) (node (lf 8412670172895966150788) (lf 9371810780636921724982) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 104464611000356) (lf 1925315) (lf 1925315))) (node (node (lf 79724190736521) (lf 3408201) (lf 79724190736521) (lf 79724190736521)) (node (lf 6863008549520194945170) (lf 7822239225953552613400) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100344827939109294114947084) (lf 14161182740) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 15973417070) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671546503) (lf 3473789) (lf 10671546503) (lf 10671546503)) (node (lf 101717107974297) (lf 837769590141796380) (lf 101717107974297) (lf 101717107974297)) (node (lf 114912724066449) (lf 78074452492296) (lf 114912724066449) (lf 114912724066449)) (node (lf 8389566579) (lf 1071986461069115452) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 13355835527) (lf 14093884494345342271550) (lf 13355835527) (lf 13355835527)) (node (lf 95119098552453) (lf 107214598307894) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691405495) (lf 819747497601056808) (lf 106115691405495) (lf 106115691405495)) (node (lf 1827019) (lf 114358739402766) (lf 1827019) (lf 1827019))) (node (node (lf 81000833945388945089052676) (lf 3178789) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59927477723179) (lf 7527109330774125920272) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535120437257) (lf 954865382027067450) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 1062939679261163556) (lf 16443580645) (lf 16443580645))) (node (node (lf 12013707411) (lf 3539279) (lf 12013707411) (lf 12013707411)) (node (lf 11363464594523139899412) (lf 9371900836136794882072) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 130306960629901) (lf 14966669354) (lf 130306960629901) (lf 130306960629901)) (node (lf 110016824868412175078228012) (lf 129755526299716) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14563877013) (lf 107212048171024) (lf 14563877013) (lf 14563877013)) (node (lf 67624059232307) (lf 900825483422728220) (lf 67624059232307) (lf 67624059232307)) (node (lf 134705007239381) (lf 130851011411976) (lf 134705007239381) (lf 134705007239381)) (lf 139104664330421)))) (node (node (node (node (lf 1335429) (lf 1144050111280365750) (lf 1335429) (lf 1335429)) (node (lf 10478164980977407000588) (lf 107214597963804) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738222026805) (lf 1135020364117164060) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827033) (lf 90169349013516) (lf 1827033) (lf 1827033))) (node (node (lf 92919001325703) (lf 3260675) (lf 92919001325703) (lf 92919001325703)) (node (lf 819747502366670982) (lf 112156629106755) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 21475369022) (lf 900814489917128748) (lf 21475369022) (lf 21475369022)) (node (lf 8389369885) (lf 97866467393556) (lf 8389369885) (lf 8389369885))) (node (node (lf 5301739535) (lf 3391797) (lf 5301739535) (lf 5301739535)) (node (lf 7449436199) (lf 837753097467166744) (lf 7449436199) (lf 7449436199)) (node (lf 128107668971721) (lf 1135017065582428232) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911047) (lf 104465013653546) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108257235091) (lf 3178861) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437260579116744491030) (lf 864783491727163420) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 131405532684431) (lf 16376389748) (lf 131405532684431) (lf 131405532684431)) (node (lf 909391) (lf 104465953177660) (lf 909391) (lf 909391)))) (node (node (node (lf 4630585349) (lf 17114833147) (lf 4630585349) (lf 4630585349)) (node (lf 12819095695) (lf 810737553727979550) (lf 12819095695) (lf 12819095695)) (node (lf 68723570810925) (lf 6863008537417445982238) (lf 68723570810925) (lf 68723570810925)) (node (lf 5973385289) (lf 127552744914956) (lf 5973385289) (lf 5973385289))) (node (node (lf 7379454317793767399558) (lf 3244301) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 101716168319113) (lf 6641512492847125954576) (lf 101716168319113) (lf 101716168319113)) (node (lf 125907840344261) (lf 900818887963639860) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332622901328) (lf 855765297222090772) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 927828394321764490) (lf 3375425) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 63225878470707) (lf 7822194189957278826520) (lf 63225878470707) (lf 63225878470707)) (node (lf 15772278987) (lf 122604673794056) (lf 15772278987) (lf 15772278987)) (node (lf 1049465172316979368) (lf 12349489202) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3691192343) (lf 3408249) (lf 3691192343) (lf 3691192343)) (node (lf 135802505322675) (lf 1135001672419213340) (lf 135802505322675) (lf 135802505322675)) (node (lf 5436448841) (lf 129749620514876) (lf 5436448841) (lf 5436448841)) (node (lf 202317522370640) (lf 1071984267011932264) (lf 202317522370640) (lf 202317522370640)))) (node (node (node (lf 13221798021) (lf 14020088509751603462204) (lf 13221798021) (lf 13221798021)) (node (lf 1351843) (lf 837768497676632116) (lf 1351843) (lf 1351843)) (node (lf 69823350956063) (lf 927828391100006430) (lf 69823350956063) (lf 69823350956063)) (node (lf 761883) (lf 8781505939988143390732) (lf 761883) (lf 761883))) (node (node (lf 15944059559947) (lf 3375389) (lf 15944059559947) (lf 15944059559947)) (node (lf 129204227498123) (lf 1143993478645252112) (lf 129204227498123) (lf 129204227498123)) (node (lf 6912860231) (lf 954863183003811894) (lf 6912860231) (lf 6912860231)) (node (lf 8929278100447367282850) (lf 129753378816036) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114908697059465) (lf 3539273) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929061901273685835922) (lf 837753100017549336) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 130306155323595) (lf 116008409333780) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943787) (lf 13959299132) (lf 16040943787) (lf 16040943787))) (node (node (lf 1261021641035644936) (lf 3383707) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115288703145) (lf 954863182198259740) (lf 106115288703145) (lf 106115288703145)) (node (lf 696403) (lf 738665109706276872) (lf 696403) (lf 696403)) (node (lf 8389566549) (lf 8560226103384309628990) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1122313) (lf 17114816703) (lf 1122313) (lf 1122313)) (node (lf 99517413499013) (lf 102261024383034) (lf 99517413499013) (lf 99517413499013)) (node (lf 140200686117047) (lf 7379535391378320605224) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056403) (lf 134149948997646) (lf 2056403) (lf 2056403))) (node (node (lf 95117487743115) (lf 3326245) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403915789) (lf 7600923328666862616592) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485877828) (lf 7600959383852160712768) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676933) (lf 11140562982) (lf 15906676933) (lf 15906676933))) (node (node (lf 7748434236364146507923) (lf 3473749) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025331) (lf 774706000279355420) (lf 134702591025331) (lf 134702591025331)) (node (lf 8707854109071898132620) (lf 679996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590605) (lf 129756331606096) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14563877001) (lf 810737553325326360) (lf 14563877001) (lf 14563877001)) (node (lf 94905178124558541550665754) (lf 105559559241756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134704470204565) (lf 855785093397463048) (lf 134704470204565) (lf 134704470204565)) (lf 1135041812513849524)))) (node (node (node (node (lf 1335431) (lf 1693418338862825560) (lf 1335431) (lf 1335431)) (node (lf 10478164998020038557708) (lf 107215269134364) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 33539064504365) (lf 1144030862041055260) (lf 33539064504365) (lf 33539064504365)) (node (lf 1728711) (lf 91268860657676) (lf 1728711) (lf 1728711))) (node (node (lf 110510650499205) (lf 3326211) (lf 110510650499205) (lf 110510650499205)) (node (lf 1035927981061849222) (lf 113262784675918) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1581241) (lf 9298113870836938735660) (lf 1581241) (lf 1581241)) (node (lf 138553297895628) (lf 114359142055956) (lf 138553297895628) (lf 138553297895628))) (node (node (lf 5301723143) (lf 3408183) (lf 5301723143) (lf 5301723143)) (node (lf 4228177935) (lf 927825091356753944) (lf 4228177935) (lf 4228177935)) (node (lf 8560262142083443769540) (lf 1135019264605683788) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 129753781469226) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136316053) (lf 3285391) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512784544503480342) (lf 954855485616750620) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8781650092566125265038) (lf 12348809276) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144045712696983758) (lf 130854232637500) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 2483200005) (lf 17114816755) (lf 2483200005) (lf 2483200005)) (node (lf 12953313433) (lf 86867861594142) (lf 12953313433) (lf 12953313433)) (node (lf 95509714816837451367415836) (lf 7084387480700872769566) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 794713) (lf 101164465487884) (lf 794713) (lf 794713))) (node (node (lf 5033287691) (lf 3457297) (lf 5033287691) (lf 5033287691)) (node (lf 1044936279962468516) (lf 756683904920027152) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 125908377247941) (lf 9298113875234985246772) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 91270471270436) (lf 1990885) (lf 1990885))) (node (node (lf 9346855575561) (lf 3506497) (lf 9346855575561) (lf 9346855575561)) (node (lf 100617462112403) (lf 7379508360984463310872) (lf 100617462112403) (lf 100617462112403)) (node (lf 1679437) (lf 116007872462860) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 127555295051826) (lf 1925227) (lf 1925227))) (node (node (lf 3691241495) (lf 3506553) (lf 3691241495) (lf 3691241495)) (node (lf 7010591510958326464662) (lf 864790088797028380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5436448785) (lf 1044957721847988286) (lf 5436448785) (lf 5436448785)) (node (lf 7852679219) (lf 936856480001851452) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2617319431) (lf 16980549869) (lf 2617319431) (lf 2617319431)) (node (lf 1351717) (lf 98966986031156) (lf 1351717) (lf 1351717)) (node (lf 4228341791) (lf 1144001175227203614) (lf 4228341791) (lf 4228341791)) (node (lf 1007691) (lf 90169483231246) (lf 1007691) (lf 1007691))) (node (node (lf 15944059559941) (lf 3490077) (lf 15944059559941) (lf 15944059559941)) (node (lf 1053936882281627786) (lf 9297915697060171284496) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15503843527) (lf 7600923351756606799930) (lf 15503843527) (lf 15503843527)) (node (lf 7047258149) (lf 801730897652367396) (lf 7047258149) (lf 7047258149))) (node (node (lf 14026940557) (lf 3440973) (lf 14026940557) (lf 14026940557)) (node (lf 64325524299827) (lf 864774697781821464) (lf 64325524299827) (lf 64325524299827)) (node (lf 130305886871693) (lf 14161313828) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 16375513148) (lf 1941613) (lf 1941613))) (node (node (lf 1261056275853262856) (lf 3506559) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 864792845495992472) (lf 864793387331960860) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1990867) (lf 97865662087176) (lf 1990867) (lf 1990867)) (lf 7852433461))) (node (node (node (lf 40133852274697) (lf 140204578889919) (lf 40133852274697) (lf 40133852274697)) (node (lf 8412490009117514285188) (lf 927847087293972544) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200551866527) (lf 7527172394363048755240) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056347) (lf 855761998687207438) (lf 2056347) (lf 2056347))) (node (node (lf 112709673787525) (lf 3162411) (lf 112709673787525) (lf 112709673787525)) (node (lf 95119232770189) (lf 7600977371862391160848) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135754527527676485861384) (lf 9298077853035035983936) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15369543845) (lf 129753513033766) (lf 15369543845) (lf 15369543845))) (node (node (lf 15944596496389) (lf 3424599) (lf 15944596496389) (lf 15944596496389)) (node (lf 101716973625493) (lf 864777994168942620) (lf 101716973625493) (lf 101716973625493)) (node (lf 100949364644900102929465414) (lf 14161526846) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135037413930598604) (lf 130857453863016) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 2080612379) (lf 83569326448664) (lf 2080612379) (lf 2080612379)) (node (lf 105015911276715) (lf 927851479636181020) (lf 105015911276715) (lf 105015911276715)) (node (lf 9002984002601856041108) (lf 936823494652952584) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2023543))))) (node (node (node (node (node (lf 90117) (lf 7986896951) (lf 90117) (lf 90117)) (node (lf 12550660251) (lf 89620801110044) (lf 12550660251) (lf 12550660251)) (node (lf 138001260109995) (lf 927853678659469340) (lf 138001260109995) (lf 138001260109995)) (node (lf 680007) (lf 8560145008904202862600) (lf 680007) (lf 680007))) (node (node (lf 79791760605864921497911300) (lf 17047716032) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3691307015) (lf 107215269396544) (lf 3691307015) (lf 3691307015)) (node (lf 1144019871287656606) (lf 1134999473396383784) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 8389402717) (lf 90169885884436) (lf 8389402717) (lf 8389402717))) (node (node (lf 7527046280383705464964) (lf 3408175) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129753983303844) (lf 1134986279256850448) (lf 129753983303844) (lf 129753983303844)) (node (lf 114912455614601) (lf 954868680561950784) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 855775192826740774) (lf 7449927719) (lf 7449927719))) (node (node (lf 46731190509573) (lf 3318163) (lf 46731190509573) (lf 46731190509573)) (node (lf 1098979476296319140) (lf 86867861291036) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 114912858300559) (lf 14966980688) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135037413527748780) (lf 855785096216035378) (lf 1135037413527748780) (lf 1135037413527748780)))) (node (node (node (lf 1335443) (lf 8389615723) (lf 1335443) (lf 1335443)) (node (lf 10551960982613777367054) (lf 116561319460892) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 68723570860061) (lf 7084306415907579953182) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826967) (lf 8707628891700623392780) (lf 1826967) (lf 1826967))) (node (node (lf 110511187435657) (lf 3178761) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112224777) (lf 138549404860512) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663171) (lf 7084387492795500675124) (lf 1663171) (lf 1663171)) (node (lf 1827023) (lf 801722101559345172) (lf 1827023) (lf 1827023))) (node (node (lf 113809185431687) (lf 3391803) (lf 113809185431687) (lf 113809185431687)) (node (lf 1360147563424301070) (lf 6641539518842936737816) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 8560262142083443753096) (lf 1135023662652194900) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 860201) (lf 855777391849996330) (lf 860201) (lf 860201))) (node (node (lf 7822230218758660702340) (lf 3482023) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669491) (lf 837764092583575580) (lf 135802102669491) (lf 135802102669491)) (node (lf 5436465229) (lf 127558315606120) (lf 5436465229) (lf 5436465229)) (node (lf 1144045712696983758) (lf 1071961177267748926) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 11074084997) (lf 9372081034555501134010) (lf 11074084997) (lf 11074084997)) (node (lf 12886196376) (lf 92365419733032) (lf 12886196376) (lf 12886196376)) (node (lf 35738356244511) (lf 7600923336363444011038) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564368585) (lf 855760899175579660) (lf 14564368585) (lf 14564368585))) (node (node (lf 10403045515) (lf 3293461) (lf 10403045515) (lf 10403045515)) (node (lf 1400875) (lf 864770297587531792) (lf 1400875) (lf 1400875)) (node (lf 7822338331541218279556) (lf 9371783759039157452854) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 8707628904894762926116) (lf 1892547) (lf 1892547))) (node (node (lf 1225023080250851340) (lf 3260741) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 133603213631667) (lf 9297969744653746339864) (lf 133603213631667) (lf 133603213631667)) (node (lf 100344827939109294114947140) (lf 116010825924622) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7181262891) (lf 13960151120) (lf 7181262891) (lf 7181262891))) (node (node (lf 12282175639) (lf 3391869) (lf 12282175639) (lf 12282175639)) (node (lf 9076653868811560468630) (lf 98962489376796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 114912858317001) (lf 1099008065611399276) (lf 114912858317001) (lf 114912858317001)) (node (lf 16846315699) (lf 1062977062656868412) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 13355786375) (lf 14093884496544902529118) (lf 13355786375) (lf 13355786375)) (node (lf 88255274414891845003001860) (lf 100062001020963) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216672799) (lf 810740298346299432) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810635) (lf 9529950222) (lf 1810635) (lf 1810635))) (node (node (lf 42333143932933) (lf 3473695) (lf 42333143932933) (lf 42333143932933)) (node (lf 24741897609229) (lf 819734303461523472) (lf 24741897609229) (lf 24741897609229)) (node (lf 40136939708425) (lf 900822186498523194) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 1098979475154960420) (lf 7852564517) (lf 7852564517))) (node (node (lf 82814444134824463330082835) (lf 3440975) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64325524299813) (lf 927825092565123096) (lf 64325524299813) (lf 64325524299813)) (node (lf 130306155323533) (lf 14161330214) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389500973) (lf 134153170223166) (lf 8389500973) (lf 8389500973))) (node (node (lf 12416393367) (lf 79171279937552) (lf 12416393367) (lf 12416393367)) (node (lf 34638710399019) (lf 102261024309276) (lf 34638710399019) (lf 34638710399019)) (node (lf 102762089264516544363790356) (lf 114358336749576) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 134706483601589)))) (node (node (node (node (lf 1106053) (lf 17114783975) (lf 1106053) (lf 1106053)) (node (lf 33537050976269) (lf 98966985670684) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126004372998013082) (lf 1144026463994478620) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 974871) (lf 81373255860236) (lf 974871) (lf 974871))) (node (node (lf 84122371432583) (lf 3187075) (lf 84122371432583) (lf 84122371432583)) (node (lf 127005875314855) (lf 109957605818435) (lf 127005875314855) (lf 127005875314855)) (node (lf 175926223028284) (lf 819749696624312364) (lf 175926223028284) (lf 175926223028284)) (node (lf 6241820701) (lf 9002749779680795328532) (lf 6241820701) (lf 6241820701))) (node (node (lf 1171471) (lf 3162419) (lf 1171471) (lf 1171471)) (node (lf 129753983254668) (lf 774702701744455704) (lf 129753983254668) (lf 129753983254668)) (node (lf 128107668906181) (lf 918844281589432392) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 97867943788586) (lf 15638257863) (lf 15638257863))) (node (node (lf 83418980840616371454885892) (lf 3260771) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1098979476296204436) (lf 810740295393411100) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 131405532717255) (lf 15839518828) (lf 131405532717255) (lf 131405532717255)) (node (lf 8523735143) (lf 1062947375842558002) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 872488965) (lf 8523833403) (lf 872488965) (lf 872488965)) (node (lf 12819095707) (lf 138551552344092) (lf 12819095707) (lf 12819095707)) (node (lf 68723839311917) (lf 774706003769131038) (lf 68723839311917) (lf 68723839311917)) (node (lf 9076798002143725928598) (lf 104463000387596) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 7379382255801213173892) (lf 3326217) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 139646433230915) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681115941660810297348) (lf 7600923348458071916596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 436900847076180048) (lf 855785094202769428) (lf 436900847076180048) (lf 436900847076180048))) (node (node (lf 711647915559436422) (lf 3277117) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 32439284441139) (lf 756688306724732952) (lf 32439284441139) (lf 32439284441139)) (node (lf 13893214411) (lf 14966390792) (lf 13893214411) (lf 13893214411)) (node (lf 128108474212521) (lf 8707718980185845383210) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1677910035) (lf 3309941) (lf 1677910035) (lf 1677910035)) (node (lf 135802102669479) (lf 927836086473162780) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510223439) (lf 122608700391484) (lf 6510223439) (lf 6510223439)) (node (lf 7315726417) (lf 1044949475108126800) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 13221601413) (lf 14020088513050675347516) (lf 13221601413) (lf 13221601413)) (node (lf 319523) (lf 94568939520044) (lf 319523) (lf 319523)) (node (lf 69823350956087) (lf 9371810767442782191646) (lf 69823350956087) (lf 69823350956087)) (node (lf 761939) (lf 1062926485121630220) (lf 761939) (lf 761939))) (node (node (lf 13624500363) (lf 3473689) (lf 13624500363) (lf 13624500363)) (node (lf 90068884532266470469812234) (lf 954842291477118992) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1630279) (lf 900819987475267638) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 107763145932836) (lf 1925283) (lf 1925283))) (node (node (lf 9731956877) (lf 3424585) (lf 9731956877) (lf 9731956877)) (node (lf 8929061901273753084066) (lf 819738701508034584) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 100344827939107644646129676) (lf 14966489108) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726059) (lf 16376070260) (lf 15906726059) (lf 15906726059))) (node (node (lf 12282224791) (lf 3506557) (lf 12282224791) (lf 12282224791)) (node (lf 106115288719529) (lf 864791188308672540) (lf 106115288719529) (lf 106115288719529)) (node (lf 114912791199888) (lf 81372987424776) (lf 114912791199888) (lf 114912791199888)) (node (lf 7852679253) (lf 1099008059235991612) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 11208417415) (lf 115457101795695841518534718) (lf 11208417415) (lf 11208417415)) (node (lf 125905692598437) (lf 864793393975787578) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691405471) (lf 9297978760649094119464) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056415) (lf 127552879132686) (lf 2056415) (lf 2056415))) (node (node (lf 81000834017453136398098442) (lf 3227941) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59926403964941) (lf 837748701971038224) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933166948361) (lf 1135009369001033786) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241477) (lf 1098968476816998436) (lf 15638241477) (lf 15638241477))) (node (node (lf 10403111059) (lf 3375445) (lf 10403111059) (lf 10403111059)) (node (lf 11363716799950764785684) (lf 1134990677303361560) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8707854109071898132676) (lf 14161428530) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 130855037943876) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 101715094446217) (lf 1144021517400522768) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638576115755) (lf 918839882200645660) (lf 34638576115755) (lf 34638576115755)) (node (lf 121510599237781) (lf 134149546344456) (lf 121510599237781) (lf 121510599237781)) (lf 134705544077493)))) (node (node (node (node (lf 1597573) (lf 1693418338862825560) (lf 1597573) (lf 1597573)) (node (lf 10478164998020038606868) (lf 102265520603164) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35738222026797) (lf 1144027563506122780) (lf 35738222026797) (lf 35738222026797)) (node (lf 1777863) (lf 738667308729532428) (lf 1777863) (lf 1777863))) (node (node (lf 110511187370119) (lf 3285391) (lf 110511187370119) (lf 110511187370119)) (node (lf 1035927981128999074) (lf 112163273048140) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 21475369020) (lf 918828888426643500) (lf 21475369020) (lf 21475369020)) (node (lf 14832804045) (lf 12349243412) (lf 14832804045) (lf 14832804045))) (node (node (lf 2080497675) (lf 3424565) (lf 2080497675) (lf 2080497675)) (node (lf 4228210703) (lf 864774695634042904) (lf 4228210703) (lf 4228210703)) (node (lf 119311039013001) (lf 1144024264971386952) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911015) (lf 107763548586026) (lf 16040911015) (lf 16040911015))) (node (node (lf 117110136283283) (lf 3244397) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512784544503578662) (lf 900812289282998300) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8781650092566125297862) (lf 116010422599730) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735119) (lf 114361557975100) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 1409392645) (lf 16980599027) (lf 1409392645) (lf 1409392645)) (node (lf 105014032031887) (lf 864780749256523806) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570810909) (lf 7084369466302363254814) (lf 68723570810909) (lf 68723570810909)) (node (lf 729173) (lf 129751768203276) (lf 729173) (lf 729173))) (node (node (lf 7379454317793767399556) (lf 3375377) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128105521160357) (lf 7526956208386795044880) (lf 128105521160357) (lf 128105521160357)) (node (lf 112713432342661) (lf 918833286473154612) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 1071938082557100052) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 927828394321764486) (lf 3408193) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 92487031301390908245950482) (lf 774702705234247704) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 13893197963) (lf 950340894631034892) (lf 13893197963) (lf 13893197963)) (node (lf 1049465172316979368) (lf 11945869362) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2080563219) (lf 3424633) (lf 2080563219) (lf 2080563219)) (node (lf 100617327796375) (lf 1144008871808172060) (lf 100617327796375) (lf 100617327796375)) (node (lf 44535388905489) (lf 129756532932668) (lf 44535388905489) (lf 44535388905489)) (node (lf 202317522337872) (lf 1044939574134423612) (lf 202317522337872) (lf 202317522337872)))) (node (node (node (lf 7231862348606289805445) (lf 16980599029) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368227) (lf 864790095440904244) (lf 1368227) (lf 1368227)) (node (lf 4228341815) (lf 954849988864278558) (lf 4228341815) (lf 4228341815)) (node (lf 1007711) (lf 8707800028486463782924) (lf 1007711) (lf 1007711))) (node (node (lf 24740957888523) (lf 3391773) (lf 24740957888523) (lf 24740957888523)) (node (lf 129205167022219) (lf 6198817656675055681552) (lf 129205167022219) (lf 129205167022219)) (node (lf 13893181639) (lf 1135007169977778230) (lf 13893181639) (lf 13893181639)) (node (lf 1876069) (lf 130852890460196) (lf 1876069) (lf 1876069))) (node (node (lf 14026940559) (lf 3244363) (lf 14026940559) (lf 14026940559)) (node (lf 1482805) (lf 7527136356769936703512) (lf 1482805) (lf 1482805)) (node (lf 114912724082829) (lf 1044951121959649300) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846250155) (lf 15570108476) (lf 16846250155) (lf 16846250155))) (node (node (lf 10330573011789929414664) (lf 3408255) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115288703129) (lf 100062001020956) (lf 106115288703129) (lf 106115288703129)) (node (lf 679955) (lf 9002749773083725561864) (lf 679955) (lf 679955)) (lf 8389566517))) (node (node (node (lf 40133852209159) (lf 17114783983) (lf 40133852209159) (lf 40133852209159)) (node (lf 125906229502117) (lf 107214866743354) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200686117023) (lf 837761896110571560) (lf 140200686117023) (lf 140200686117023)) (node (lf 1728667) (lf 801718803024461838) (lf 1728667) (lf 1728667))) (node (node (lf 112709673787531) (lf 3162407) (lf 112709673787531) (lf 112709673787531)) (node (lf 59927477723149) (lf 864770299735310352) (lf 59927477723149) (lf 59927477723149)) (node (lf 99135164195684672269221896) (lf 900825485033406528) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676901) (lf 104464745218086) (lf 15906676901) (lf 15906676901))) (node (node (lf 1220629) (lf 3490133) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 810734797835190300) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707854107422429315212) (lf 1728572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590573) (lf 130855843250256) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14564139161) (lf 819744752580083736) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550600218) (lf 1135012667535654940) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003002018649834406084) (lf 936849886690279432) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1103514964915290292)))) (node (node (node (node (lf 1597575) (lf 206716105719896) (lf 1597575) (lf 1597575)) (node (lf 1302559) (lf 109964249595932) (lf 1302559) (lf 1302559)) (node (lf 33539064504349) (lf 138546787385372) (lf 33539064504349) (lf 33539064504349)) (node (lf 2023635) (lf 8560036924712169029644) (lf 2023635) (lf 2023635))) (node (node (lf 92919001325701) (lf 3350935) (lf 92919001325701) (lf 92919001325701)) (node (lf 1384489) (lf 116554675683363) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 1135001672419639340) (lf 565315) (lf 565315)) (node (lf 794719) (lf 127553281785876) (lf 794719) (lf 794719))) (node (node (lf 5301854223) (lf 3424567) (lf 5301854223) (lf 5301854223)) (node (lf 7449600039) (lf 954846689523630104) (lf 7449600039) (lf 7449600039)) (node (lf 7969930299079227113608) (lf 1144026463994642508) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 134151828045866) (lf 1908841) (lf 1908841))) (node (node (lf 117110136283269) (lf 3375473) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730988573316399126) (lf 92365419511836) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8781650092016033906830) (lf 122608298688574) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139654017663206) (lf 134152767569980) (lf 139654017663206) (lf 139654017663206)))) (node (node (node (lf 4630683653) (lf 17114816747) (lf 4630683653) (lf 4630683653)) (node (lf 12953313425) (lf 107212987695134) (lf 12953313425) (lf 12953313425)) (node (lf 95509714830349899516968988) (lf 837756398552432670) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6510288921) (lf 855785093665898508) (lf 6510288921) (lf 6510288921))) (node (node (lf 9597722763) (lf 3490065) (lf 9597722763) (lf 9597722763)) (node (lf 1044928033423917192) (lf 774698303697944592) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 117111747289221) (lf 1135006070466150452) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 7674593222366639472676) (lf 1876163) (lf 1876163))) (node (node (lf 44531361898509) (lf 3522881) (lf 44531361898509) (lf 44531361898509)) (node (lf 133602945179827) (lf 7527082313574408159256) (lf 133602945179827) (lf 133602945179827)) (node (lf 59928820162635) (lf 950367282910494732) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449976939) (lf 129754318340146) (lf 7449976939) (lf 7449976939))) (node (node (lf 3691175943) (lf 3539321) (lf 3691175943) (lf 3691175943)) (node (lf 9076653869361651925158) (lf 900818886352863260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510223433) (lf 1071972722542493758) (lf 6510223433) (lf 6510223433)) (node (lf 16577896691) (lf 1044942872669356092) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4764852231) (lf 16980549853) (lf 4764852231) (lf 4764852231)) (node (lf 29140078370853) (lf 98962489499700) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341883) (lf 774711501327269928) (lf 8523341883) (lf 8523341883)) (node (lf 614427) (lf 7674593210272011567118) (lf 614427) (lf 614427))) (node (node (lf 24740957921293) (lf 3522845) (lf 24740957921293) (lf 24740957921293)) (node (lf 8633913990596238000266) (lf 9371702673355143708688) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893165191) (lf 864793389479493690) (lf 13893165191) (lf 13893165191)) (node (lf 7852630117) (lf 9002812838871671652388) (lf 7852630117) (lf 7852630117))) (node (node (lf 14026940553) (lf 3457357) (lf 14026940553) (lf 14026940553)) (node (lf 29140480991253) (lf 9371810764144247308312) (lf 29140480991253) (lf 29140480991253)) (node (lf 130306155323589) (lf 14966620196) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742797) (lf 114361960628286) (lf 7315742797) (lf 7315742797))) (node (node (lf 1261056275853246472) (lf 3539327) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 864792845495894168) (lf 900822184887795740) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1728659) (lf 12349145096) (lf 1728659) (lf 1728659)) (lf 68727329169461))) (node (node (node (lf 40134926016521) (lf 9408965512754617893054) (lf 40134926016521) (lf 40134926016521)) (node (lf 8412526037914533249156) (lf 954870336271843392) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140200551833759) (lf 900812290893873192) (lf 140200551833759) (lf 140200551833759)) (node (lf 9224371956932425629850) (lf 1044913185855340558) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 112711552868493) (lf 3375405) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125925) (lf 918813495263854608) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614661) (lf 9371864829330008408128) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 7010564480006927826982) (lf 1892455) (lf 1892455))) (node (node (lf 29139004497941) (lf 3490135) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025317) (lf 900806791724777500) (lf 134702591025317) (lf 134702591025317)) (node (lf 100948774286038799349235726) (lf 14966833214) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135037413930598572) (lf 134155988795496) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3959660571) (lf 89620398997528) (lf 3959660571) (lf 3959660571)) (node (lf 105015911276699) (lf 954873077803057180) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003002017000365523092) (lf 1044909887320457224) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 974963))))) (node (node (node (node (node (lf 90119) (lf 8523800631) (lf 90119) (lf 90119)) (node (lf 12550627475) (lf 107212987154460) (lf 12550627475) (lf 12550627475)) (node (lf 855786745484361882) (lf 954875276826345500) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 679959) (lf 8560226073697495678984) (lf 679959) (lf 679959))) (node (node (lf 79791760605869319544422404) (lf 2080960) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6912663591) (lf 1144019869408149568) (lf 6912663591) (lf 6912663591)) (node (lf 1144019321196298398) (lf 1144006672785342504) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 6510321693) (lf 6567779561946705330196) (lf 6510321693) (lf 6510321693))) (node (node (lf 918828891648401546) (lf 3440943) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1062944631225090188) (lf 1143993478645809168) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311039013061) (lf 9298113881832055013440) (lf 119311039013061) (lf 119311039013061)) (node (lf 6912794663) (lf 8560145025396877279270) (lf 6912794663) (lf 6912794663))) (node (node (lf 46732801187861) (lf 3514795) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098979476296319124) (lf 1134993975837704220) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 131405666967751) (lf 15570985064) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 1044936280565940274) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1597587) (lf 8389615675) (lf 1597587) (lf 1597587)) (node (lf 86441664369572064459407374) (lf 10939531292) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738221977645) (lf 756691605259616286) (lf 35738221977645) (lf 35738221977645)) (node (lf 2023623) (lf 97865930522636) (lf 2023623) (lf 2023623))) (node (node (lf 110512261177481) (lf 3211529) (lf 110512261177481) (lf 110512261177481)) (node (lf 1333122667058085896) (lf 138551552344160) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1613893) (lf 837768493180338228) (lf 1613893) (lf 1613893)) (node (lf 2089183) (lf 7010564470111323176980) (lf 2089183) (lf 2089183))) (node (node (lf 113810124972175) (lf 3506491) (lf 113810124972175) (lf 113810124972175)) (node (lf 1360147564766511118) (lf 7084261376612771282968) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 1663051) (lf 1144030862041153620) (lf 1663051) (lf 1663051)) (node (lf 7047028777) (lf 936842186350624810) (lf 7047028777) (lf 7047028777))) (node (node (lf 954862087049461892) (lf 3506545) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091751) (lf 864785690750451740) (lf 105015777091751) (lf 105015777091751)) (node (lf 44535523155985) (lf 129756533555308) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449976937) (lf 1098982775032021054) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 13221568645) (lf 2072701) (lf 13221568645) (lf 13221568645)) (node (lf 12886196368) (lf 107213658783784) (lf 12886196368) (lf 12886196368)) (node (lf 69823350956091) (lf 7822284265248361283614) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564368537) (lf 882782497342455820) (lf 14564368537) (lf 14564368537))) (node (node (lf 11476787339) (lf 3375385) (lf 11476787339) (lf 11476787339)) (node (lf 3959791659) (lf 900799095143366672) (lf 3959791659) (lf 3959791659)) (node (lf 8412634141899923931268) (lf 7527136373262611120182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 12349374500) (lf 1892515) (lf 1892515))) (node (node (lf 1225023080250851336) (lf 3293509) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 133602945163411) (lf 9371756720948718764056) (lf 133602945163411) (lf 133602945163411)) (node (lf 100344237589254090412032012) (lf 122607895691278) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 15570763880) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671546515) (lf 3416479) (lf 10671546515) (lf 10671546515)) (node (lf 106115288719541) (lf 1135006070465789980) (lf 106115288719541) (lf 106115288719541)) (node (lf 114912858316945) (lf 76974940848136) (lf 114912858316945) (lf 114912858316945)) (node (lf 9224480056519836713138) (lf 1071984262045827132) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 10134610055) (lf 14093884496544902398014) (lf 10134610055) (lf 10134610055)) (node (lf 88255274414894044026257412) (lf 100066497658934) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341855) (lf 9297969753449839362088) (lf 8523341855) (lf 8523341855)) (node (lf 2056413) (lf 104463134605326) (lf 2056413) (lf 2056413))) (node (node (lf 42334217805837) (lf 3490079) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403964965) (lf 9371765723749927010320) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259986953) (lf 918836585008037946) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 855774093315112996) (lf 6778560549) (lf 6778560549))) (node (node (lf 10134659219) (lf 3457359) (lf 10134659219) (lf 10134659219)) (node (lf 64325524299797) (lf 954846690329395224) (lf 64325524299797) (lf 64325524299797)) (node (lf 130306960629957) (lf 116010826121254) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315497005) (lf 114362363281476) (lf 7315497005) (lf 7315497005))) (node (node (lf 10268876937) (lf 89619862126608) (lf 10268876937) (lf 10268876937)) (node (lf 33539064487979) (lf 1135009369000722460) (lf 33539064487979) (lf 33539064487979)) (node (lf 102762974726248130400632852) (lf 127552476479496) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664461525)))) (node (node (node (node (lf 1138821) (lf 17114783927) (lf 1138821) (lf 1138821)) (node (lf 51131384569869) (lf 107214463729692) (lf 51131384569869) (lf 51131384569869)) (node (lf 1126002723126591642) (lf 954876376337989660) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 103367511432038938879508502) (lf 9002677717688710758412) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 92918464454791) (lf 3195139) (lf 92918464454791) (lf 92918464454791)) (node (lf 127004935774343) (lf 109964249792584) (lf 127004935774343) (lf 127004935774343)) (node (lf 175926223028284) (lf 837764095133827116) (lf 175926223028284) (lf 175926223028284)) (node (lf 8389369933) (lf 91269397528596) (lf 8389369933) (lf 8389369933))) (node (node (lf 2080514063) (lf 3277107) (lf 2080514063) (lf 2080514063)) (node (lf 4228210727) (lf 810731499300290584) (lf 4228210727) (lf 4228210727)) (node (lf 119310502109321) (lf 927851480844189768) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 12349423658) (lf 15638257831) (lf 15638257831))) (node (node (lf 83418980840616371656237060) (lf 3309923) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1499191) (lf 819747494782369820) (lf 1499191) (lf 1499191)) (node (lf 113813078204559) (lf 15973638254) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523735119) (lf 1098976173398392882) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 1409359877) (lf 8255332411) (lf 1409359877) (lf 1409359877)) (node (lf 10671546511) (lf 139648916504604) (lf 10671546511) (lf 10671546511)) (node (lf 68723839311901) (lf 7084360459103108497438) (lf 68723839311901) (lf 68723839311901)) (node (lf 1777753) (lf 107761535320076) (lf 1777753) (lf 1777753))) (node (node (lf 7379454313395251101828) (lf 3178765) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 139651063988320) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681115943859833552900) (lf 864790090944610356) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 53332622934104) (lf 1044936278552674324) (lf 53332622934104) (lf 53332622934104))) (node (node (lf 7600770206283894702214) (lf 3244351) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 32439150206995) (lf 9297915701458217795608) (lf 32439150206995) (lf 32439150206995)) (node (lf 15772262603) (lf 950357387037261832) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542600) (lf 8781505956480817807402) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2080579607) (lf 3252619) (lf 2080579607) (lf 2080579607)) (node (lf 105015642841255) (lf 954857684640038940) (lf 105015642841255) (lf 105015642841255)) (node (lf 53331750412305) (lf 127557509644348) (lf 53331750412305) (lf 53331750412305)) (node (lf 1657385143260479568) (lf 1098992670636671056) (lf 1657385143260479568) (lf 1657385143260479568)))) (node (node (node (lf 11074183301) (lf 14020088513050675216444) (lf 11074183301) (lf 11074183301)) (node (lf 352291) (lf 94564442988588) (lf 352291) (lf 352291)) (node (lf 4362592287) (lf 900806793335734302) (lf 4362592287) (lf 4362592287)) (node (lf 761931) (lf 8560145011103226118156) (lf 761931) (lf 761931))) (node (node (lf 7453250302387237781643) (lf 3490073) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102815948431499) (lf 79171279880208) (lf 102815948431499) (lf 102815948431499)) (node (lf 5302198343) (lf 918834385984782390) (lf 5302198343) (lf 5302198343)) (node (lf 1990851) (lf 114360215797796) (lf 1990851) (lf 1990851))) (node (node (lf 114908697059469) (lf 3457353) (lf 114908697059469) (lf 114908697059469)) (node (lf 8929043885775664726162) (lf 9297978751853001097240) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344827939109294114897932) (lf 950357387842568212) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846282987) (lf 12751192124) (lf 16846282987) (lf 16846282987))) (node (node (lf 12282159239) (lf 3539325) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719513) (lf 900819985864507420) (lf 106115288719513) (lf 106115288719513)) (node (lf 114912791167120) (lf 90169080578056) (lf 114912791167120) (lf 114912791167120)) (node (lf 7852679221) (lf 7674728344649111994430) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 13356032135) (lf 17114816759) (lf 13356032135) (lf 13356032135)) (node (lf 99517145063557) (lf 102261024309283) (lf 99517145063557) (lf 99517145063557)) (node (lf 140200686117051) (lf 9371765736944066543656) (lf 140200686117051) (lf 140200686117051)) (node (lf 1826971) (lf 129751902421006) (lf 1826971) (lf 1826971))) (node (node (lf 81000834017453136196747268) (lf 3260709) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 33538124849165) (lf 7379562399781945344016) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729259970569) (lf 1144016568389992506) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 8560226089090658467876) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013723795) (lf 3391829) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 1143997876692320280) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117504253868195217548) (lf 1728696) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639725) (lf 134153572876356) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 119309428007061) (lf 89620398440472) (lf 119309428007061) (lf 119309428007061)) (node (lf 94902964506261946789871642) (lf 927847081589604380) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 134704738771141) (lf 801715504489578504) (lf 134704738771141) (lf 134704738771141)) (lf 1135041812513980628)))) (node (node (node (node (lf 1138823) (lf 206716105818216) (lf 1138823) (lf 1138823)) (node (lf 10478164998020038606860) (lf 107214866432028) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35738222026781) (lf 116554675683356) (lf 35738222026781) (lf 35738222026781)) (node (lf 2023641) (lf 7674584201973245181964) (lf 2023641) (lf 2023641))) (node (node (lf 110512261111943) (lf 3293443) (lf 110512261111943) (lf 110512261111943)) (node (lf 1035920284480454790) (lf 113256140750883) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12953575609) (lf 927836087681400876) (lf 12953575609) (lf 12953575609)) (node (lf 16980353237) (lf 9932603412) (lf 16980353237) (lf 16980353237))) (node (node (lf 5301723147) (lf 3506485) (lf 5301723147) (lf 5301723147)) (node (lf 7449600043) (lf 900803493189877784) (lf 7449600043) (lf 7449600043)) (node (lf 128107132035209) (lf 927853679867445324) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 114360618450986) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516071190661) (lf 3260781) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512784544503578646) (lf 918826688060915740) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8191291231262545068174) (lf 950363986925699122) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485263) (lf 127555697705020) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 2483134469) (lf 16980599019) (lf 2483134469) (lf 2483134469)) (node (lf 8191210140077751713934) (lf 86867861331998) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570745373) (lf 819742000042917918) (lf 68723570745373) (lf 68723570745373)) (node (lf 5973385241) (lf 130851279847436) (lf 5973385241) (lf 5973385241))) (node (node (lf 1006739467) (lf 3408145) (lf 1006739467) (lf 1006739467)) (node (lf 128104447385737) (lf 684626314640162832) (lf 128104447385737) (lf 128104447385737)) (node (lf 125908377215173) (lf 927840485727911988) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 1098959680723976212) (lf 1892581) (lf 1892581))) (node (node (lf 927828394254614662) (lf 3440961) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 92487031319405306755432466) (lf 6715425574329711493144) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15772246155) (lf 14161117196) (lf 15772246155) (lf 15772246155)) (node (lf 128108541313192) (lf 107764085456946) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 3691175955) (lf 3449251) (lf 3691175955) (lf 3691175955)) (node (lf 105015642742935) (lf 819754091852234780) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510223437) (lf 134154579509308) (lf 6510223437) (lf 6510223437)) (node (lf 202317388120144) (lf 1062953972912341052) (lf 202317388120144) (lf 202317388120144)))) (node (node (node (lf 1105927) (lf 16980599021) (lf 1105927) (lf 1105927)) (node (lf 1400995) (lf 954862087988478004) (lf 1400995) (lf 1400995)) (node (lf 34638576148511) (lf 9298113863140357341214) (lf 34638576148511) (lf 34638576148511)) (node (lf 680011) (lf 8707908114877520871436) (lf 680011) (lf 680011))) (node (node (lf 42333143932939) (lf 3440925) (lf 42333143932939) (lf 42333143932939)) (node (lf 837764100167843978) (lf 711647912404434960) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15503794375) (lf 1144014369366736950) (lf 15503794375) (lf 15503794375)) (node (lf 7852597349) (lf 134151425392676) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731940489) (lf 3342667) (lf 9731940489) (lf 9731940489)) (node (lf 33538661834789) (lf 7600923333064909127704) (lf 33538661834789) (lf 33538661834789)) (node (lf 130305886871749) (lf 1062965520469164052) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 15838576700) (lf 15772246187) (lf 15772246187))) (node (node (lf 1261056275853262868) (lf 3441023) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 101716973658265) (lf 1135007169977434140) (lf 101716973658265) (lf 101716973658265)) (node (lf 1745107) (lf 91268592222216) (lf 1745107) (lf 1745107)) (lf 7852564565))) (node (node (node (lf 13745036271621) (lf 17114783935) (lf 13745036271621) (lf 13745036271621)) (node (lf 6641602578041397330052) (lf 900827140743299136) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 105015911309471) (lf 9297996775047603634216) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056395) (lf 855785093800116238) (lf 2056395) (lf 2056395))) (node (node (lf 112711552835723) (lf 3457321) (lf 112711552835723) (lf 112711552835723)) (node (lf 11068316684945203691532) (lf 7527172381168909221904) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 99135754527523827993837576) (lf 7600977398250670227520) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443547845) (lf 114360350015526) (lf 16443547845) (lf 16443547845))) (node (node (lf 15944596496403) (lf 3539285) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702322573477) (lf 819741997224149020) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707854109071898083468) (lf 778300) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307497500845) (lf 134154378182736) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7969822186296669536392) (lf 864780748853870616) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 94905178115550791936065562) (lf 1144019866924613660) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8117540287063797563540) (lf 1044936277747367944) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9298262528114529304756)))) (node (node (node (node (lf 1204363) (lf 206715971502168) (lf 1204363) (lf 1204363)) (node (lf 10551960965571011592206) (lf 112163272884252) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 68723570860085) (lf 139646433230876) (lf 68723570860085) (lf 68723570860085)) (node (lf 1728663) (lf 93467883945996) (lf 1728663) (lf 1728663))) (node (node (lf 110511187370117) (lf 3482023) (lf 110511187370117) (lf 110511187370117)) (node (lf 22542605918217) (lf 116559172075604) (lf 22542605918217) (lf 22542605918217)) (node (lf 581699) (lf 1144008871808598060) (lf 581699) (lf 581699)) (node (lf 778319) (lf 129752305074196) (lf 778319) (lf 778319))) (node (node (lf 87420906365067) (lf 3506487) (lf 87420906365067) (lf 87420906365067)) (node (lf 7449403407) (lf 83569326391320) (lf 7449403407) (lf 7449403407)) (node (lf 8560226109437932765320) (lf 954876377143345230) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 860263) (lf 8707664936990316838954) (lf 860263) (lf 860263))) (node (node (lf 810731505810817156) (lf 3408241) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091763) (lf 1134999473395925020) (lf 105015777091763) (lf 105015777091763)) (node (lf 1712209) (lf 116011631575108) (lf 1712209) (lf 1712209)) (node (lf 131407344877774) (lf 882809992917844030) (lf 131407344877774) (lf 131407344877774)))) (node (node (node (lf 4630814725) (lf 17114816699) (lf 4630814725) (lf 4630814725)) (node (lf 12953264273) (lf 864783498371137576) (lf 12953264273) (lf 12953264273)) (node (lf 1564735) (lf 9371783745845017919518) (lf 1564735) (lf 1564735)) (node (lf 729161) (lf 936849886958714892) (lf 729161) (lf 729161))) (node (node (lf 10403029131) (lf 3358995) (lf 10403029131) (lf 10403029131)) (node (lf 8560118005452542083208) (lf 810727101253779472) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 125907840311429) (lf 1144013269855109172) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876131) (lf 93469494558756) (lf 1876131) (lf 1876131))) (node (node (lf 44531361898505) (lf 3547567) (lf 44531361898505) (lf 44531361898505)) (node (lf 102816485367955) (lf 7600869289869380583448) (lf 102816485367955) (lf 102816485367955)) (node (lf 59928820162629) (lf 1062965519932293132) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742795) (lf 1507388) (lf 7315742795) (lf 7315742795))) (node (node (lf 10268893331) (lf 3187075) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651925142) (lf 918833285130780700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53331750363153) (lf 1071979319612260414) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846332147) (lf 1044949469739221052) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 9597689991) (lf 16980484317) (lf 9597689991) (lf 9597689991)) (node (lf 88253503491431971867082756) (lf 107214464090164) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216705567) (lf 6862999535715749363752) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007643) (lf 93468018163726) (lf 1007643) (lf 1007643))) (node (node (lf 42333143965709) (lf 3359007) (lf 42333143965709) (lf 42333143965709)) (node (lf 1053944578863022218) (lf 774698307187736592) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15503777927) (lf 9298023806540972556346) (lf 15503777927) (lf 15503777927)) (node (lf 7315693637) (lf 101166076100644) (lf 7315693637) (lf 7315693637))) (node (node (lf 936828446616682632) (lf 3490125) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987412517) (lf 7600959361861928157208) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912724033677) (lf 950357388916310052) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501029) (lf 127556100358206) (lf 8389501029) (lf 8389501029))) (node (node (lf 10268893333) (lf 89619861569552) (lf 10268893333) (lf 10268893333)) (node (lf 864792845361676440) (lf 918836583665713180) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1744981) (lf 9127297032) (lf 1744981) (lf 1744981)) (lf 112434676543674628493180980))) (node (node (node (lf 40134926082057) (lf 17114833089) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526040113556504708) (lf 105559559241763) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 864796144299327646) (lf 918826689403387944) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1810525) (lf 1098956382189092878) (lf 1810525) (lf 1810525))) (node (node (lf 112711552835717) (lf 3391789) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125901) (lf 9298077826646756917264) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147973) (lf 7822347334334842257472) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 855785095410728998) (lf 7047274567) (lf 7047274567))) (node (node (lf 46731190542357) (lf 3359067) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025301) (lf 918821190502694940) (lf 134702591025301) (lf 134702591025301)) (node (lf 100949364644900102929465358) (lf 14161576004) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1067481769849749676) (lf 130857722298476) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3959676955) (lf 83569326710808) (lf 3959676955) (lf 3959676955)) (node (lf 105015911211163) (lf 109957605818396) (lf 105015911211163) (lf 105015911211163)) (node (lf 729159) (lf 1098953083654209544) (lf 729159) (lf 729159)) (lf 1040503))))) (node (node (node (node (node (lf 155659) (lf 17114783987) (lf 155659) (lf 155659)) (node (lf 12550627467) (lf 92369915805724) (lf 12550627467) (lf 12550627467)) (node (lf 1126004372998078634) (lf 112156629106716) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 974919) (lf 78074720927756) (lf 974919) (lf 974919))) (node (node (lf 79791760605869320014209030) (lf 2064576) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 88859811120682653817520134) (lf 1144021520621748288) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581121) (lf 810742497369554988) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 828752501322055700) (lf 6241820749) (lf 6241820749))) (node (node (lf 918828891447050372) (lf 3457327) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 129753983303820) (lf 711652306021744664) (lf 129753983303820) (lf 129753983303820)) (node (lf 128107132035269) (lf 1135012667535917120) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 8560226090190170095654) (lf 16040927463) (lf 16040927463))) (node (node (lf 83417800140907063963435012) (lf 3162467) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002839869819446395028) (lf 1144001175226662940) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 114912858267791) (lf 15571083368) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735147) (lf 1098979476094484530) (lf 8523735147) (lf 8523735147)))) (node (node (node (lf 7158066364012550996100) (lf 8523833459) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10671579287) (lf 13087014940) (lf 10671579287) (lf 10671579287)) (node (lf 35738221977629) (lf 9297915704756752678942) (lf 35738221977629) (lf 35738221977629)) (node (lf 1630359) (lf 12349177868) (lf 1630359) (lf 1630359))) (node (node (lf 110512261243017) (lf 3227913) (lf 110512261243017) (lf 110512261243017)) (node (lf 1333122667058069512) (lf 139646433230883) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 46734412161093) (lf 7379562419573154644020) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826975) (lf 9002812830075578630164) (lf 1826975) (lf 1826975))) (node (node (lf 113810124955787) (lf 3522875) (lf 113810124955787) (lf 113810124955787)) (node (lf 1360147564766478350) (lf 7822131139562495524888) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 5302231115) (lf 1144052852273938528) (lf 5302231115) (lf 5302231115)) (node (lf 7047028777) (lf 1044928579018129450) (lf 7047028777) (lf 7047028777))) (node (node (lf 954862087250813060) (lf 3539313) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 135802505339063) (lf 900814488306286620) (lf 135802505339063) (lf 135802505339063)) (node (lf 53331750412361) (lf 116011227922492) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449976913) (lf 936856486981271620) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 10000375941) (lf 68727329366077) (lf 10000375941) (lf 10000375941)) (node (lf 12886147216) (lf 1144021519011135528) (lf 12886147216) (lf 12886147216)) (node (lf 4362592311) (lf 864777996316704798) (lf 4362592311) (lf 4362592311)) (node (lf 14564270233) (lf 936825693676208140) (lf 14564270233) (lf 14564270233))) (node (node (lf 13624270987) (lf 3408153) (lf 13624270987) (lf 13624270987)) (node (lf 3959775243) (lf 918813493921284112) (lf 3959775243) (lf 3959775243)) (node (lf 8412670170696942895236) (lf 864791190456238134) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 11006345252) (lf 1990891) (lf 1990891))) (node (node (lf 1225023080250834952) (lf 3342661) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 133603213598867) (lf 7084369463003828371480) (lf 133603213598867) (lf 133603213598867)) (node (lf 100344827885064449117683724) (lf 950349691261059092) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846266603) (lf 15839199340) (lf 16846266603) (lf 16846266603))) (node (node (lf 12282159251) (lf 3441021) (lf 12282159251) (lf 12282159251)) (node (lf 101717107974313) (lf 1144013269854748700) (lf 101717107974313) (lf 101717107974313)) (node (lf 114912858284177) (lf 630578718649188360) (lf 114912858284177) (lf 114912858284177)) (node (lf 2007157) (lf 1099005860212703292) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11208351879) (lf 14093884496544365527102) (lf 11208351879) (lf 11208351879)) (node (lf 99517413531813) (lf 100062001127478) (lf 99517413531813) (lf 99517413531813)) (node (lf 96114251527134608856891422) (lf 7084369471799921393704) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 1810587) (lf 107761669537806) (lf 1810587) (lf 1810587))) (node (node (lf 80999653353768227677749252) (lf 3522847) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538124898317) (lf 7084387473004291375120) (lf 33538124898317) (lf 33538124898317)) (node (lf 57729796874309) (lf 927843784262795322) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 936838887815741476) (lf 15906709733) (lf 15906709733))) (node (node (lf 10403094675) (lf 3490127) (lf 10403094675) (lf 10403094675)) (node (lf 64324987297813) (lf 9298113859841822457880) (lf 64324987297813) (lf 64324987297813)) (node (lf 130305886822541) (lf 14161362986) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 127556503011396) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12416393365) (lf 79171280199696) (lf 12416393365) (lf 12416393365)) (node (lf 33539064487963) (lf 1144016568389681180) (lf 33539064487963) (lf 33539064487963)) (node (lf 102762974708232082422267924) (lf 129751499767816) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 139104664461493)))) (node (node (node (node (lf 1204357) (lf 16577781943) (lf 1204357) (lf 1204357)) (node (lf 10478020865789331144716) (lf 100066497314844) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9224227823600260169882) (lf 113256140750876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777875) (lf 6272631652368769122316) (lf 1777875) (lf 1777875))) (node (node (lf 110510650499207) (lf 3252619) (lf 110510650499207) (lf 110510650499207)) (node (lf 127005875298439) (lf 112156629106723) (lf 127005875298439) (lf 127005875298439)) (node (lf 175926223028284) (lf 864785692898099244) (lf 175926223028284) (lf 175926223028284)) (node (lf 6241755165) (lf 93468420816916) (lf 6241755165) (lf 6241755165))) (node (node (lf 43432789811215) (lf 3309875) (lf 43432789811215) (lf 43432789811215)) (node (lf 2886000655) (lf 819738698689249304) (lf 2886000655) (lf 2886000655)) (node (lf 128106595131529) (lf 954873078608461896) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 11408998442) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516071190675) (lf 3342691) (lf 99516071190675) (lf 99516071190675)) (node (lf 30239992635415) (lf 837761893560287260) (lf 30239992635415) (lf 30239992635415)) (node (lf 131405532717199) (lf 16376291444) (lf 131405532717199) (lf 131405532717199)) (node (lf 1040495) (lf 8707718984583891894322) (lf 1040495) (lf 1040495)))) (node (node (node (lf 2483101701) (lf 8255266875) (lf 2483101701) (lf 2483101701)) (node (lf 12819095703) (lf 139651063988252) (lf 12819095703) (lf 12819095703)) (node (lf 33538661785629) (lf 810734800788160542) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510288981) (lf 114358605185036) (lf 6510288981) (lf 6510288981))) (node (node (lf 7379454317793297612932) (lf 3195149) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128105521160359) (lf 684626310076760080) (lf 128105521160359) (lf 128105521160359)) (node (lf 117111747322053) (lf 7527172400960118521908) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332622934096) (lf 1098979474081218580) (lf 53332622934096) (lf 53332622934096))) (node (node (lf 927820697673220230) (lf 3350935) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 32439284424723) (lf 7084324427007554584600) (lf 32439284424723) (lf 32439284424723)) (node (lf 13758980235) (lf 116007604027400) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542568) (lf 8560226092389193351210) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1677910023) (lf 3375481) (lf 1677910023) (lf 1677910023)) (node (lf 105015642841239) (lf 94564442800156) (lf 105015642841239) (lf 105015642841239)) (node (lf 5436465169) (lf 127558314950716) (lf 5436465169) (lf 5436465169)) (node (lf 202317522370664) (lf 1062977067757174888) (lf 202317522370664) (lf 202317522370664)))) (node (node (node (lf 13221666949) (lf 14020088513050138345532) (lf 13221666949) (lf 13221666949)) (node (lf 417827) (lf 107213927219244) (lf 417827) (lf 417827)) (node (lf 8523358271) (lf 918821191845249054) (lf 8523358271) (lf 8523358271)) (node (lf 1007709) (lf 8707718963693170966540) (lf 1007709) (lf 1007709))) (node (node (lf 1155085) (lf 3522841) (lf 1155085) (lf 1155085)) (node (lf 129205167038635) (lf 1134986279256293392) (lf 129205167038635) (lf 129205167038635)) (node (lf 4899528711) (lf 927841585239539766) (lf 4899528711) (lf 4899528711)) (node (lf 1990819) (lf 127554355527716) (lf 1990819) (lf 1990819))) (node (node (lf 9731956873) (lf 3490121) (lf 9731956873) (lf 9731956873)) (node (lf 8929061900174174208146) (lf 7084387477402337886232) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 114912724082885) (lf 122607895740436) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 13153894460) (lf 16040943819) (lf 16040943819))) (node (node (lf 1253401) (lf 3359103) (lf 1253401) (lf 1253401)) (node (lf 101717107875993) (lf 918834384642424860) (lf 101717107875993) (lf 101717107875993)) (node (lf 114912656949392) (lf 6567779555349635563528) (lf 114912656949392) (lf 114912656949392)) (node (lf 8389566565) (lf 8560172060188781084734) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 7305658333200028598407) (lf 17114816751) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125906229469349) (lf 102265520914490) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691372703) (lf 7084387486198430908456) (lf 106115691372703) (lf 106115691372703)) (node (lf 1728715) (lf 130851414065166) (lf 1728715) (lf 1728715))) (node (node (lf 81000834017453136398098436) (lf 3309861) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59927477723173) (lf 7527136352371890192400) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874249) (lf 7527172407557188288576) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 12349390886) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013756563) (lf 3424597) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740181) (lf 756691601501437980) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707800064226900869260) (lf 1827000) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 127557308317776) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12416393353) (lf 107212584484888) (lf 12416393353) (lf 12416393353)) (node (lf 94905178124558541550665770) (lf 954868679756480540) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 134704738771093) (lf 9002812823478508863496) (lf 134704738771093) (lf 134704738771093)) (lf 1135041812513980596)))) (node (node (node (node (lf 1204359) (lf 206716105818200) (lf 1204359) (lf 1204359)) (node (lf 85837127663780156267462668) (lf 105564055535644) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311931) (lf 1135023662652096540) (lf 68723839311931) (lf 68723839311931)) (node (lf 1777815) (lf 8707601870102859120652) (lf 1777815) (lf 1777815))) (node (node (lf 92918464454789) (lf 3318163) (lf 92918464454789) (lf 92918464454789)) (node (lf 8486322021408760414342) (lf 113256140750915) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1581247) (lf 954857685445673004) (lf 1581247) (lf 1581247)) (node (lf 16980353229) (lf 104463537258516) (lf 16980353229) (lf 16980353229))) (node (node (lf 2080497671) (lf 3359031) (lf 2080497671) (lf 2080497671)) (node (lf 7449436175) (lf 918817891967795224) (lf 7449436175) (lf 7449436175)) (node (lf 128107668906121) (lf 954875277631717452) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 127554758180906) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108257235077) (lf 3342701) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512780695877238806) (lf 927833887449874460) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8781650092566125297806) (lf 12348710972) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773452495) (lf 129754720993340) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 4630618117) (lf 16980598971) (lf 4630618117) (lf 4630618117)) (node (lf 10671562897) (lf 89620801650718) (lf 10671562897) (lf 10671562897)) (node (lf 95509714830349899919687724) (lf 9371765731446508404766) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 6510288969) (lf 134149814779916) (lf 6510288969) (lf 6510288969))) (node (node (lf 2885787659) (lf 3440913) (lf 2885787659) (lf 2885787659)) (node (lf 828755251310133384) (lf 711647907975233552) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 117111478853765) (lf 954862083492184116) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 9002866873271107174420) (lf 1925349) (lf 1925349))) (node (node (lf 1187857) (lf 3473729) (lf 1187857) (lf 1187857)) (node (lf 102816619602099) (lf 7084360455804573614104) (lf 102816619602099) (lf 102816619602099)) (node (lf 8634004080183119200394) (lf 14966423564) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108407095464) (lf 114361155321906) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 2080563207) (lf 3473785) (lf 2080563207) (lf 2080563207)) (node (lf 135802505322663) (lf 837768490630152220) (lf 135802505322663) (lf 135802505322663)) (node (lf 53331750395921) (lf 1044951124778221630) (lf 53331750395921) (lf 53331750395921)) (node (lf 1990771) (lf 1098982770468175932) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1006706695) (lf 139105067245805) (lf 1006706695) (lf 1006706695)) (node (lf 1466531) (lf 98962489376803) (lf 1466531) (lf 1466531)) (node (lf 69823216705591) (lf 1134993975838244894) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007699) (lf 81373390077966) (lf 1007699) (lf 1007699))) (node (node (lf 42334217674763) (lf 3473693) (lf 42334217674763) (lf 42334217674763)) (node (lf 1053944578930204834) (lf 756683908678221840) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13490512007) (lf 7379562422871689527354) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 828760198977306660) (lf 7047258181) (lf 7047258181))) (node (node (lf 114908697043081) (lf 3391821) (lf 114908697043081) (lf 114908697043081)) (node (lf 33538661834773) (lf 7822284261949826400280) (lf 33538661834773) (lf 33538661834773)) (node (lf 112713566560397) (lf 1098994317488193556) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 15972810812) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10330573011789929414664) (lf 3473791) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 864792845495992488) (lf 1144014369366392860) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1728707) (lf 93467615510536) (lf 1728707) (lf 1728707)) (lf 7852564533))) (node (node (node (lf 22541666230281) (lf 17114718399) (lf 22541666230281) (lf 22541666230281)) (node (lf 8412526040113757855906) (lf 918841539252813888) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 140200551866551) (lf 864783493874843688) (lf 140200551866551) (lf 140200551866551)) (node (lf 1663131) (lf 1098979473678565390) (lf 1663131) (lf 1663131))) (node (node (lf 95117487743109) (lf 3522857) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068532865973856059404) (lf 900799096754339856) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 99135754527527676485877768) (lf 918839883542921280) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547813) (lf 127554489745446) (lf 16443547813) (lf 16443547813))) (node (node (lf 46731190509587) (lf 3359063) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322573461) (lf 837756396002066460) (lf 134702322573461) (lf 134702322573461)) (node (lf 1695823) (lf 1826876) (lf 1695823) (lf 1695823)) (node (lf 139104127393965) (lf 129757942218856) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1269787) (lf 878307490654584856) (lf 1269787) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 918844280247222300) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9003002018649834406036) (lf 882780298319200264) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1135041811574325428)))) (node (node (node (node (lf 1335435) (lf 2056315) (lf 1335435) (lf 1335435)) (node (lf 10551960982613777399830) (lf 113262784528412) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 33539064438813) (lf 1144052852273938460) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827015) (lf 765688906493804556) (lf 1827015) (lf 1827015))) (node (node (lf 110512261111941) (lf 3514795) (lf 110512261111941) (lf 110512261111941)) (node (lf 57727112241189) (lf 116554675683395) (lf 57727112241189) (lf 57727112241189)) (node (lf 1614019) (lf 819754094670823476) (lf 1614019) (lf 1614019)) (node (lf 1040479) (lf 134150351650836) (lf 1040479) (lf 1040479))) (node (node (lf 113809185431691) (lf 3522871) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449600015) (lf 1134990677302804504) (lf 7449600015) (lf 7449600015)) (node (lf 8560262138234951729288) (lf 1135020364117311566) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 860261) (lf 855785095679164458) (lf 860261) (lf 860261))) (node (node (lf 954846693886673028) (lf 3441009) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107957927) (lf 1144006672784883740) (lf 101717107957927) (lf 101717107957927)) (node (lf 44535523156041) (lf 116012436881488) (lf 44535523156041) (lf 44535523156041)) (node (lf 139654017663182) (lf 936853188446388286) (lf 139654017663182) (lf 139654017663182)))) (node (node (node (lf 9463472261) (lf 16846315707) (lf 9463472261) (lf 9463472261)) (node (lf 105563720712336) (lf 878307491728326696) (lf 105563720712336) (lf 105563720712336)) (node (lf 35738356244535) (lf 7379562407478526738462) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973286937) (lf 1044936278015803404) (lf 5973286937) (lf 5973286937))) (node (node (lf 11476770955) (lf 3178773) (lf 11476770955) (lf 11476770955)) (node (lf 1044936279962468488) (lf 819734300642738192) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 125908377182341) (lf 7084387493895012302902) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925351) (lf 765702100633337892) (lf 1925351) (lf 1925351))) (node (node (lf 44531361882121) (lf 3178821) (lf 44531361882121) (lf 44531361882121)) (node (lf 133603213615283) (lf 7822230218754297856024) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535388872717) (lf 1098994316951322636) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742763) (lf 12752191550) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671562903) (lf 3219847) (lf 10671562903) (lf 10671562903)) (node (lf 9076626847213796245654) (lf 927840484519739420) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5436416017) (lf 1062965523690389572) (lf 5436416017) (lf 5436416017)) (node (lf 16443662515) (lf 1062963868517138492) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 10134560903) (lf 1139548161054703836) (lf 10134560903) (lf 10134560903)) (node (lf 88255274414894044227608610) (lf 1135006073083625524) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228309023) (lf 7084360464600666636328) (lf 4228309023) (lf 4228309023)) (node (lf 104576584825608356753915930) (lf 7674611224670521081870) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 42334217707533) (lf 3408159) (lf 42334217707533) (lf 42334217707533)) (node (lf 1417261) (lf 810727104206766096) (lf 1417261) (lf 1417261)) (node (lf 8486430125394151096454) (lf 9371810782835944980538) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693605) (lf 855785095276511268) (lf 7315693605) (lf 7315693605))) (node (node (lf 1204243) (lf 3359055) (lf 1204243) (lf 1204243)) (node (lf 64324987412501) (lf 900803494800850968) (lf 64324987412501) (lf 64324987412501)) (node (lf 130306960662733) (lf 116009483075620) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315693645) (lf 129755123646526) (lf 7315693645) (lf 7315693645))) (node (node (lf 101715094462613) (lf 107212047613968) (lf 101715094462613) (lf 101715094462613)) (node (lf 1531963) (lf 927843783054671900) (lf 1531963) (lf 1531963)) (node (lf 64327135043605) (lf 104462731952136) (lf 64327135043605) (lf 64327135043605)) (lf 139104664576213))) (node (node (node (lf 79790579942186610048679940) (lf 2081020) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1368103) (lf 105564055797824) (lf 1368103) (lf 1368103)) (node (lf 1144019871287689398) (lf 927833888658145320) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 6510321749) (lf 8560226076996030562318) (lf 6510321749) (lf 6510321749))) (node (node (lf 774698310208405636) (lf 3506477) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739076749) (lf 927820694518611984) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 927847082797678656) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 936849888703545382) (lf 7047274535) (lf 7047274535))) (node (node (lf 46732801155093) (lf 3391835) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 927828389891653660) (lf 134702322458773) (lf 134702322458773)) (node (lf 100949364644900102929432590) (lf 14966882372) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135037413930401964) (lf 134156257230956) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10671579283) (lf 107212585041944) (lf 10671579283) (lf 10671579283)) (node (lf 138001528610987) (lf 1135017065582231580) (lf 138001528610987) (lf 138001528610987)) (node (lf 974937) (lf 7231979435594699227144) (lf 974937) (lf 974937)) (lf 974951))))))
set_option maxRecDepth 524288 in
private def p42161 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20e43e2515d862e3d5a8adc6a5107a11e443d5159824a16528abc5d50d2617da8aac5d50bed454e25785f2a2a31714295856ca29f24e44728220a29b1b9c3bd514b8a4a15ca8a4c5f702e607528a3c5d50be543763a290dca28b05a41a4514383f610541095141a20e231a87cc1f9035a43e410f5007a00e0752059c4d70c5502c6058800b016544fe350810d044544f630086aca2771014103905ea27305f4885c5d1221544de19b8404a26b209420b884ca2670cac7c45131866e1022897c69f0d59443e31a85d1221d247e49e891ea25b27444e7512b866e0ef2894c42d21f5449e34f880508962192892c69f100a118c43251238c761ab2890c865223f273c4e88931091944763c78866a237209488cc6a103720cac22a83f11246271446f821ea22f134c2905115938a270a889c6a1088607f410f5111938e25bc2f2494992da27144a4496f936a25ba887c5e503aa44364b689c5118d442e2f2896f136a235410951098f8e2132472c98511c9441e4e288d2a20b11247f79103891a440646e90ff93a224c287ec1c3101a0ef287dc821109943e610988dd13a22342130c03d04c143de34984af0be943d632081d8a1e702fc82f50f18e2e1c5431550ef8ea21e6a856c2530e2e42b2867c25307ae0eac3158717219d43b636386cb02de0d3a875c6cb0d7e018414a50e9808e041a873c9b921cb261446650e3817e03fa870c6e70e5d437e374872ea1bb1b9c3be50a78e9602fc17e82daa1371c348534109819219ea082c105001a0422475d09b11d5436e3a582d6a19b1bac86650d98e121f041d888751021434612b90d0a1af1bd43f750d58256434e032862a9257266449550d182d20ddc83450cf80da0a52866d0410e59432e06282d8a193095c1b887bf069925164c18944a18f1b9c84350c58d721b1c3be50c3820e317e2ac85690cf5317626a85209717317c62e841517154306023819ca17f1cfc3b450bd8e121b4285dc4d7004d42e636086b90e5d42de24d85df095542d612b86bf0d8e0a6400b8350a167095c00a801d05321b041a850b18c8618aa857c04f0be20692856c06d052d40be027902ea1571d143bd50a9840e081401350a780ce0a62457c9bf115d42964e889aea1471b1c3cd488991120022850c06705b21afc14c509f840a1022841c707210522364468008a13b1bcc3bd509b935a24a284cc7530cf5425e4d689928993127c2b384c8a12b126c37085df0959424e32185f6921715942aa867a919f26f448548a19142233a4d5c6750ae1225e3ee818b112e26aa848c6b3132226f44c3508f80d218aa846c49f0991422e036862a932f019c14a498984a226223c1c2510f05226e44d899691e726f4479508984a2014437c827aa10f1c1c397498f8d66226c4c75085894201a42c8871109bd420e43b879aa1031d1c3a4867aa0ff1b44013828f0da2009c407907d839a0f0283dc01d059a0d3a83cc2510dee1efc13e800f069941de3df87eea0eb002c00682950d7e0b62839c70d0e5d24363a582d89127224c4865071893e014437c84c4a0df21dc44248c3893e014437c84c68313062444bc897118523e64de88f8917f1d2c3be48ad8d2615aa2bac617078115be2ba86630add222e323852081db00cc105849f016e09341f28161059623e444588ad117e03b40c585390bba1322836c8b120d726b44a050698f7e0d3a833c25100a21be413c5065935a23aa831c75501960b6a4c4c6f70f7e0d3c007827c911f223c4c486b2a0c3031482fc75105b11e0e1a4834b001e1ae413e477f8efe1adc3c1505d9166416e4e888dca0b31c1c7fc50578e0e1cb2099c6eb0e5904c60988015026541563df83750fe5414e1b8839d07b141466eb8dd5061a377a827c2bf056e1bb4396504d819619ea825c7bf0dd21fb2824c0c70cf5411e062874b05b92536248889f936626d449a489d936e26e444e889f129a233427b860903ad41164db87379346253239ac7370d6a1cd2808c6a32021410e768853d1d99410628584fd0c5540fe3a8879ca07b35fc6be862aa0770fe41a886c705b940e63a982d8a06f3d143d58f46a06b1d343cc5033881a40c6420883f0da1148e7fe82350402009a28ec5230c261472817c49f0be21bd4264474f90ea22123a6c74f0e9a19ea816c5310cf61d342cd502b8c8e07d2814c9c512d9409e10080cca04b1a2c2f19023842240864b789b511a9407e34286aaa03b109c244501b8a4e151280cc5330b35405e352862b10da19ea43cc6a50c5621e433d4967913e259a80ac3d5033207d2809c6a309a614ac2e18594a023134c2cc500f906e217a806c6470baa12bc34985f50332321c65a8cbb0eee170c805c52b0ad5402641e87c3069d1e863a882dc8f3f1e8435f879ea00f23744e888c4a00b203424050038d4207f44158221200321947ffc8e5130a2762203c1fb08360fc2202c4070cf210127fec1c503fe08d27fdc26b0e560ae27fcc6e90e593fde208848c9feb1dac3b886d09fe73fcc5f18413175d3fce20a842919193fc62dc80dd02853fbe35081f91fc13fb63b687730da13fae21f8fe986560e527f3c0a70a3d3f96195841106d53f8e32088169fc311247ee4fc38f521e9c7e14fdf8d3618bc33f86ac9fbb06e410f4fdb8d36170431d86b09fb302f4060867a9faf05a41a64fd5849209827e9c0470201) (q (ReplayFast.packedGroup 6 0x5cc8aa51c9882a472294ccc8f252a10548d291c8a52f180492f5295a34a2cbc6465293906a20cc36852918b8a15aa947c6670cf2217a4a5c9b512954a3646489b5126a1232945d25b0911236e49e88daa5131a2c0be81d12282450a466c985119a0742943d25d03b14a162238490a393327434f882b23914a0e40d89af139f274434f89cf10c949fe415927ea50327444e7927f88b6447634f911ca4fb20ac34f8457100a2192897d12f24f718042ff9000a4f320ac22b918ea3ef1a7c41587fd103647dc4d7516f8d3645ba93bc1590ad5452e3d685790eb2452a93ac6071035456635384d30b8e4562939c801103549c6322918ca4df033c2a451ef90561a7c8f74c8fa34a323a936c0f9004d178e2e885e2a4d7037410a45f38be6454c25a877ca4d3109c0bd9267a44e124a932c7d9221d498e345926182fa443a8e3c6a1238d497e3508491126224d44e889b511ba26cc10f925d8c16206a92dd1071265246e47089b51236485a74dce9b1c62082c7a9525992be22ca8f2c68f23c9495e3da89b3136a267a91ac68b2469495646e89d1135e206a885c68b2215494e0c2910aa4a3129c278524f809a067a91dc66710bd44ee1af835904252cbe5978b8924764694442844d0d4a07e45258837249e321c7f08c8b101a11dc19b887b227648c2927c1f9084e40748b489350c02182c4da89b319113f8635091c51fc1493647091710731225600489831129468e23b91a2a4971a14924c6a1224546363f4918ca48f081c82fc25520bd491637386d0a48706b40ea45f78baa1a542fb524182f6075291fc2070a5e19ea91ec173042548ee59791a1191d48e619b83829fbb1a842318fdca46f17440b985e4a33f1a848cf52358ba206143ec85e4a4671cdc4655177a2ee26da4b9c98512e5257e4e8895ea46320dc898522f807e03fa486c69f0ffa48ba0edc255121907460ed860103a148be3c787b310d244b44cd522d82e648a2915d1b7126148a632e864f0425489e0ea9225a2da24d2911c6010bfe0e62910c5d10c6606143ec868b0bc9454e2ea9152a43f03742d28142a1ef175487b521b9276124a8bbc7b31343268c4d04b2fa2ee2cbc8d28c2aa3470cdc9054b2f906e11e4101840904ae3a3459791a523460f6c90d521d853a376a90dd0931915468e41b8479234a080c20482571d1a322c597840b0d4a06fc11a80c52142468a90ac4b50be5468e8d18b88a127111c79f4c898e46206a597cc8f106e080c23c840904ae3a3434d8c89165d41862ea86950fd2424a746c80d20c2456a644c4790d4a08dc41b8203081606fc11a80c50812095c64490a117120b641408eef0eaa3bc46b181e70cf63a3434b820b020a38628d1c447234548466ef8ef3053a3b228d1c2811de5466e31a91a2a31b175434a918ca2ef45dc8d28c9ca2ef48448bb92150d3e466c61552158d3e20dc10184090652485419b844f2336321c90cc4271e99485622792191711245e1ca891713a2485290cc7fd0d3e466c64584911262274448b82810725485e1408398a2ef10f434f87fd22ee48564988490a427275c483c9a3120d48469088c8e965f45bc59752118d0a483e31c912ea41b1a5c42f51698d4245a2905c3c921f948262ea918c9387205c1ddc3bb1385481e22181ad240b12348809112a29f1a84086914f091d45ee348817b22f6480e8a081d4a0c320f423b820320c247c2900c82b23ff1174800c69f2001477632091dca3fb1a7c4158415239147ee32086910ba205f43e885e523f346f440b51218d3e44828ccc69b233147de4e889cf23dd47d631c9196a39f17440be91cea3e7066c0c98026a3e31a9c0e58203046947be22d8864a3db1c8427b51eb83f6106c0bd8212a3d3189c31283bca3cf1a5442f51e581ba08428f1c52b0cf5478633b8572a3bf0e2c1cf83888d5b1a6c35651dd83aa439c40b51db830a1a2c3ec910a877727144d843b9877218a41dd51d991b226144e551d78d1605f40d6910ea3ab20943e9841d109945f68be8812a003400410f51d38cca199c20451d18ba2473e3e885e4a39b1c843d951cb882e12328e4c7fd088a44828e3c21f238b440424851c38b1204c28e0c441091946fe23b912aa37b40a44d851bb8d3618e4356c6830d5946e61ca83f112332464491c9c5124542968528394a36f274448b51b59362205a852d0a5122d46ce89689aea36313344bbc9d112ee18328d7c80710161b428d6c65d224917de32285f6927724f449d51ab93ae25964d18964a35305f43e8910e98b701e40ec4b899712316a8d3c44709192e265c491a58d36466a8d1c17d03a945ae350846322d54686350919aa33f117c7ee519d90023fa28cdc63923331a1435651978d361ab2830d0610815465620a9193887e12328c8c3290729463e1958406a31b06642fb518b8c7a4626390881aa30f1a7c232911c8d5318dc2dd86a8a30b049480951838bb219ea8c0c70d0e6145fe7ec8026a2fb181c27b517b82f610cc10951798dda09da8b5c82122d63f728bbc9d1139e1e3c434513d9262274446e913d043d45d63c787b291cf24f44735173872a45c64da891aa2df1a14891516d936a23228b5cfff224945a6881821ea24f24c44e888dd043e1944356444b8896447c89350ffa1fe273a8b3c5890f39459641d88390da1458e023819d22c30074083515f8bb2) (ReplayFast.packedGroup 6 0x204a98ac7590f614c4e415911ca6231e4c434529b8f8e4a6a987c74d0b1e14da986c4d30b294c2e2a087b0a61314bc2b6530783620762982c045098545f6390917ca607185c11a53018dde1dea97fc52d0cf54bf605d8106938b07344e252fb8f8e477297cc69102fa408c8e752f78afe46ac43349498d0e129c4a485e2a5eb15e43d692f392ce26920e2c1c5004d4bc6914884c937f1e444df52ef867205c2976c6f509894bae29585928fef1e442bf47f18fee1ae43f851b58c6a1f4434485e5221e40a430591b4a5d320ac22a9000a5cf200431a85d10fa21a2496489af136225dc81484e30bc14b960e28170a5c71c4c14c52e18e9a1e7296fc5fb20e20e2a96ec3e9125d4b6e44a8978a5b348d447289d925af1e3c43444e589ca25da96ac64322a949768b689570c8249748cd52d38d222094211884ca5a3053c04b8522a0fb0a2483e52b1a3d2146a89ed13d1025452e02886f904f944f630384f0a273190435851298f2215e2893c5270af143e619b83b8a1b7451c850c04f098941ee2958594a0eb1e3c23088688aa3154433d503b911a2292816c4d30a31409602e80630b2921263e38848a03f010402285f4a02b0734801c0630c55274602685f8938b071c01349bf8d3a452a076c35701d917ce2ea85f28d371a6c89349bd8d4243e24dac68b227126ce34d913c913b18fc44e45238d4e148a4d6c5d12049268e34d901e93331a8c816498d84ae40ea4c5c45d2005261e1b292b084c31b9413049858d2244a24c1c2552141260612a90da92ff007c83d497d84aa41d249ec6452029088635082208d631a6c3584333849e0cca19ac24f06690b2e12682ca8953126c25444ab893612aa256c49b0959179e2e885e684bf092412f4265849209922bdc69d0af517962e885e48bc317442f046af8d361aba432c69f10c908963508224843b1a8410e42238d42088a433c69f10cd218e34f886290d71a7c43545818d3a16022bfc69d0afd15e634e85788afb1a742be42638492098a12ec24904b9249e49e892691ef24f447b465f930a197a45ec985117922ee4c288ba91b3261446c494f930a253a453c9ad114d22364df888c92b7268c4ad48b9934622e247ac9a311e918364da860c92af26d44d94913936a244a4a9c9c512a525564e289569223271448848fd938a23f2497c9d112a9058e4e8816292432744490490193a2240244cc92f1131251e49789469153260c45448c1933223024bdc9bd12f522264de88888d67262c359497b930e1aca4bcc98d0d65197e4c0865e92ab25f432f495392fe197a306c9790c1922f64bd860c8a53254c294489992aa14a20b1c8bd02c5002644c80089123224400452cf8ffa47fe41581fd23fd0a1e12582868d531a6c35452cd8372087e350821e8d571a6c35552cb803a0d3a1d0c3710f7e05b41d0834ca2a7190c349915290d31a7c43452c990023f8a90ac6952429451612b9144a12b00ec84a509b84a6426a865c2552195265e1298996a1e70954879504784aa411a82ac6f720a941a612b906893130dd44c4507986ea41e2963c713207d40e612a9038a0331a8c80c500984ae40223d0c2550f4109f6128827c84f7094413d44c1893e1302263c49f098d1f162ec87c482e3176c0b8427784a209da13cc25104f109d61288274852f094c14b429984a60a6216ac25505a90a5612982948527094c149429184a60a422fdc5d50bf517d62ea85f48bf317542fc4537894614da261c49f0985131624f84c48b2b1a8c2ca44df8942137a16ec25505b90b5e12a82d685b7095416d42d984aa0b622cbc6a30b2d164e35185928b331a8c2cc459b8d46166a43dc6a510f50d3e12b834e86a3095c1a8434d84ae0d321a4c25706910d2e12b834a9faf095c7eb51f188ea47c28afc80722bd429e12a90a6a0c709548314ffd8d4e3ff211ac6a704694b1619d86d0a587135431552c189a6171c29052bf8a5615c295ed1b3102d4aee01f80a8a573172428d52b78dd21fb4360872ea56b06c41cc52158baa1f9490a526582fe4992959c6a309a618aa958c3671db94abe23a81cb077944462ef8d8ea12f1f6c8884941a12e2502956c69103f6108c10952538fb6494a8b5c1f922d54aae4e5895d930a2572888c5d10d2210cc88852a992e6272a888c84d030a44424a4c94909e1448e34d9122a54f46f440c51cf8c821a448e752878c8201f43939286a54b147428d86e90e161cba46ec9d111ba467a929c6910866494a951c1f9233d45264008816965f190403e872703b225b6873881a91a726c440948c9a34a25b46478b2f1712323420a91490c5a2ccc3918493126624d44e289b511a626cc46491131036182c87a8c9700fa4a863218c90a293323c5c48b2f12da46946468415092624cc49a89c5136a234c4d988c91666444c64b87230c82175434a881b103a182c3e39148a46b1a840d6821ea2271a2c0be914292db323c5978b89222618b432286470e6a46647f98c970e46124c4998935138a26d44b689b3246a49cc6438c8b07923d1294cc89f09154a5620a8492a2f309448bc5113991e4a5420a81fb25324694889518d8e46497a889cb890e4611042498935136a26cc49889d111ba444c615918d08f63d328c6d18d1e79444e94b9112a31b322c1eb9273231a18cc64b529fa2da076294ed0ff092147268e48c8ca537))) (q (ReplayFast.packedGroup 6 0x498634581b124c151ae0fc9234a8d31d84412884ea8c706e4a3154678a6e19eaa32c8e51239506e08d941b04493ade3ed8eb6a8c711548ce54618d0649e2a2fc65f1395401e0dc900725995076400941ca8bb20ec43d49158bca24541b5545ba0ca22c2a2cc767109d515e1809047061549e63e99278a8ab1f4c3e88cb6a8a7514ca2a8f0f05da3872a2ac2e105c638a2a29cec71c220b9c75e545185c20b947aa544f8d821fcaa26cf591c6e0b9c78d544b809a512637b827ca88f510c232845b18615116390890ca887117c2298461187950ee31c943aa88306b48039234a87f013c846543d8c9e465aa1dc6330c822d92a1cc5110a0218aaa1bc70b0e1218aa21dc8eb087550d637982ff04f9121635386a509092b963fe880115c950ce0d8919ca86306c40ea542f8fb21a1c8fc542d894e178aa15c72124e550a63fe880119a9509e320895722da206c30581d4a84b003416c542385fa076aa10c6510c9e4002a0fc2cf0da1247e48f89daa83b18cc3e8868923f14fee0d891dc922b25cc48a53f9a36649f293cc9c323a924660d8832b08ae201493c891907294af640092bd24f94fb60fd8691084608529f1c5c10d5d4b6631c89a2a50311a419b91d2a27f06e489f492591b224920d3c07703a106860d3800f034148063e888169fbb1c3414c4c998ffa226623292d8911f4b4c88a88de8f0f04344c5462f9fba23944ec8463100a4b5a294d115109901d69f1862f00ea466464b4075a83a2e9464c878710fa4f8c317888f04763f7c56e8c9d0ffa05f434591f90fb201d46438841191901d60fd87fd0d3e2934524817d0d161f2c3ea852903aa07440d581af00ea01e49408211113248044b585e2a50320ac94088d08a5320ac0fd869f0d16174446288c7225a24bc88388630a520842900c0dd01a212a48dac947001146b602480fe911f4f8c0be8ba519321e1c43e868b111e3f7c6158c9d03f206b43fe9333190e480464684690c5e4fac3e385e512d6416c9f6488f878a3f7c6158c9d190e06b49fd478799324f8c8d6878728391e2e06280268f0f2e947ef8c8b26f2200446291b7225a06c443e8c9d24fa3234101846127f114a606e80d10f1a1e2c3c3888f0a512266896868b0ba207ec4158211125e218c06e80d10f1a1e1c44c4983818a260a8d6cba51fbe2ccc6158c8b26f2231482d912d235a21f464e4c998c5e4f8c8da8c99192e1a448cb484188de21028dad1b5283b3f7c5995247866e20f49f0880d080a491c43d509d8e9642728dac17d22de46d464d541ba6b215faa0cc7bf0fe5505e3e3941592ae4b22a09c4a30cf5504608d821ca81f04442bf540d8fa24c6aa05c10d028950262958572a80f01e43909328a27f117c89f54058e4601dc15254038cf6102ca00c75501960b62895c6170c2a11a489553ff83fa4ff622c8220a7f71ff499953f9906e125c9fbd19108114fd648e917111ca4fce4ea91aca7e3080c91853efa36e11841ca53ed88ca48d29f5c33724620e141c18167249d4fa6024827ca7cf1ca439586d0a7cb1d1436853e3a7c62eb24bcc979128a12a29f1cfdf175d4f8619b93df907a10229c1c10f270615f29eec1fd08b248d29edc45f17412cc611d8b708c5f18bc598863b192d18be31a862f16654f6613293d7928e23c29eac7970f2a1b429e9c6f109893f760fc8fdca7a307e410f53cf89be18aa974c1b925d14f3695385e0a797209449753c98c16204a9e3c7f1278b1f6c0c284331d6922f645e89b8a7134e2410e53c392ae206a9e0c10d04414efe3748ff9277b1b043f753bb87e2249e49389cca77314bc2b953b791ce26ea9dac7bd0fdd4ece05d80fea76320f443d4c8f8c4a14825d2cc8f17494ebe2698592a75b16ec35853ab8b6a4ea634086aaa74f1c8c40e52f1a20e445497853a58cb21522261c04b09854e8e02593a18dea131a9cfc4cd224d4e760918026a737131c3788570a733019c14c53978e4e49ca9cad36b10bd42468488768a72719fc31786aaa7230d0c3e2538f8c26189c0fa4899913200229c6c52b0b351fde26687f6a7171be4846504b8702412c1c553898c1215ea9c3cff510bd4e1622a81fd25994e0e32d821ca703134c2e5537f8e8a1df29bec4a50f8e451a9bdc0dd26914d960fc9364a6f306c48cd53778cea217a9bac7070f3947e68fc85e4a6e7225438e8978a6e3012c262532fa65e275a9b7c5792356218a9b6c1cb101a11ec1de5319894a05cc2fa44f38c7e1f1c2fd84a5263213ca9b5c6750ae54da6145880f0e314d9e406847b10f54d96086821ca6c715249b0c95b11ad4d7e4b58975225a236c431865d04214ba60fe92e8a6bb0174055534d8ffa4d329adc01703394d664b288e2816701940595357a52619ea9aac56302054d4e3e39236a6a307549a7c60b102d4d363c68862a6971c6c28f53498d1e441c4aa8211268f196c2a25345808e03fa9a1d2210fb247e29a0cff5267f14b42b5533d90120cec3e2533b8cb2218a99cc09f266f12dc28d5335a0b644b48d6d1ad1fb94cce3ec817f23b94cc63e391549083080c19b91f10812101442090caa65f25942be532d8ffa218a995c10d08ca088c7ff8864a6534c1c8739272a64f080c11a532582fa46d2991c01d03394c8636087eca63f009c977c1c725dd4c76062905ea6374c1c87392c8a63318240ec53178bbe) (q (ReplayFast.packedGroup 6 0x17c426343ed87de19741f649b58c6a26d2428c6330bc9212e425864f10a1570e2d686aeab831a9c12055bf91ce276c98855bd8c9e4922addc64127f249caadcc641100206c493989af236e0e5aa23c38b0dde0e043df87ec9ab735dc6ad82e11ad1510e6bb8d5b05de362a264c04b0de21322661c55b20e1051e0388146986f1a943539447186e510c22c8cc2986f1a943539443288e30daadbc373081156d616a82d7001a56a2ad9c2d90819508e05f9422ab63018405450ff892243fc43455af8d361242ad6c011020d56ae340920eaa1f0124a8755a98d6e09e2ad3c0bf05a9569637695a3809209e2ad0c1550489567e3dc8334ab3b34dcacdd59b1ab5560e01a9582ab370bb46bb55998e1a0e94149559783fa48d2acac6ed056a564e0218278ab230eb41c1558f8106563645488eeab171afc3be5589890e5582ac3c70d21c1561601a80b52b07516c1324d2b9ab634ac1518d86aaff1c3414b557baafe5582ab1c6a50d4e558cab3957aab031c4c149557f893235baabec18f25dd55eeab186a50d4e30e4abcc46519bd44c6336866b226155de386956aaaeb018414a557380c255c6386829498db015c0414c298272015c03f4c21984230a422f8c6c984311942308c20a5d3201497452dd87aa090a1f3c3e725b9516ea2d80e6aadf1a9c122556d8d4a1a9c241556b852a006c3685569904244ba147c28f077d559e22c845b189555963898294aac71a94353844f089a110461e55618d4a2212aafc1370201511e35286a7288d1dbe3b786d0aabb02ec0964481892e1202aadc0c50f4155663fe898aaaaf16b49c955558d461a943cf55538e26265a75bc7231e890e4e0c28eb687230e4c3058390aaa30a8c6ed554f870617c41c0554d806e12a483680e8aa9700bc7ea554980da019c2ca51678e8a1c4c8b355478a1241c2aa2d5451d420d8476b554586ae0d5474355438f7e0d32a6bc03f0292535a1d7c16d075e0d32aa0c7450ef14d5e34b9356aa7f143c3758045098d54f62f2902123c954ee0b380c3004d54e631b86b0aa6f019ca1055359c523b1c1788f54aa670b5c16e80bf061554c602286eb0a1e1312a97c74b0de60bec3be552d8e461c8463d552b85f2012408355298c9e1a043428c0b23671ff48d94f0194d2291439182811e01549e16e8300aa4b29a44ff8a2724c22a82a91c6390d61541e34a869721193c96270872c9dd3004400f80fe9d73189430a851f0a32056c2e54b938e462e4a630c72118c1375675c82a3053e375275cceb91b993b9e37b837b0fe53b0e00781009d833d4c76782e11e2d391e7a98e3105da3b3a711c723171138860f282bc9c2b385477382e31c8d385617382e11c29387e7928e2105da3b02709c38b02d20d42172ce231d86387c1728e129d870baca834e239c963ba41718f289c2f385c17382ed1d85385e71182e11c2d54867c783e31e39547e006801d033d54760058017033d537631c94dcaa3700840098106aa333c7c7c882e71c75545e3908a8caa2b006400d91aeaa273c4476482e11e9954467648f5f05de3d32a87c6f304f1543654685a91531542e06e8146aa131bdc13b4ae9aa12039406d8ae8aa132b0406f8bdcaa0f0bc475f5505809209d2a81c17d1d2554067ec9344a9ff3cc479f94fd87d63c32a7dc633221553e61628ca4a9ef1d4416b4eb985423ae2a7ac01d034953ce7ec949b01fd53c631991daa9df1f6495354ed8de609daa75c04703494e663899398a9d3323410cc0db15d5083e10786510431539e3848810956717042da8ab296732ce435554e58afa538e32686aaa9c305cca5254df90a619eaa6ec5b50d55536e0948127004d536602594d781760402a6ac0bf0201534e31d85bd0d61534612982510575533e02685faa99b013402885f4a9971b0436394c98f3a21eaa63c7070e5a530635b879ca8430a64405871310f54fee0dc88010c72118ca109196a75b255c8b694c0a46718e49d650f78c86454c87b87c702e64fea125c24b049e0e5a32ac6550af1294634186aa89f3095c12a840514a10766320872100f2076491984f8a98b19040ea54078c82501aa60c64129824b22a61c6590af1530694d81d4a7f720049fd54bf8f7e52f637787eea96f451ca5b9154a977080c12054b9a2aa451c0b494b7809e0672a5ac6650cce102a8d9c8172366218aa59d293276952c626985890a4152be8788298a95b1734a5285caa9573ff4a5582350a4619dc26d8594a957189c0e48595295314cc01354a78cee08d2a52c64321ed528e3a48536a943190c290549f9c56082c7a6549d8d7e1cb2a4dc047009617d2a15c641285552669f3872ca92f025c0468026a86b0124a1a4b3d904a213259dc0bb025d2ce635485b50b8216ac59c8b3b1562461459e54958cea15aaa49c46b04061022a48c6170c4e147aa47c4db02461652a46c6c70fe5522e4009278a9130d641ca5487a7ae12a2972c1ff25c9446e0fe841d2235521640b83bb10a151960fc9464a907114c75254818eee15caa3fc1ff0cf5480e90191eaa8fb16242e5547b807e0402a3cc5270af94d0e3199342a8ef061475a546582f6117c8035463a8c651949c25475906e1022a39c205069951c63e1834c838b07240e2541b899a117ca0d546f836206b45ba546d90021ff45eb48bd917a206a8d8c69d23614a9e31992a70bc9) (ReplayFast.packedGroup 6 0x29429052f58f5a4bd44cf8607278524be293895f125e180c89356f18d7a1b3c3f756ef802e0a240e6906907855bb60249660a77b1ad49de56eb9f360d847715545aa8a3b747c0835b1d515ba635d86cd0fdd5b9e8788296ad1b1ad4b4656e58d861b344089624adc71af4362872cadc31aec361872cadbf50dc39655e5856e426c1604faf8d860a527d4c6c309421b2425195e49c7f3ebc71f85411f515b7635e86c50e5d47e631991f8adaf02ecb6b56db88be3352b6cc10d1ce15b5e02e812aa71701449c556d58e465b4e3fe882b08ba4a0ab68d69d19815b3e35b86bf0e5d5b361bc96cb809a09eab64d3f508c60e52127c0a5057d0936126824f07ed5b1e0269668ad8b099c1c54e139c260e0ab61c0bb02555b060b4834ead7f595c5a056bd901e20247f656bb8d7a1b2c3be56b989b618aa995c1ad26555ade148829300d643c2b5ac29500d60ef2b59c9af225a41d2b58c0cb05b95abe26b90b0ad5b1d2c16d56ab811a0a2415b56a984a2095418056a785824f9cb4f454d84ae0d0483f45478a8e19342a656a5ad4a117422a8cd4ad4b33b42318cc08f0f1ff43c356a38fd24b7ab50cf3d06ae3cc2b4fc2c1056e1c347fc569d80ee1c8c994569b85860fd619483f4ad33099c1855697821a3992630c72318c15a560b4836f06995a4e0b48408a3a318cc8e845838b0619eab48c6f304f55a3e3a58778ad1b1afc3bc568b8e960b72b44c6150c2e0ef2b43c4d7012a147ab42c1ad23b95a0e35b86c70fdd5a06087857aacff0174054567d8d6e1b1c3f6567b87720f040e3834eacf359e4181563f857258fc16056798d6e54cab3bc6110cf559d640687a110f559ce3df9648ace31bbc37885faacdf185443d566d8d721b1c3bc53cb8d424f2ab35d11b18e5594e26b8520919b23344dc53a9859a594a2d0c5a1275159a6379827ca00f118c8035667817e040a9cec11f27395996166840aacc71d6418356618dee09eab2fc46508b233b2a0ad415138d1c1637787ec810f0e541cc83350e0a021a9f9c8e127e55976400895722e24b241ca87c706520e12b2dc4db0b3559660b08334acaf1ff4b1556558d46134c85856538512009ab28c271061515d630a8574ac9f117498953818a3e4e0428e564d92420b141fa564b8de250faae2c4d32b89592637b87eeac8f165c2cd84d30b9d59163779541aa8251743bc56438d4a20f4826840aa5bf4b7c8aa56418dde576296fc64325bd58fe0308298ac7b44b48f7548d8d6e5232b1dc251070158e620c9637858a0fca2f9c85f0c8617ca3eac7d50f964b6ab1ac681224558ce37b885eac631d643e3885eac5f0eec40a562d88821e4424587b3134224dab15c1ad23fd50be3c895f925e61ec27dad42f0c163ed287fc7fd0f1e113c87f55f98f2251e28e2c10d089a4714111529783fa110c94b95f8a4af495c40d56298822481a892c3290711401e0d881d5200e231432e912d224957e60fe8443238d4e96427929d8c9e4e927dac68724c9273e3fe84510922471c498865d139d3e3e3e9876110953e2e222929d2bf13cae82d912d0442197488e4f299da2514478c4cc990021ff46644f1d878e099c15b43eb87d63cac7c783e51f690fae1f58f2907c23c721f5c3eb07c63e2ab13c2db0d6e09f2b12c4a10bae18aab11c6810d51588635285d50d2a20c47ec561f81e203dc013561da1c21b9cac5561b867a5862705ce370bbe382ab0cc1bd02e1585e7a78ecb05de3da2b0ac1c100dd584e12b8253077d58467a78f590bbe3a52b07c4d700dd5836290851b1a8b1bac8464d439a8a350c3154b938b7216d42d18afe9443288451180268d672844507802681131c845c9408791261aca000c0870002022240ac8150bfe20729d3c7d90c661c8c8bb93a6a79707f49e5560b87160e043df8350ac13171c986536f8ffa20ac3c6936eac0f104c2455605901a201c1a6542f8c8205fca17556b84a655aaabbc2532aed580e81b8f42a8d31a34a34511983fa4462935c68f24d549060d89240a637190498d56018c824e9a994c641265125263188948a29f11348a755cb87a2572aaffc6e9210d41d64029074a673190c99c53e188ee4f82983c64124e5174e320930682c7174c0b143ef8dea0fbaa95c0bf2a5557f606282d4a2570f1489553f188ea4fc2130c24904c157ee3e086c70d821e743e1887aa8970dfca2552158c864852afcc82b088a4472afbc33f22bd46a634891a8a12f18cc84b512f904211448975103a2060882a54c5990b2e136ca5455c9866e09bc13695c8a163175485845a78b4e13342bc530f8cf6031c98751bf901a46faafac1c3014e24f2031c06309fe137a84bd2530cba425aaf9c2030d4e20dc34b867aabe301e40a255eb893e128436186bb0c8657aaaf7c2d9081557b636186bb0e5d57ae28c851b014a1cbaaeac5c92ba957a624f86cd0d7619142fa914703321fbaaf3d2a9109557963cd859aabc71a04a6e4e1f893e1284323851e9c2b385470f55e188ba2194aefc60b043d577612c82e505de385aaedc3fd0cf55766a998302abaf1a942eb84a12ba32034ae855d5893e128405186470a3537566ea8de51d9e0a7477b55d383f626d2ae8c1c30c55573e20d81fb04253a860bf8ea0ab9b072c1e055cb84ce0b02ae4c3b905120a2c85490310811571e1338382ab8b047c299859487df)))) (q (q (ReplayFast.packedGroup 6 0x14ac2cb58498eee217ac23c7d922913f9e3238fe6928723044a158458bb617641a8576b8a565dac2cd57a1904a1d8cbd05843814e40aa8f1c6a323c54e264af905b0cba19649c444bb897617d29c6c78509964e32c20c10d08ca1e3c192583f81621cd46ea583da94a43448a952fba94a454c0b992fab07718940375383821e4e0ac1cc0712b9545f603c917cb06f14ac2e1982f0ae21e1498a5383a70618242bf583580f63792c19c7d110254ff60fe93fcb06301ec27b582f8a56170c9d7582d8a561e5c8c1582b84420c9448388e2a3071b448189182a9cb238c4b294e4a7fb04349fe58298fb248848de88149ddb0d040b84e059c0a3bb414e8f06b04f107c66d5803b006274a678c5ab19e15d9e8a984af2ecd60963ec913cb04718740e0917eb0431364315581fa86e1cbac0ec04f0a35606e20f8ba4b0331c8c93958179002485ac0ac17d0bc9604e22c8cbeb0231ddc07d9698b01f0044011819c92db1904391896d233560367ec8106b017082c2a35809883e5e3a9a0c6970b9202948a984af0fbe1474394934127cd601e8aa85fb0c8641c2c02c4bb0bf533be2dd85b519dd600e49183f2a11b1bc48465801805e1b7c1315121a2425f6c24657ff82d25ff602681a484bf1b7c12f57fb8d2e403a1f7c04f07dd5fe6144806eafef509c49a543da87a26babfad3fb161d5fcea20865122455fc60b99142afdf17d49769154afdb468c44252838ffa4a0abc4c69701f61ddcbc4576192ae5d82bf5d33d270d586e0c7961aafd33fbc82d89312f8d5f9e8e38c692fcb18048c657e38c8e065cbba543da25a50f2bf0c1c3101a11dcbef93b10d4a20dc2ea86950c8a575c31590a90e22137c2c5867aafbf095c12983c2afbb0f5415e57db9266441c91457d983f205eca2057d78fbe4e42beac7232ed15f4e144960eafa31c8c3d957cfa7aa21eabe6c25704aa101296ac69525a9479e3f491e6ad471a54b5157cb83f25d7abe4c42509255f1e2268490af8b0cdc1c457c382e64ab2be0d48f21515efe2328220af7b1c8c4009273135e46dc90b57bbae5a26c488a8f8eaf73033c10b52178372117c90b57b78de21bbc8a357b58fa6452248dc1b908be246c8cf57b3808e067abd8c96911ce0872bd7d2ad2282490abd6c641100222f21bed4a506fa454abd5d1d9109d41ee2e2907aaf531afc3bd4ce18b7616ac67057a793aa255c4094fcb8ec63f2abd2c72110295e8e3c88324af431084427579f8b9212bc2b650d380d2434abcec7e3267949263419248af371c8466557998d06448a4a4c5b112915e5e02e8026a40318cc90053978c7a4e5abcac72116295e4e247925b04292d360d681b9169950f6a1e911cac370814b0d539ba73615b27f0d28b042511262248fe0af2325ec4d4578f8d1e039410a55a9809202fc17c95a905b15c4eb898220a26b1a243e89134ae471f1c226972309195e363e3934e831305840c4578b897217eabc4c52b0b8a15c2bc3c4492b5d5e1631c8449037256babc1c2cd081906260c4890eaf031e44979577f8dca0992bbec3c7237d5dee06d8214aef3019c0955777a9360402bbac4b7203e526ca668052a74b1d8434880dd0b72085446bc8d711b6256c4e693a4a73f167c9cf5773889a046c8815771aeca40028e8c68923a15dbe3938814aedb16a43d9576b8c3219eabb4d29910295d9e2e492a498f31c8c3908c78936726cc24757658ca2465abb1c7f10cea19949da84b90dde15aabb0c7d910294bce3d992f30afd5d7e22691c6aebb5cb490dd21b13755d6e3ce93b0aeb3267c3d9534f8c024d3ab91d72322d15d5e2c2862aa1af17d486b9154aeab1134110468d8d1a213c32c8542aea7476410a5751a77a5a0c3ce5723926a1804b914881890e220240ec7210c7a255c40e86072315453e0fc914ea27b16c489e510b8c661f64885536381ba4d8c935574f885a4412885c1f9030a109c885574d890e221aba2c4512e8944f634384a70e4244f2ba5c3d52d8931c63918c70ae93099c1c4574783825abab95d72b0cf55d163fe89cf0c022532b99d73328aa32ea961c80f25855d0e692927119795d0617c96669e5704342328f2aae7f407c0fa573d901a11dc9d852978e464a5ab9dc6f1098144f631e913cae73070c1e781f4ac1b134c2e3960cae6f070c05383cf20555cd685d851ea8b31a342159458ae670d4ca2a87d91a455cc63f387e10da1484e9098324a79b18cc9e652518b624942b97c173071549be18183010eb249baa16d071285a131289ec5e112e240a439b89b122795cb63918814929b253440b572b907a590cb94c40b2e4f1d5429b501b8b4a406a8e2c1b923895c9619b95c6ae47255c9a7572189224894a62571f84ce0f6a85dc4a1217550b6378830292931a1c390942d129240a430389b123155c761e3907cae371974996537da0b64f72457c8af114920764ab894b103a4df42785719926a1242b8bc71b05795c563b28548ae2741740a149538216050a301c60312a55c46052970f8dce1cb2b86c3c704ce5aaab85c4132c6d5c263e8884cadef5bdc0135707901621eab82c7e522a95c0e3f2877310bd5c064008641126224d48db895722da0e54964835f03a95bfe2e39010adfb1c842d887b2adf70c7477856f98b46046cafc56f7938a0a24046812309b601bab7ac5a3023608949ac95f8ade7) (q (ReplayFast.packedGroup 6 0x1e947df4fc19f823f143d58fc8a8a33b1ca288f0ea5531f4496992a923a15bae3fe97a72c9d4f6600783509d0f00f49ec84a8930f3a1c4c396ea9daf0d8c76b591b86b23b8ac8ccedd06ba3e02c8bd5cb057264560309420b227024c04e9911804e42a4b32590f8b2204c2c86c6970eee403ac85c2af2afd4cbe0f981e30c553a1674296b690c71e4c088932f10c564264af912d224e181c431586d81360654136986cb0f31a4421a9878b20f07dc44c5905886a5e3ac81c92131f93a263838e890f356406c3e89d924fd63fe22c93baac6f07ec20f9636b1fb20942109636b1f7209421181fb07e12c0624381cf048d2b2e56591f516012b2e580868515950e1e969817306521f1c1c3577d885a20842254f8daefa3e32496d065125963e60368294a8c32004a30581b92764a129ddc82527762132902c4112409480e3c78866834707740b281a2a19f21dc6bc50ad82f6480a84ad01f2fdd41ce07a80fd004d3e36bd8880d2aa60f0a775d7cd107a2034205907d215125e624d89789db71054c0d4ed9ace217ec8aa85670c864dc2753c8770f3d3a8e3868996819b14d43ab8679019914f629e84e909510e8639a86e907420dc43df872f286e190c3f94e8b85be1df2744c6b70e5d0a5e30b83a9052d3a161d490ce9c2f1bb48394297a15a0a5c035862a9c1f07e448d49439c2e250c707836306aa3a9a70bce171d0a3bac1af8ed89d0b0d5c1b28eda9c2f3a1474483591d15383e4a18ea306ba3ad24a1c36706c20d6c7c642e5802a0034054418b85ca385c17982e91c1d035e3dd87c1071100261b385df04921b8424d98f904ca035c0048891128e230484a80e50315035e06980d71286062ac7cc5df093623a447688ef111223044a2818b01aa4252c7bc7b9066563d637183670072098ac6ac03131aa020a62dc1cb2f6219e411a463f8c7e316ac79c6472176009c049851ab1e3017459d58ef878a0cdc87c83bd0e2a265a984c0a30c8e1a4c25794a50b925f8c28d8191217603cc98456c9900a5b224a1c943095963b60b08186b1d7135428f58e986ee3f5ac73c6e90fdd6396298859ab1c7005c00e812eb1c3059c10458dfad1a4382c6ec67f0d021a1460254778fb651dac6dc1f931b3200448d58d794e629a45528a5d223628eac6ad58d04c1634e181885f201e20d416e57bb88661f4cbdd58d1ad220c1c13a58cf8c6618e465b58cd8086632e376827ab193176c2ea81a4b18f108ca3451678ada15cc8b3887b10fd63163df834a844b07f40dc845504495b2e1bf96cab187015c01581390105630606282dcb1570174055800d025d0bc617898aab17f11e4b95c203107a1a94b9558bd8c02182427b58bb840620f48ad931d081562e6a109537039208d2904c64524115dd63219774b16f11a4c5a8337080a0ee41c0838305160a248f987eb0fc60b4c36858b588d257227c3c75305b53b8e7c38f9b06aa3b8ac59c281064d62c63a58747081562be2c9859709b604aac56d05f002a0a52a9ac37b2cc10bc61788e3305da54d2178c2ef05e238a2c55ced11c220bcca9a58a9a1e24f3ac53c75305ad62960bd89bca05b170c8165893a026042cc4952598d0216dc357521f8a4e1694088857d24b2487ac51c1670339624622792d6abe316fcaf857b1901a21ea99dc57f0afa181c99d51ab86820e7c0138269057516b62d698912f6121ae11182210c12182c32d865d0b0246ac43558a1821e07e410e88e31172487ac4fc4ed0951627617d9668b13704dcc2d85bf19e53a1e7548eaf06c63a1a8e5c43f2395432e3a590caa8c318e4a3056b587721b0440496b4b13307341de527b83fa20ac93d86b0a9cb238ca7289650bfa15fabd8c6af0d621934bd856b189320f62afcc5a32bf158661029618a72320249c850b58eaa5ac2859c3ad07f242cc85a82dc9e0357b478055298c7254a2ae4c2512b9154f6345953ca9e71754a7941d98b7e07629a8c64126a14b9e0d892e681db0b9c076512f8d0644baa06c6332819625e0d8917ab12b14b43ab55e183fa44b482d882b2bc160b6352982cb127050c0679836b0f71c4c8775681837261eaae1c10f0b5a570c35886510c9a17f411093592d015de60629778af631804bd858918ca21ababd8c10f2f6215f2aefc5bd2a7114a6294893290cf416c896886710d21974aef588f8dee1fd2c46c3072d220c02c45d44b2d8e217ac44c6ef0fe9621e24c8ec4af175124bc5827cb10b128c24f85728a9b0d0c2a658839042213ac40c5db0bb20d328c0c6ed055a460291ac8c520b648d2b2dc52b2cb532ae8098caa99e316ec678587f88ca5dc2c3ec8e5246b448c3289234ab7b18ec0d68463100a465cade8651200161ee4029000b0f31d8c4275873814e61cac3bc7d725b550f631c943caee356f40d686390ffa5dc2c21c3d5308561d60868142ab8b171cae2574180925d02c39c647292207d2c38c639248561be1338380b0db412c160586b878e0b02c34c7e510bd619e29780ccb0cb1dc49ea57ebafd61f8436887e72fd5504e2eb9412b0c720348ab84b90c2e5f7c8b2586183ca0afac2fd0670df25cdc263585d8b821ac20a3c0cf028d616e2dd85c115d96166388879c8f5b1c843d658578ae615bc29585ccb0ab0244b9c58538bb21fcab0cc3412c3161463cb859aac77095cb1d584f812640aac26c5c53097) (ReplayFast.packedGroup 6 0x481c51d941733c229a2a0bd225232a05cc49a94170bf1387e20a80a31c3e1c6cb165289944e4a248fe8aaca513289c944864713fe679449c9294a513105494489ff2bae29a4882823714754a2624f84a125114d2ecf98e5f33fa67fca4089e8a513444c0be928911aa509c038934aa903289c34581fb082a18cc24f84a3340247f44ff8aad0c8e575c5348801087e2534bc987d1019e037406d8aa51526520452759e1901a6782d00c4152226496c24959ffb3fa289ccfe8aa133fe221a8ecd1d925a567fecf98e5f33fa004c321849f0d2a17d401291470fd206743e3817323fa2ab42eb84a12ba267fc534891112664652cffc5d70942574452e8fe514d167f68d2863930ba277acfdc6472ba167d6cfa9146b3e7287c72f99ef2a2e5434cf98a26b3f316ac35859f78b5258b2bd6c1b12f5967d63f4819ca6df209434e852726dd67ce20a962cadcb06fcb72570b88825c2a456c691104a127c25192d3109e1f443ac88ad154167c634995e8a403175c25086452ba10eee3e8920107764b4acf7ca1f33db16aca9159eb82fa4aa2cf4c82b2699397e50f8a830b56397a62dc47b18b5234e426911511a5397e96c8a189cb7397c72d83111d0157760978234831757740c54ed79dc63b5cc8c59e78712293c1338a44b3cb23648898fdf144d48963209195244a50c2cf1c837319966be32285f4b19b1a9c101941295331914cd74a1f9532469450f42b5856a6332cf0c6a703965892cefc8590ef16776338866b0c55669e3e899a6b3b7107cbbd59d9888233b2680c7911a0145ee320917ab3af1a548a359d582b20412ce9c80d110967461589534b06718c43909832b39f57ec1a659cd8c725aceb5998189fbb0adc7ee82c0b3970a6482759c98d2e478ace3c27f049d64263c69908b373115c40299b924f9668e2dc99a2b2cf05ec2139966b38b405480f80a88c7f01e439085bf231626dc4dc873721ca18face1c17b0d1664ca419c7e1106567067ff9952b37f05f48fc57cb835a5f2acdec6770ad566ee1ee9553078166e648f8fe889cb06c4400930709ca174acdbc93525095e46bc887dc9fd306c47f459b584722e92cd9c80906860ef2cd8c68527c566be0cc85f89937109c7c84bb199362ec2923c46d248d326e8d28c9aa8bf62ec993505d81ba4172848c7b1104e20a484846038f1a180c996536fa8be51a28b0c9c128d1180e9b7860313a5276e0239161033d239e47389db20e966b60fc8c98b357037471e59a9a99a5122c54d08b3151668e0fc810d3345669e0fc89b4a8ff176ca3f58e98f7e63a2cd2c23d1575627e018989eb3470374b8959a181420912ccfd8431921667623883c0b33717242b85101a2023fbaccac459332966667788e63061e3c3a77dc2811df5665e2ad93d2b32b1a4421998a483db07f4c6c41df83da077c3154efb88a63beacc9c021004a0824a0953d98fd21a5483085fb300e4f4c9ec8388a4a707e492951db8836476aa77c1850d1653ba899c43f226545ee0fc81ad22f551060fc9440b32317fc8dc453d8f26487a040c05700621b74274853d027a0202cc7c645228d42de01d90b6b31b1a4ca67598b802a03faacfc1612b3d662602293d28feb1b1c3fa40df980a037c5655987957a1f4c567598585be1dfacc1c2df020966062ef803b112f05843dc835f112d62f660591a51a3518fec5e863eae0306c4b80510984ce0cdc1e384090706207c884597fa0ce17e2cbed3f1110565ee8ea91d9a3b24ab29d6c1b127594cee47389db11c62594087878d2675461eca98fff230d4f5e9eb8260b2f314942c054cf80a2533acbbd5fb069d65d61238245037e4c9aa05c1c50c55088e2df940b021a22cc45b905b129662f41115973879a20341e052f78f264bdaa71c63929c565c68b89222b2df176c959533d9ae6211c6c7483390664cf2cb6c429091564160be85e2a5574aac4275459b20a1974a2c596b8d2247d2cb4c2030cf560563459814b2cf124c91281d0b2cb1f7c41b8fd70811658e3f48886b2c30054080595f8d1605f4108501b8d1e037480d595d89e605cc0e8595b8d2a19eacacc07120555dae34b976ab2af121c4425955813607d2ca9c10d2f7d6546202840b040a550aca7c17323c9653641591ef30eb116c4e989232c6d4f064228886a0bb4f0482e9874b22f099cc8b594b814207d29e0c44d2781273e0d689ceae3345b4b8c5949887a122aca3c6250a353f0e7e1872eb28b19dc33385c9096603e42b653958d2e1ddc9ca54818d2e5202a6cc55d29b1650e2c4879ea0ef1bdc202837520ed607e376981ead971bdcb65594186e64512c9fc25704a60ee2c4fc6d7313d3aee101883d08f2102a702d93f1d760a84702593f84b20a8c702593d8ffa21a2b83c2932b025c1ac9dc6e70ef164e634984af0ad564de3c88326b26b1104b035239b16a48e2c99c7d923f164c6831874b02120b6ac97c17b0fa64d42c96c5cb22a61732c95c0bd020164a612b8255081d649e2ec834eb24b1a1c8fc578182225e02c91c0c7025d31563e987d918a930c62268447088230c2c90cf5d323f3d843d28f5eaf9f4594be74081928e22ac040591d8e6a3deaae8c6a52ba161660e09002af531ad4bd45823acfa4c02bd3c62b0e9a61627e4c1bd3045160e11985829f8b16fc3908f6e9f871c247e0d0410e693efe7e08fc31f7a))) (q (ReplayFast.packedGroup 6 0x6742a87c2ff2a1d032e0659726810f1824043550d8f2a60b2a50c49f30c5521e34b97eaa2fb18f48be54818362597283fd93f20fd17ce34a85f2929318cc4a4492f8d3a24baa17c5a3285d506e1e395c8a82f0144c2f53f78d265e2a9f7c63b2fe54e460dc96c8a6c7081cb21533b8c66611a988c8092fad458604a97d2a2431a4cbcf44ad807a12b2884c2b903de0aea447c88f27091216242829900d6422a4e4c68f1392196c32c97ab24d5272634780dd0a924d8c4ad865d1392213a7dac4292ef53bee41f93909deb0acca9a4e7d8dca521c1304e77809a0de413a4e1f809613242b394a127a5383643b994289771a4c25d4db19dea3b3414f8f6e95673bbc6ed82a11e892a367778ec5053e3d123fac6b70fe9288e5598ab50b722d8250fc27704ea1adc00682da9367110c4d94a0188360cac22a81fd03726294a20864f332127ae1498efa81b31a2c06c81830421114613383d5056d043e228810f110d270e08d975492c70f54ca546038436090a087c451021e21fa29ec3d30d921b3401086c30d7611a487c9281066e57a420287ed2ad6112e19b95c705b1043e30191a508a22a9429e844b0c065d6c10d8a1f0d9a008435d801b047a04b44f4810f12c629741e991a314d206e4c508a9333e21fb44df8e7692c70d4c3e984332dd239f229ec44b0c06114429e8963234a26fe4df8aa492c7258c8d289fe92c7475c4b1498584ce412a4b1ca23154114f6225821b04825d6c4b1853d08da1b24228849f00421b0c35d801b130a1cb4af686432bd6029424c85c902b21de4b4c924705b23f74a5a96e0930b127c25089850c8657ac0ad851e930b5d6c29e846d0c061144bad9417101a4694225860303f2287c4ff8a8d2a1a29a40d687912835258ebad853d08da1144a088615282d22b66ea94808c0711442cfca2b2376289a29ec87f08a35d6c225853d33de167c228821b144e090c0fc85ad089229a22d6d1a3240229748858aa088a3167ccf7844b143e11443c68aac88a32ab43fe845126222764472811b10d5167ecf78a830a7b21f4225853d155a289c3fe81f90b3e08f444c89fe8b3f287c22589e90b5e4cecca9453d90fa112c50f859f0c0608f429e89eb0f2216b2301c53d1401167e43e91a530fe28ba29ec5ab22c1112e301844b33de29ca225d9ef089627fc45684a30bae14f4af9938315262a842cf8a8312c64fc47da8a5c92c7289c4ff9383154205f40098025033e19045349525100206c4a1887c70fb223148b68a5d236e24d42238399072a65b4140832933cd167ecf7844b13fe22b429e8013004a4e0c0cf8a27154205f42cf8a690362080c41b846b08120ca443e8aad0ffa1904a1893ef1189167e9c18aa10946175caf98a93144e004c36680210d764fc411d8a5d0fe627a408087d901ba383229ed9ef144e112c4ff8aa50a7a4c94550453db3de22b4225853d14d2167c24c99ef115a112c29e8a690b3e08ec4f48a1f0042006c09781111cc1167e4ff81b110022a945138203150610b4bbe8aad08f220f422391a7126215ee8db93f68a7b67bc5528a27089627fc32088ad0406287c36686bb08ea47c4085853d04762a0c216859f0af61f1c3f7898527c22ab22cfca27002600940b9819d27c22ab43fe844f224115ee2168691093e17e42fd86430d262a3454984cd0b3e149c2bd896112c6441c88a895722da51649438a4f148a4424c978a5c8a7b387c456444bb3de270c55688ad2eb6287c25185d7046e289c4f4853d33de22b451382372eb608e454189c3155a008400d8821085a112c6d88a68938722b44e1975bb3de180c53956e1a28e0dfc2fa55dd86e60dd42fd55d5add253960ce85faa9030bc45c454178d921b0cbad887ea823127c0098025033a5ba42fc4a23a2de288a9c1c69533c5270e23c82030042006c0df82372bb9212e21687d1109522b65028a1f115a28ea4c2c7fd13862612740c11b1d014dbe0fc82208a7b2a94af9853d15254d36051902aa2c3046c3c9846529ca21aa7e3c11b2f7d3ace0d681f92821387e010801b1b6304bc8f84603943e67b430148ad8c721a142d586aa8f3305cc3e391d88c07287c3c88a270f322a942118691104a180c0fd8a1f0d3a22b455099f11526168c4979160915b289c3cc8aa508461a4430181fb1c3e287c36686bb0ba217743e8936f0fda4b4c54989c120b6257c45696e12a2e3f1a4dfc7d115411e663018e1f143e21f4556882b0f1a4d344eb89d912ca239411e8798915b57543ccc9e90b5e4e0c11c8a3a8c07289c0fd86c91c3e287c24f8013004a1b0c4ff86410c0622b443e8799155a20ac3fe878d269a274c4ea9107205226fc9a5819f154205f4c0a87c71d66107c5279395019e657a4dfc9570c82545c40d48ad943e387c30189ff144e127c2518aa5104a108ccf58aa10d2626fc45689cb11b24fb495680cf02e652b42b648ad944e108c3488825109a22b43e3992c937f2a9424f84a30d921aec4df856b0ada03ec3bd49bf8d2216742e49517151a0564266849f094615cc3ac884f138227244af89a1137d180e51381fb0d921aec54985270b461a3c3018aad10fa2a943bc84230ec236c49b746038d3a20ac301534b8c864a2634a849f00260094cfa85f49cbf199443d4e1f943e67b472f99f32696287c24f8a27082a4a2455086432bd616744428e1f13fe) (q (ReplayFast.packedGroup 6 0x46eca698c9f08aa3d32a69c665107220c441e99d133221fc4a2a8f589f6f108c41c88310cca48f4cc887f11f6d48f6348817332f53156348866518aa05cc95689cd24793156cc887f118aa4c8e8dd8c2e98ab108c62a8eb5030a46ec629523daa4630ba88cc28b0781414600693229f67070cc5483c2907720ec76b4ea184a21be446192c30da1273646d89cd23a9235e348926b0ec2037446b489789aa4cba426c189112e20f442691bb19b52136055883d109a27ae8d28ca4909b06240558691107220c441e881f0cca10cc8dd89eb047230ec3e981f9109a272c46c8973244233a491e999093d746ec2198691107a207c3e9884d1396271c872895716a205ec9a840ab907a27ac0c48ea101562c445f186830d5e170411e8ac093d727ac4668bc293d73ecc750818922363fa423889ea9fd346ec5e949eb93d6062441c8831107a199440699d133221fc420e87d31eb13ece75089eb047206247cdd1bb170527ae055818923762c7241dc1e7128502ae4668bc3119a062441e8ea117c61f4c20e80ab09323e6a055cea11f6611cc46681cf107220ec418883d0cf24ef40558b9b13d608ec71f81cb159a402411a8077001e59fcc60899720a127ae5cd8be306962f4c19589ea815720e441887ef0dd21fc44668ea11f6620f45f18473039e062440f86651fd22f4c406823b1c7e0f2cb778acd20125b0400790d70c862ff4055872100f237d27f4c41d0c8206c4195880108a649e432891b89f673a844668189107220c441e8b8317c6446c20e8bd31fd21fbc37486ef08b211c44378fb30e462e6c1e58fa10f4a3e8a7f4cea1119a2e0c0c4883d17c6446c5e98471083a3ede3e984591f6d3a86466889717e138fe0e58471101a12641de48cda3760626418911903122ffc9198c1a83134464418818933fa2c7c46681a10fe2305c0bf87d91d3d233688c88311d42225c5f98e3f07962e74cfe8b1f1072199432190d702e6306cb1a8c0922a61f1cbb185c9159e01dc46696009c7f20c488c99fd163e1904750880d10e220e441e86750cca306c7ef8c1724662ffc71f93ab181138fea5284af22a65b043f786e90dde0ef48f48617038e435c0ce949b203e15cc28f8c0917fe1c8471f4eaf82fe1f647574ea19062062488c99fd107a20e41a58be517aa0cac7508b1f1836518c5c2889717e608ec5678fe90c86534c5ff4fe99062446441e8be510720d2c5ea8189065667f458f8ea1100206c433290d702e6531446291b708a63fa2750cb1f03425ac47508c16b3ff518c5c259fda23220c444b8bf323b7306c31c823d30ba2b3a88cd1db223208e444b883133e746946835119a3b620c48d28897031267cc88c8d06b297652c1e1511983f220e4418883d103e19944368871223233ac0e183cd08360ef4b60999129e2348acf9c83118ad67c637586e9228d18de31b85bb1345476e8ed916f33e5476e8ed818933e605ec418883d19d667c462b59f582f667c632084592881476ecf98897106245bc68399f322de476c09b99f0a3b720c40c4916f107a33ac23991db1a4607ec20d817b10722c0c43699f519a6072c24c83bd2d823aa2cfad6d7280e231c688910721ee49ac68c59f3906246945b55483830a520a88ccceb18ae334c20d9118b3e320c4cf85121a24264e48a980fb2601476e31a81fb23b567c611d8b02b3df1164cd14189906205865e291a5197500ce0b08033031263dacf6d0f109092496956892531f53afe12d82c51d7d679e4188886b3cb053c15d59e188822e8ace8c1c32d82079c1de59918c8a435acc0c067295d14a62948492b2e71f4c7cd529b8d22207c3329107222a084c94d884cb2a70134c65594b879e3a12ca1c9211261225e418974c805b00b444b59278bb6649ac97c3c903e9646e1188153048964661c58859288d370e1ef90469b7f35546e185df1b7d491612a85d90bae4912c82c66f0baa19849c588c30a0e15c2c80c2550bb2175c3a586f30da149163a59244b1770e7cac058a585722a345c458a18e8a1bbc42c877ab0c7175430c860f211a5cec022852084cb1b8c1325575855655d2c2fc23104851cc62708730b08f138439a582d8566632ac0ac5d50c32183c28f85210aba4e2abfec5d50bb65ff2bf9c04521194f9638385d90bae1b9c9f257eb8e8a1e72bebc04731915f4e0208f08af2f00fc2eb85db01765e5ab3bc5d50bb65eca78cc60f2ced0bae78c82eb1c3a0ba471442eb85e60bac7874f199c663c641738f54af7f09cc1c157ab83f220848c3579f8d6a1adc3cd578b80360084095577d8c8e029c88b4af595ea16e42da8af695eb2bd42e08d0aaef71a8c30c858d0cf54a1e33785929dc7255c8b692869daf3b5cc8c8ee2aeb7005c00e812a9daf646c76b57558dd21fcaac6c02f04ba0216ac68084abb7226c3b45005a00a11f21ffc3ff2bb542f640490bc9e1305a40cf4e0b9c1638b218bc30f062e3c229efc20327bd12ae27684aa887710ec132429788b2640201cc629052d002601c8008ae4f11e4c5d527b888649ea73ec03d1cf930a60158c28adaf1904a1846e18dc26602b64c1c332e5567e31a9904895b1b94256509d85f642721afc35f2b3d59763a2914ca9b30534a6c564382925b5aaf6c635302942de37090b6ab330abcacc55c98f76639a988c83f262145860e691609f533ea408755258086) (ReplayFast.packedGroup 6 0x8c0cf963ab3fb11945b656a188ca3492ad6c01f2b59597ecfe965f08b631626b4d6a11d2534de6bb8d3705ce35a2d05c01d001e041acadc5d532b50d163678809004e0d143e25a0988b6681e2298cd4940305ec5005a058022008c0d24f2d8f1e3cb2d01c01700160692cfed65f18756746162845b1e21669e12d8ec4b32b1914caa45478b62129c2a3597b8ffa600e41582c508b6600c8f759558d2a452ccd499d6b2071a542fd58e7838607d430a83bcb13366a48a35857aee22c32c27c16f0411612618f8e6ca187003c0b790c28e6750dc3995813a1e250dc54657a1803a003c07f57758d2a5dd2a7ac00d29e95d8e35b86b925974b2c16d57538dee4fa2ba7c61d0c360ef2b82c04304e95b2624c82c0a6431ad49905467a0a2628ca33567b86f65422b35c46d0e5e421c40593b0ac731bb4397558b88e25b22a45c5c12a45520e08582c3064551de1618324a8e3454c39a5187a30e0ee29efd0f92e7a0cdc8c3c713230d4f2e101840aa43f1e4490f4ec3803a3b0a9a3c1272031428e36090a2a6471014a38840aa5ef1a5cc2452f1984a119464252ab8c7245228c3c293052a2034c4c4edf809a5b0463ac6b904f531ae415918698cb3b7c1aa8f82984f07ec9dd4a438c864b0a520c1c1309d26f619f87c48f9317243bb856e8e871ddc34b98568dff0d948a4422582224bda02dc05b2376309205cc43f231e650c80e405b80b646ec639405b98ca211410d91bb1736309cba78c7708461a445208a4308aa016c6408225137a2cac0cc888f0f8e4e1405c88df0652248cc7d422594862904ba78c771002108c348845503fa20940dc8173111e1f1c3e487cf044a26bc46288d11382213c9c288df11c2248c8b898fb07e60ca4197873f01722cac2e9930702f24fb41cc80b700b21bf637f92da844b416c490959731f62cac19480b987a60e1202dc80108461a4422a81fd104a06e435085d10c661f4495492d311a64eec0c181771382272c198905b12424f2c4bb8973044a0fcc3a180b900b61bf42f086d725b531968dd8c68984f309c9558c62984f31948dd8c75184e518c6354c65a3763192955cc69190659ac612529b8d264ee2948c647258115262dc87610a9147ae2959290a3ab193c8d951bd83ea06fc122500981ba23644ae934724d5245e22389169f6f45b4a408f0982e65b5a776c6910b7203743b0854924d527c639085bf0f65250636e89f112821da2752d21b10353a460d08f09070530ce16c940105ae081c33d45e7a37a179a618cc311866114c22f8c389867604c6194e3f85ae4d8c16c4c55a61e08d259ec6952e092ce61ea9954936707f44d94a598d224bc2518d43122da66da4f9c47927bd27c636e803709512736062812e936b1b641518fd4922716d458e48cd8d6a562a436c6970ae1213634991e2903f42a44e28eec8fb71a5c2b645498cb61974955854889e7108c0fd93a487271fac8aa41898d2219048bd948b186902ae62a99e7015606244268423107220c4332839304ae0944c0784f3101a11c4bef8e3f0c2e435c3f88943146113ce62a8393015613cc4f8916f14b113ce62a8393301e02ac0c4884d09e6095c4fd817b14ca0cac22988711d4913ce8b7946113e50e4e4668c55103e068427999e7109a02ac0c487db07266654a3b911b16910e4ecca847110622d9422c87f107251f6e62a881f034213cc055818910621f6c9e38b648fb702ac279817b33ce21b440f8189109a108c0fd86910fb6314c71f832923d623544898b3890db315440f81a109e6679c0558189109a21b40bd883d10720d2c21181fb1d220cac3ed8cd090db20f441c834b16522d2c5b284730656520a40fcc5510da27344668b29119a27342798c5533ce02ac0c4884d084607ec3488839106220f440f8665167a203423889b508b21f4c8ea89c1138e4eec82d892112ae0ca49fe963907e65cb455a8b3305862cac1e5907d2cf60ef41458617038e4594b0f97b704d60c1259ec8cd139a13cc62a8189109a2cee88d8b4a939b0624055884d139a13ca59cc7d306d521b605584f310da062442689cd8d2227348f5486db3ce11cc2798c55015606244268423107220f4436834b23762cea436c86d10de20e4418883d0cca38fc11d81cb18b64024b6098e321ae595431686ad16be1f4c3908f5931ce3d4a279d32318aa21340c480ab0d2213cc558916f0c722ce2558cb4133d632da279d32333ce11cc62a80ab0312213421181fb0d2220e441e86790cca2ac45a08fb715be4a6c30b8643046a32c408594070b7e01e4af88c9f116a22dc71f9115129645b4b6084f316794a6e41c8831107a199486b929b02e65b0446396d71c7e327a7dbd9e704764c8a558d323015606247db916f18aa679c11d8ab0a64721c40558189109a108c99196ef88b23d32b17c42303f61a44ba992d2abab1c8ca694b3b96960cac2298f8894ab4ecc0058b3a936b0094009849f2ba91f6e3ed89b4946327c451899a714a94d6e005935a922b061448a54d3ac5e4b4aa3bc18525513ede2e08fb698ab679c0c480ab18aa213291ed7a13206270262ac87123765bbc62a823d0cca108c41c8831247a66443f89477159616e42df85af1a2e343ca698d1caddf315411e91bb15be16e42df85af196632c465a94d390de60ba7dbc6910d5d31564368831107208e462a8fb70846))))) (q (q (q (ReplayFast.packedGroup 6 0x3bbcd30828119011a6e6918c15196e10cc34d52ff886a3cf28b3c539044a027c674887d1a462d9460a8aa1153a314c120917b196e126497f8c9722ce33449ebc45f263f1114951516781f620f4236887d101a5cf487c833725024f848c39a53316a5c341c086772152013c8b352ff90fa348c8bd8cb708da0b7c21a924719a2117c7c852bd870a0c1c0b997b8a4f708ec629523d8b521eb2493c4971e99027e04f8539044a325c60a929124f6249c6924ea983f61a4491e49279d52334443e8d23104a249cc3c527b9d5249ec6684ea983f6107c1e681c31d523494406847110fa0ef46918329104a61e4b2689c0a5232d9460a8c972522349443e8d23104a1a44c3c89c11396416c46c99db159608ec9ee8c52a52330540fd8c97083e65ea93dc1fb34e93aa6415987524fd31ae39084cd2f01027e24c8539044a305404f8c6b19a208e462992e908aa518c9c28d25196e237c43e91071246445469198fb2f864b4a635c539044a305404f81fb0472314c6358d2510fa348c21184712ddd31ae11e8acb047231ac629409f893214e4112809f10fa30546918ea188463cf234dcc1516ca06843f89733196e05ec75a409f8a72089404f8d24888b3edc470409f8d36111429c822516ca50ec66895bb24fa4af422b871b0e421c8c4ea87c71a1e320424c82672b96520404f8e908d3714e41128c190d352c9e5938b64983308ec5b28d25164f595c6294b1b8b7e511234dc4450a7208941e28b65159634943fe962b18a611bc43f88330eee1a5c0e58aa1341a0f7c58d869b1832217c3388675106a2c9c0e5957b0b8615acaec8ea106e65a2260cc7770d2e6834abd885306fe434418596892e9e03f4961819f290e059c97f4b1b9a4a2d943fe962b18a62a84565869b16362c9e6928d1d0f1a1e7c22d811127ad2c6e3bb852b0b86404c43682290252049c07e931e8d372d94565863f1a1d111622281a10a72089460a841b16ca05ec24c8ea8888b14e465b8225980a2c9c8d28224852f10fc208832b34f2122a112c22517de0a5c58d84450d362e02222c4451637522c5654297844a2fbc58d8297349a2e0214bc297088b548c91985ab34b22fea14bc247044b089443e9a5e844b49ec58d8297183220acd348bef088a49fc89699f90b824a44c2e8c0d0bfa0892d34c29724f608e458d527bb4d2306493d8f8b17dd49ee11d8296a25f126415f429798322e040fe845d052e69f4565823d17de44bcaf0927b182e24c42d5960734f569f6c2e86010bfe47fa14bcb81052e2c6ad3dcc0d2f122eb2d3cd94307e169c64989a71126569de33286750ad969d620f88053005676e0fd99dab4e70fb4190832904fe0f0ad38c921220e44540194927924e2d22be1c3290f8e5f0c1c25893b1fa650cc9a4b4988a658da593cb27234a2d22948c5c11166266caef93e317f619f4c494b49b4e618e45a49a7117de1a6e22686392f8e24d434d89570c1648cca91881b17f616ac38d80a325223032d39c639047a2d22d38c237170169be23d880d20fa06fc11a85230ce6026c0ca938f2ba11fde08d87f6b4db0f541369a6caca303f4b285a6d81360adad35c427092567e611b8acab2e710cccb9577d8b865df2593cb27234a2f8458d863b341e090c8f88247024a67e46065a0fb41e305cbcc8b1ab41f2c6cd07823b34d33f6c5655a0f90fa3064d078b809f1b0cdc41e8f8cb4cf05ec7495a658f8e6432936c0f324d9698e2ae830ab4c31264133991720965f4c15b5a5d89323cf2593cb2734ba697e8dd8c16b4bb45bc59391bb16cd696e1ca832913e5606ec0d89bab4af111c1ca57878c3a4c9a5b4c6852876465a593cb27180a2da4d2b8bef17a25e1c5c0923317f644e42e085ab159669668c28c0caf0f06c431d9786b4af45bc5b4d1a516352d26c2e8aca964f21f45a48b2704762b2ca1d985c96932da48b78c18964f2c9c8b78bd12b7a2e02593cb1b169218bc5934b6990fa2da2901c465240569564208469226e0b347e98469066e5d3c898912b21f2080c0e591f1081243c44cb903124721bbcb4c5a5388da5cf41e2913727c20cdc87c8751059a19dc1029187258e525c22598b534a35824b4f5a4f888200ca68bc0a32521301660291a51a2d69360e784870c0500ce0fd98fb0d224b4c95693ed227600cad25c4991f6d692618583012f6e5a3ad23c0cb07fd0edead382f0876b0ed41db98a8b24701a430c867b2ef6648a9ebcf61046239ba256d3d7095965a6353834d069262043e19968b48b514c1808b88ad232a3455980432d21632e02498cab487095c1288942b483375475e8b88b47f23245045a3da91e14acd155413821e1a8ca095a3b85020e42d1cce8306ca3b52d1bc64503d64252d1ac64534671754a4d980cb4633c5476682e11ea168be3dd8810b45b543c1e89434b457002c00a8106b45320dc20654519e9e38b41738f129e5312842518593021d3af6a288f291da20ba475e4f29a8a20bbc7945a2785665692d12cf3d1c4e0bcc7a35a239706046c6075a21867a427ab52d6a5186a30ec22b8c58b43f4ba464e5a1db43a106c20c8baeb43b32342178be2b43720dcc535a19817e0b6ad0bcb7d27f6302ad0ad42504f1035e41b833f0fc2035c3e257d98c825f62d09cf3d1e1a0b847625a11a0a200740068695296e640c32193d2b41f61fc58d5a0d8022) (q (ReplayFast.packedGroup 6 0xcc4b1a900116ae50ec1989207215a20dc40081b116d2080c87f9285088e349449884790af542b6b1a880103621a3c6749195087e48948568931126624d40b98cb7236e441c4ab8395164e4b24c0c8329192e1f1cba48c80a40f2d948b79207013e3344123833120022da49f891f1034232dc0a9812502f634742d18e98a40f481c5b2d1a516c9481e04f888516ae52045b4916f08f633a420a91b988823d32198d43b16ae40046028225066246e4668809f048e20041ef8b65026e111ca42894d08521f1cc868c96a3732d5c11291b921fe34928dcc331013e5cf43c2824706622d5c1128b65180a50ec8008b6927e247c40d08cb7021604940bd9a6b24d234746a489310c1257cc4af997886632d5c1128b65153e2a6c800884519d207ec20a91b919a206c44009195087e489449889352e0205e40ba91b71242255c8b6839507324b2498385d306621c7438f80590fba26a4444897b058e20bc1f951b9a00208945ab8b6519d247f469288310d4a10549038c53180a027c406936708f61e148dc824703961a5c2e491c1088224c4480892112be69cc1628c970eee5e2407d8d1d0f9215c433785250cee410411a810b0afa3d743d58f5ea3732d5c1128ce9082a2d94a1d8d0f23722b2c249863f00f224d4305929ea37308945ab8b6519d247f46928415240e314c23d900110624d9c60291b91a3a5e2464b91cba9ee11041628f22a3730894687872116ae33a420a99f696af027c681916f16ad1f3e41881250dfb1e5c3ca82351fda5cc491d40b7900206c4348842d03f620948e5843f244a46e44988933126a05e40ba8331236e2484883911512ae45b41cc83f327da4b4c42793070ba6016405b87cf0e7e1bf2a6ad1b734b5521640081b10c824a142238931126a3a944a691b722da1c8c3908399072a5b5c2e9828306be05e404188a9121d52068d28cd08cab1a7440087210b52462c26689af2f5a257c32a5469b28a42a29ebd7e52ebd4a46b7c93591d6545ce04f8d02a003027c4434f8f88b2481cd3891c096d3027c121444b8a621d5a04fcb691596027c60285b90896548c60a4eed90120ef246bc6470146583234dc7231219112e225809f180a2da434d444b8896235c11c8c5310fa027c602823d15965a84cd14e39814e3f7264cc2672d322576a6a830291ff1d945d848d791ae112c04f8c05047208f46298cd112322b2a46bc8d7089608e411e8c531a46521469248d791ae112c04f8c052346348c65b84331f1e272c46c823d1dda2b2a46bc8d70472112a46bc09f180a2da456588d724b233a246bc09f180a2da456588d724b2314a46bcb69013e235c60247ad8b621eb247dc0e5083e1d9416282f711f623fc490895d253a2d225b4c23d08952d9e1e690fc967f002ccb0491988be668a46bd9ef1595112e2259a0f1829112e2258e3916c9112e8b7844a8d3749645654549ac8e172a225c91908961524235883704061024194887d1a4a1a6c66881b1100a118483a917313a91a6e04f8c051232112c2a4823b159616e406e887d1a4a47c49f8810b196e05ec3c78143116622d489691072e3647922a4d16f18a607e4225887d1931112e04f844b16d21a6c5b28b67167e10cc602868f0b6a08ec56580dd0a92235a34dc69b22de348a34dcb690d36027c602916f0d1e32dc66884330ec252024e4c7610b7227225b4cb691c73027c602868f013e53746024b698d3633446918b6516d234942308821223a692c4ea4b6996ca1a6c6688d231232112c2358203107a27ccc5c823b15962da4b4e9a6119012da604f8c051596037464b8105086a126471c469b813e112c602823b1596496404f891908961a6c11d81cb23e211ac4208337078a63bcbe692af2b8e099c40487ed07021aecd2a444b96d2112a34cc6750cee1022225cc530896334424c8d2316ca07e4a1d989727ae32da225cb6518a6027c34c8919035a07e46918aa1153a45ec65b9001078a11a419b974f226e2034b9e9247237e4d8c3a89187138a112cc5a9645070249ee023830a98330394b8a4919a8d22462593c1fb3011246693d8ce91a46306443e8d25164e116c48c4c19982a027c602929110fa349460c8acb0b7249fc22d89d7121a22e438d87232a1660e4640527ba4f651a604f8c0528764eaa93dd27b19d14df6b1e88d0a4f7305421181fb013e3014a3489cb11b249ac565927b013e30145b28c15084651a49be89c0923321f46928b65182a068465b841b123205ec668846f1d615216bd58acaa2cf07e444c409f8a72089460a91670472314c0fc823d1596027ca428cb71a4610cc3f897331eb1027e8b3823d159614e41128c150472314c0fc809f290b21f469287fd2d42426ece092d6813f459c11e8acb0a72089460a823918a6348c04f97ab1a49027e29c82251a46027c674916707a608f45658c150472314c0fc846d107a468c668845f233e043449388e1086a45c464b98171902645c4c28e6503ca426c2285481a8762004b9994849933326469250019a4a1ff441096a12001459e8b3948109325932bc0c7a91ea5593604f8539044a33a423582031a4a2d9460a887f106e1024add8cd1066e0684d338cb6ab77118479f5481a2ce14e41128d25182a314c0fc8c9916c9459e29c8225182a027c674887d08da20f46919167040627cc24c92ff192e1a6c9f08cd13172) (ReplayFast.packedGroup 6 0x50c4b5359658fd26592c36c3d530d93bae23b8eeab16f0f1cc5b517d8b7e45f27e4c6231f91160e3518582b1df11a4c775933889e6762702c0711c095dae351976a82ff05fcc995a0fa36e2484883891112ae0602cfcd0bb0a4167de7ec9776b3cf20fcbce592f838664ba27ac7210c7a13d2a07c7910b5e503ace2d3d522b566de9d699b6afef1c8cbfb8492abb7576c47859c1867a4b9298cd9f10e594026936815c927303742dc868f092624cc49c910720124c6410757c9832258625abc0e516ae5f22c10c6a3101e6082ca1c6d10fca12e4cc74305a93653341825935b26a650cb1b59a3a35e456acd0c5d50c8a5744aeb880d03861a948c4847b0e225f7ccd088870d2a668c915879d0b22136c7fe852320d2065c8aa59a38386652eca583bcb34320340e1847b2fbe175432295d12bae06641e481f5132e029c8429a6eb2f7175432295d1101a070c95984db2fc165e63f2900eb2eb3fb48f3596d882a05ec05c5961895e15bac7cc83d08f2080c35385d50d2a1fa4807867b13e63aeca0082fd1e7e527c1b78e96b1c70494b7f4c278d22309ac4ac27f2499436e3ab98950cc6436c8aa53cf83f244142468ccf279e24c225dc197097551ce20294730815632e34998950ede66a2c4bd0a90e995db63c8976cb0f332c40bd8b5eb0ef1754ce2537b8b724deabedd8e31ff902e621f80b92fb64072915d0ed0e99489e0348591139917fe30585ff244d488e9159222b0eb014428e539f99ce4e7c671584d999a0a0463e58398b46339ac04c595021d27468a589d0896b12d42fc4799a94a1e648a957eda1021deab92c3c72e494d4e9a98382aad70cdc89b83b92d125d3c16790f12ad50a3e16782cd0da2009c407828eaf7f1f9cbdf57e5b3425ce2be1c19504e20e02bdcc0a12e715eb60728afaaf0719cc11a574999aa0a04642571b885210b45d857198aa60412b8bc04d06154c2e29f930aae2b53741df56a1812e3f72b26c4270852321ab22c415084e3292b1ec19504e20e2a8a8c69722a1573613395c726a74d4c1c054dd8c5643c4c7c5485ae324de2a18c25304a20ada9ebc1cd138a42a4bc1463582fa18d41c344bd8d2e3fd425e856aa79f416c4e1529f91be0a5e8838923052d1dbe3ba876e92c718543148962a51b0564185528b8fc257da70cce2b1c6a0c6c70c4b39832a2ce291dc1cb08f620348c7836f07853e3623d8f8c8fef16a43fb522d8f8e57b27c6c1cb1f1a47c2886c68b23364434acf52199ffa0d328e6c125294e45628c7c80d08f657328c4c80d08f6453a867d0cf22b5457638394c1210d453ecf3887aa24b398c8ae8f0ea19f11e43149326a0f711e4101840ea0bb154c2b0867a9fd70c0cc6583069f1f005c0de93ce9a470c0cb7683069a1f43cc1784aa18d822a824cbc1bf0d4a265c1e04297a22a0a5a670c0710445265e670936718b619c4878899699c311ec0df87132aa60a5411a806d0ce657420a2c1110b5e0c9c0a287b304fe01c4b8b4cb7882a10b46754c9780b6320a640cce119c633842d48ce695431b1c3ce4a9f824a613254dc12520f528c631a817d14610e46213842d19750e1e9469430866311349454297b1f60e1c956422584ce44920dac1f9082a110cbc94033a34a00cc800833119a2200422397e918a62a84565849121fe24c449989351a4a46dc49091071222255c8c58d0f0dc632040da8ce908f2089490c8cb6844b0f5479f41b5afd2314c0df8447153e2a6c0c08cb7082a07ec9358c05052e348c64b4181882a111c400832b01723fac112839107da20b441781b503764d3c0c08285058e61da691c1fb3086099c0b992ad2452083c69183f3019e1ddc161830895434004019833119a25fa455046e38502488cc0c4225882a07ec223832b1fd6463c1b48fe507220fb40da81bb0c9e20b441786e3050a0b1c10b803525b500ce8d290011f1e2b2c1128331013e314c0198ce923e2042c82e8c810e4643fc692973d2346221c3c28cb7084e5d7424987c7126e22e44d08ff10f5e30143ac97faa0bb0f3c442803319d247c4085847503862034b9e91a307821e1465b827f34d624c4480832305863aea019c6a71596070c1c681cf252a11048fe8931126634944909107222a11ec0198d2310624d9c3c2905d07920f3c64090cf0e4607bc0f98f5d1d0a607c908505d83f6105494a8933220e49ac60291fd1a4a203449b89a112622484480844103860f0487e827f06520c9c1f8810b0222193c68e9793202604ec8e68d0e9f1f089419891a5154308dc6294a9d824201ba112d0010662027c0fc8a9d15962a8411285b520b92a868a78415084e33a4bf68cb6953b3e3c8d281f9089a2a749eb8c80953b11341e78a9d1262416c89693d10c16624469284771e7d2a761e780a1153a2a84d35996d091e32dc64b842d2c360cdcb8682671a46587cae388330af53e3e8d281f9071a33a420a8443252a4a5c7c7977322d2440c4988933126a32046918d1d0c02182c0858921220e255c05083cf245a3014347914302e65cdc8c48d0ea45b171429597890b2a325c9c7922d2c6d481e0fd841504290a5e20a81fb01b6676c107864f02e60a5cc218cb6a15b07e484dc4652135400604f8d032bc608925b4c47932e91bf6418847b26ce20cc37e4b658e4216fc8bb881496af496c107457b86020b3cb53433196ca))) (q (ReplayFast.packedGroup 6 0x334497b86330d161f1c90391432eba1784067817318d21294c21874281a333040fd841515c64a54499910724d6333481489350882299464f92212902191406880d9199616fc40e40d989761914a529153014e12bc32c40d1890e31a41eb87232eba3d143e394708173085c05c974d24e200cc3198831100206fc2238491253224c449a87c7236e255c40d871b01a214a497b84150dc6462c6398ce304ce0f54ba58647014e4e0470986b9287d034649a89571266441c93880330d16121c64688c92286462c0b9999e8173085cba69645092624d44ab89331222441c4988921236e034405c8c8d149229340c08c8681a315e456f40b9ac8a124c49891b71002111c0dd8845126a255c499910712be248405c8a5b14ae32940fd918b24d632c4659891523f23a943e386d50e3a454c019868b01b21f2cbc9914301a205dc96d8917905e0b241f949158bfa633ca07900c8173111c249893512ae24cc8838931236e200499d80330c8a1a5405c8a6f0dc6462c49c8c7319c6339405394a522a612bcbf187770cb305cc0c887c7041e5da4067871b25365cd22bccaeb13c6279c0c04529888e3d3443b8875037e1a9c6b98f3d1eae07cc11899ed2df6398a141c217046e14a4213842d0406085c0df8487050633546458a6914ca334c64f8479107a2da4c5c89f31d760b3cb0d810b018a196448a915b0c2a1fe44058b390af25cc401389af321a04a44af8ccd2bf2333a48ac3d515c61e1448a990d2c7a3334a3e81010b7266aa48ac7c706ee2d94c218cca8af30f54133927119a218cc40d85790e363884b624659a4e23344319848716d2042c75d82cf13e620f45718a6514d2080c63487230cb226dc45c8ff1122a333232cc72315c61a9cb96881b0f8e1fe4c86915b199a489ca3e85b91b024cbc7a142838a52109c10b848732ae11e45b489f302160ca4141865907aa424a32cc801084e0e446438adf088e4a1448b89370c0222e494c8ff10f8e6434659428388f227cc41e82033172085c1418658922b643434b87e706e246bc6b68f4522b6478c8ae42839002111c2488f3f1de624d40f7836d05020a0c4ab8ddf1d92462cac64659890e0f5c84945798f8e0ddc40998432f3514a610186a7042e121c2498931126624d449b895f2052255c45c857919aa322c5318ae3107a2da40858ff1199a196414d891519a218cc34585292442334c64f990d07aa099c3e38edd0bc220543908e7c922b1754349867b23c6149466787910b5e15f232cc48718d25d743e3990d110d15e62498937117224d44ab8931236e085c2bc9957088e121c5b4810b08f220047c881f307aa079c32c8c8714ae2b7c8c58ff1196232cca528033319e14a48a49a65197519664008487268600cc443869522aa27cc3e38329269e0e522bcc493126a255c49891b7088e15e423c8f4c8af31b8c6424325a2ae41c210bc48704866964214911f34b2085c2148c9b064a46942438b6d16a211ec8e59188865f53dc7914325a34a085c64d89fb1d1a2db217bc7d91229085ed2c9a5b085267948d289fd13f22d2c5a88801087e07ec1628ea92c0e2dac4988933126a24048db892112be441c47e891112ae1b8c5a483ed0302462c3278659105e20b41978b4116be06ec10b8b6305ea04948098b6085eb039417b42179002462c5af89f913fa1e441908325050a045410b85fd287615e43f491530b462d8210bc8010852212c40d871f25b6263c07088f1042e63d417a41bb850606ead2dd1a534b50bde3b282f6b4b769645b6842908f22d2c2238f4cb4b3326c8d28b32b4ab50e43965a4f84d20c0264dd1a5090e090c64d8b51082a655cd27847b2371693e8d28c9b16a22d2c4009195126a255c8c58b5f126624448838931124246dc20a9105165210fc4fc89fd05be121c0c086e316822cac1338247014a37747a68ec72b1a08c402b8e629937655cba684870486121c23c89f31d760b3464d93f1039647c4406973d048e0484092814f33764b1c087903f231e1c1c8d54c9ba34a326acf2c487048d326e23c8203107a62e464d89f30652121c5a58801250a111cc7c8931126a50ec8db895710360e54371871b03522cac993826733ca091a64dd1a5090e0f645a58b41088e326ad26c4a5320562460138269258e1c1c15d5135926224cc4909107222a44d4d2741bb83760e62c02c19b0d26601203fc07f18d5573619f95c6a23f1ff488f53319d225b123aec68b0eb94c5e8db89570dc54a66400894ca21f4a64c0c4c6b8c661c8498b84f492f34e3c28d484ba5324522411d0292b9905163c881448fff16bc63547fb8362245a3aec17d221d14a621687d10d1618cc90d84930a521fe43ff87fb12661974411915b220e40a488a80d90f0a17844258b650eba25e28fcc8012435443e887860b23f1486e90d8816a4b7109c109925b203902e6213843f017246740b99331269d447ec48844f223d484ec48878f2425692e9499974b3b3507c2054b57884e2d5accec48d113e3f8a91cc3c7247162d61e398b4a9533ca4a5447c981f61f22b39c14b276512ae36b84aaa0f72034cce40398c3a00e25b3c47116cd3b7e41e907a937b0dcc76f49b5805e26d241fc83f1379567e1ba9672a9a31a2cacf4bef813e2fba25dc6450975021e3038086a35753448d544e58c821392c8bc3d1322d644ebe69912ad4f) (q (ReplayFast.packedGroup 6 0x11dc87e9773089a0d0c65a848f22d25e4c49989350c12033c883894b042605ccb9b938f19623344390925119650ed60e1880d079e584c0fc92010c8a49c4bdc8173032e1d3c22683b5194a5dcc8e08cb51266441c10992290d1e64d46599789190d0ed60e1880d079e584c90086452f72065c3a7844d032205cc35281f9203a440c4988933126a042c82d8921220e255c10f82132452182c34783b52caa101c8c58d0a880f1714a5488771f210ed622685d52c2607e4380840706520ef41df83b526825dcc68a47018236339a244c1f9042e070c38080330c661a2c8858789079211342448933220e084c0b9934d0e6a54b47ca478998c611348c6470183f249c434a878918c64a5c3808ca48f131a5440681f903861c04226901d126224d482d8957043e180430589c30f1259548c6918b18f51e26673929718fd1c060e185d50d4a203432294dd08ee0f040f3972322a9133e05c8487048906de10b8a6f00fe0354267829b160a2aac55381f9089a5dcc8b4848f22063484304860b036606dc49989350226441c4ab894b0e0234943459793042605cc0c197371112344c4518c2918d51c065568aa90c8a5ee40c8819723165bdcae28d12899f321458281f9089a440c244811b1262348482d821f0c02497c198c71b0e4e345c68940d580fe5d3453780b918b2035456a42f78f225db426685a9133624844af94c32c6d035605c821706620f3c0e182f7185e46fc61d844103f649c4629868b0c6620cc0508a3b146e28e451a92952f2624cc49a8937019e441c4a589a1042605cc0bb81832e6e4e3c62687212eda31446688c4f24a20354b7e913d0e02133c3c487d499a31a5c2e292bf30ca4baa17bc0b90662085c1e7880d0386334462982f724420ca44ba83bd12766522668c0b90662085c1e7880d0d4a28ec51b81c30baa1914bdc8173032e124c49889331242441c914874f18761104ae784072c6e1a3c1948c2b189e0efcbc4934131511d3e32285d52ba21a541e7880d0d4a11dcb9e997b20fa1c44245d8970f390cc605c8217038630941989271079246fc6298c3b0d161104391848d1266441c7ca87352fe24d32198c0b9184a20343528217185e1c8cc148c53091630ec10b80b9184a30bc391982918a6191434a84412faa1f1c8aa8173091224cc8838931124207ec0e185d524520fc419483312e29122e0e18645101a1a942ea94dd08ee0f04198c6950c8a5d743e381e722a901feba68a6f0916085c3a78e2124e23aa41ea829b089a07e48828a6314ce3344345833122d2123c88182130352182430581b3036e24d408981730306255c4a5934d1112332c451807e9d5307e4882844d18d23344752c63323191d3e10b874f1c420284882844d03f2327c885975f00664f3c300864524be1c6c39092c1199538868828ae28e9f11340fc91052fcd122eba68a6f0172316456a80b9186a200410b84470e9e38841ea927118a618cc7c8848b126a21dc4ab8f992316206c3c88c4d0e36345c6284e218172085c3a7927118a618cc61a8447221e30923a7c0b9186a111c400848b126a255c05c8c2f2686314c10b84871e7a462c62686450baa3d340f1874f10ee4acc7ab879118a1326e498893520b6255c9e4821e96cb4a146604b49986a3094223928512624c5c49a4a6f8172121c09b824493fb09fc15c49fb821e04947d440b9a1fe02e24fcc18f06724b924cbcddd0272398a4c7c723305124e68a98cb08173469405c4915840208d22bcc2c519810c86a8482750c8a274205cc217046e02e2141d4f1006502e6cab80b9042e0a0c48a832108520f5479e45298882624a190c429042e06fc2438529079211ec406918f132e09fc322918900661e14aa9868b046a07dc2498931126624048838fb515d6110416283208a5310a410b857901b614a22bccad715c615e488791a70502488a294c2df085238a4ad38f0f058a14a46604915850602e4cab842905be121c23c8f8d122a036c75d8d731c52500408295f3110d24567a68579888e2b8a141d95701721a9c10b80ab122a0a0c21482df1e7a079c0f98e95127238a4a7480db13c6279c56f8ae3088215e249cc2df0852569c37e8f0f00660614a7c4915890e10a45b4888705be27cc75d8d732e4e5814a0097a12be638a406d97ac8dfb041434994f28cb34f4c1854579891624c44999a0f126902e68d280b888eb099c88440d183ce618205cc21701720344ba69957106211ec10b81bf101a5f7c9b38283079220cc8c787130af210547f98a731fda196483e826708ea40fc1814659901a11ec4cb8c730c8e1c8c39a8f448af3085c14183c91e7911d641893670792463c389847b24160ce40df880d2fbe1bf43ca81272e6258f40134283890e6684019847b05050bde345863305ed0a0eb228493126640a49108181a372329206cd9f10e5d0346ba691f132ae2034b93973d0f0a203411b820308ea20dcc94923123e2042c4f98ebb06860d0416182cd059e03441e7918f20fa09fc14592c70b12163c0c0842701b1060656f8a5d0646009c3688909097a22ec7f88cb281b30f3c79e40d1a44e20343539553231e079c0f7932f1ae6358c6948d49084e082c6318d35053a0be46ac40b9842e08dc1419957042e06fc05c8cc119162b8c20a81fb252a24cc89a91072052334c9358831199a1a5c3bb80d124e2) (ReplayFast.packedGroup 6 0x10545398ce50f9e339c2d18527080e4a3c1da8234880f4fc45398785039611ec40697df10661d647f692f50e261c8c8c783c718e50ed6085814b2ab6598ca17436f800205f42498933126e441c81489a12226083ca68930b19c9084e0bb848732ae46243c281cb08f62034bef974d10620e440c0883327e21a9c3f492f706de10545398ce504261f3ccba899b0e22257c858939e86df072c418847b0baa1a543f492f70662479c3ac8785101a5f7c41993f1092624c449b89011242268410987af0e4608a43c281cb2fbe20cc2209a731f2239e41e3830f148a3c0c389997486631a9c62a42139062479c3ac87e925ee1e145398ce50f621f3cc1c4181a34a5d340bb8001039e121c1c8995723120cc40c080330eba1f64d008ca48303121c00081cf02ee5d341c891890662591423d8181000205ecba68695090e073c0bb839123120cc4b2281cb08f62034bef88310c8249a4d3599670c12182c4988933126a01c490d895f220e255ca1387c7041e033c1b781f7040207fc11482130f4252dc34786130c86545c1da97f9349e148a1dac3dd18f2461cbc4997686df1a542ea878503965f7c3538235282619ec085812533764c3c29293410b02462c6864331839611ec40697df1062080c8f884091d76049408e814f024266ec1a082cf021e62443ce42a185120aea0c1c48d0bfe66720bbc0010c824664000817723fa10541ef974d030633542208831091a24cc88391130066097464f87e923ce4bdc666868f228605cc83093d919961b04390970f1ea5097600084150882123449a916d12ae24cc88389311242299c53181fb02f653149a881d1284e083c91481ab035e1f5c3e6802b07e60b1c1649372830705dc20a80010c82121c400996d0362465421f8931126a46dc4ab916d073249cc2e9827f05421c6c0c18071039e0f6415f8c62844b3f7c01942179cbe45520bbd1a52e9a05dccab8001042e29a45328cc104ba30d423c8ebb13e60b3419e8331006605f43ae87c7321a33344a48ccb044a198c1c89159199e168c1da81a9264e054c7a1836f1d310ed62d18791000205f44a48ccb04ba30d45328a692336443446288cb094a257c4d095f90f665f44085871b18d24c9ca4b949087232c040004225b21a3aec16789f32516403c3b991af044a35b41b78d4886634a2c41885d50fd21a548f39975321a1dcc405822484bb5f2c00042178002111c10b9285290a24d401989570d2a50accdb864319c5085e0008217146200ca112d9c5317d085e34a8447000263e4bf48491126a66dc4ab8643285631320dbd0ff19a906d61339330830719040e784870362469c2238931126a66741c391b71f6e1f1c0b98395044a0f6a0bbc18302ee469421380012c8a327c40081b1088e5fa42488c2f03675354498418382ee469421390ff197905de00081cf090e0f6479e41178a561714a479008822713842e740e184d60c2a000d1a50001035632297e481731f84ae6407fb1c219ea000d0ff017201fc000841514de085c06a8117038620341e781132c2605dc8d18aeb1fe629cc070417783860f3c4069613022610a4213964515be297464384772e7a113487e907d07820d041a1961f0e26527c7f68e97061601343a781a4822f01fc0008415022e33048808b64822f29bc03f81f90306000405c80d5042e113408b8177251610a40d997e9191506ce05083d504ce1144a1882c11fba5794386801b1fda0c0c18582cf0da25efc37590b31f3a37c473a8fa1010205647cf418388922b8a0bbc4272fd2327a08bc42d07225c6c5818cd307aa099c050880103723fbcc4a82b681ab02e403f81f90002105410b80d50226045c93891a3089a31cc7528ce8822f07e4213844d0f1218048e34113996e468c1c840d580fe07e40008427085a085c06a811324e211340fc80330c664634bf48c688227327cc6c8c6281ab320cc6c8cd2817300042168d27084e085cba18633197a1054676961b085232745378b05155a2aa403f81f9089a02e464283d50142099c228827f01aa20ccb92970d2c3e15ea06accd5285206e49268fee81731134248925f12620cc482d89c31a4101fe0008429084e10542168a6f0172085c51b8a3b18b22b5462b8c3b185e30ac93891a32516314c61a86330d1620045a483d50142099c7ee845105820a3438d84471fda206c79f830313620fe4411400194de5d3403f80d5000206da070c0a11e3a0a2c1e78267058220ccb868fed06165764b0f86b7031e5cdc3964001899e122414d8217076a00cc20381f9089a06cc0b99737036a20cc0e1880d079e0284070938f2c2607e40d9910b0d16085c05088310d4a02e4247910322d25e4c4998935022e044c304860b019e441c4ab894b00021a5ccc98cd08003060c0bb829b0b5a2a245458d0b112a2224bc788ef1146324412e800104ce37422d6c6330e4231ac9288c2915222a3c81d41b583f211340d9818302ee442c3458a5b14ae32946589295036a440c8b48935016a045c304860b12ae252c4468c6b114a30a20d9c68b1fc103860fc910b0b5a1134345863301c2099c78e8f4d2d3e5642070c1f9071a5dcc247910322d25e4c6738a97152a343464a8931022e044c0d980e10e420b14490889119360fb444998f68b5b5dcc65a4407876a00cc885868b0c66070c40683cf2c2602840fc85ad2346)))) (q (q (ReplayFast.packedGroup 6 0x42243f4938a94db09dc13a86b7284926ae33289aa94cf19949b54a65837e08d2216c7670859298e2e6965b0b9d296e4a490d494b30f7cc624a458a56552251cca391f7613bc6fb4a3989ce13a46fd4a358c2a651a518c75126e90a7614e8ddc932f265c71449cd827a398a0f8c1f103c218aa329c0cb348e194a4e1c69333e126a6376908692931a9ca05491f838a08d23e1c4030f860d42487c0432b6123fe4e283be91fb230c2b9405b80b62e72077c04900a215ca075c0eb000603ba096c12d211e019409648cb9b6a36a42ef8d50917f138426248af826e04aa452c2f921e503a601580b5318622bc07448a383de091a44ac78f1815224e017945b136922462839070911b019c4e64889875618aa440c0b50276139c29f86d72a99208e378937081cf02d409c80e69013331c1408c76900b162481f47dd99ee340c2538cf28f1301dc3c447d58faa2f642298bca8bff17fc220844f17cd1f56220844717911d3e3c7874e8f9f1d4cc6047cd8f1e1e4469047c9b40e33b23c4c07918f51d763908b7a8e9f1e4460947018e9642d4329c10905b918d6876867a8bff2f6422d8bf48af715ec68345f3a16a42622d6c761189d15e62bc88ff1a31160660d8761180d15ee3b08cf68af31d8c3b08c928a53036c0728afc89cb1ae4363877a899f1d94725448f85be403c42f8f871d7912360ce98a32d2512263ec8eb4885b039472544299ade53721b7c2df06dd109e12d9886882b19148a599a9331d101e2e2852b2f82478a1f6c4652b7e3f1a1dac16929d50e463b1876519f10e1e00080db01ca2bba1b7c2f128a65edc45f4333a4d6324a197c79f065b170c28d42f79de20c3478742f5a152009c81896648593201483a891f242d0b1e2319680850b1754cfb425d817a6382126da5d1109092e22d8c72842719040dbc72323ed06ce25787c8835f40c4cec41ab801609a4b50418182ca52da0bcc80906864aba0bbc7d302f629644d888c726a1050693e93ad13a9034e32281c33322455440487bf077901ce085814080030004be58001039e121c12191a500e502de407911880e706040d9817702f23fcc0398001090e124c4998935220e40a48b680b72e9a46243c281b7088229b45388213006605f41b7919b29a2497410781d10a7206ac0d78031313e034c8da421380e605e424391890f0a20c40bb8ff3092624dc4d087e923ce1d643a287af0be61c8467141b7816e01cc23d817702f23fcc7a640b782ee05e47f980010366124c49991071262248403980b70af229945348cc103f60ed422098fd22262c9c327922907da334c0198ccd240e676c0b983290fd241848ab80cf15c6457c665861319a21c8417b8cce816f05dc0bc8ff3000206cc249893512ae24c449091b706a6190424388010362111c1258635070e452493983950daa1ee444388450fba26a4467835f03f60ed448b86530cae02dc24e860c836705dc0bc8ff300e60d4c0008c8d149229340fd8441091a24c44998935236e248488389572226245c05b8c8b08f605dc243888711920f1c7c840b7888200043208801036202dc8a49273072a0e6436a87b9050a5e420bcc179085201cc7c6847902ee124c49988fd0366111c0db8cd31d760b0ca0082f5199a57cc30e861b28bd06de0d9844702f210a400084931266445488380731f1a20f4101958902ee4c94a2c8033199a1754349867b28023aea0d9c179085201cc7c6847900025d3494598f913e63e44b4a803302fa3ac20bcc0731f1a05dc0008c8b088e124422381b1100206ca039c35302ee00040db8ff3042664cc2468931126624d4490910722da09741c6824d03f647f41da82c522262c9c2948aa7155662f4327882d24520fb40198d27240e05d40bc83330fd2454c069890f1a2622540d7807321e90976c99800102ee3fcc246893522da255c49991071262084c12691fd076a444c5938cd5317a194c32b803321ee1394689424da1fe33b20dbc487040665f41268429092650a4ac48931126a46dc8b68881036e20dc0bb800103624de42238033072a656c1949401081909360bb90ff193906068d28180842705dc8e441818722655c12e81770156084c0c08c2f190e329423d936729f21104197418182ee00040bd840703f611047fb925b030224c449989350c9e1f343eb8921220e45b4a13993507e609341f8820f298a074452682c9058e0cb401581af26e5101e000817b02ee1904646849324d22d5c49a860b19ca255c90d99c323161f1c019915319c50ed6220993484bb084cba683b50d2a124c498893522da09748b689570426121c00081cf07b236646cb8c9f194a489427293ad0c8661e212ec0010c82490412e8cc08723655c1098177000219041c88407185e30ac0bd92670926182c49a921b33862d5c4ab87c70066313c8c591531899101e40681772e4e47c21c8d957042600041c88c35185e469c2239700876b0004019875d0fb228c464f4391815611e410198b9042600044f98493065224c48db8391100206c4d2b4391842600042498933122224d40e7848707b2327c0bd99672fee509c1b4807118d21c6c12c82bc842759340bbc001039e121c0bb824283072714b2a41818002109c0bd818282ef46940bb848732ae46243c281cb08f62034bef974d10620e440c0883327e20004320821300661d743e392f706de) (q (ReplayFast.packedGroup 6 0x474c20495e921514bd6169883d0d4a175449e862903824ec47ee959f080a474c3a88c3285a720f40cc864515320e2c8ab8195093e41c452080a728420b4c15f529d87164a741c244b58e6a59ac35a84b4a5cf5f34c8844b5acd6437c25a52db8e0e4ec2169da212f9a009c854840908160cfc16993e6a5a30c0418582cf0ef10c961b983250bf14af6169840aa56b3ea40a98f288fc71f8cafb529d86e665fa7d7c33707724a7400d8faea53b44dc16782cd066e679c94e83810706066c0c987eb20fd4a7689b82cd22625f341388273138a55aa424c56b284615b2346c761222a255494e88490d191c5e0cc8645325e070c1e985d50d4a480440684712b16405477690f1052a55d4afa838b0fd61c5a8ccc6b70d7e4662958c5c709a64ce40c1468d92aa05cc2fc84a530161a3238bc6a507a658ec238880d2ba2562cc9790150e2e5f3c26f4c718e4e31c2957c3c50709074e32194a5095e454c2e4817303a60ddc03892b09c730f4c1338a411c714aa64009832a53f43bc181529b82e6656294ad9dd10f549a6b3e87ed20aa5902933c697270d497e07b80f1103e587a7e3c3c51f8d235e80988d6a4bb05cc520525b88b2249a8e0c2f30f6106560ca91c09e531b0c364879b1e51494625298729f773eec8c74a798b6a16ac53c930919e94936400918a996f170465b522b8cee165a912c25704a20e0a4aec95d0615488e39a8647303d2b9657292d69ee71e947b952198d824c847095213a16a19ea86bc615100e435a903cffd069d47f69c186951fda65e4368432d895e134c19651f9859a4c8a426c5d5109945d6bed99cea12345d43c7871f0e3a4244996416382c64b6a8f6c2691fb92d762d585bb16b9478634b8a9b0c32478a8eac23b1109472e1c4971f070947260a782468cb341c432c510d81f64432776c33b1dd9471e83395dca38309b41c543f3904a44744e99107124644541f950599d760b3c4f9833f27ce099c1c589850fd64164cd151b98fd6066c1c551b58dce59aa8d3c137101a072c8c780b705562d944cb94ad0b12595443d85cf2942299a8cdc6d123334594bd887510e8a0c0a8cac7c72e5d46362d199089d4b191475240e9827203a2318c63124a145f6227921296af31aca5540e7829a2d5a015c02b01cd07360e697f8a2d368f455351018fca44025c0c09f1701243e155890ea29349c4cca40398c4600e2411c5671045127635f98ca851f09541474087893a021a8a1d8c928cd0626cb58188a1b71adc86d44bd8d6a12f28a0c08d25a1430e00e90c29f1f176c7c751218b924482613c423184d44d6c93922a868b1b341a251338c3e648a88fc29b2d2125062a08940a233104489951138fd22c9a887c2710716011c180510d8ede0c2a885cfed2cf2692a1f9c82103f6108c1f998faa1f701c488143f3a1f6620c1f983290f8e1d6416192bca20b072cc7791f0a20711ac1338fdd2bca440a0a3c7b30f621c6c3ac82c1028e0c2a881c1c9264d2c9e7ef809e85af1a5c831898105ad151e0728b270eca151a72fc11b1cbd0b5e16b82d52b4e03242b986b7001a656c2634eb18c8e3ac2880c4bf320543d608897a292ef17440be94d112ee138c0e9402da98a174c7ef802ca1ab30ecbd58aeaa1334ecc2915095acae2e0a541ca2700022a0a849ccc700022f4a625cb870002312a847c00117cd2456afe891505a940ee62380011705407633391e0a01b2c7cb2b8b84a0131944327970aa0073a747b485df1efd3fc622a929f27093fbe12b82551dbe29aa7f0c11b16c53f1e23b93de91ef525c16048f591ee26ea152d3970e4e01ec4db88f505493eee40681bf0d4a191cb9b8a4129ba0a54338871326cd3ed68a98b149f3b1f447a54edd9dba4ab2447d41525a50cce44793850f8e1f4446f809f220e482434983329f3305cc0cc92a9013d3c8e3e387d1300a027a25ac64309693c0e2df807912ae252c8b6995d22f93ba6af6809e9dcb20049a14edda2825b5a75ac6b5289d3ac61e481c3032a02740fa4547a6c2151a754d1f124313a960f290949cf34b9ca064c49989200045c24e5f8fee4d649ff417f8c821ff40bf87d923a937de3e88df6988b1f4c7a542238e42088a5c0cc4500022e02721c00116ed2b9e57380011581388661f800116f52bb657680011589385e31e91ec9bf71adca4e4d018f1e34026fcc45d08c62f2244ec5bf0e4201e444e918a830757140c14df7abce473a6f8c7910ca9366640092b48d1b255488a868c827f04fc7034d978d125c22692c02f054613bcac789b4996f16d45774a39947232da444d59d32b50ea61d488889a431d2c17d86f33429344e0c990609a1b08ac12144ab806212aa63ccc79144905260a498f09a170ae415b87072e2133a6b38877a99a305b41a44cb79f7a37e42768fb899374a4c3e28fec98ab31547144c7f808609ea63cc00114fd31ae25084a330113156731813b1ea130a63a58c291301314e0008cfe985320dc6194b659c523d4409f8ddc96af0bfc05d935496933ba47fa810485c73b9479182e31c850a7614e8ef096030ab470b4afd8f765922555cec71bba0a8c7a949cd939a3772554c71331592a9e005998a952f0b7c16c4a958c5260ea548cec7095a3d3a099c4af02652a3e05f82f9235927364e68f509517017c8014a8985be03fa538c66733790a7614e8ec694df) (ReplayFast.packedGroup 6 0x116462b4819a56e022499188192cbe43546938423124d206699192b710320904044849916ce591438b833b013e49a440684712b161a940e1931719d61c8c62b8b0333de043422c8f5d1a3239946bc8735287255c45228130a62f1f446c793170c8e1cd49c35645a8ce3cf2991c81904824adc43f8499234647fc3f897331e954ade40c8b27264609028ffc6450baa4c5a40cc81910fd41de04f92b71f3920660448499103246944e18c75892e3cfa4e1d1ff187647fc22f8cc090332064236883d2e0e09044e18b27093211b441e97071e02586c77787231e8a59ac39a827332264874762481988da20f4b8382410112270c5938818938719142ea846d2f9a20f4352849913860b4c0cc87eb096a2acc546827120ee567c16791d3081257a485491af30b1270e23695910932191463a84bf13862a32b1bd55b305d5356a6a8ad0a42f35ec6bc94dc8113022443f41ed8d064f8a044c1ed09320224120918f242e58dc58e80770e46376cab9d5731e8958de8dd95cd9fb62c7aa50d73d2aa647c2044c1ed093258dc90b8b670932528438b833b013e49a404487d12b9902266c793170c8e0224c8e54a1ab1608e423880ab2f62554ca505637ab1608e4b9e9553242e528673094a1021a2e12a50c10d1f35485e5668fe98c7258da0f6c1ed242e46eca5041ed84723fa40f68acf17aa2f945c28c1b08aa570c7ef8c11013e577c92c864517fe302426994a5095e170c0f2851a83db08e47f491bb17a62e0c0f68be29fd33fa4b20cacf2b9b522c60d4fe988da126441e97072b9a56c47f4563ba3762b32109cac115a2084c5575637959e1ab45665607850241d423096b332e22752ab5c9572ad557de23096db18b157d6575810d1875579e8dd8c1ca1ab33b486a8cea9a4f315c58187871a4d016e64b91a500b50fce34883f2ab9b2e14adfcb830d0656fa4e1c9c32cd556fe55b93e3170556c6140845f1df956ae41e90a908155646236883d25a1563e5938c5696bf2db458d8b5ea82b505459555898e2242c2abacceb28c6334a59dcb5116d62cec594549f99d630ec8bd8b50a8c351c4a4f958928c267fa500c87d2aea2f3cad58bd6831346940bb8189140156268dd8bd4aaeb518ccdc8b869403334c5008c56aad745c4371554d849a53e4a79841b2d7d54a65c78b9f04765436584965716dd53863fe872310365b4c4d7912d33d24eac5bf978916f94fbe31c90e5275661c4a708c0aa4f361f49f7892713720d94b9651ff88a6116461a436ba8da2dd4a3791fe83b306c40bd85dd28ce073c320880124f2531446391071222083c06e817706563b741b583691a321f1c256915303b234420bbd46702ee33aa93ccb0315d61a4493c4c71853631c2a7cc24d083632f2a79c24d083630baa77c24d08362b7aa6acaaf2cae2adaa61cbe717c62f249fd8b76a95b106c12652538c66494a22bc45d08ae2dd2a55d48908b62f5a0bbcb5102ee3292a50cbd5159e5a7458f549fa3762f92a4ec4610f915246660842319a55226229846117cd52165e9845317c5520660d8be3083a2f0aa02c8f5280951f65a896d115d551c65c18c1b17a62f8c88d8bc2a8cf5194675841b1975519621984231949206604f97330e462062a2fcceb08a6334aa2cc6770cce15b417f856a903360a440c8801193d513e90189aea84b42e4baa42c997060b2460e541596da5acc5a554138132023c973540fb3fa2ca24c7c98f168105fe5e18b1d02fe3072a05d6b318694ffe41b92f70d2a663c2fb900f104619660278658a7bf0de4c0353d98eee348cc86417f8f1e05fa9e3c09f03424f1a9ebc55b34c547e6103801d23f10a4e23296da85230a4c14886c1002e0d329e9d9cd161d4f3e5b5843316810b261648bd2a7932e7c5848b6f2b7a2e329dacc85184a31a45cd916b19054e7e56f843316054e5e9cb809ea6ab053c0aa815b06020c2c635903f0ede16543319a48a673010424652d180424b4263ac645267231d2968c015001a007497344bfa6aa4b4425f5397964e4e5a90bcbd3163a5a7456648198c6620644d791b7273e53bc6179217193d4e7e5e9981717054e5e6318c691dca2e6a564c5ab0b822b229c3c7231ef54e0e6318b2b17364dc464148958c72465c34088952a51429640097b508be429237fc6ff2f322f5237fc63908be61f449393ef13721bfa9bad1bb163d4dcea148b29186a31640d8846120ea27544ab917129124b229b8c43302ed4dae3178b6ca6c345ec320946519a54d668af95fb0802543284fd4b9213e52da9aad77734914b4634991d3296a550c166800f0202257437792d0a6734224b6596610bea003caa191d2897f191434991d3097e17e40cb8fd72cda257225fd339097e012c96853398202257437892d098eb1914844998f0bf2474c0cb8c751fad4cc6bc58fa8a64719142ea887f262f070c352880d29ba562a57ed7cd04d609a4acf8afd276a4f5c1de530b81f60be4a5a9806a5eb0d0cb5a50d7af9a1854405880721ae504433381aea213567c3df96a6953352d42fd4393af9a0c1c18582cd059e09a436889c5016d0c961e981992c76191419b92810a7a64bc1c08393316e564a169d61b033219149048a9907160e14332849f04e20c9452092e683c31c5c41e846d0d4a0f4c0cc963b0c8a175416987eb25ea026c04881e1014e5084b6f91092b3e))) (q (q (ReplayFast.packedGroup 6 0x26140b983228727117cb4b43238d221f448e892a712d6182c400905b186a4d9457142d3a34620f423684990baa19140cc82d3322e38e43f58c7c82ef05dc43f40e181c20e4a0bbcc7b0112016c24c80ab101a11c443d878506464694a3285e9047205dc69381fb0bd62d0455893a519661e643498cb10b7e1c8478197588bd7022463d8323234a126402d85e904724db4238817728ca1f4cb178f59019e41a4acf94571ff917a6a3284710156203443d824121fa0ca4c9385e9185e5bbc65245e9ab16070c40686a50fa6425c2c7809f0c8a5744c8785e923b258bc0b980cf2e6e31542c298a88bd357d4731458f95aa2bac22c8c26864731ec23880ab101a21ec3c2808900b61264ac891a51ec6080c11c81cb23e23aec8c78d27021622342c78591058609fc2f48b410646240c48490291176473caf8809f2caa32c22f4c1cb08e2203405586a5093210cc9e385d50cf618ac2f485eb130e0bec17c91a69ec74694238993f101a41f412090fd02560d0404d809f0fe2425c6178adf28aa5b6204dc5d52402191401395d10136065c9c74c7b98f621fa780d49f1949349e7808ab498f702248d28c7b0932519479e4c7b81124694055805b093211b4ac897cd18f60904a5d94931d7662048ba82cf3172320c670c84d193209ac134848d21ae4ec43cb8ce1209e173c9ae8b5699c3190c26994111291326615c82b7327651ec1854c83813e4f1ca2a8c9f24c22d0263dc23900b6126423695910112469425f809f0fe231eca2a8f6298f7425c410cc9f08be30ba25fc6452f9a175405586a5097e09ac134882118fa31ec33382052bd24b9c04881c1057e01b4641862a904319142ea8c9910421ca463d4c99af9a1a9433382052bd24b9cba38c83900e46bc167947298f7102463d840b059e5f3435291af2762320c389871103e20afa641c40b08125f340d7903f068e4b9c0e096b898fb1a94b6f872d0c524b6a410c409104231ee01286cd0699208620582cf08125f3435286d1235e0d1cba392e6897f191405586a5097e1a4c4108c7b057264541604c7b8c8a17549df99f12dbe07748aa4821814e454c1608fdd2b925d1a344cab7157e4fec568431980b6099c24c838b02e6507404f819b00b6099c24c8e1322a659b464c42f5871605a41c14089811221fa0f6d7cd04d609a417a40898112016c24c831903da2084513841d29023cf220ec4710932072c7768267016e463cc9f880d20fa46648cd95d90eea1bbc37391df30d6010429194d728ad07b6b1d808909320c648c7847100b6072c05b993f040605e48f88f8d2e7a3aec446858903da289c5e181af0fa63d2c7a186e9297a40da18cc2410632016c04484710932203483e90fd083a46ec5c18be3021a1164732975b2d861a2413394568d132f0c83487d31ec51076044847109320c6402d880d20fa5644095841d17060434730441d83da0c6655b8241159a1a0c0448471093243f41948319158207f422c841d0e2e2c9a20ecabd330e10749dd431988e2016c24c81c3016e43f44ef993f101a41f48df959106860d0455e8027013609a4160919923364424373927b130d022643f8089093211ccb1d88210632521479f431980b611cc5128a2717a61a9c24c82031d7620f411c82cf31722c740d894071e7e3bbc5fe831b06323fec7a48e61235e08b491390b1013e1a24932940d21f62f0a610cc210c4e136c2914c21a032166c33b891e904307b4b1d4089ab7e0224af38465104244744ec88e52c7646ec89f8bd2811302241208c212b7d1aae2e086aa9843016c24c963b23762f4c4e194711002099c56c81992e9638e45fe969f0e42338256cc09f0d12099c24c809f24321f44b1f871b1a4e2612044cf9b08da12648dd910517a5016e044805b173a4694641405b90fe2b6411c80891f3a469402d8ad703962b4c24c907b14b631cc030842309e667ac6ee8c7d013e1e643c44ad99f3a022456c90eb234a3094bd58c8495b3022402d8f9d04822b648d28c73184a2b6e211925a95b3562c8d191ff2e7a027c59387f12aca318cd0193c480b7022402d8ad9173a66c4641405b8112016c7ce91a518d221fc0e78241036202248d28ad709322004a0391a918f6027c97d8c7d01ba13cc3b08c731d763d1c17e8e2680b702247ce805b15a708e48d28b2a80b7016c0448c2533622b4a02dc6910112086c0fc805b276a3084ab493e315b5016e044821b00b611b424c91a518d2441622f8f3ea1d7469456b4f9d81122ae40f68b9a9e032b7c9b88b029d432e0c8dd8b8498e307e43fe909a80c30184875890f05ca4aeca934a5ba942463a3e4c45b0f910226044887e9033581c5a54089903202248d282390932296c5818b6b00ee5a743918ddb19a655cc8c74a5b8932022440c91a5256e11cc11c86a714b63a840e5880d231e4db47768f010baa537432187351e7a108c6388f449e03126404f92691f393a86750947c94b711cc11c86a7093252ec75d89f3220a564441e97cd344262e4167833f1e024c5c2ea91b92cd606bc8d78ab3151a456c05882710e22190c52d891ea37309cc3f591b9307e2a348a986e712b94c5e24c809f0fa24c5c3f68f4aa62f09cc546904b0dce5ecc18552b788e6469411c872301563cf47a29467279e4e7c83b84b500ee4ce46ed4d2782e64a9a22ecb0515aa2bac22e83f296cf) (ReplayFast.packedGroup 6 0x327c0bd99c3113a027c66586950c8652e4c748e92911f2c3c8d28b4a90c733548d28bd6900b12fc120460b8f8e1fa477445f384ce06c440096c52b8e05cc19494c5118a22848db89bb072e17cc983453b8a762c12239cb6d234a2c82230c4bf100a11cc230860b0482125c43184992b75218e24c849710c600a4b4e8f3f190a527441b820325a2102c44787c7321a346c06e8e27167e0be4a3d8fdc911f20040d8849926364774038817b220632f2431d5bb1839182e2308fdb1009118640284730932218c5828acd08c2223c4ea860a911f19048b68fb724822b7a431c4990a76118463a4805892e12fc29e84730932522cadd8b6c8a7b2ad48d28aae897f12fc29e84730472201461a45e98c661f640c2953c8a7b17a40fc84bf08e6218c29e8ae290c711cc11c84bf100b57dc3f5c49918e9182e5728b048bd312fc5e9823917062b3423985e8897f08e4014887d097e1faccd88b750c162e1a3f5d1a5156d12fe014887d291612fa3c4cacd29de2baa39ecb071fb62ada355c73d10321904355473d8e460a6c66a8b6d2e92501498346fb8c82322236dc9ff16a2116c34d859d0b5e288c5b1877710da03f4a6d46d3a02658dc18146ab8e46581c8fb8cc08d1b18e4357864f250519761ac8f308c171ff431c85c108c25acc355944529c6243432786850d022dec431871b16de2df4bbe8b7e8be71c6c4fe453ba34a2b4218fc52513ca279c4f184650ffa1e3c43489d71342274c8148029108a0b7c391869b0f5e5bac2ce853b0eb21cf43e386db0f962bec3b4869725ee15ac4c88835094a25ec2f186fb02e60c7a2f4d48b183a239c89f453da852426c66a44bf88ea12fc582862f159912fe10d91a50d1111d655f91a515c511ce43e802888cf4cac32e909a883b601c4c343938b3a16c49868af4863f12641c592af04e64b12169c6c9233107b618a831f06363c3473097791ddd076639a80b10f1254b46fa416188c60b4a095c455088a4e12044d3e72b95016e7778f470ec26132014c08902c2016c8d28aa5005207640f6405b825600a6044816100b600a40f691a516060e4c8d28aa5154633ac0e18267093221fc11c84972332315c77680b72bb267bc3b78d1887271264b0d8469066e44dc29e993f21f25f0c9d441ed811205841c991a503da126443f824108e6517c79f439383da04aa169cfb727e507b60f68239011205848d28cd3100233ac02d802904ce55ec24c8c5708aa06e49c288df11c240a48b882d30baa19140cc974b0702582c3f58329037a0e6cc21827f0bd10b4e40082670932027c345863326a60ca41cd827f08ea11440f2898483db00a4b0d823900b6022443f8497107a564416997cd30da2c9cac78b03154a334c013809108a254dc1c941d98052016c43f841d048105860449640825700a43058240805300a404484990256591460d412b825602248d295cd159d04ae01480890472223c60d946719d6496c62b402990fe0584234805b093204ac12081cb016e47c40bc821b297664fc1ef838d01120a6c16f848710c24db4406973d1d760d0483e903f100a076455294db035e07b401486d3310e3cfc7ea892d08cd07668d28acf0b823d0a095c87f02c211a402d8499047264fc044880d21fa564483e8341013604ac3f8958f164e2c0cb9996d882c312fc43f81610be6022402d829b05be1a344478c1b19a607645b5488fa34a2236a458ace8d1b02ac2ea805b093211b4ac8824129765f34a498ebb22ea62e41678ce0897f21fc2f984bf0d19058604481608d1b022411c868d234a315caba8cba8d1b2f545e28b8528c62f9225fc05b093211b4ac884be8be7022404f858f0be63f7c60d45f3964e3b94669458f964e32ea256c5f305b90bd6133849907160bd4a8f8e912f66443cb45969888bb1eac7a943479dae45144c343238d3221242024319976a118c5b94297812a594a111d1f902ef40c4854802708120d1c0d740898112016c0bb8323234a088c14b831910fd0fd6412842303f6099c24c96990606033c161962f27da1f1c468838312420fd218cc23904ce0a6c16f841d093e27a44ff8a7333d6108c2798a90852f0c64111817700b6126411c808906464694133829708ba05cc2c7445d924a476419487c707050fce76e9195111d0c6604482970846088c0bb805b04724694133829b05be0c645718b4b09e667ac6668ec7013e1e642568ccb1e9e16fc9eb8f508633114c14bc22302ee08e40448323234a1a446608aeb16a22004a0381b119c647ec18c809f0f8e4bec32192c923ba33944d880dd0b721a32111c0890646016c0bb8223234a597c133849908ba223414b83f311be4ff462c488da34a4352111c32300b605dc1338499044611c4c9f82412b161c5c0e190fd05163bb4934974b03d20794aeb95cb2336466437395d88447088c120458f87020e2cb0583290f8e005c6138fdd19822d44038931a8447022419191a502ee016c1118f99033233044008ad88447270c13384992e9638e41c087c72d3e0ca4613858f00e230ec1118ce2864705dc191860b90fe11acbe682390406016c13384991d76564441e89f327c2645c88182cf067e62e464c860b0d262134c66905927ce066cc55891e8c175f4c4c245eb98b24c7c5b645e9adbe11d2191c87f02ee022402d846d107a09048d182d3013e2c9c24c99170e36)) (q (ReplayFast.packedGroup 6 0x469457d4077960e2c843c38b1080c32c745a894ad168100a60bc832f028a04c4147849908de64fc01481cb047221f40bf883300c202dc13381a700ee0a6c1a98487016206de3c7845b1ec1069e877879b0eda0c0a058c84505be29cc3c78fed060643bc7ab8f7d1da610dc475825e80ef099c60e8aad19da3fb40fd96992bb2033c35b9a4b013e0bd4caf90210c1501860bf8179065e0514098828f064e126423781cb04721a9c03087fd1ada3cfc12580770e461bec6ed8f45137202c428b90e52586069c0b981ec80c300a424c8145026211bc1478179065e0c9c11c887d19da321403b8ddb05ca3cf479f806107c63bbc786831b0f423d220bfc179065e0514098828f064e1264237993f0052072c11c86a710fa05fc05b81d9036e0e4c0ec81b70ffa18fc0db8f3f08b61a542ea8ca514e6338c3c7817b0c863d2474990a321de1e6c7f6830531461d321c9c7fd013e06840be99c3194a116c74b41d9983a2f8c22d8f3e82ff05e41978641028a04c41478327093211bc01481cb04721a9c43e81d902fe06dc79f8d6d063e1a5432192c301b23d14391824a863f027c0d09502836f53e4676417f983a2e6c0db8be282f300a441b8145026211bc101840b059e12640bc93f1065e0a3cc9f81cb047221f418f80b723fa05fa18fc029106e0514098846f0406102c167849902f24fc4197828f064e64fc11c887d03b20c7c0bfc09f0342540c0bf431f83961a9c18f432f828a04c41478327093211bcc9f8029039608e443e8b6d13fe2c743c7832f16a2116c5af892708362d044198393016e099c7b08fed253d0e4e014887d04722db45a8845b093211bc58e993f15a61a6c51185af16c614ac809982f0db6554c19c83b8865f21f411c8b6d093211bc3c781cb106e080c205832f016e43bc7a4432f906e11bc101840b059e12640bc93f123e208e458e993f03962b4c391898f013e47f440783c11d461c4c7d84327805221f458287fd093211bc56689e904722ad4c9f81cb064e1e24575883324fe274c4ea902912ae182c37d8ad7016e099c88582f4864f00a443e8b05093211bc3c787fd159a64fc0e586a7106e47c410193f102f2102c56f82cf2686027c34a91fd2266203c05b83c121623a8c389952d1f610a3ea4591a5051d0c7e2ea8a4323f907b686f96390715051e3229089299a5984cc7413183da051c0a291a5064e0c7c3fe869f005221f4b2f8241038612646388c3b25ae1e3c58d81fb105653cc4e989d713b2313493891071172027c2e8868b0cbe14940988c4f0b72479494d950a826328dc998802909321ddc19781312026170cbad886d019e41cc92e8210826304c43cf8e6e865f042c088901318a10c7e014887d2cbe090456a878915d607e4938809f0d161a7c415964f13b24b3c302865f0a4a274c49187fd07da2bfc4c5810b0c0257844cd896b13d200a424c831f0f1e2b5c133935306520fdc16183030eb21ddc3d8839315f50c9e014887d028e09040f691a519da53e4938802910fa33b462c8b0527fa238c48394f903fa597ccf78d1b092e00a40a2887d160a31640868e65026214ac3bb8697021a0c9cb898f5b019e170c47e830a864f1ddc7af86970b3a1eac3d3886d0ad63d741938f612c861bac13f8f1d210d07b60a3802910fa11845c18be3159a1e1c60e4147828a0904014887d093211a499881470d5617a40f681c333665f3436987c9016e3fb407080cf065e027c34587fd18e230bc91081850f1e4d7a197c1c333665f3405b8fed01c220dc96886950c8a5f2423a949b2eee1f94973832f20fd1f263fe887d0f1e42b461287231e8a3a247a446d380521264120887d08d24cc435587fd03da070ccd997cd15aa2b7c23281f924064b5c1f689af12d6276457f922111ca027c9b793d10baa1a54322847502161804c1087c710b21f940d788132e5a12fc854872115ae458457b46ab8c722c9cbe4864500521a5424c846903da070ccd9883725a25f344d184750b3a21643f284bf25ce41fc35f82cf035e0c0c1838d23325651642f898548bd3051c0148145048221f499891a518b207e4014887d160a126423481ed197a070ccd9883725a25f342f4885910b61aac05b80e1019e1b4c04f86452f921f94bbb90730da20cbe29698550512024483e82cf0eae17c48278625065d1b4e3459221030a408a355cc850e463d146b794250dd21cbc39a87090e1642c22f4c49908d207b443e8cbd321a11d468d85e9013d12fea66949b061511d6be48695038666cc41b92d127fe403c90a97e30eda41fa0a3c029028a11a441b81470ffa11845c18acd0f1e1194086909b10d207dc4eb840b120e51da230d48b051f18e40148fdf2a464eac8fa9233013e16745648ac70cfa2b1425787772015051e014887d15a230742e0814683db070ccd98337226e586cbdf97c3051d051e014887d093211a45688b87021a3cfc7a18e6103da470c7a4414588c212fc4028475111e00a443e88631fb62f4c44e87fd198247bc4eb89a1120e22e43e484990d561e3c58d892718d2332c20d8c9f04ce051c0a285b9199e33343bb86d2913b00a443e8863111e11d47ed87fd093220dca49878f113a2f4c320802910fa218c3fe88c50f8e1fa48d9809f0c9e66fa462c029106e11ac101840b25a22f4c23a8499321a333406e8e271fa60be41c5489d97a6) (ReplayFast.packedGroup 6 0x30d441e846d184a1c8c99480712e0e0a3a02dc49903f2016c1728a6880b711b441e9a21093200a4ac897cd00b6099ca4b95cb056e1c6c13f81a719a611b4be6883d3442564401494972b96099c24c82b70e1a08f47ee953703b21f8c8868ccd2522333c18f970f19965a642d881590ec23dc218fc029011214c4b0441a7a60e56e44dc832921ca3c24c37405b83f2126402d82e519a5016e236883d344200a424c9707060a31a43918f4520ee1cd4b3581a70dce016a182c1f909320b9622f8445233d0a3e40084990df62acc4dc84b521ca3c22111c46d011a20f4d108029093208f4ac897cd16962ca44ff880103f2088ca4b95cb04ce0adc386827f169606e44ff883d2f9a3f74a9b81d908be467c3f188e111c644348b8896516c20e6cb7c832916c60e0c34c9a50844700a411e8b2903f22d2c400891b1655074e8d2812a834f190ca099766825702340e98b8302562894513824b17c611c40d3412b82ee074c58e8b83011a12645e9822302562f8a111cbd308da126488241d382ee023431c91bb170a28a45158b1f04462f54238824b17ca06b4014849908b248d47ef92332c6a027c5ff81d31811092e01484991f8e46fc19b912b2b22694c91c82670c4e2714c37814f02a6013c28d969e8447126422f86391f6e2384bb292cc811300a4052808883b35474825414596e62f0cc2b8bc6811b02340a28a5d234a28320a2c029047a167c8d28aa526e227fa046c87f011a07640a28029047a088c8d294671e02496c6174223978a2dcc5e192491619076643f808d028a00a411e81d9234a519c780822316d667d462b4223805208f49b8925b165107660a2849908e23a840ec8be3290211647c841d988e246ec5f281a78932062622c8f3e828b00a424c8471047a02acbd8993f101a05140d38c2f17862d040c4907d04463bec0bf81d90496266c82d8eb3196a4f54958826b0dce32c4b64872102aa4ce474d424b8eb21e14406824b0f2e4ac43b78cb10f5a32ca125c7450eb21e143ce8cb52d1a48f449c41d9813e0684b99817d1d3d06260148499047a02ac9c187231e8a0c7c8638179096905fec9f817924be03820a2c17f015600a424c8471047a5ec44068145277a5a0c3ce8189230e4bd486f81d8828b00a424c8471047a092c05597b1051e051404f81a1278e3abc5b5428fa7061c8ccb98b6b02f63a4c7a290c702f1092e0558029093211c411e97b1101a306c62293bd2d061e740c48b9b21be3ada111c1892ea105fe8d2817e83b3567ca5e928d2c0505fe014849908e208f405597b1327e20340bf93bd2d061e740c4918725ea567c88691bb2a4616d460441898fe24b44c9f907d15fa4ac4b4f8097292e4ce440f417f80521264238823d01565ec48dd8fdf013e05145ce87231e7a3d2c7a283631352621a0a2cefb01565ec4c9f8145267212340bc82691a161d14160828b0dce52620a2cefb130e4c2c13480e105f63baa046c87f011a05fcc6b91a5028a28320bfc0250d9a0d3401496e9093e004c055849908da08f424691d30bf605fc0d38a5c82ff2c9c0bf408d811a06240ec9471194a30bc64f946708aa249a0ecc029234a2f145b99249047a2c320c4c08d028a51c40bb8189167505de11e8028828b4694a30408d90fe00a4236823d011a1f1c0a281a7185e2d0464f8bc310424b249db946a828b1f1c0148499047a05140ec8bd31706306c58e86410372200422f90a52d0a0d5c7c84145a34a4dd43e381450dfe2dd20a2d1bb25562e144dc845f30f902360148499047a21fc23680ab028a05dc046822319762f0c410802909323aac7c88fa50416211c71d8fa101f60bf4b369472844712640bfc17f03b307649b8936118ad07665948b4b279e117c493417f97a62e0c60d87d308be3e92046c14510fe069c24c8029015611b411e8177011a2c9a0bbd35b267247b4246408d88da02ac014823d0932261c13590d710f64c2c13485d50d4a088c18381d9011a5084155806b27324b1c26d815d0c56167431689a2811b1a14014846d04d209ac111830710f64b44be686a5093205fc12782bf011a525c854817708121e5c388816d0c5618b48918029047a2d744d141d9930e4c2c05585d504d209ac86b822310f64dd431d81d905564e640ae859d0d61088ebe682fb2a8251cca5a8405080e57ea0ecc30702fe0afc0ad960282ff09ac13497cd056a1c1c8278223207e171c091815c828b00a411e887f02fe069c65d8bc318c6051464141a7a34a069a0a2c029093208f423680ab2e0e051499c8179236a2aca0a2c46d01565c1c24c8029096a447c5598a8d028a056c0a7815500864224c03830704f617e433182cf0d6a184c30a85952991069e8dd8bc482ff05fc24c8029047a076423680ab2e0e092c0d3848d02f203dc02683011dae10047eb95fb109a59b20d3c499005208f40ec846d0156069c0a29a6716d62d84bdd8b2a84972f4c5c195b11735076604f81a1272e3abc4c78b1c82ff00a424c823d08da5f340558b2702fe069c246800f01ee01341808ed71fae581435c966d10f61a4c9ac41a7930e422417d8a9882ff11b424c8029047a02acb838b27028a05e44c3841d211219f42fc862d232d05e624680f72e2d05160148499047a03ec18590890ade056c2e4873515664e5c34994cf091a17ea098c6710cd650dc94940b1958e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58602d817f02c22f8c014887d047630745c187fd02ee58ac58e416180b605fc0ec8b8310fa30740d987fd02ee2c740b08bd308d2641c918416180b605fc0bb8b1d10fa07645c18c1d036612640b041b382ee06cc0bf802917c62c741698c1d047642520d9c05b02fe28945138bc303b22e0c43e8c1d005212640bb8b1d0ffa06b40d984692666027c0708b9b289e1bea0d9c17f00b605dc58e887d183a1ff40ec8b83005212645e98463059241d45cd89d512ae45c48c593071b322ff438d99c683132c44ade8bc882ff469417281b30ffa06240bb802900b608ec31c817f05ea2ddc583931313aa255c37d93ab2a1a60445be42f585ca06cc0c481770052016c11d863902fe5dc4588964f13ae25949d58b1730225e24a868b190e4616ac3c696eb29c64e4c3e385a71f6a027a172c1b3005208ec0bf822388ca116c5bb41cd8cfe04aa0d9c1770052016c43e8b212c6a48cc7ef8c0b180206cc04f418982ee00a402d823b02fe06240e68b0d16e6595c5db41cd90fa2f1a0e3d16f164505fe8d2805b09322c9c0bf846904460cdc3f495c71f5d05fe02d8b2702fe07640bb887d031200a40e387e9321a1ff40e686510d022c5c44c8b7c844705fc0ec817703122dccc3f8b0c839b448c17293d330224f220e3c319028905fe02d817710fa06245908bc71fbe027c3f4990d051d03869888837038e2164070817f029605540e6862520f9071e98888370d2a403c7f6909f0c2e02da0c4d1a5031218e40e38029047605dc11182f524662f6cb2b8b7a85eb2c1c58897952da5088e0c48639038e00a402d823b10c205dc1118fdf013e4d2cc3f8b77140653845b7934105ea2df2111c63900524eac58b80fb0d2e1ddc18390b53335062601481c7047605dc0c482232466092ec3f8b7a844748cc58a418980b620dc0c484690052071c430817706a63f7c04f8643064e1f1c42c8179294a22520c4c0290476071c0bb8223063e092c22b8188863f05dc0e382230ffa016c7ef831f013e51bc97d8a0116ee37e4bb84223838e05dc111831f24662decade8bcc84970cbcbb8875d04962dea197d79504962c52111c1c710c205dc02d80290932088c05294311fbe027c9a593412bc6685c5e743278d2a20dc24b909e863f5fd458342e58c720232111c05b106e18e40e387fd10c205dc1a9849927921c8c40d89af225a3f7c04f86950c8650f48fa86b1087a193c84f932d10b21e9c7a341c782ee0d4c02d80290932088c43e823b145e28b45908b871fbe18ec04f86952466300432193ef13720b940e395292682302c17ac6810255071e7ef809f06a649e4b0086fb087a1f1c3fc94b72972071c1de42e58d2a21f45178029093220dc2349311213e1f1c42c972d102e2e7c3fc907d02fd088e014823b00b621f411142d390fa016a111c17700b600a459082231fbe51bca36809f25f60a3eb1a8c0a849716ec346422397ae2e1c60081b928da18e4354918b0c961a044d78c0b23625e24609421788ae2f5c22a8b8683db1a4ccc7405b805208ec02d41d9847600a20e9c07d09ed06266fc8b768257448c9078b20811b4eac58b4089a0ee3d1202dc87f011a04ac014849900b611c4c9f823d234a074c0c4826705a607640f68c57154a33acaec845927ba237c8148223042e022468887211cbe347c1258d19327616c4ae5815b1fa1092e07d876f0a56515c26c98508447027c91682f483db0234095805b005208f48d281d30312076413384990d2207b461d81fb044507b63488267093207e40f68223904a108c1fa8759109e27044e5892111b24fb495680cf02e60c04b4d838083db07e40148471093264fc13382d303a6469411e8a732bb207b410b808919c61c841118ce5327616c4ae5815b1edd088e10b85d5327e29cc13382d32bb255ec07d86930ede515c1808701016e0a2c16e886f0c4e3c7480c815b19ce32043c88e80842f20e4bce41ed88e21264c9f826705a6576404f82f5288e4be499086ef2a3e033c8b29675060107665a88b6b15b62ca20c4c08d00b6074c09591a5093211c40ec8c57031233aa0ecc1d9011a016c0e9812b234a126423882171876309439199eb0846027ca698f950f8e1cd40f691530b5a3e5a10bc1d3234a11c456d8029093231cc39193251e8a027c39a81ed1e8e1d8467280fb0b9265820f6c7352b0e637cc1e83b883b3023402d812b234a00a411e8b29005208f48d281d316a22b6c5b541d3805208f424c8471327e3f1c9f091bf21f244dc19b912b2e7a092c1339725040a189c145986f258e1b34009819f26aa5a7c0d3c5c72bd5016e046812b03a6016c0d381d903da30d46698cc129221a4441283f50eb2213c4e0905b1386565a0f6c26709320c1462b83f3187507660d3864100b6074c046812b0932325c0ec8c3519a63304a488723035a46a4bd78f9529a6027c0b984970e6a07b43e386430e121c1c10b41d983a6016c0d38c970c8204ac40081b1165e076462b8c3b189a46a4c0c809f13621e6488a98c7189d076640081d300b6325c707812a834f074c01481a7047a2ca20d3c05b03a6023409580290932069c133823d16a22d2c7f88b6a834f016c0e9812b0052325cc6d823d1695016e0e9808d025600a424c846d2f9a564441e9a210446016c62b8c35147606c48d4809f03b2099ca4b95cb056e1c6c13f81a683b3) (q (ReplayFast.packedGroup 6 0x452c0c988a53449025e59391bb00fa21f4014924723fe06d4b9e8469012e419cb82917903262aa4559409790fa00a45d891a5063101f6234802910fe20dc0ec83cb00fa0cdc89b913125025d3c61491e7164d01f604081d9079621fc234823d047600a404b8b2700fa452c41b869532aa622cb4485fb05ea2164ba982ea812f020411e823b005201f40ec808110fe2c9c1e596ab08d208f4be6802907264ad4a008097056e0b0414582e4812f20dc04b815521522222172c469047a20dc0148695072650041cd931905ea5a220ecc46910fe020401482e5064a0f1411e912b226e43e494081d927d61f9c4be8278864b0b94234887f00525424a76900f14da52d2172c87f05ca0f1419b911307050b9624c8b27064a020411d802905ca01f68d2807d16e10b9643f86950baa0c94040846900520e4ca00839b07da0b9442c8c290c220c9a172d4010d2a20dc1789443017e656c200968929360b94aa243ed8e6a31847a2439b8d2a20dc0148643064e2164178944302b264e4d1943938d2a1014a298ebd068221648608ed8864b08f40404319978a669c5ce408186320e6c0408240836b0fdc5ce4081a3760c6443e973d07360e4c0148bb1064a562c23483cd038666cc41e9247036a452cb2482ab111a073c8dd802917621a9459383ed0baa191437e81ed085e5744294990f01010e4e014877f31421d143bd86f103da2c9a192c3cd0052491c43e91ff07250c66014831910820c94120836fa4e22c9a192c31900522104120802906320c94593431988d2107441b836f297609048f886a7081600a47ef809f0baa1a5418c436f88d20fd41e581c3336608e420e91a500520dbc55d83f3088b17049c9809e86df0dbc59343f587ea4694014844508af2aec7ed8b0a888b46941fa8457083a00a441b84692976102c22294ed151e118624c9a2488af2af47ed8b0c888b0fd48d28499088a669c7ed8b08888b669c55c43f587ea111222ac0493449111611c841d07e62c9a1fac469079a070ccd9841d07ea2c9a190c0291fbe621c190809e883b46948dd8acf2b9a46ec56785c100522ec460f8239170a1e3c795810d08ca22cc4cd81432382249a207c2e71e210fde8b78b2c81034b647228dc71c96020470443f3879a070c34a80e10052452441b8469336664fcbe4864507e602dc99883f703ca024459e90a9004e4af436843f788d264fcb6482b726324f9c14490a9257a009a1f9c1c30d2a452432285d5171235bcc0980d91c463d12070c64501c10dbe0e183cd016e00a48a4993f0c8a0fcc0fa819726620dbc16943f58d2a00a48a483cd327e19140e185d507e607d40cb82d310b2663c24f836f119a203c2b383c12b3a53721b7c69516923fd41b743f38d2a452432281e5203e17dc42c82d287db1a149f18ae0877b60bc5ef43b78052121c11c8074873711bc0e5880d2fbe00a4746439388d21fc4b9e80ab0052070c87e958b06822aa4389840b040e0e4ca7691ad05d50e4e75e945321c253ac9178ec1130e40ac630432f83b2471cb44431f886210845db4319818a500481c867a83271014a5a834103250bd620094011e310b9681c848c85a70bc48718ebc859353dcc5397b084e30edc75e41d9a0ce5b820eace472b4e3b020dac02902ed06ce1a08469016e64fc0148693036605dc8a58193ab3e064a0d9d70f0e8a06cc3bd90512d8e1aec47b41b38e8a33a20c9d4cf29c9058623483cb327e00a40b0887f01565cf40bb914b02f2474cacf85f913a212320bfc6ed20ad05e68a5989882ef343c75e41618efe1a4ca0884e52f5252f4bdb94b9296e1b4481882050e96103a070c1972e7d01f6585987f17650186a868b8e80b752aca448bc88053016c43e8029047601840bf965f0fd50186030805b0052126443e883700fa20cc234833725a2688489b92b52f7e0b3c83f80f704e20c2c05cc859070501f60bb806102f2016c24c81d910fa05840bf8029092e20dc96886950fd2643496f819303364894a1492b525ce01f407080b904ce06ca03ecc592db601f20d9d975292e0a3415b40e1836619048b380e083672064595417982fe016c43e84990052058403081d902ee027c0d9943b341a4ad40bc81ab036a125c133805b093202e441b802925a2688442c949706060b3cb5341b3a8522db462c8cd5035a25b464291d70f8e17ca0bcd42901c2459ca0a40e1a816309203ec5eb19a901860bb802900b608ec43e816102fe553403e806118763294b2f97d880fb05dc014805b047621f40b0817f05a6016c16486950baa00a424c81b308d25f3441b8177047621f40b0817f05ca19040bd82f518b228ec3fe80e1184a1bec39189b921ca07540e881a900fa313490a8643064e21640bc85f51a9e3f0c75642f5836605dc16482e502c205ec320805b08d200a424c817f10fa093411d97d9248622844dd86952f9a20dc95a80e125e258043e38363321a1074246804d1d890b9602d84690052126411d887d02fe503c79f42c98052016c0bb823b10fa05840bf809f05920b4e65e8b41335a30ba164c02900b608ec43e816102fe061491087d912d625d481488a113624d44594920316d906ce0bf805b10fa09340ec817703664dcc61741b382c205fc02d817710fa50a40d98cbd22ce2d020d9c17f00b621f4a1481d902c206cc66a9167169506ceafb97d926d5) (ReplayFast.packedGroup 6 0x1914ae8880d0d4a070c7c784df315201a404d91f108f6463c7d981e701b341a42fb409b901a191435285d52ba2025c26f9015038662a434a931924e20b24b9e809b0f3a40fc1e780d90e8a051cd2042c98baa1914ae8809709be0054352880d1f1e480441886950412656c85a92e1059214dcca185d50c8a574404b84df002a1a94418880d1f1e0824cad90b50d2a4b8416485370fbe663c485885e85931a94418995b101a19142ea95d1012e137c80a81c331523e3c34a931910fa020493886c70a5a42041a790db077e0f3ca9a81eb346a023204dc80d0386584c34a86a50c8a1754be4847707824d8ca6e828901350a5634a970283d749c434a83cf028e07ac181428f94fe0a2e8d28a1683d7079c0f5425b94a6000450541eb90b217da06cd2710d2a0f3c0a383cd012e02040e18645106e4c440f5988d06064f640ec82230ee61db406c866d2c4a0a143688253042637540519a3683d74c4441b80970d2a09540f581fd1fda61a20f5c2c324e21a541e78147079a025c0e18645093e043c90085f50d4607acb1287f900360a5406c8fa91baa042c51f917d148d092e7978f07061e39fa111c3a707461012109ca3d0002281a0fec255283d0766205839d345107362178419084a2f620dac69510b21ddc262998e82ef308c0008b6e812f203c36086bf0102070c32292710baa025c8a48177036a0f041df8d6f258650dc31598a509ba07341fc92ca839b1b1436186450d2a1754a298ebd1046663c2fa8857032245fa0dac80f051610a20bbc80f038619142ea83cd079e05dc87883a5073e19ac33684092ac6485a0bbc3cd2ac20f3c1e680972292203c04081c30c8a1a542ea92c3286e18ac26584dd02ee1f1c0da81cd05e223245c48dd500e207ac2fa84a5174e5dbc82284f4839b020404b83cf0baa19140e192c3286e203c31584dd02ee214c0da8081012e0f341e785d50c8a070ca1b880f0c5613748a498210d8a1b0c35f86951fb268d401397c903220b6c2fa8ebd0aba23245c48bab1b6216ac5d741b58102025c1e785d50c8a070c9619437101e18ac26e885902ef452435a86950baa17dccc7819103d642846ea8b8902ee159c6149a4482ef1b1436182f124da0b4a04bc80f0d8a1b0c36086b50386191493886950baa025c0bb900f0bee663c42f81912d8219accee92c321e2137485083bf20e60f3cb66830a82ef00a4ab080810baa19140e1880f0c56137404b86c50d861afc0bb830b060602fc01397c92a6506ce5c88411171d064e20d8c6e82ef175432281c3101e18ac26e90f1286e1b1436186c124e21a540a383cf077e0afc050817703260644b609073106e0a120c9c1c30baa1914407862b09ba4b0c36286c301021a542fa97ef0aae41cc0b794de82ef19140e185d521e20f3c40783bf016e025c36086bf24e20c1c1fc897f05b905860708f6f1eee1e9c7bc40e181c21eac3d48f7c81c33dcc7b840978eee00a404081c30c8a1a542ea80e105fa2164cc780972859038642c87770052070c32286950baa17dccc78659012f5584961408182c2070c2ea86450102203c31587110d2a0384a4d94cd032e0f342fb8097001a216435f830905ba5cf444241618c8a00440098695032e17dc3ef80971fda12fa0a2ce051bc504ae31c921a812f065c88086952fc617540e1864501c20f3c04087330bee0f34a66949b203e023642c85d533a6537445640818d2a070c07083cd2ac101f65fa846516f101de1738e8f0bbe3c4a030c499234a05dc0b0808110fa01f403b8b8717ce07f40308ad1058a1164086982b2b864964aef87851826302cc178c0080c3020443e807700c208f45178a2d02561a0433f8c0b013e4d049198c0080ef023411e807700fa02040b0887d012d023603e816100ee020443e809700fa058403b8b771582018411195c324b22f7c5ee8fdf2bbe027c5ed8645014e0cb203bc17702c2020443e807d0ffa47d4328867f3006027c20c808d0c7201dc938985d157901de3fe94d50e7a119c03b408d88b6548c2ce81770ffa47d43289803083219fc04f868102c20184040887d047a3ca40a292330fd24894046934104962c52046c63916fa595c0464177805205848d28b7100fa2e8c040887d17661ff4b2b898b16160434cd241618052469411d823908ae08e411d816108de072c8d2807d00522454ce88ac11fb62c420b0c239010221f4239823b1fb614ea030c061010221f40b0823b047214ec7ed847282c3020443e80610472469403e816104763f6c1098ab882c346945888b0908b61a6c2e0823b0a790186040887d00fa46940bb823d02c218e403087fd0e46088c095943d0d0219fc37d8813162e027c3e392331f6905868d2808110fa05dc11e8b2102c2073404f92331802064c8a9828e83272e7c01487e92a12109c5e34177a34a020443e8177291618e45688ab72daa2ae20bbd1a5010221f403e8be716ee05dc58882232ee105de8d2807d171e05840bb8bb704b60c820bbc36f0101058601491a516e201f45d1808110fa2ecc5c486392da9025e5f38b7730fe2c42040d1a52376025c58f8081012e46ec03e91a517ca00a45c2900d183e11c45f28bb108b20b141648f10812f46948dd91da810308ec7ed8ace80fb126403e973d005246ec43e8bb1248e02042348097164e08f40b086170c865a240d9877f02ee))) (q (ReplayFast.packedGroup 6 0x20040008ba50c660eec5d8887d30324fe464e408981b200045d28089176249c4593887d193a00045d28b27047218bc6154145a15a2b72044c089013606cc06c91a503262e2406c8001174a06641e98145096a3ada0a2c001174a08e40a241b3a37632320c9c0d900022e94422823903c246ec0a2cc2b22d63272044c0d90d2220040008ba507a6177431987d1164e08e461581f901122e2446e89af12d64aa440991d10bc2324438d817324a10226422829b0e460222082c0d900022e940308193028a03640008ba500c2064c5998105191a595c64e887d15b62ec20c9c0d9020a00045d28061191a07ec11c823d18562b740c981b3193a21f4905871717620ca404d869108461f44c7f41b381b200045d280610f0e2b720c9c4710f0e32720a2cc2b047603640008144820b03640008ba500c200045d28469226e0b0c9238841185632743fe846522ce4b5c59989d7047a241cc208adc81b3064c0828ba501b211345b840d9820a2e940c980d9088e2e8206cc105174a064c50480d9020a2e94cf08192820b0414598819327b601845d741938326041411e823b175e2c2c0308b710c7661f491a8ba1137224742e99819260e36640388b890e3609fc8974193975e22148dd8bb12a4606cc5d297850c062e84031819283672dc408285ab0b6a16ec5d58ba9230a2e9a0cdc6510c9e0fc20c9cfdf01350516066807482833ffc43540cd819a041655d948b175d03662278e8d1765033635385d5000246945d28239166603346439371176221f434a824d343a11aca5d8837280503368d28add00022e9435385d5019a190c06c846f039621041e28eed258632340a08105192505063cc91530fd22ec2082c1fb234a00045d28a4b149e1a9c2ea80dd0d1e13cc5d8887d20c2485434a87e9193a05cc0cd86d12526217c41582110e8a42044688229231a308464a40d9819a46940008ba504722ccc56e8c8b21ee324c08280dd01b212642bc877f1c81036687b8c930d1e190c0008ba510fa418434a87e9193a05cc9d699d7028223544ac84a5191a0844807865b0eb2152a066d1a500022e9411c8b3315ba32440668145234a00045d2887d193a1ff403c8193108232340fd80d919265a8c0b9937d23c9036643e8c9d0d2a21145248a4d0a7216fc78189d5133e4242066d1a5192200045d282391666292c5278bb1019a03640678aa70366322c23781cb10823234b178f23213106cea038adc83270f141e88c8b17121c9c99440d9819a46940008ba5192203640c994e909322ec441284230d261a448d28c9100022e9411c8b3315ba501c7818c8b11aa271c23792ad25a6213c0b987c70eb20e2c19791a710fd064e8d28001174a08e4599819315b903660668bb1234a00045d2823916662b7464880d9191a064e4208145a80e322a06cc69300f2108cb1793ed1b8e3c8c46a935d129645b462a859d32b903365d891a515ba3244649810501ba16cc3b085cf0efe394a04dc09f174a00045d6408d8eca0b92040c063101a070c12b82512c260f24b78883b04b5018e43e8063101a070cb0997df08ee02041e7821324e2096c12a825103d6023400088c91d7e29aa046c80d0386018cb09825503d621f41e782132fbe11dc1288a090e465b740ea4081879e49c412d8255039a07acd1f406390fa025c93886950baa1914ae8880d0d4a070c0469655013611dc23d887701020334c7085f70bea5cdca5288592082018c27d814729ba3efc12282c9028a2e2c0d980010325033604d847b10fa09142ea86452ba2023434a9201012e0204064809b10ee030cb1080cd331e13ec40681c32caa018c0ae4081813621dc23d8477101a070c0469655242a19149008097106221f404086950baa5744352995b216a036485d96210a5e031c29a80cd0da2663c3e284fb073a0eb412282c91cb60c5c79042c985920b942d18c53181d0b9667b8001180d0b262d58a790b6a06d60008c0281b3025c34a81c30c8a06440b885f5073a018c0fa409b901a1a9404697470386595490080971062020434a85d52f62122c406808d0386595441897b1012e49c434a86a50f3a44d4172408d8c8a480404b883110fa020493886950baa574435281c32632026c26d97e10592023443b85850b1619ec17281b502de03620dac6a50baa20c434a867b24e20644c709621019241a4b60998f0d7206d485042e590fa49c4171c80d0d4a070c32285d5329506d693886950ae212e40da914905ca000418c8321064a16ec5ed8e21174e110c171432580022e0c5d7844d05c50c8670a8fbd0e422e9a18ccff3246600045ed841117750b965d28e1505ca0b8c0e68bb91db6328a172c0d50b76335c22c8c3e81ab336c22c8c46811b026c0e192010baa1914ae8808110fa025c26d82c905ca20c434a86a5011a064401394a92c4214cc33d80c9019a663cccb887d0102175432295d10136136c900809703860b24172808d0322009cb1086a510621a54299867b0192217c066c7e50fbe216406686d0811b026c0e192010baa1914ae8808110fa025c26d82c905ca1a5498c92710d4a17dc2fa80d52fde21640a3984b0b8a1574056830b01190b9604085d50c8a574426d97e11062025c34a92010b22161c2c6977b2a76030cc5785f7167a5fbc3ef88592f121b4416a87568593462423d90850a45026e04b92710baa) (q (ReplayFast.packedGroup 6 0x4c311861d00ca42a48248026861333c467985a919fd0c167fe91f12a850c0e009862b129208b481342ebb0b6626c57942d99afa44446a4428b8d2652f42fd425bb24e18d2126c0292b4d06265f3818916ed07865c981e10b5616bc57d41e197262be42e08d14819b0104c0e408181020784145824c8103020400090ff1459020618183df05d6000412681e104b6033450184432c520b6404089ec819b10440008253019a283a181c2eb049a00040f082550046004400f82570032284c76f8a032f0a1acc040860285d7078436782510046004435e82570fe6096c0d2894285b300040f0825b1406283c50981b92409094e406825304ae11ec0e583c2859321644a1424d83c231e2108c25504a25aa4a29807483d70c0c75e807483c30954128802900ea514c75e86bd0d9608443c0856703c21b3ca5e81ea842300a403a825504a23af4b5d8255005201d412894531d7a159c0f0885903d7690cc0781ed34090786014807503c213e40f5887d14c21b2c12a86c50f360b1422d8f2c83d7078427c802900ea1b2c12a86bd04ae297c3bd876307d50786014807504aa094424a9a12834f643403a412b8d6a5302087c6652929040e00982550f1500b6a76827500920752012c23d195a00045e14021805201d4126841f1949006e0d8802c8027043c351801b0026008443e8025144e01840818a0513f6277c7ed89ef0c8a5b92081c0250042004c5138061142221f49fd8a2e804b469400d8013004221f424f8aad004a28ec0818a73025649c43f4928913fe640c316912b02e6401c534412b8026008443e802900ea2974217824c8207004c010887d005201d420f824c804b006c0098695004221f455687fd005201d4cf1994d14e5008601280210036078400940218036004c34a8021140a678c50a8a19021e1a8c24f85d709421914938998f037e28343e3862b08221fe40958a828043004c087849f020600040d3802114ea0c148a88a770d1e16c43578a82834f0844cd88a828207040c00d80131432069c0f0d34b143648cc54141a78946004c00d810f0d4620c4cad81f724021124508410382062864175801b00261a5424f89cf0592663c3e397448207086c9988001004229d431b8a828043006c0d3810e8027221c00981eb005201d436486bb0f02546c5528a27152610d421640138052006c087849f00261b2401086bb0d26040c0f080fe83d718e401491a503d6040c9d58a1c8207006c36486bb020507ae00d810f093e004c36480210d76546c07f869303c31dec8f541038d26078200dc01b110e0c2451380290d921aec00d877b00420b640ea830500521b2435d801b0ef60c5c18480130042040c07f8683021e127c2b785c30d52286a081c0290042004c08186c90d76006c3bd81ea862f0c2400d8a2a861300a403a801b164e2a9421a89bf0d9a1aec3f686c90ef63f2a00dc321003600968d28a8280370c8400d8317005201d459393311e52043c36486c30d7617142e38a930efa546c39695170eca039472a401b862e043c24f80130946175c01086c30d76006c0148075013e27ec07f8025234a27a406d83092be61f6c53985c3083e545c3968e48861300a403a80db234a1b2435d8a93061229cc20f877d099d0c2601486c900420c22012c0290026008407f8a2713be00949c94309906e0c22012c49f094616742db87db1439006e5418013004a008400d91a506310c5e18b8321944e009400d801300420c667ef8a20862f21f40008a7b1fbe2a0a184c2d9060f11ac9e5430582b2052c63542eb950e000451742c993ee00044f7421389ce380a108c9df000227820f5c2d903a907863bd988483ab0bac0d9c30700e9066ec6e86ae83273c44779830f1cc9062e17c8404828b052c05d9345235a0e22082c309031601d206cc0d9089a55e206ccc3d089e30e2069c4110fb2212a066c639013710fc8c9832b126224840cd9196811310fc2484075819a21fc03a80d9019a2ec40448193190e034c929809a81a7064c04480cd1762036403a8c8722f62ccc21987d31496293c05586a500022e942ea8645020a322c23883cd2b1608f4ae88add00da272464984bb0d26034c0b9819123b2009c91f8c8c820b2ec4643843300022e946438bb122363234236845f1e99033606c8001174a21f40c98075190e022406c8001174a093464e80cd19163b94231809b2fb21a54599841527220d54c4340cd832632743fe8075190e03640448001174a033404d99c3166608f40a240cd81b200045d2819300ea321c1269a1d08d202240828b3302f606b4a6290e7019904160c980d900022e9411e8add193a1ff48568088819b1a540c98075190e03641269a1d106e32743fe8089039e05ecb4287c7213e462c9504089832603640008ba5185603341db4075820a03640008ba50112064c6458b330366022406c800100ea033606c8001174a08ec06641b3860a30aa0c9d1a501b1022608280d90112469464540898112036400099b48113022406c91a51856687c06c8001174a064c43e8bb08327022406c8001174a46940c981b3013618cc345880107a620942118f990fa2365c46989cb0e3625cc2f084a530e61c8464841b381b200045d291a503f649c45d8823d08462b7411c83331855064e5c48001174a0f4c0c9809b0c8a49c40cc8bb1253a1f1caea41939712) (ReplayFast.packedGroup 6 0x478448dc201123523ae37988ea925b1b7485f45a9925a303c2d48bfc925b16ec2d58bf8881f103c715447fb3824bbc23f49258d7e14b41fb410f8d2e17cc13c810f2c65247e079820130cd247600099f292371a9ca3f8251004e1234028856c922b0de41b692e4921b107c6754907af6e163216fd48d152d03fe16f80fe82f30b7c0bc48ff85be59ea47ec2df343100b616f802c91ef0b7cd0d48eb85be42aa0a2c2df0289062e16f950480eb062c03a48e785be2452138c2df04e10a5614a807485eb0b7c17a41ab835601d20fec1fd00e90b4e16f82d291cb515c03a44df89be01d246ed65100e923664ae807491a74f5c03a48cda5a201d2014c02900e923268e58074918b5a6403a42d785be0b5a456c2df2f51227616f922e897f12fc03a489985be2a9a44ac2df1851223e16f9592911b0b7cad1488985be5c62435c2df21b9139616f84e490d30b7c8a4486385be4d1242bc2df13b506be0d780748947128c03a44a1894201d2427c2df2fd9212eb1e80749083571c03a41db85be076a41cc2df342920a67f58074904f348c03a482585be6032410c2df25f9207e16f9a0a90330b7cad6481785be45a2407c2df3455201616f9a268fe30b7cbb147eb85be23323f1c2df2a011f4e16f97528f930b7c8d647ad85be30ca3ccd78900e91d0e3a180748f1f0b7ccaa478d85be430a3c5c2df1c7d1e26b6280748f0f0b7cc98478385be45323c0c2df2b4d1dfe16f96728efb0b7c52a477b85be5ab23bbc2df1ced114622880748eeb0b7ccea477385be432a3b7c2df2cb91db616f937e8ec30b7c8a5475da4de01d239ed39500e91cce16f98228e2f0b7c9f446ff85be5c9a37ec2df1f0d1b6e16f98a688b3116403a46d3b1a601d2368d88d00e91b3e16f94008d9b0b7ca0b46c985be622a362c2df27ed1b0e16f94488d770b7c98046b385be59a2355c2df2d8d1a7e16f89808d370b7c862469185be5aea346c2df2ccd109e2138074884b109403a467f85be589a335c2df2c39197e16f95948cb70b7cad2465985be53da32bc2df2639194616f905e8c970b7c9d9463f85be57f231ac2df2895183616f8e8c8c170b7c8b1460585be260a300c2df21d117e616f90f28be70b7c83345eb92fe01d22f4c2df20c5175e16f89888ba70b7c83c45ad85be1e0a2d3c2df20710e9e1d380748b3f1db403a42ff85fe01d2134c26900e909f616f827c85f30be403a42fd85fa01d207ec0fd00e90bee17d8074859f0b3c03a459185be3fca168c2d100e903d607a807484cf099c03a427985be09e216ac2df05a9163616f8780820f0b7c08342db85be0b6a185c30b00e9162e3ba80748b0f1dcc03a426b84d601d2139c27300e90c0618080748b0b0b7c3bd40f181e201d207bc0f700e90b3616680748b034bdc03a457b8eee01d22bcc1cb2585153623894a881f703ec03a454b86ea0dcc03b4517805201d42fc851681ff2a9c07f83f3017e102a069c63301a50b866b38d7305c2356229ec48f017e07aa0bcd6e102f114ee01480750a7a0bb413a8d59019e14ea29ec02900ea033c13a8d730a77514c178959b10ba30a213ac02900ea126413a86f72b462164d1245359c4a0b9c78545319c4e14a61738f0c84ef37141738dd684eb00a483382750de609e40269903001a543c03a809f03b601da13ac02900ea09d4ad186b70d6a1ae413b9a19093213da291c2e91e2109de1288837201e133ca958497296909d694782750052419c03a849704ee20dc8f395b70a2f13e404f4277805256d40ea4275805253b4a828275143e075213ac02904ea003c00682770d721adca76928f106e145c1a684692bdd13e627c96108a2f20dc01495b280ef513403b961089f3400c1798e0a80ef01dc70544f79e8e3c341748f3c860f20dc18344f5ad4a469410b94c288c7107c56642c795ae469455c4293852630ba016ca6d005905d601480751d7a0bc405f823d020e012c0ac81752c2e410c65980612d623b120bac17509323d1a0bac02900ea0bbcd2e41318ea20e92043d65703f206b432087fd0d3e118c163933527e64fd4a2086571052209c4d781750c1a205c40d86d5010d004e009813083fb004c0fe44f38026308226fc01320e5133e0099266898b004ca6d41838026060a25fc0131935101e0098406897b004c47f44b98026252225ac013123d06be00981ae822f004c08b449d80261272251c01332e912860099a4a893f004c25e4495802651a2246c01324d9122e009914088eb004c85e44738026525a238c013273911be009923888db004cb9841c580260712235c0131f91119e00998b488b3004c8d54457802663ca224c013290d110e00991828867004c9a0442d80261532214c0132d4d109e00996bc884b004cb0f441d8026271220ac01328350fde009935687eb004ca9d43f3802642a21f8c01329650fb600993e687d7004c9ea43d380264a4a1e6c01323e50f2e00991ae878b004c8b243c1802641fa1dfc01320610eee0098522876f004c81943ad80263fd21d3c0131fd90e9600986d0804f004c01343a3802656aa1cecf531d9e0bbc7bb439b9eee3d4c1798e3087272f4c20f8cc086df68e4763431f886a0c7a199c02904e201d2197cf3d1e960d8c762432d8c4e185c95c432780521df2192cc4100022df2190c5790b0200a4000857a86332e34bc28b6e862f)))) (q (q (ReplayFast.packedGroup 6 0x38ac529876d1c3a0c5471a4a538de60c9c41089fa864f1d2c41083270de6293e01484991c4e3cf41768ec4948f00a413e83d104f1290e4fd8029299e014402689d980ee027a34dc16f02ce0e12348c029104234dc34d86910fd627ec37983a50e926614840995b0bb6027c9c5924f00ed215e1f980c307ea276410448218052661424c8a4d0de650d43f5876d10fa216440c83d31d161a6ccc18049020e02f40608821047a207c3ba823b092e165cc588a4300c20d441c28857148e656a521c0290f9a290c6de8dbb109d2936a118a3c949736046c190809493249c0148497081d291e61b8d7a948710f4c58965e909f28dc840884f1d16215462f4a3f811e192454543b18762204251ec0290932684a51dc23d00c230bc5a08cbd335a2f0a51bc85d0ad26612517cfe1165128b641b80fe821b04340888c50945700845e14a2990f64ec436d45b789de16dc7d34a25944a2b242d78c0e944f68245038cc08b231b3c36a8590944b2b2456649e78c3a18642ed89e69447184c30b806e9443660c5448569017a3f6450fc855109d2876379804d04f1286e36783ff14331b3c36d810905a9285e456970e942b121c5dc4a13968610d45864a118ac6660a36ac1db001a627200dc1b10002124494c8931126a46dc4ab916d072a206c35686d50035283e3a58e8a890f00045e18487110e283c0008a1116e65e145da84870c06018c7ef8bc0941f00045074a11800228445868bc30c761ac42da85c10b7616ac5de8a13157928460008a11046e2af2509cbbb230a2efa508c00129162f0a507d0ff178d28368e491f094172ff460a92d51835249635b892483b320dc0ec42f588060bd203ec44f00f90d1e1a983469413563c6244a07871a5272502c38d2bed280ec6889fa940354cc0f5449f8d72127a4ffc0292ad90fc604083f08c1b094c30649fd807a5dfa098c255026106561ea819481cf012407349fba8a60c023c6d22501011b4e12b87bf07491276365849c891f123c36944bf8b0e12fa0d7d7cd035d130e2ed878c893f004424f430bae764e2c26182f08283046c0a042f185e20c2a4fbc899077527be6b38d7305d236224f4c19f0711277e0198be090cb03f44ef479383aa1f240f541418ffa21943c9814093cf01bc01349e586e61aaa4f1cfd90f910c166ac8d7305de362209dce271cc204ec7a1413d827a378c1828dc893bf09a4185444f890e11342278c4a827f277c7b8413d827a04fa4f0c3dd066e0f6a4edcde713b637324efc2ef1d99276e1778ddc93b305bc1c249d78af615ba4e9d1a5172127461f9840c939f1b3c33d49cb9b0a361c33d41318e0e04c204dc41101350c660008319173507360e68439083e104c5dc49c9998e46945e549c795e6469456149c58ee605724e0cdb71b7218aa4dfcf471e8a1e947a449a3839633424c7d43f2e765fcc81540af89c202ba4c5c1e5048d15e635385788b6f13b42738df28b4b301456585b70b4a3472182c13b1b8904f609e8304827f04fc73440d981b21104ab34989a8b63f52148c39f052126162d88cf293073d2478683111ddd260635197568aa3157c2a8497f901a0f0a4b6c1e7048525264ae894905d525762da85b915e525264a48959305e32da4a4ccf7305e25620dac5b50b5606d44a4495992b233fc2d78af292b317042d58af086130c2400085a8929316d42d58cf48b1b4204378858c927300045e4488d8322009a2c8c7610ae5122e23c8871242510e65db8001194510de21c8001086d0c1673481391c5d08b63a882da8393336c0008be283671bcc2c24117910e06cc8ea8877045a122c75d88730b22469412889391542045c18286b3075a003c389834f03920f0c446823707b1045e49c8aa123aa06cc43b822d0916045c75d88730b2246941288ffd069e072411b888d05520f0c1ec488d9d764db43ea8f911e3e3e0c0e683e5176d07260e481bf039612341ec87d52a31122e32b8659129227ca116d1d510ee06cc116865712da1a5c443422da3aa21dc0d98251045a122c08b826d111a1d1447589390f3a1c1c3888713123e245415f488d84a2475443b811704da08b40e28ebb10e606cc2c891a512960eecb8e87d50a473d342918f5e822f06cc8ea8877045a122c2c8825112b2252c0ea8ffd111a045c09549598be6475475d91a50de623ac42c950f04f21a5c49c94cf009a01dc5cc8c0d17de2f842d58723082658b2245c25100860714245815504f21bcc0ea491f838a2a74013422d823a247a0d9d1d510ee221c49c8aa1045a15ec8ea88310d2e03ec12881b3060a2562116c57b23aa11e40d38873045925268f893271ffa189c1a68a9b1541246e223845319b516468ea825112362a84443869710e621dc4a4859112ba1bfc32b8305075a1c4c4b9497d8cae25ce17b8f4c92bb1a5c8ea895d12db1d4432c97870f1525767318f4d06263c3a4a4d1d510621a5c128857b0b0208b4182894912b31a9c3d090b5002a0034100867b0c3a0eea182d55b129508b637b80fb23aa0944353820313e606bc1ba90550e220c142ea822d02a618ac2f6856e8b23108c75d86ff264e1d4430e878a88471644c138bf0882f108c60d8bf1082e2f8a4a5c14b03a9252607d81b2923747542e281250a562a6ca47862710de21dc11a86671235108e0008cdb0846341a49cc52b0b8a523c8ea86971062) (q (ReplayFast.packedGroup 6 0x2b042e0887d14a22f921dec499031200a45f1887d17ca1a0c3b186a917b63d1c17b869f0b92684c7a188eb0b560ef20c4cbe300c22a8c560823d04760622551d48b17c502c6a4580b124662bb2058c887110a522c32380b100022afc31c809b1fbe2b9c565847904061a54ceb9965335d02c67ef8acb095e578c0584a759c422bb45fb85a904064782446cb13234a2d62404c7411012469453a4197832e223254ec0a128f52a6687682dc92ff11ec4bf405381ee014a549c16729d52a461e5887a950f1734ce485ce95072fa45f7982517d529ee11e81a094f347c4903497f839625fa53bc03317a129d61408bca94e7068405f86010d26011cc5198c90156273a536c61502f129ae3e981d494d303248264a6185525b2a1e1c41d0785297e63b8001173527a68408e8a8023095c008802313d1210e3a3884294bb57b4810995e94ab10f4bd88c3094a70c0438082f094930014c6a435d86ba37446e983591b9d0d761ae8def06c637b21aec35506ba37f2042c02f010a552a32ec65d1e79291e128825503d5274eb94867a9347158ccc249939ca239343d28e4e88cb18a430a889d10c607d209fc13f1ea105062328140932320cc1d3493f808661d204bc0970fe5232e41b86fc908f214c421483f89ba585241cc46d107d043e024810e8e83274c63b473f846a3aa44d14571814e5f722b6c0bf020d10ae7ec87928317062c2158d4d06c23572215c35706aa351a1bfcec5243a3bba176cd351ae60bb46ac42ab94020a5e3a8874503d5062e6c98d5f06b6354200dc639088e006a076c5d50bb608e40cf40038006014437c80ed148e0a5a076c00301da17cc014829681db03b442288870052000c15580ed108a01442ea938b04a219bc2ed86610e7e062c15f8509012a009c05f909d0ae10aae2ea80032716186430782ad05566054290855b052e0b2c0144297a78203b20c5c84703163622076c0ed1ada17542ec8ee681db000c02885d527161be433986711ada291c1bf982d05660de41b685f30b0220e46b3840d01da35ac6b98297085503b600185f31072359c02886f904a264146b993e51ad6352469a8d8d0e8203b21bfc00300a21be46b68a470baa4e2c1bf87610be60f542b64847800617cc39f8729320120e617c82fb32091cfe2ea8d6713de132439f456d848e186430785c92de50dfe2ea8003271619c42c0837e852f00042b6418b800617cc3ac80510baa4e2c37c82510bb2176c30789ef031634d42ae80bf1b02009c14b81310ecf1e9c6c6456d87ca3372215c6730ce20be46b3840d07ca2f921afccf902af0004604400382ae000c1bc8d6c859734d40c5cd7305e636220a6c2ad0cb500ee6c68d63063a3502001c15700060dec6b640039b1e062c215800309c20b646a48d7d216e00ec4a388ab059627bccc1950f026e0d7c14d80a5029a34a46368d40859700a46b986710baa198417f885f1b12211c165435f84a2176c30c860f0a36146432f835e8857000ca95435f811e1092165cc17000234120c5c15709c2062c16582d91ae617545f7835f17c2104c17d8d6707ca10aa1afc3df1b1e35246be90b7127e233c1af842b9ad60db46b642cb85b21754019418b8006062c014856d05961d9c21586710cc2217c2ea800105b23412215c5d50856211c4658c048ecf34f46d9820b1aa915b600186710cc2217c2ea82d9180a305c6c4842b885615046e088471b5110ae69c88471a7d062e338866110be062c21588cb1b7e15b41798d3e885717546028c1717de1d9c2158db2831719c4330885f0baa0b2c2b6809f031630122b6c8cb1b7e0bcc69985df1a75062e2ea800101ca341421a8d3882af17642ea81570dee1fca0abc1572ffa062a165cd571a7e082c6da418b8baa35246b98d3505b2363c1b2820b1781055ebeb80030c32183c0ab802903161c5c376851f014a660a0abd4350c32183c0ab851f0dda17542ec87f30ce2198416541578006094430c860f056a5e5c28c81572e82359c2b682b10556186430d861d0c1e350c1878d648adb50d4b7686710cc2217c2ea8d491ae6362499e82d91b1e0d9465c4003800615b42e185c90cde186430d86610c1e26442b986f31072147c447873f014e0aac6b39901213a1c64123887d0f3d20e6379873f1ace64043a5872910712646001856d0b92158c496ca8f13dd23e66b3873f9a6a0b9c6b940038cde198400185730af60dfe0148886800700a429c84e104a219c42ed86190c3a1984307804905fe137c52480930a3e000c8158ef50597217c443400385f2359c17f85d50bb653ac1bf837303ce36946ce86dd0e7e24b44c8899311f241ac254800300620b2c69783e51a5924b699e892c949300a42b685c9048d15b633786190cc2183c2b5856d0a36146432f82fe90431754c294691890e2cda29dc69f00510c9e78b82e71ea50c562da85c1158d0bde17b802910420c9ccc2802913f61bcc13e885d10b2290a17bc2f7330a00a217bc821064e0c54014853b07a2294c24b84051e7e0bdc57485358a5253f47c0452987c214d217bc02910420c9c18a821113f61bcc3f583d30a760f4417b8859092e3cfc5298385080a217443e823d04761a440b38209002a597c030829885ef208419383150a760f440148a490a520bda529c9fb00520dccb51809f2716152e2a589fa862b125c0148821064e) (ReplayFast.packedGroup 6 0xcee2bd81ea84af095c19d46c198de00045c740978d6a1b0404b4ad78e76576a56ac43d080a30c2569ca15090e46946564ad18a1e1cd248dc7d50002469448d89c88f9f20f43e74acf88f212d2564c2dd0796456a563c04901fa195c0f54ac580022ff2561c6cf275d2b06025864a87df13841f7465b8cb60be255ec6e90da52aee0008bf6858b0b14787869f1ea92ae64438abb048a660c34b883d04062da455c91e30ef92aee0008245138e11e45b48ebb0c1a036c30286571c312ae623c861d0c361bfc9934aad959a091c43e8fe88db718d455686db13f52ade76683551e6d2ad66ad82e10fc52ac605f80bd1ab60b8462f4aad90b218d4a118a3d110d2a6e2ec82e104aa1d2c1d24a99aaf6656a486c029234a243253dcc4719e633fc72f8cda886310bc2188c1a94ef09542c994a909b6040a241c3b7080a080c2414a4d8c8a526c2354a438f2a112a0f6c90b211906760ce81ed034928be3dd87f294430ac463f4989806a2622504c0c915311f4600687d0940f29ec4314a058bd21d840778573017e19fa4e9c6970b21273e12191d5048d25de36086b907a616024b7cf512f023d5a46ac615191d0bbe74e8e9505de3a0a346c55d00961a32468c70b265d1fbeaf9823e8fcb1bbc2c247db803a1b3c50c85a7040a19ea3e8c7f5152d16163a585848f4700cc53b8b81182a5e145f746a18a5a03ba109c2131c023f342768fd08427084c6ff84ef1f9d084e27482128d070cf401346218562223a14fc29f1df116363d28f5705e61a0a2a5c7df0fca0e9229eca0517a513763a8908288df0bcc6e244639e2a0ba47a8445d8176192c0908026884311747a84403805210d4210818887833d647bf82e91e350e4e7038e5d05ce398a193c3271c610cee1c4808086731a9c2b485670baa3b648a387e30c262a6a183c029009268b411d8a892a3e0e1216cc0490de6288210ec3732ffd0436086816f008e08740248257017a009c014867903ee0bdc20189e50ad23b642b18567286a543c067809f1132205c11e847305b208ec10483fb02960c1c19c8b27145e688ccaf88d120b644b419d8c5920ea30d219dc1ad043e281408d8cce8673027c014887d11d621ec30a86250ff2146c7ef943b145e0ce435081ad06762f4c60d8e7917f90ceecaf88d111aa45b44b789772bda1f446884339941247ec5c142d982de0cdc11d8208821b0874014804705ee100c4f285691db2159ca1a950f0de6095c19d83370672043404f82d9109d043617b85691db2159c310810d092e5c72086c6a30d4e00a4246955d1aee027c03083072bea0434231433b843a00a402382f7080627942b48ed90ace1bcc04f82d9109e1a9410e9423043a00a402382f7080627942b48ed9013e21fc42a849705ee08742b38029008e279420186f30816611419d884e860f39c473385df1cad08760148047060e1b5410e885d0052011c4f283070a7a0bdc42a8275080609b4abd8393139e027c1e082d90aa10f0601486cf0fb50e4e2aa855b1216656c001939a8677352c6c885df1afd0c1e0148497081e011c17b8403043a126447c8d370ed6215443e885d0de6290c359854b0ab6242c0b7830707260cec03083c10402597a1c9c16f0052103c12b83510d8211bc1148b570f46016c89291a5140e0e4a237c02909ea103e2078f4c860f00a447c821d10aa34dc17b80470806217452186b30a96242c0b7855b0aaa279424c876b04ea21f43798257060e0cfc23783f3040e0e9426e8a4124124e6a26ec28d09ba126401488f91a6e090420384730f3e0afc0ae94e70e520c5c315862d0b1a1ac42d4916f16b916363e685311ead152e01489cf0a96027a10ec497008e087443f8029036623ac3a397b0843b011c3f7836d0052274c2f9805105ee156c2b283730806095c0d988eb09ca42743a38d37289a23e42c681f702de0d4410383f3040621fc9d886150ff2455c461809f14820254cfc82410e360574085943b0fa228245a692550439274e02382f70fde273c1b980290806027c84e8076939f1a4caee47ef85ee011c01484030d666634355876113b21b5401444038c6a1efc1ba8859311e1d8414540478052011c201875393f60bc436dc74b10b21aea214c85906e252fa201c02908060bdc0f580bf330605540a5830528861dd44078499092e011c3df8a4d0dd204c436d84292d3e1d4cb7f83331fba10044e9833710b61fba36dd6cf152d100e02387bf04ae00a436d81eb28860c1405f89cf080610043f68a96949b1264b0147ed8a5a1fb24e7c6db049a07aa3f6c6b70cf6249434987ec8db71b6c8538a3c8db700a436d853d14791b6e0238859092e00a4c5886ba808f011c17b86db0ad2293a36dc029139e27ec52684030db5293602389cf13f61d2c014959d05da1eb24e7ca4d008d14f633c866d0ce6199c200878682eb05d47bf40478932011a0baced505de3d62023c1eb05e202fc01480470a7a1a5c3009983130e0e2c0ba404783d60ccc200840305e202fc014830528862ab402388630c0208f47488693139d2ab61c5898700522ab48d28aaf978a1d8c7a34aad80522f0c97f8cba9553010c3594aa785ba1e84a2e458d92161632552c8772b023c12551c44103910a8623982a0830b061401949858b6a2612528c06311091a0e3d28e34877b414443494f4831306245f183bd0c72))) (q (ReplayFast.packedGroup 6 0x1340cf85d50d2a0c1a076c2170042013443e849700fe00a40c480ed183a116c29182a1003a02fc6bd8139033e175434a8a18827308f411c81e5159a2e0caac8e2b0272377a150c07f0052125c0c4802101da21f460e845b05aa148a076c217009a125c03f80290542148c076822d877a19fa076c07f0052125c15085230312085c026887d09320b2418f823b151e18e407691970cfa08b218fc061063e08f493884450d110c7e18f836b161d0c7e93e92e913aa3edc58342c980c22f5c31c82c9170e4e14c2e88e10d123edc11e8b20859300a411d8a8f34490a86030887d00b5008643e821700fe1264084802100c20a8402d8029164e1a1434a831f05921e3c7aa864309ee1d9450286a9195d0a86010807f05410c7e3f48384854300a424b8523063e1e04150431f8cfa47d2150c029092e0b2c116c3070051008643e84970932042403f8029004206245e18c1d070a20ac3fe87c710b61fa442982a1013e075416586330bd2116c6bd911d0cf627540648957045a647c4094021805201fc24c810910fa00841c282a10596216c24b81d5060e597c3538a18860f07546bd8a18854300a43c0885310b621f424b807f005227bc291965f04761a9c215421780fe0cca0a2c7631975042603f8353010200a424c810903d60bc41829443008e551476b80bf11fa18044318a070dfa1b1c3f681590be229c2084c499042e0d4c014876108aa09f436186b902125b041a787f1003a075408396110d8a027a084c35308aa09f435b86c3344a23f432e83c080ff00a40848499021a097403f814484bb551436d8ed6842f00a420c842f0311042608482a1028b0bdc0a282170ace15a443f802903661d1c475849710f629b43994217828a00a40d987470de6161445688eb021a125c17b840f060e21fc43d87330c2a1a4c0bc855b026625ba0a2c10d0932051410b86f30052161427282f7070a1d8414589d8842f1bcc0148585028a06cc3a388eb04a2013419c821710fe08e411d8029021a1bcc2c28497081e0c1c7a8804d11f234dc0d9874711d60bdc43d862525d60c7c11490810d265f6c0cf4217805223ac379858503661d1c0a28a1d04a2013419c8217234a125c207965f234a00a424b840f2f62270a10bc029021a125c20783071ea223e469b849905ee0cec12e890b042e4bac2d48a25014a21fcb37851a842f18948f4887b042d0cee11d8a2525d618948f4887b00b50ce601488f91a6e043424b82f70aa2059c12e823b047208a40cf84f332590c1e0148403121a14a40c4425d8052125c20798e101860974bd889c3234a0624294912484bb597c8d28061042d051601481b30de61614475810d09320bdc38b89a30ad20c1c1c2814530960c7c12e8a4a863f4494201890d183616ac60842a1947a043424c810905ee00a43a5877b05421a4c2b286bb013e00a41c1858f29ea0c7cb0842a180521dec06490a72b3a0bb42f4810d093219ec3f284e5070602ac421410985ee00a434b885500fe02e4853877b0bd20bb4ace810880ff126442c810d092e0bdc3b880290a7601fc11d83070542103a183c23904761a9c08680290e2e0c1c2ea82d885430a848d294ff03110a8601485350052062410c8e2680ff14ec42a8859021a125c24c887d00fe0a84030965e80ff0bdc34b87710052103c38b83851af235ec01487e305ee08f403f42a190fa13d210bc217031101fe2ac967701e601fa127c3ed049d095e27b8028817300440ce82a10047126408680b8802307ac3b8819d06760d1c42c8855004627ec2b1856701f203cc12b833922a61474051808f0022009a19cc33b033a07ac3b8885910aa27ec1a386970671095eabd85db04ae213a1fdc5db03fe213a19cc0f301f2158cabd814b05c268c4427825707f608dc11583090ac60ce40088b5687f708241848407309641bcbe6401b9002006a1ecccf3234a2fa21d1c001234a33fa011c1eb10aa21641a3819d2af60cec4fd82e106862ac407c8c5f0046095c24683a30e6a5c3c239828d0e160adc48f92dc8747216407c802310aa095c24688170ace1dac8a983a32f6664641c4888507b2278486383db231208221ecc08f21760fb415783c72516247c23e95fa84af55ec0b38256874755ec22b818f04af130c1c4402380465b74b7182570f1a0df41ea819e868f27ec0f5885510b2067419d8697110a55ec1708ab518be3b64c8c82451d7608ac12383c91236544a1a1c9fb0ac607aa0ceca3d033a2212164c41f13d50a8675e833a833b21f4418808106761a5c4fd81eb15620b842b1876b0ee268c41e582c905420d0c42c819d090e30b4301814b15b1067607c85670d4a317c040834704120674203894307f6532c1a643478986059c4a1434385920912150c2c9048a02044fd833b03d620c455880f905921dac3b883cb05c21a9462f834708ee5cf420283a3040a0d0c21683ad0e221c1c150932f07b90d1e0f58759039a6384c27885912860b1421c42c993f607ac19d82e10d4a20c462f85631562020434b8ebb03fe0734164847b26ce2b4c42c8347046e03e4860845d16ae250c5508a78868f2b4c4fd8ab5113a250c4c3839f053a08a412389cd079e0b1a164c33b05c207ac352883113f6317c0ff85590d2e65a41a38ab505922b4a1a3c1eb1d7608dc569885907b20d1a56cc025090e16ec2d58cab194d) (q (ReplayFast.packedGroup 6 0x18e400086ad173a018c7ef8b988477008452f82a1000218e40e7801b04760a2c36084410d5a1244a458b9d12620b1c4909139232e578c2d59009172a1e645cb428b80420a2a150c0210e810a4e87f8b9e851727cc4f08a5a84eb24ac21b426f9ea237742748f4e807f00fc02182f084db008448e8bf284bb00841ec425785e223f40f542458042220a120c0212b4108f6c40932e847700845c6800118cd08e60e181bd069908b60108beb234a0b9210cc1c1211503560108aa301a9085e0de818f03e9076e0108cef0b6a16ec55d41c780420c220a2c021142a0d2488c40ff80422212030c02101fe1d4c03085f3021a1a5c42c86cf0ae50436010888680c3008403080ff83aa2164443409f80420912030c021110e027c36780612af618d4037826d06f6084442c8853059619ec50c820304720fca04fc02110b6221a043c39b0b1a38ca037c02132c5018631a876100c201bc349859080df18d43b0806113a61f44361406183aa2164272828b3111016e010825104aa0042023c7950f2e11b2014c47d0043125c01040238d9e1032010c02300b6008c02480ff0052011cad488a5284602fca958a970d6e1c5c0aa8159029600a4367859701fe008c0108467152e1b1c35f82510476169c11e806110fa1a5c26791e710921f1c04f943b02c2129438d8b270f9a50a49e688130d1626bc29e8c1d10ce2e0a030c0230042094401485a7092e6884013887f145218a4312806f055a0582023c0470042043411640478932095a011c497010e01840a280230042021c0308145106e688407f823d05e2479cbd98499008e0e020a2c0ff028a0bc40ac8029060a07ac0438061017e0084abd80ff047a00a424c804723a61a641c086010ad6553c3ed97b2828b021c0308029147a1f9424c80470705021e11d80fe80c3125c01080ff047a00a404386a510fa071c10b806117862d0465d81451eaa37dc17b84e5013e1a4ca5e8a4f147a29cc76c4061808e28f434c91a501fe08f403096b103b600a210bc029004203fc11e821914260184b588047147a1a648b781db955e3f7c91982f70e96027c8908bba838f071c01040878042021c0e3c0ff047a00a424c804723a61a6412e8ed72a8a0bc40d085f124ee182a043c0ff047a076c0438217038e2dca10bc0ff047a085c59a8b0d0c5e2d1210bc21730fe3282043c0ff047a32f46178a571786327c0438b40842f56f48b78bc683b728ec07fc02901fe125c023824100421014a3a80c903b6090401080ff008e125ca3a94bb080a032441b949310fa126401482f12a220b4ccc18863113a12ec1c0954531ce085a120c02901fe12640238497004221fc202883d13e6102412080c904de11942fc887a84df03fc527424f9d6a20fc0cb424d8be61ddc47f84f8845b125c20240ff892e03fc010419f8f3e058207fc02900b601241288a2d10fe016c0248251005220f407f405b893200a402d887d045a0084202909d3449016e43f805b04ea09b41288021045a125ca3a83f3040e19b4339887d106e688434c91d3080a0f44233826f005222543d6865110be479c35f8b27345e09343e6819e849b29dc26d859b062e181402e9a55057d08e62b993a133362904120422d821a00a402d81b386da68920cfc19f1ead04262e58108833f00a471a818985e63df202dc19f013e0624014805b0ec21aac84e81b30fea01da0cfc19f00b508662188cbb086a2f0a0cfc18900521d8417b86ab09ca0a2a0c4c0210052062424b810d0daa10120c4c275004200a40ea84990312081c947819f05bd085e5938292833f4a3c36180430016199c41b86c903aa0ff4200866d05961e3cbba96890f5a1afcce5418983aa008441b80290ec206242348409042e5ffc0cf42178d2a0bd43c7419f8052027c82a84f88313008441b80290ec2125c20485d3201e1a5404f97ff09f104e62378de682130784076cf711ea20bcc717407f9e1a0ba47a3402180fe0084126805b88c200a2010c02101da018410b807f148e125c01481d50a460124084805b16ce33aa084c0290efe08ec0e589f681db008403f80ed005201fc08484970a46008409c91a500b6517a09cc02900fe042424b852308a60622084c0290f02067a076c05b17aa4694669405b8052100c3b18f548043085c03f802904ea00842eb80ed0b5a6504137826d00b61e0408487c3003a232a084c02923ce217c04f950709f1016e076887d092e01fc01485230212469402d4109805203b403f84970a4621f451340ed80fe085c01480210bae4a3c13a887d092e0184084826d027203b4b2f8522827321f4030810900521e0409c4109821228aa09cc06100fe085c01480210bae4a3c43e8275092e1264137826d06e620cc076813930f62c04b2f9920827309d452380290aea145ca83885f22aa20d426386cd049e0902076c0290476072c11a88e70c960752010c07f093200a427b80ed10fa085c010965f04762a3c0cf40218052085c0108219093201fc593813923cd0866026822c833f00a424c807f344903b610b8029004218d424b849900fe148c0768b270d2a217c09cc83511fa6892076c07f0052125c29180ed042e008431a8a4702720b6c37e86bf0d8e133ca958e2b124e039420f8ce4827303b403f8029092e148c0108217017e249c20f819f047a04e20cfc2191c5504e629180bf003a) (ReplayFast.packedGroup 6 0xcccabd890a86730f4c1e282448667175400188c2851f008414743138146097217bcab302ed0bd628e825c85af00845ef800119b10a9640681cb25650a86053825c84db00845284047906260bc023858084971a2c2ee81852b9d091e26985c70d46191c0518d1733f6146c330866f0ce61bac22142338c86026499b41f18a564ebc12e41c7951a05da0bfc2670581049e8c7836d12fd00460108887054205fc0088737136e07c2008c0210542097431e872104da0f7c35281c7138e0bac3ff831f024e004412a90b50466199c33981ff040228643d085970b36591c53184cb09be13c42528742846720c40ca88772ed6591a0cac021048d00460108127054209740e389c70ffe0c7c175817f0e4220c43528011032a1d641198877048f29941234233aed6173cb2385990cc619bc309862709b6136442f94af1ff2092a0cac021054209740e382eb02fe2724400863d0e42495a008c021024e0a8412e81c7138e1ffc18f82eb02fe2724400863d0e4207fc10080110eb2495a008c0210cee199c12e863d0e424a3c3e38813136e26843d987850b2e591c531805b002203bc0134127804209b41ef883105420974390817f123606540e389c70ffe0c7c17581f1136e26843d987850f6a1d6409382a505ae63046fd8d8502c264841198a8685af291c09381eb03aa09a408084c50d2e176c0ff91e2854b18fc3c941f18042097492689c8838f0a840bf81c7063e008412e89c90f2219540f841c780420a840bf89c904ba1c840e3930703e308dc44641c780420a8413683df03e208b44c28125032a05fc48d89c9100220c4352825d135e26c48db8955046e22340d894331b320e54569827f0652071cb1184cb18f22fc434788fb04ce0a949a3859b31ca0b74292875c854b21cc3ca8797055611b425f41f180422a7c3cc81170cb200420e3c021024a097431e872107be08b44c2962309e2385c63c8bf10fba129403888fb0baa1a548f387e90e02640cceb82f514460f320cac021054205fc13683df12362724400825d0c7a1c840bb88090e6a0a949398aa5138e26bc4db91b70e6e26846cc9a3b07325db4446832b0c120c7c5698a9f24e208b4b1186311a0505fe010918905420974390826d02fe071c18f94c7099a203423d81cb07be07c43c2810b25e505fe010819523120974390826d07be1e543cb817f048e203423d81cb07be04940f8c23504022a9c0f8417f82fe5c3c50041f19eba07c473d83131e4d07c61f18f16832b008415091890f0a203412e863d0e421a9411b89c713e226944a7819502ee1cd403d823b1b0a379426581f0832b00843c28237138e27c44ce90290ffe0c7c3cb879500c6203423d825303960f3c83e923317e2340c9108ad313f211b40ca82d68543008417b825d04da0004150909323120ccc58e8237159a1e144f883df1546269c49d84908667008417b825d04da0ccc19c82a1212646243c2880d03961c8441883df039e1924123834d046a199c010872107be2a8c248833b126a104c2088957284e3b8c243881502e605dc3e383c70f110d360108125210a2a8ca6389c08673008412e82f70e4218f423d9093303649ca199c25d2466008419c83190d2a097431e883104da0ccc84991890f0a0cee2498935126e255c4d088152c621eba19cc02106320004418826d04ba104c208848724e21fa48f385810eb248cc1728b1d0b6218f43da9257134a267c303894f284e13c40b99a4c866749cc44f919286331c8412e429580420974c128033150509b614a82f704da000412e8bd305432004c0d918a852b0a8417b829504da000412e91f11f1a5cf424387850e420c640a98125038e531c7b7431980421c841238acd00c627c460a9761133d0a8617b826d00020a8460d42f785ee16ec12e42f7aa72097214ac02104ba48cc0e4426d80420a847f78295138e0bdc1368021046e223412e872106321e14199812505d247c411689c9130a45dca1543338042097418c8785046e22344f98ebb258e0c7c32a89c923e218341458a0d231e531c08e812108b10c660108237111a462486789c9024a37c418f429580423fbc150825d026e0c1c41e820308f20c5c532826d05d60c649d8861b150e0a543ff831f80420e8c5f6429588f24ec440588070c4a3aec1018a65018a20f41748593045a198c3aa86cf15920e9c14a900f0f8e44f4800431980421c8408587850ffe1ecc4d288bb2bbe050c5f88cff01ba0ba41164317826e0a4a184c02111190c1e01082f797b246940e442a5804205dc40482a485eb04940788533204d0ba60108479040620f48f099c90a562da430d85db0bb2453c26283eb0b12127a16bc4c507750b1e0108b6929063aea12ec02104ba2bb4a4582c684bb008416b8e210c06008412e800105ea2ffc16b8e2105d230041639785179a018c7ef8bfa85eb46ec16342d784ba04341638001046e2c5489c8021058e0ba412e8001180220c410d81370d4a0c240ed85b50f322a7c53a82d7022e02e2174d0ff04b90b6e1e4884b251e217cabe86610cc652a42cd815902b6184c9c788c505e226f4b8a42c98d6e161c1398a00858f00845628cf2854300849e042938042091a11dc7250b7e60c20bbc2a100020a4c010823b02ee0b1c1648602858f0c64150423b80420a840008a5f04762c24a458237058d0b2601082a114be))))) (q (q (q (ReplayFast.packedGroup 6 0x17cc159800b0aaa1d84028819b02ba1bcc47c8d370422142c394876f0ed60fdc1e983ad10b208a4224801501661e0c3e0951509051dbe3a3855f080e27ec2f982ad0ede0c423a3c10d0336002c2af826f04ba101c08bc9fb0de608443b58d3711f205741968747074a2164d3b87c3056603fc1e5915f13ca40ac1218575022e21ea3e1d63913f51d1ed3b87290e0e1c2491186c10aea21ea005c55f13f61bcccc2800b0e8e3a2a005c7c30016005e137825c8017101c335800b0f86101c435819b0abe3d440ae89fb0de623e469b821105663a2c3a493af10ba19ec1148859002a013403b9807180a00cc2d18c0c802b215c13e400b8f86066c0ae82110016005400b812108ae090a3e1c40710d6157c4fd85f3055a0c42203c19b02ba157c4fd86f311f234dc108873300a21d842039071271623543218c5d016615943e1906107eb0fd41e680c715311f0e20399848acb19943a383d3120d101e399855f13f61bcc47c8d370aca101c33c8a1e880f157c4fd840711d625ba203c19b02ba1ccc2af89fb067608a43b080510be6084420387c300ce0aa442c88568f87066c0ae822913f61ccc3b085f3057e0f1c3c1c4e50052103a203c7330abe27ec19d85650ec201442f9819b02ba23e4108840707e6019c15f896f06da3a9c202455f833627143c1819b0f86157c2ad85c904ba1f3484e87d1112a36bc6d584ed1a611e1eabd87868fa334bc6d484ed1b591f363e18d730f9a09143a5855f2b3a1dfa3e6c55f05d91f0ecc2952f0f5f217417647a18dce172474547838e961e0c42a86e71d161a5c6bb8d730f59066e04d8b6503361e846b989970ee634dc0868855061e15423d0c09b132e0754062819b00c204341a6c6971196217a0cdc10d01360d345b2859d05e23d54149808d10d2066a1a6c09b132e0d346b9998501361bcc4cb952f1a6e3a2c42e9081061f08a404f40e782b2039c1b582f905fe3d543a08ef11e1e0c3c7318e0d12e5039e1b587a101ce3d543a08e0d12f91e8654799988f2703fc3c7c83110bd1d063a08f568ea737743a98f5286233bc478783111ead1e2e1bd93de8eff286c3c546ef85e21bbc2c7477b87d6166a25ec02909b212f23b8c2f1208e27ea3aec6e7141d196e0bb81550eba3d540ac84210ee2052c32d89a922491dc60a5817702aa1d740f5829d15563cf405f87711eaa05643bbcf510f4e3d5a3b8d5990f424b1c39a98bb0d3258223aed50f053a561c555456d8ada07aa3a9c4ed1e9d1d0e42c810c8e831e947a947338a3a28e412e426586c6099232cc6cf0ad50bb64fd959d05da225231fc3a304ce5ac22ffc2b532a607d22c7c2f12d1e27ea2b8c09504b90bae22d85f1098a0baa168c4d304b90b1631f8aa705a26302058c71b0e4215c412e409b81fe027c32c8001159a026c2c78aad0a2e3aec0df82c51fbe2b2c2ff80b1090d17fe32c8001155a104e938810c858b1a94406973d244e17fa04dc65900022b344ee801107be043441882930c8e026c031852915964e4c5128315054a404c3cb87950892000caad819c813719640008abf021a20c41ef8acd13ba0044a918639144a0c5404d982f0f2e1e5434b848708da217c023875908260b1238bcebb207e456a15dc267057517fe9198fdf04ba42c4565445b8bfe11742e0845a8b6f16dc7d54439887200045bf47018f8e05cc19485b4892b5ac415f43c3839e169a19bc80d2e7a11dc9f08337226e19dc1038495328a0f0caa492c68dfb203423d8529022e1bf41008aa70172043237ec1cb08f608d4aad814b13f51b6e031810c88632c5c000843085d717c480982ea8dab0f7c50040218042246a241c02109051b360108a7a81b3008406c434780420d1a364c02115711b160108ad48d8300844e746bb80422b4a356c02123791aae01087ee8d230084404468980423432058c021016119fe0108a5486bf00841af465d80421a4232cc021138d19560108a0c8c4f00844e4460d80422852305c02113150b8e01082e2839b00840e6447f804211fa302c02112d9072601081c8864b00841924603804240ea08bc021022d17fe010895c836b00840da44238042108a20bc021082d17c601089588bd300844a442eb80420baa2ebc02118f10b9601082e48ba70084ab7407d804201f2046c021011916d601088c88b5b008484945a98042312a2d3c0210c0516460108d008b1f0084573458d8042228a2bac02130bd15a601087d48a7b00842ff453b80421f721c8c02107210e1e01083868a6b00848a745298042462228bc02116d113ce010906e89cb008461844d980424012267c0213235130e01099d289770084742449f8042332224cc02120a50f5e01083d6892f008463b449380422a0223ec02114f911ce0108a3288df008453f423f804208fa234c02113e9119e0108cfa88cb008465444618042331222ec02119ed116e0108aee88ab00845f64445804233f2221c02116a910e60108c42886b008467f443180422d4a216c02116b110ae0108b46883f00845ad441980422f62206c021197d100e0108b4e87fb00845f843e380422fd21eec02107b90f6e0108cac87b3008454243d180422de21e2c021188d0f060108c38877b008459243a380420f6a1c2c0211a110e0e0108cde8703052c080436b9baa0aec0bb433f867e27421a6c77313f5090e01082428677) (q (ReplayFast.packedGroup 6 0x5e604d845b0b72000418a82e481cb023434b866305e2291c0f5881f101e052c0aa80bf004e276c025961709d20974b0480e881bf09740ed85b105c9023604680cf10ba0bc434a86972716023442e82e101ca216c0ad80de81cb023442e885b0d2a1a5c9c58845001603941798f7f1ed2033c74e820b06ca1b8430681b31e75039634b808d02f20004072822c82f3002c04680cf10ba216c1798f7f0d2a087479d835902f2183206fc0cf070e037c30584f885c3217404680cf01d9023642e8697011a04fc34b8774827f04fca9584631ee1023634b82e1011a217471942e1a7261a5417782e118290bbe00092d922e50b8633e86ae85a746442da42c19c623ddc2a08f668573191c12e42af874a0efc19f429d85820a1e75b817684e31c2c383859884df0c240008b0684c703fc00888752871071e15c81c681af0bc40f580d713b602fc0aa889c84af07ac17882498bf2058206bc0d70219066e37f851682eb080c04f40d7860a07ac17880bf2af6232c8f380d704ba05d4b0b84ed09d20e7409f819b0fce1f847fc81310e12098a0cdc1eb05e202fc465920d0ee905d60cd93a32419035e13881eb05e202fc46591e7060a291cabd80d7094a012c16981070b921a5c906855707fe1f1caf980ff066e17e454b82430f46058429a96cf0c6603843fc8963102605cc2f340d784e207ac17880bf00e20c14abd82490c02035c12b851d02ea1f9c0988a3504c703fc109c53510b6286a0bac07104e2092412b851d03d60bc405f860101ae660c40796171196479c52381752f8a0e2cc8580ff04c608dc0a58213219e0a5c1f642638f46177c17742578eea0bc2124c2f1060a09242a985c92be6027a124c1eb0d2e1962109c17704e201c412193f107460dfa0dac21305e9063631c86331829061e7b284ed1edd057e43d80fe82af08c4913887a80730804017d0bb123d00563a780010b21002e005802f002a012c2b386f10992206408380bd018266143f583d31531005e28f825c802b00e4017800b02ae094402486f32af605643998d73029a213c05e8017046e0fec48f90bb0029005e0178039001605640ab82511ae650d4abd8049146e1bcc4278679017a196c121846b002e115c0b3984282af002c01c815702b21cca0abc02f0016508c01786e7021a002c01c82e11ab602e4427886b0cee056408680b9346209bc12e93af01d306d417285a300f310d40008c0e80b3508c05c40398016026c01c89cd0e6600bc3738d771ae60c3c4274039805e2844005402f8072002c017804901d2192a01cc079001600bc6bb8059007205343a9825d062203a47aa81570ac2170c3e4809f052602f47ec81950c8e21c4c7590350e81055e0749983001501e618880e900161574cc14059805e03a4496800a8073002c017804901d22a3c3259998805f07ac00585f91eae3d5401787a5073900be074800b113200bc4ed9443060a0c4404d870d00b20a6c79e807b007255fc12e83ab287101660178177055e3cf2017c00b062203a40f5868d1e9e3b1c05f89db01363d5414e8ef102ae097403c875309da13ac27199831512218c0bb85611d2a0adc02c815f04ae00bcc0086c70f6e1efc47488fd1e66233c1ef965882bf66bc149402f9de207ac37481311eae1c0c7aa873b1d2a3d3c24d8ec70dbe09246b88d7504ae1fccc00802f06e269b41e388e900023ccc4bd842b10060e3c45e40599d2a3b1c0ba85fb2c220d9c019802f9d2a0164763802f03d63d54c0088e911da23cc460818d31da061cb088f3302be1ba43df81311eae1c0c143831b071a2634a8842578dd23b1c1a9835b28323cca0abc4e1053a3d5476386df13b600bc005831101d207ac3468f4f017e0c1452399831112218c1b581770a72529439587290952027c0868157128a57cc477825704c60d4ca46431181d2026c00589cd0622660c3258ac7305e1df2188c25d01d2026c4e6800b158209ba13ec3d32419055e19c815681d3002c7aa80e908421ddc2fc800b03d6201427b419b809641c42b640e982b2002a016cdfb152d002e00580e9005a299c0308157a41a0432016c02d02ae004407f415780163d540468765005a090c178876302ae21a4c6e86a904b9055e0ab839080df195c561402d8016066c016815d03aa0c447aa402d80160bc4037802d00de066c2e3800b05e207547aa835f05661d043a88a970256003413e435f80166892037c19b0b92002c7aa876500de3014074835e849b0934d12435f85e20d7c1bd9a2486bf0bc427c817986f26892037c00b1eaa1d943b1819b0b9203a4321806f33ae0d7a074c00b1eaa377417881d5033617cc14d817909c211242e48507011a1d943a086571c52398c8d280e88893002c0ea8f5503360574188c6570eed05e600582f120e2230c349876100c2482400ac6c10022090a005c55f13f6002c0bc8cc302f2097400a875282f3157c005819b0b9227ec379876d002a0c9c1888179075b1c8c0bb417985523cf200ac00b0336054c005819b002a03fc2af89fb1602141c28885c9330a21740bc8d370f4223e484088590e8a14041d68c5b1d7608ac203c021081d0eb647c89fb0422090ccfd96150f461e0c03b804d07e50056005819b02a6157c4fd91813331002e2af819b080e1d1c0058a17002a00448ea401593f6230c43482428017101c2af89fb0e8e) (ReplayFast.packedGroup 6 0xbc018808d063201fc193405980760124554957b0de6010c13c802f00620844046952f0fd623e41938087012a0c62024c0310f5d00be018803b011a00ba018d423007600b404680310172158c2b385592af60b6432f800304ba19cc3388d7d1b02139c4e5403b809200ec016806100b2660a030c061106e00ec016808d060a07aca2180c90eaa05d433d40c9807607aca21830500c2023441b87ac80c300ec030800b01ae0732030c049007600b485380b93305012601d808d05da0bc201dc0ff00760124016808d1062018442f876b013e094437983cb0022000c064819b0f0d0326008800304a21bcc1e586a500163aec0e68293037e191c31584d5074a1f144f2836d0d5900ee024802d0136023401d86f32a5e3a2c69b88f921020324079803b009254bc69b88f9011a1bcc74590810e9221543b6802d0b96152407c820326ce160c20340f381e600ec024952f1a6e23e404686f31d1642043a488550eda002c01680f90406172c2a484230b060cda07cc02d013d03ce01d80492a5e34dc47c808d0de63a2c840802d01360326187813c807701240ea80c9018a00ea064c049005a026c09e81d501e619dc06486510a9103ce024802d013604f42e7810909a61a8c16581d5011a26643bf80fe809300b4cc1802d013655ec024856305b2000c6c085bf04b90126abd8049005a02344f780ed10a6278a076c08d0f25039641880fe80ef19bc199856a809300b4547403b85e202340ea88f710be18d4367802d152e0b54363829310d23b9c356809f04063c62018c02d330500be32f82ec805b00bc024803b13f617cc018865f005a1cd4b67866b0f42045a024c08d005a00bc176802d1a4200ee016804900ee54bc018865f055a00bc046957b0ee605742e28895146200ea059c05107e607b203bc031009200bc32f82b300ed021e1f99081055d01de298800a809300b43d7802f805a00c43738077286a55ec128880506b60534024802f02aa052c396870b0fd603cc246891f2c2a090a03bc02d010e1fac01680312e1e00be0168031005e1ca4a8780590cd500be0aa8159005a00c4373807700b603cc2b385590ed603e451a80b32a1e50d4402814d067e55ec0ed835b005e0822059c077010f01640164077805a00c437380b3010e55ec03b40b380062a6a03bc14b005a00c443596ff02b21b9c0468fd900ee528c024875d036668c2043c855005901de0468824806300b4018815902aa01dc41185670992012c3788e1f30c6187c26a88190c8602342b2882480ef00c40aa815900df147412e806f00ee061c6f1407789ce13bc6f0406f8a3a01bc12e403180620234176802c806300b43798087067200b442c800b010e000c379808d0166054c2e485c70eda54bc7458d3704ee42040728eb928a200c419384e1026e0e4c02b80ed009a01dc255894711561c8c04140ed8de61acc13c80ff0a6a1a241ea853081cb00b42e4952f1a6e000c04686f31d1642043a4821100a20c5427d85050ec249c412186890606080c20784c3004102ce016885910aa021c00186f30422023449f851d11aa057435982792af602cc19d89e8816755ec11482430c8e0f540598856810f0974390808681b3089c188406f9ede01bc6f24087864e55ec016808d00ff361444a406f89d23d9a016c02d00de0e6c06c808d075a075416580a5001603940a9807f010e06241798d8b14366124c90407f83aa0b2c3a8807f01fd03960ea81610cae0572037c0ed011a00b406c82f10c6a0754165806f0d865dd407f948d00ff55ec3bf406f805a0bc432f80ed011a0364429863500fe0754165957b06f61fa49c580e502ba01bc065867b0452090c323897881cb00b40ea82f101da1bdc3f0813106f655ec04680d90c6a0b2c0a980ff01ca084c8678629269a090a072d57b1431036601682f100fe0754165825d20e2039406c839b011a55ec07f8dfb0efd03b601682e103a9036627384ed01da056c09c800a80ff00b40ea82f1011a018442f900f0cea20c45338a05333647544619271048500b60aa800b005a07ac06c8a6b06f601fa06cc02d011a217c807883123aa0362016c10702b2023432c810702b2052c079834d005a1f4c3f086f7027e04c4c258155148e053438d88cb23ce0dec087808d2af61f1c252824d01f203cc4f387db0f02286c246802f082a2a549d88141089e3cfa0a0c49f20024f34327868b08aa0f8c0a083d0827f0564124402d82b2095c08380f3069a056409f8557005a035cc9c82de827f023408381590cb1041e0aa8159011a04fc1b280bf119654ac083860110be035c4ed804b2c2e13a412e977505bd036624080d90a450d960f58049020e056409f835f81be5714074435b8bb6216434d884e867f543ca1a872910720fb219cc0a5111d0cde8d2853d081d0c562ad908c862308a411583ba85df1874bc142e1811a23dc42f424d91861fa43b041db87da1ca42ec83f682af16ac2d1845c81cb055c7a7408d8d2e023407280de82af38b41798f6881cb039442e8697011a167433180e9275e582432b894a81cb217434a869701ca4e2c046859d0cca026ccc181db04ba0a4c0ea8647049a197c09e8a350a36027c0ab80fe849b026c0ed825d330616749c582930c8e147428c80a709a609342d241db8b7a16cc17241b38b3a1db42cb80e881cb2174046869701ca))) (q (ReplayFast.packedGroup 6 0x136203fc07f34524364205407f8cee0fcc1028757167e583c43984710f3d01ae199957b0df20fc47ec82f904a20e943e380510352071420e806b32a210f41d783b703ee19dc40a8757135e1e1443b905b225a087cc9e85a880d70cccabd8fd900a2094420e81c50c524e2c838864300d61d34225807f029604b203fc02909ca3e8c73a831d1df901ae0288251038a05ac1044061a71600ec838802f14de1be412880030e5255ec3f483f10fbe0e9c44880512a0e0ccc01181d500b229a40fe84ad00c201940b5802680c34e2c01d9071005e29bc37c825100061ca4abd87e900a2541c1f887df074e07540fe833314d212b401182ad002641c40288251010e090a01dc02f1122004c02886f92a0e41c49c5833304a2008c001980700c2422439482ad07a655ec42f859f05fe0bec1d3805900d618a423a83cb0f8200ecc51995a80774d6c001859f018e14dc33b9a290076049425e84f51e7d01ae02890710df24e2cabd95070026190c1998043208101869c580510df2541cc03802f112241c432183330046000c072885f05fe016400182672af60944c0f806507e900fe3d38f48805f094437c938b00a2541c838864300260ccc011803f10b2214c0308c5d0a9600bc32185210c3e3f64cfc81610e9a07fc121402f805e0752030c023007e29bc15f938b04a21be4028950720e20ccc27d806100d601fa046c1cb048501ae42c87130a9655ec3a8874d2162075405e816b00d6009a03fc859137d018642c80ff10e626fa01fc2510df20144a838023007e018442f83d30e2a0afc17b406184a2000c2cf8044807f008c028938b20e21be4a838013300e1e4cabd8061007e03fa030c0030c86094462e84bf06e652e202cc13d0093057404d403fa71641c427d90b10006014437c9507300e094432180130046010c121826706e608bc0bb84bf0a6a1c4c559401380460144199938b20e21be4a8380130092601c321825100c207d45208623037a009c01f805903a90186011825100a21be4199938b20e2541c93881470026601c0248ef50552018403f80fe810f0364114960e80ff07540f187df0c865ce493880030d4a20c4534808d2c1e009c04a807f03fa0d2c9728086812b1a943a88873112e152a046c8310d4a0234439930f2ab65d1c1f9408d90621a943ef800300fe152c0fe875532b608a4043c67f00526482030c06101760e0203fc4d510161c62030c1e324e2051c15498071dea0124321973904a2583c030801d00fe152c761823702b24b04445861f02c203a43a684f307e613947ad407f8c8631740ac810080c3000c0138425325603042e9885332b501664298a4c80932164c03402d8d4a202c315401383ba4e2c81780510df2541c838864306660944001802d0026217c2cf957b208201161e580fe805b4e2c81780510df2541c838833324e2051c07f878f0006167c068825104da0774321957b01fe0f2cba394ae80470114011802d0df24e2c838950724e2029c0a3402d8046011401692ed10b2000c024402d804600b4bf981e50bed00b60118045000600b4024c0a311b100b601193050d2a3a92011c04902aa008c01682f0809300b401180450006236201fc85314d100c6261862a805b008ca9880450006161cbf999892a0e142427f802d0062163401f80a5074500fe83086432af6175400183c7075205dc01f808f00920f341af8db0809309540aa8300807f000cc3b80a90032109a018d7f3331200b43f4957b09fe142402280030b0e541c01195310f1a553c018842721620ecc0e3403180061fa43c68d1320c255ec2ea8855007e023c2128030807f21543218d132af60a1401f835102f20f7c3f48353000621147708f931f5a38f421b803512524194132403faaf6190c14287e90f1a41842ea87c1151600c61e68a6913f500b6cc484ff008a000c2c395072fe6008ca9884a510b2020432185d50006455401696b1084e684425c8604805b190c038802d0062026c8aa817329723b5c306865d090e0744232937b118d00c632185d5014a023c01881770e46368cb7381c6806306048aa402d8c86455401680810006109c0c1859f10aa55ec8a1402d8102000c21395c12162684420e4023808a000c37c8333271641c4aa3950709fe00b417f82fb0062243c01186d11442025401f86a303c2368201fc643007e42c442c80438302601a01fc6290136000c17f813b05f6094401dc855047e08c406c83311305008e04d82ff004500c6001802d05f60bfc838938b008a1be4a839531014a280c3c58286805b41c49c586f904a20114001802d00620294047827b1a261092018c02d20e2011437c9507271600c442995c10c860a12018c0450df2541c9c5860b300d00b6838938b008a1be4a8395472a6200b4052827b0f16580a016c0450df2541caa3938b2a6200b2017c75102c100b6001802d1442580a016c09b00471e2c133967f0275000e01d800300460bc401f802d005e09e401880a7052500c6001802305e200ec32f8319073500be001802305e21bdc00180ec8047008c05f803b005a2272011c00313de00ec016808d2af603fc4188fd91139000e01180030d3d008e01889fb0de600ec3108f0d1c4e0b9c79e400380b200ec0248aa92af61bcc0218279106e00c4108802d011a00bc00180a7012a48fc35583f3004e0cf4011402faaf6) (q (ReplayFast.packedGroup 6 0x4403f809b0286021e000810b0222404c18f407f804a03fc00891a500c20004116807f133626744d2899f236e441c87288bb12ae021c04d845b01ba02c418481bf018e072401080c10dc6125a063c09b12a6145a060c00103f649ac20d83db329e610a058c011234a0324086408780fe2694872802501fe004403080c701821e144cf8957133a25544cd895f000208b434791a500f203a4550852728f2449c60c810b0c1217f4c0c817701620044052899f12ae266c8db93070e36021c101847913e620f4c5c82bb0e7d021e8d28001039200848ce8d99010e0f6a063c07f133e255c4ce89551336257c8db8001004a08b434780ff0022469403098e300f203a43c8852728f2449c60c810b0c1217f48679819039200840bb919d014a0f6c11b842d260e366438d808784fe0aea03fc02501fe0044000807f0f0a1e4418f98e30002009403f8791063e1e1407f828f010e0a4c008810d037e595440385d50c86134c01686a7000620c490a83a70796290c3aa98e50452656a043c001004a08b404d80dd08b601fc3c280ff00221e4418f84d3268e469403091731dca0f6c14981bf018e021c19040c78c8e1ed438d872302ee3f9c1ea8b39211a04047204087804a03fc00891a500c200043d28087085a4c1c87380c8810f1e943ac8001004a46948b9822d0136037422d878501fe00443c8831f09a64d1c347806110021a9c0df8647018e021c011947b0581031e0df8001234a45cc319801109a61a9c063859b202219bc33b826314c9031e085880102864f0c45b40878f4a1d6441884d30f0a147c88b84a5279a1f1c42f86610cc618ac2cd8875330253644c9831b1c3501fe0008025045a1a3c07f8011234a0a3c030807f136226e44aa90e5018e026c22d80dd2fa21ecc3d881770e360c840648309037e191c0539381094a004c2a2901b0a4a0c7c06b9173010e3b9435d40d789a620c4353995b242a595425b81ff100e13143bd40c980021904b6b9379248205cc8b9906107b5031e03f802501fe018406380b101d201fc4d7895f0002009411691a500f2449c304947902161a3c29389b112aa30648db80ff00c220040e780c907320e5c21e802106520bbc8e9972a8193009407f8011000209fc34880a50f661c6c15d8494818f26e48728011024a5bfc060c4f3024a582433b80b10b8e571426991a500020a3c25a823326f245ca03fc02501fe0044030880100fe05e407481252c125bfc33b80b1260e1bec38d8177014a4b0427993028163000411b830880ff4c5407f810d0f661c8c0bb871b004a018403f87b1000200948d280ff1062479c8b9872302ee000c13383530e3e1c7438d822d0022124c23e80610eb6021c21692c90f8e1f2c42f897b0cc623a412f8293014a0aec8ac81eb258e3b4a043c72302ee1c6c0008025045a03fc00881bf0c8e029c1ea8237308602c404d938102e609fc06e84a5287e40bc9a486b912060b1c709407f821a20c40018011234a000435d8ee522e6190c34a885f0f8e4b2418480a72fc608dc9c0801311b101ae11b809a804b01fc8d0806100fe07e4000802531b2125a012c07f0b4e018403f81b903f2117c035800108ba5bd403c891901361a3c95188df11c2441c4ab9171021a2004021924d04ba021c012839522762052043c6470006028493883d503565832035c06100fe021c035408d850262ccc9b8785305e01e2043c45f03f2000440092a331b2237c47081772052255c8d28087085a02348c5825c811b00040538647011a00cc34586331dca0f6c1ea80bd0bca17840b984a520560cb435640bd8f8e02ee086809580061a5c2bd878e811b191c000846f0d4a175434994a5095e454c0cc87c701560f6ca31881503921c6c91f9687032d021e8b6895700025f64a15937907b609748b9837d1f6d01ae035807f8c0601fcaf1832480ff0004301916f077a66c404d86850d5209742399309044901ae030806b0c5e00041c283d90d0a3f7c9f18637249600cc04d825d2612107a035c0010c5e0e14af1846680c3000431340438e361c842d38d1704b900c620889b2805f000c1e9806080270144017938b0df2541c3c5982d2112004c838864306660944001863f00624c44021822303b219b410383f3083a5aba021c251000607f416684d526d21074aaa92c2806355ec0178003002618fc9c59071011a00c426196ae8063008c128805106664e2c83886f92a0e004c017878b000618fc03583d30086601c2a587df074e0234018862509a613ec03f8fd9004e169c043860304de0c9421c863b0b41021e0ff92e50e9a12640af407f83aa016453487550206096c97281348063190c018406ba716004c8388643066615e41214043a716014437c9507005e1e2c00990710c860ccc1288003205e41449ad804325860f4c1a28061874e217a01dc4211ea900be9c590710c86014437c9507066609440118003005e1c6c27e803b14de1f7c3f48729055a0e9c1d283f12af6018417c806b0c5601fc04a867721da1d5c43994e70772021c26c4095804609440289071005e00ec53782ad0e52000c9c587df074e1be41d287e907e2018417c95070e36224427e806b0c860cccabd862b00fe3f64817874d0896025400182f901d23bfc790830d1f3d02569c590710c8613f4199957b0c5601441288875076205c4013960f0462) (ReplayFast.packedGroup 6 0x972076c5c704b9026604c825c81cb140c12e40e389fe097206fc4fb04b90296052825c81bb1ca412e40db8e56097206bc51104b90356287825c819b145412e40c98a0a0972063c51304b90306286825c811f023c12e40938126097204ec09d04b902f6321825c816f135c12e40b189aa0972055c081074900062308001179d029e20180011621028e49c840c8143390c1e0408d8886000458c4087a11e0e0a03fc469000227b2030c6c70939010e352848a8067474c191402583be0f72005c001001601848d283c4801700942d38001234a02341c286db00c2027c00091a522e60094046838508de169c01981f900160f6ca78842f083604340e487992e7a11743ca8797048e0a52005c001234a45cc046838508de169c01980252346072400586190bb219bc02185c50b8e054c22e825d0ef6151c164810c808719bc2ec86190b261654aad83eb029623e413989fa801700048d2808d070a169c01291a322e611bc0e180330d46002c21184170f321174021807f029e052c472801304ce488c037407f9066468c1e481c300fe0974164913d07d61f1c915808680874694000808d070a169c01291a30016108c01984170f3211744188833008645cc406846f03861a8c2e3815902a60974164913d07d61f1c16d885d1322294cc10826703d21cd474d400ba34a0004019800b0b8e0282005c033234a000404683850b4e00948d183c90386002c03f810d234a000404683850b4e00948d1803300061e6416480df0a7613047dc400b8d46053c0a5800b021a23943cc801304ce488c39940a18b8a0c2c29d8f4e811b218407f40878006212cabe854c80ff134c46b934d0c8e171c0664033821a03fc01980010786110c03c802500c63f7c2224011854a0042030d1a5004a072c019800100f20a3c08680ff101a004423d965509a614d48b9879500a61aec0c292210fb225d481488a113625cb40bb806133f6191c05385d905de0fb4a58406180024d442164053901a11ec29a87970f2a072c00891cd000620cc23683a7251e065414989f91d621312019c033013600940008293013e487c11680ff002211ec02983c924163eec1bb80ba80a700cc04f91a500a607240fd8577004a03fc23d97db05261aec055841b26ce2a841a782e30505014e01285770066027c07f8293101a000404d921f045a1b248d18717021a025c0d34033a34a00ca01cc84500061da2019c0ff00c20724086800108de15dc01286a5101a20c403f81cb0dfa004423d82370a520c240958aa100721aec0bd841b00a600cc0d087f30911014e00185d50d2a5abc858864306621c4410081ff207e5fac0138425299a041201cc577004a01fc2948aa10022072c0868831101a1a94001800108de00e40199589094500e6000807f004a08dc184864108de018437e815708ba11ec00881cb101a1a940e4849308fa1e442ee80870216045408c82ef00a600e451f80990775014e0be85270d1e07eca6889ad12d625c44ba80e312be24bc4ad88db224e20bc416922907d2150c30484d10ebe058a01cc02500fe11ec40680610396021c085823504022a9c33385dd0ba2000423786fd08ba149c34785770a522a84095810d046e0c2400881c903f6000c34e84a500721c4cbf5802f0f8e57b4ae98a5d12d60f9c06785412a424154082403988f6072c11a8ffd0072049c91d8052810f000403f8025046e0c2403086fd08ba57e44b0902929a207240fd910732be1504a17407f80c207240fd810d0aee009400083c501aa046c2d382210d9a018c46f88e30146191c019910720522594345863304965be41ed845d325e02f491b4061821a000c3c88577004a000441b80ff2e7a11dc0958aa1119a01841e281f90236169c8d1806307b600cc3f9868b2442069c4b5845d02ae4e24497406188ee5cf40e591f1046e080c32a89f31d76048414581af0262116405b40478142026a012c061004a03fc03f8047017a08dc8d28001085a06c432080110b920a3c96489b1137240a487295ed22e6190ca5284af22a605cc0eb8071254a10cc086404780fe009407f8011234a01840008047085a06c487b9173017a498a023c07f004a03fc00891a500020a3c35381bf0c8e011c0e482030d9211e441e98b9010e125c34887231dee358c086943721c2437cbfd4087821a27cc23c81bf0022069c17498e9308645d2023c02501fe004403f809b010e46940308453011a05dc0538061004a469407f801100fe026c0438453011a05dc05880db00020a3c1ef80c703f606fc0608047021a20c42c087c701921aecc62832b1ce608c47c440c9800224f4c21917302e653ea023c3df01360004023841681830f7c00089032052030420b841b04160834418858107b61f1c49e885122e50306480899b1212259c48190291246033c0fd84e10002043448b884510621a5c2bd8581306e3d543e3807912821e442bf857d0bfa193429285e10ae612bc8b9408d811a55ac48240b18002009414780ff002201fc1ef80c700c2030405840c78c8e16742f885e909a61e54063902d0a36029c86389a91401031e2f487950c8e06fc25984b105d60f2ccb740c188a607ec008809b010e4694000828f116622d44809107011a05dc08680030182011e20d83db008e099c03c8347058643d2060c001042a083c3458173294a45ca058c02501fe)))) (q (q (ReplayFast.packedGroup 6 0x852030cf531ef60d6479c40298262000c41380b9017a1bdc030800304d2045c06880e700520c5a068c0e700cf1a5c09880d0805302e437b80611d6a1fcc3dd882100ce000c05c826901021a5c1e9846b01ce02f405081312af603fc792812720ba18ac4c084db10f626fc4e884df079e07fc014406d801618340d08d6880cf02e405e806100ce1bdc0408eb507a601b2068c5730a56049a036c00b00c202f408d86110c1e028409881d520ba1834549872103e60572033c6f71d6a3c92030c0610c8a057a030c2150d2e175405e80b90142000c04086f702be05bc07a855d0bea065c0e0806700c23c94abd943680cf214c040819702621a5c08280b92cc21f7c2ea800314c20a34144854b02ea01b410c84b90d8a27fc6cd406180ce02e40af8003010202f40988697020a59840b780f50aba17d40cb809110a6039c2ce824f0a9601843c2881d133e27c2033c6970172057c0408131020a59840b7800301ea15742fa819700ce03420bac81110e601820b7c13103a9057e18b80e682bb3ab47c283571f29039e098800301f6075205ec09b01ce03fcabd8317017a03e4ceb885301721a5c0d596cb0baa04c4001808105420644095854b00c214b443985730372137a095c0b101ba005a073c09b0142039cd148203013d039e05c813101ce013410a86f702ea03fc3528821034a059c82e81d481cf0854098800301ce03f40ea40e78172021cb30800b0136042405c80a1026207543068d69055260b415880e708220ff45f7955708a902860af8109042a1efc34b81310006028430786110c2a03fc05e80c90fe641540ce85eb02ba15cc33b84ad025608820aec21502be028405e9055033a1844307885302ba4172050c21510a6057c084800302de0674111855301422a64abd905d3102649c26187bf07f203fc3f9812b10f5088e0b7813105e1087e33b86690cde0fe4bd393b082db02040b6841d2a8505be0af82150d2e04c40b7821f0ae603e482a421f82de087410a86f702be1efc34b80810a9e14b429783a5016203fc82a802d299a17d420e98e8843b1a5c098866f066615ca0b7c21510a6057c001855301422a6482a40a181fa03d404086730cda05bcaa184df098602820afc2150d2e04c400180810446057c339866d0cee05bc8349543040e10040ce80ef07e61074261862b09b6087c0ea415f842a057c41b8175906a20c40ba415f82be153c54c82150dea50620afc223042a167434b815f0bea2134abd98e932b609b4119415f844608543df8697026208940d090d131d20ed410e8239098615cc0ce866f0cd214ac1fc97a702bd0896005860d042a04c4abd948d1d6a41543908abd044a417417842259aa636b41b08d60844708543df859d0d2e183c42982230fe61914112816f1e326724119c5250f8e1c8440a89af12be08c4046c07922720232118c4cd2251089610a87c70b3a41a4aa180ff0e425cf440a878522ed088e10a88530c2a184430787bf00061ad435b86f7033a17ac111816f080241a2111c697339203fc256879d04430fe429a421f824e03ea10ac09501fd0416a66949b0209084e1e482a104ce114410b82f10512137a105cd810ece36220bfc3d502fd027604e820a82ff0a840bf420fa4460452106c7771ea9082e04980268413198c9bb41b9838206e20fdc0b1022907e61ef88e4829b1bcc0a682fa83ef156c45f41ed80160ff20f0c13102190726b9e8086836702fcaaf40af951602ba03ec00b00f906b616880ed021d029e392823b024e4e343d940a38222008c08a40a1883a06e2043c1c92466072404382d70b5644e4053408785a206b405081ed039207dc04380bd03c1021e18381b30146004404341f78cde36042ca85c1024906b618380a7039218ec0d6844d2b5d07b60e480a70b3a44e20f1c52b026d074600180fb028d021e87f8086814f074405341e19fbe277a0efc5f70219076e545862b015a038a0ecc2d101da16620e8c00b03b207445f041d9801610640d980a303af09b408641d19fbe07220e6c00301f605020e3c6f5022d06e605b862a83670724a4581b3014e0724bc2806b014106ce00d81c8835f0b4408841ab817a03e42fa41a9822a3514087413785a21652056c1370159044e09b8112824f04dc09340a9826e02a2097c1370b9503ce09b812e813f04dc04f409b81e6026a076c0ed0135026604c809a814b029404d408f811e026a0d3c313013503ee07d809a8337171404d415382a6026a0acc1590135052e0a5809a82a3054404d415b82b6026a090c1210135048e091809a824b049404d411d823a026a078c0f1013503de07b809a82ab055404d408b8116026a08fc11f0135053e0a7809a833316dc17a419584aa2b22069c45301a5062655b8f50830f000c086418584062b3a0c1c6f1131d06060ff847e82fb000c25f417b800612820bcc13104f9025e04b93bc82eb1ef442341718d9624920b5c0031081058e001878880ef198403b415d880228220abc00312ed05360018584828f000c4eb414380061cf20a0c13110d904fe00183a6827b000ccc2413b8006160209cc0030b3d04c6001857a825b000c2c340ad89c202b2093c4e10b99046e270864882331384260411789c2131a08ac52104b9044628c825c821f146c12e41098b860972083c50704b90406284825c81f312bc12e40f38b92) (q (ReplayFast.packedGroup 6 0xcccabd80ef0222009c0e086f9017a01940ea855b0266016403d8069041d04ce04e8ad10b7e046e3928f6e8223081c07a82cd12160752045c31700c901ee0bb807b0e4a611c6f2406580ca03bc02886f90116156c088809a816754d4b669156811703ec045804880cb02cc0a980650cee040e0e6810c80cb03bc0a9961b0df2014405e80fb2af60ccc128890b03aa0b3c08180650796434a059c0b30406090a032c2672af61be4199806502463f0c0cf40b38166048412140b3aaf60ccc077890b01f601440ea81030aea6882045c14f2af60ccc07780b304ce03ec0ad808b12162b440288251023604cc1668161004e21dcd10413393a2619c341411baaf60ccc48580510df2023c088c11723ce0432045c05104a2080c1f9808b048502ce0ad811b04ce55ec56882510666014407780b30d260444485819e823719dc0e682448223066c8f1852b204a0fca059c0ef2af6014437c833304a2045ca9f809b011e0fcc059819f33920912082c5c10b5e01e2077c837107a0912075c2b90485039e23b808681a323b44958441086d01d603a80871ec2005416892eb036e62f200fc01f01e5002e005818c819f002cac140c780165612055c00b0289029e00589888143002cd1140978016282a048c00b112500ae005802a80ef002c4404075801614f2039c00b122501b6005843a80cf002c07540438016305201dc00b163900ce0058c1c8053457c07f4025805204c40018081005a00940b08fc5042a00ec01980b905e20aac81f90ef01ea078c1749643115e29141b5403b826200a401281610e2200b47e286971d6a03e40d585ef022100ce0988029004a058401d802d0d2e000c040802f0dee00cc2e084f31eb6010c3df8aa11e6e4afc1f08075010d010e0408131005200940b0802f005a3f1434b83a500861fca017c69702ae0254bcf802e806700a401680251f8a1a5c09880810066152c021c0f9267d00ce0058131005200940b0803b0c1a1a5c001948d20aa1e743cd92bf10ee0be41fe84050822021a012c025005204c401982b300861c1c01f40438016183401280330566019c6b4800304d600a4098807710ca1a5c040817907a6010ca4681a502ce478c3ce803e80cf0094001803304d600b4014808100ce16fc06e817900864152033c02500660acc0148f428067002c098802500062194016860d00521a5c178803301ea16fc2478d810312360c7a88ecd0dd21efc0b683611e4a1fcca1b85ef1d3100ce005800301ea1a5c098848f0dd220843e380b905860094432871b005a1834014808101ba0f4cabd8043291a1fcc50086d30f7600cc86681a308d61074b589544806715ac019852b0121010e34b81310a9604cc99f402580521a5c0988003308e20a402180f52b52123c374942521be55ecaff882103561c2c3848025007d010e0148131028e4224178403f9e8e00fc7a1402d81fe00a409881cd0412000c07d802d05e2549415a9602805b020401481d10262073410486f50a5a0f2c2978697000603ec95f81d505e2012485a8051005a17b405e90550aea1a62016d0b50cd219bc869813513e6071410f4029808605dc0148003042a1f1c01682f92e5a26dc4d0869702625984077852b0d425b2c37b80a10b3a020407f83cb00da019c04d406d801605dc30697d11ad21e141eb853508f6027a016c13105e208540218177012e031c3e3972d136e1cdc45c89a100da55ec42980a10d2e000c04080f501fa154c055867b1526059cc518a4d0bde137c040812701fe09b404e80b7005a0f5c86f829c80db1674084807b00da18f40678073014d031e098800301f60bc204bc00b0086183410a802901421a5c0c59545018e066c42980ff07ba0f5cabd8063012e29a4a46903f2e7a0b72063c215008602842ce813100161834aa281770f8e0c5c07f83d72e5a018c4db948d13425f443c2973d140102ae005860d3192062a048c43d011b20544d78901291643d403c4043842a010c05086970262000c178886501f6154c046809101fe02ac1e783168157010c09882f1000603ec469821501421a5cb5899af291a027c4f98a0081231a5c0508215008604c4178800310ca03ec2a9808d2af6214cc64867b03ce628a046c00b2af6214c3069545319219ec54998a3013e03fc13689f3045615a46328f9080db1a5c098812707de5022021c2150f8e010c04d8721102a00a4021800305f208542ce87c70136066c033c067135e257c31e806b0d6201e43fb860280cf1c8431e8697026220544d789b712be1cdc04684cd09e212942b985250461010e10a80432a4a04c4014800305f21a5c04885730a5a14ac33493b904d2087437b80a10102049c07f80c7054203942b883cb00da18ac01381650355010e098802900060be434b80910ae614b429586770cd24ee4134821d042a1bdc040831700ce0ae409580ab01fe1eec0dc80f3013e010c25a40678052000c17c80670123002c001826900520be410e82150dee18342ce80810a9e034407381170bda000c17c821d0f8e041418b800304d20be410e80910d2e027c35380d929bd041631e83172e72027caf980872f4a002c4dd893b0d620ff42d684112325039e06480f901be0c5c04f86a7037e28bc31540d18a9e000c01482f9043a085434b83ef215e032406f816502ce405c07f40bd8572191408b40298052) (ReplayFast.packedGroup 6 0x43400c8187004a158c07a82670ac2123c00e87e106860d4c02d884505360504016853901fe0084093872107d6033406b8ed31d9e3b1c768873b1e4a1b7401c86bf132a032413a40d78dca098447688f11256226c06b8f551eee10dc79286bf0da9035e3b487390e76032421b8f56819b3da47658f6b04be1b7c56b4021804a061c13380190ac603d42b0848f10a600743f083432af60d4c02d829b01fa050401685390286033406e80d7026605140e7845108d6084c14c802100aa027c0a3958d1cfa37820a3cd5904c63b220a2c3170059050e0c38025005a05fc18b4141830e003209dc3df0ee102ae1ef80aa810f0614043413987be0aaa09ad475010d04ce0fe808682530f7cc22411d919a021a010c3df0041046677d8086822f0f7c70941119d76021a087c459010d041eb0c8086820757cc0434101a7e2021a07dd1f1010d03ce41b808681c7081404340cb8406021a064c3df05b902f62058086816f102404340b187be0d22045c341010d007e0128723005a0d4c0c38019062e158c52380fd01ea003429c98351ece3ddc15c80170dba02dc74380271d9e085c48a809e8033061c00c800d0b16299c0458019021a00763f38024803303fc00c801d005a0c5c04f8187001a049c08682b9037e1a9c02d8131004a1a5c0a1901d0ae62994337852d10ea18ac058846c803b0064016809f003a21dc438822b2ed6043200ec02d062e027c0c3800d14ca078480e4019805a027c26782290032162400e88310219007643d810d0c36672200cc4cf005a0c5c04f81bf0d4e061c0068127003220f44668ebb01e6007c1679514803300b400c84cf003a130c16281e103a9007e15c802d003203cc05e80b72529006600c801e803b00b418b8127013e08a426786a7030e003400e81e114ce21ec548810d0c3605c200ec021010e061c006886f10e62a84aad80bd003a0d440ea85511b4e359c1f28d94817b0ae401680f3017a02dc0dc80170cc219bc9f285728183372473384ed1cd5026e15f92c7137d00b6060809b0e42061c06480c101960564006810d028600b41bd8f44819303040ac80c881970784060818701f6026c17880cb005a0432065c267308d030606080ca81bf07bc12140cb830e032a03ac87b0d3201d2065c1e1005103260f082f08183061c07d40bb8572069c0874029805215ba054c7090e5d017e26d81230b2900a602882f0801f017c0df80a8801b003400780c0802b1ff48be400f8e86038c0648101001a00a400a8177001e02ec35180df00a2175418b81bf127a18ac35d84c310761f047eb81de801f00540bb80bb01c600a4351855b0de2003406f81010192014418a964b001e0c5c0df97391672060c35d80cb01fe250cb02823c8197677c42c87f48177027c00640298ab604bc006401581c6041c08080511baa01440718101020e34ac75b829b01be032400a8d851ab20a8c694401587525ada006c0e3020e0404028836b00a2056417880e3013602ec07689fb0422054c08380df020203240068d2b1d6e0a6c963885910aa044435d8029073e42ccb5b9707002a3632014c85d10b22154065813900520e2409f964b0c0a1c542ea8653020504466958eb705360d4c14884bb06ba01841518d58801b038c076805102b227ec96382f1013602ec42c86f102720844083800d02ee05fc07f86bb079614d4859883a801b090c07180ed00a205644fd92c705e2026c05d885d10aa1bc409c81530d4e03fc867819514a600342ea831482070bbc31582270cf5038e028810302b20bc4071804f001a234c378811913f6054cb4580bb0d2a216407f85f722aa090c30b8479264d040e02888d3022503e64c3838b0d7503be08981270252596a060c05111a60302071c6f103ed030e37a81c7117e1fa401240c185e207ac02581b2817b017407940bb82b20bc4378858e816703740fd40af88f2121203dc589025d01c6a1b8f2480a30144086802500250146022805080d311e4043406593e6021a028c0130219011637c805100d2045c03286c1008a17b405d40458df20144034811700ca1b041288045100e202c0bd810c808b1be4028826700d2045c0598065048605dc022957b066602bc03881cb045e008479f40718666537403d8ab280d301a403282430d82099c0288251017a048408e802700e202ea05ec09b01f6014419982510092030404780e301b202f42978102817b094425c8875096901ee1998fc080e35b2c1ba92e480d30c5c032c05100ca01a40d380f900e21be405e82672af60ccc12c807b037e076c3fc817700161c8c15388f5103501ee0328069013e069a032c0650cea01a407c86f900a202f4133825100f60decb6587bd042e07d40e081bf09be027c04d89ab02821c1203dc2150219019637c8051017a099c128806501f615740618217026a137a032c06900ca1be402880bd04ce0ccc061807b038207d4b65808a818754d4045c13b021901eeabd8251042e009c297867b0186080404f809b009101a637c80510826045a032c69702190116045825100a2586c199957b01de044401382670df202f4032813300d20b3c0a2807b008a06e20a2c25100a2009c37c80bd2af60ccc04e8a8b022e0f2c9388244826705dcb0d825100a2009c2ae8133026b070437c8051017a55ec199807b016e083a034c26702ee022c12880512c36))) (q (q (ReplayFast.packedGroup 6 0x44e2008c10f0135001e2ce800700ea0494a538136801f008400781cf0485003e00780290002075c7ef802c801f5e1402240098e5e02a446840078b6216ec0104005807e0bf40a68015000a3b340038153007e00347658dcd09da384472c802b1162229c0114007800a053400a815b1d99001601f82fd000a0054717800702b63712003c03f000a0bf400a8e2f001a38b427682a331aa015c0a98e06800b00fc17e814d0e96005438d8035000e00247a8806f1bc6007c37889b50546001401788ed11de211449588a9010600640568437009e003a004c0070db2053401f871b001a0024008801f8db21c6c04880a7019e3754aa8836106aa0d8c6e58dd91bd605a41cf90c8802300fc003800d016a004400f81531ccd00461518010803f02d4002871b007e001c006801f02a6030200fc03f31aa00460a98dc880132aac6ee87531e9e29240534007807e0bf40a680330db2053401f8007016a031c053835305361c9c0d383dd065d001e00a80071cc605447a84007802a1d2c008801f0db2001c0ad8e68800f00d401f82fd029a09540a880c51eea0d8c13280cf11d2001400388cf001100ce42c807c801301740048e990082009c0b48f370f7204ec19a401f9eca05447334015802a00cc01f874b029a0bf401b80111c5a3b2c00f86d9007a031c0a78e66807b3d3c1b183551eda3d042148f34806f00cc01f82fd029a1d2c3d4859d0e3601bc378802f003e012401b8e351da637a404880051a4900de0a6825506d60a74c3d8713273221cc42c839f02f900ce00f87ab0066379c00a8f69030e0144178804b017e3b442ce80e10e360954692836b053a015402b987b25c6009c73681390f9e21dc1cf80e3016d00ce00a87ab1ed2061c02882f1003e0552011c723318500563d5859d0046005407086571cda01dc2fc8e32802b007c01187ab0dae139c00a8e3305f23b442ce80e10e36129417a808f014a05dcab2829e8047139c36b87a9007e0bf400a8e35007e0bf40a686d709ce0054708803d1c52043442284f310b238ac71b836313fa03440364015803e14fc01b84a920da019a008c0230de200ba007c00f06c20d8c42c8e9e801f21641b7400ba916003c00585ac801f003c00a810c801f027c019801f088203fc2948f5b012a028c00782ef062e0ae40084033813e002c2d6847b01fd002e005810c802b002c2d6801501ce03fa00ac0f3001616b42eb807b0006007c08e809f0196040407d80bd026a1aec08583170586022c1368015008600ccc1281c9057202743c2800f274e05dc1e780b31b3e004481f400b908a002c03491c50c05002e044893120b64e14301893522da255c4999029122246dc7c58033087e20041c6807b0006002c042803b28665b5c3fd8fe30e021aea042c43f0dc605dc40081bb231621140df82b9054202140fa83d50d764cec8ce978d012d02160bb880123160a840e7838d000605cc055804324e2064435d80b1065610447f28ded06d21f5c04240ab9002462c15082b9071a000c34380d30c6664942f186bb24e61f1c25283d504ce1c6c095816b022e0af40948807015d002e044893512ae10fc49891b70dc605dc400918b126640a4422807b062e06fc15c82a1017205cc055804300161a1c2f19273094a1c6c00b81b505a20252055c38d24e2064405540b99002462c15082b9071a07d41ea86bb2676446452c809680d3522c2239285126224d4896916d019205ccb6b80b900d200ec0f38f3e8193522c942893512ae24c489691b7088e20041c680030192073c320894d0ff65c043e383290b6a1aea064c6e302ee20048c580b900ca0ca401d8395037e0ae4150934f03ea1f1c1ea809726761aea05cd075006501eea458020801f003c03d40ad801e22fa051c00f02250256007812e8127003c051408d801e06a2009c00f0025008e00780228003003c000407d801e1bba03ac00f01d1016e0078a9c808b003c192403f801e04f201cc00f317900be0078778805b003c6024029801e10c2012c00f0459008600782e4803f003c2e085b905c900760d38242803307e4024400f821a000c0078131004a23741a98845005a006400e86bf0e0e083410a801f0daa10dc494906500420a6c06e85bf1ee2097c7664021842a009400780030262237400c801d0e121c1c00f885301720b0c35f86d50f8e00b4105870b25d61c6cabd8539308e00fc1d0808d087a21ec03a810300f9007e1339535007d007600c8003001e04c401480f50d2e016c00e848f0dda05e200ec131001e000c016801f003200941a9869700b6007486f846d1e4a0a6c133852d03e215ac06a80ff020a027c18b8ecd1bc614a40e783d52b1a01547ee401f8032016c0128003005e437c2368267052d0066098869700b60094001800f02c20064017846d0a5a0a5c022856a803304c40078161005a007c7e28018803f1e5c07f40198e221c3c001800f026200a401680f5004a237402d8105013e360418b82b90971003e08680ff001e042401280190ac6291c0c3802102ee03f40168095308e1f8400e801f07d6090407780ac801f0094abd802d0032061c01081770ac6291c0a285530ac203f407a81270572003c00f821522ba42e4b67801d21be55dc05480ff106221ec2359437099e279a007c2b90482052404980e5013a003c1dd80d90bb6063c43c81808043) (ReplayFast.packedGroup 5 0x2017d825000100b694b801680575f1c00b4029a27a0002013d6fd00010096a178000804757e40004021a24e000200fc4a7000100762088016802b110400b4013889a005a005c447002d00267fb8016800f124400b4003802e002c07f8001002a1c842d88f6f00060054004818700261adc35e86e70dda0bc436a80f101ee021a001c0150006001a00ac01500d6002409b85330cee076400f80490132007200fc01500d6002409b85330cee07640c380f7003b000427984b50bae58d403f40158006006430140098002000c09295e30c05001e00096230c05000e001802305a20434004801b0436090c15c80bb01261bac0a580208007002400a82d10436043400180eb0125000e00d80a5021a000c07b80ff10620b4410d86a301b6090c15c80bb000e052ca8385d524e207640408873149a18aa00ac001003600240c380f7021a086c1218015079e0f5435d98250f4600743028695018666ba00ac001003600240c380f1043616c4121805b01ee052c00a801f04d601446f180130331007ea18829d003e1ba4009401f83d6043494780f90412017c2cb8027052e13740b486d50269005602d810d030e0bfc09680130539002600d821b0422002417889fb021a00946e1801f002a00cc1218047003a0a7415b95e50e1a046409f401d8002043430283cf07aa17dc3d198250d75005600f801b0436002401282f1021a04b44fd803f04221a8c168801d0486005406e813f248a27ec1788dc30e96084401980ff02320f2c99795e4803f005c00d821b00120094178810d025a27ec35181770486008c168801d01d604540548ea30066113490884dd003e18ac99781dd01f1009617880490486037c0f2803301f1004e1388f2480130024009810c804705dcc2380288013006c10d824300120b4405d40098002086c12186a30b62008c06f802502ee00a46c086ed00110096159806e804700042d8821b0486008c00d8025005205dc02381991bc500a600085b10235009610d824300361bb4012814f008e09c439840258436090c108801b00b2047c09198470002005c0c3821b04d2099c01386bb037a07d432298250f46010c08386810061008e00082110036086c351804d030e008c2d882430c0a07940ee81e91bc6016408f8123004e176c0b4818f004a09ac0388198804b1aec0bb96cb0bfe1c9c03040238036086c07581ad035e053c05286ed0043421c0ec401f8c324a1a00dc00b002d0066af18000802b0ae41508014802f0004af181ec802b04540068016801f1c9c0e94001804a01ec000400785720232000c00f000201ac0144001801e43fc01c8021003600040e5847b000e)) (q (ReplayFast.packedGroup 4 0x5cc3e391b705a61aea001c00d04860064a91810d10624d9c3c28253000a000c009858900a6009c07d86bb134e005449d8008800b0004086883126ce1e1400c864100f2007c3908001021a190400c883126ce1e1403c801f04a611ec550800f0eb2001409f802502221c4c08580150325003e0868001030e003c0bb847b0c82006441893670f0a01e400f871b014a007407d811100ca04740908010803b061c09c801504ce3d3400e86ba803f1ecc4cd899f12be255c93a8020801f043400680010032190441882430e46003c9b340198b3a000c03a400f8f0a1ecc4cd89a5133e257c4a789570d62206c303800f0042004c03c400d839e0006000803b0062548a000c0010019004e0768002801b006400d806b0c050006000821b0032028403c8023005625a2000c03701fe006c00180ed0d460004316800d02ee19142ce80132a72010a009c10d0c2a184c3078029005e1f1c35d932f03d2058a006c0030b3a006c076802d001a5f443c281c92a725ef42d6400d8056269a000c187000600342ce801b01da004c00089511276001a000c63d0e4254e400085ad24e6227c0194001821a1c8403181c3101a010c00f8001099640f201bc01b000603b4919803a805724ec0154017ae42005a000c631000100d694c801680674a1400b403180e6) (ReplayFast.packedGroup 1 0xff0036000400180192271000e00080030c8216b40058001001a061c40081b1000e005c01a89312e02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42161 : (runProg 6 (evenMask 217) (s42161,get4 s42161 0) p42161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  intro h16 h23 h24 h28 h56 h60 h64 h78 h80 h87 h88 h94 h112 h120 h124 h128 h176
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u176 := negOk (f:=f) (i:=176) (fun eq => h176 ((endpointIff z 47 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s42161 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 (R u43 Z3009 43) 60),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 Z659 109),Z4120,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1509,(R Z5164 u78 78),Z1509,Z1509⟩,⟨(R u43 Z2214 43),Z6857,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z163,(R u128 (R (R Z3312 u120 120) u124 124) 128),Z163,Z163⟩,⟨(R u23 Z941 23),(R Z4571 u112 112),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R Z1622 u87 87),(R Z5403 u112 112),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 Z2331 45),Z7160,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3536,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z4889 u112 112),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1869,Z5773,Z1869,Z1869⟩,⟨(R u49 Z2587 49),(R Z7526 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z476,Z3739,Z476,Z476⟩,⟨(R Z1354 u94 94),(R Z5067 u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2022,(R (R Z6470 u24 24) u88 88),Z2022,Z2022⟩,⟨Z2785,(R (R Z7688 u28 28) u94 94),Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u45 Z3108 45),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z748 u16 16),(R Z4166 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1528,Z5196,Z1528,Z1528⟩,⟨(R u107 Z2236 107),Z6965,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z184,Z3339,Z184,Z184⟩,⟨Z999,(R Z4676 u112 112),Z999,Z999⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5597,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7238 u28 28),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z331,Z3589,Z331,Z331⟩,⟨(R (R u23 Z1170 23) u24 24),(R Z4920 u78 78),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨Z1888,(R Z5846 u112 112),Z1888,Z1888⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7591 u28 28),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z508 u78 78),Z3829,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1389,(R Z5090 u78 78),Z1389,Z1389⟩,⟨Z2051,(R Z6548 u28 28),Z2051,Z2051⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z7744 u28 28),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 Z3151 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u80 (R Z825 u78 78) 80) u112 112),(R Z4293 u112 112),(R (R u80 (R Z825 u78 78) 80) u112 112),(R (R u80 (R Z825 u78 78) 80) u112 112)⟩,⟨(R u23 Z1574 23),Z5269,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6997 u28 28),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3417,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1041 u88 88),(R Z4757 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1778,(R Z5658 u112 112),Z1778,Z1778⟩,⟨(R u113 Z2512 113),Z7417,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3635,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1292,(R Z4986 u112 112),Z1292,Z1292⟩,⟨Z1962,(R (R Z6122 u24 24) u88 88),Z1962,Z1962⟩,⟨(R u49 Z2694 49),(R (R (R Z7645 u24 24) u28 28) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3873,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1411,(R Z5121 u78 78),Z1411,Z1411⟩,⟨(R u56 Z2069 56),Z6646,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u113 Z2934 113),(R Z7784 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3211,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z906,Z4466,Z906,Z906⟩,⟨(R u23 Z1590 23),Z5343,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2314 109),(R (R (R Z7108 u24 24) u28 28) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z264,Z3463,Z264,Z264⟩,⟨Z1100,Z4836,Z1100,Z1100⟩,⟨Z1837,Z5718,Z1837,Z1837⟩,⟨(R u49 Z2530 49),(R Z7447 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3682,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1324,(R Z5031 u112 112),Z1324,Z1324⟩,⟨Z1984,Z6330,Z1984,Z1984⟩,⟨(R u56 Z2748 56),(R (R Z7664 u24 24) u88 88),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u80 Z596 80),Z4012,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1467,(R Z5142 u78 78),Z1467,Z1467⟩,⟨Z2176,(R (R Z6822 u24 24) u88 88),Z2176,Z2176⟩,Z2979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u107 Z3041 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z665 u78 78),(R Z4130 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1515 u94 94),(R Z5170 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2223 43),(R Z6892 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z167,Z3317,Z167,Z167⟩,⟨Z970,(R Z4601 u112 112),Z970,Z970⟩,⟨(R (R (R Z1646 u16 16) u24 24) u28 28),Z5444,(R (R (R Z1646 u16 16) u24 24) u28 28),(R (R (R Z1646 u16 16) u24 24) u28 28)⟩,⟨(R u45 Z2335 45),(R Z7193 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3542,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1146 u94 94),(R Z4905 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1876,(R Z5782 u112 112),Z1876,Z1876⟩,⟨(R u113 Z2603 113),Z7554,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z483,Z3769,Z483,Z483⟩,⟨(R Z1358 u94 94),(R Z5073 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2032,(R (R Z6478 u24 24) u88 88),Z2032,Z2032⟩,⟨(R u56 (R u23 Z2791 23) 56),(R Z7697 u94 94),(R u56 (R u23 Z2791 23) 56),(R u56 (R u23 Z2791 23) 56)⟩⟩⟩,⟨⟨⟨Z35,(R u45 Z3119 45),Z35,Z35⟩,⟨(R u80 Z752 80),(R Z4182 u78 78),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1533,Z5207,Z1533,Z1533⟩,⟨(R u107 Z2240 107),(R (R (R Z6973 u24 24) u88 88) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z188,Z3357,Z188,Z188⟩,⟨Z1017,(R Z4706 u112 112),Z1017,Z1017⟩,⟨Z1754,Z5609,Z1754,Z1754⟩,⟨(R (R Z2456 u64 64) u176 176),(R (R Z7248 u28 28) u94 94),(R (R Z2456 u64 64) u176 176),(R (R Z2456 u64 64) u176 176)⟩⟩,⟨⟨Z344,Z3601,Z344,Z344⟩,⟨Z1254,(R Z4932 u112 112),Z1254,Z1254⟩,⟨Z1913,(R (R Z5982 u24 24) u88 88),Z1913,Z1913⟩,⟨Z2664,(R Z7601 u94 94),Z2664,Z2664⟩⟩,⟨⟨Z512,Z3842,Z512,Z512⟩,⟨Z1394,(R Z5094 u78 78),Z1394,Z1394⟩,⟨(R u56 Z2055 56),(R Z6574 u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2846 56),(R Z7749 u28 28),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3179 u64 64),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4349 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1578,Z5275,Z1578,Z1578⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7004 u94 94),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z237 65),Z3434,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1057 23),(R Z4761 u78 78),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1782,Z5671,Z1782,Z1782⟩,⟨(R u113 Z2516 113),(R (R Z7426 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z380,Z3653,Z380,Z380⟩,⟨Z1301,Z4996,Z1301,Z1301⟩,⟨Z1967,(R (R Z6186 u24 24) u88 88),Z1967,Z1967⟩,⟨(R u113 Z2713 113),(R (R (R Z7649 u24 24) u28 28) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3877,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1442,(R Z5127 u78 78),Z1442,Z1442⟩,⟨Z2088,(R (R Z6736 u24 24) u88 88),Z2088,Z2088⟩,⟨(R u60 Z2947 60),(R Z7791 u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3236 u64 64),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z921,(R Z4496 u112 112),Z921,Z921⟩,⟨Z1599,(R Z5358 u112 112),Z1599,Z1599⟩,⟨(R u109 Z2319 109),(R (R Z7112 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z269,Z3488,Z269,Z269⟩,⟨Z1104,Z4851,Z1104,Z1104⟩,⟨Z1850,(R Z5738 u112 112),Z1850,Z1850⟩,⟨(R u113 Z2550 113),(R Z7457 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3688,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1328 u28 28),Z5046,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z1989,(R (R Z6404 u24 24) u88 88),Z1989,Z1989⟩,⟨Z2759,(R (R Z7669 u24 24) u88 88),Z2759,Z2759⟩⟩,⟨⟨(R u80 Z604 80),(R Z4032 u112 112),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1473,(R Z5148 u78 78),Z1473,Z1473⟩,⟨Z2193,(R (R Z6826 u24 24) u88 88),Z2193,Z2193⟩,Z2991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3047 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z693 u16 16),(R Z4144 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1520,(R Z5176 u78 78),Z1520,Z1520⟩,⟨(R u107 Z2227 107),(R (R Z6934 u24 24) u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z175,Z3323,Z175,Z175⟩,⟨(R Z983 u87 87),(R Z4631 u112 112),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),(R Z5476 u112 112),(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u45 Z2339 45),(R (R Z7227 u24 24) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u23 Z310 23),Z3564,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1161 23),(R Z4910 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1880,(R Z5809 u112 112),Z1880,Z1880⟩,⟨(R u113 Z2613 113),(R (R Z7570 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z489,Z3810,Z489,Z489⟩,⟨(R Z1381 u28 28),(R Z5078 u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2041,(R (R Z6488 u24 24) u88 88),Z2041,Z2041⟩,⟨(R u56 (R u23 Z2797 23) 56),(R (R Z7733 u28 28) u94 94),(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u109 Z3134 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u80 Z758 80),Z4202,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1537,Z5247,Z1537,Z1537⟩,⟨(R u43 Z2244 43),(R (R Z6977 u24 24) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z192,Z3375,Z192,Z192⟩,⟨Z1029,Z4738,Z1029,Z1029⟩,⟨Z1769,(R Z5620 u112 112),Z1769,Z1769⟩,⟨(R (R (R Z2460 u16 16) u64 64) u176 176),(R Z7257 u94 94),(R (R (R Z2460 u16 16) u64 64) u176 176),(R (R (R Z2460 u16 16) u64 64) u176 176)⟩⟩,⟨⟨(R Z350 u87 87),Z3614,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1267,Z4960,Z1267,Z1267⟩,⟨(R u109 Z1930 109),(R Z5996 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2677 u120 120),(R (R (R Z7633 u24 24) u28 28) u88 88),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u43 Z522 43),Z3859,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1399,(R Z5100 u78 78),Z1399,Z1399⟩,⟨(R u56 Z2061 56),(R Z6585 u94 94),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7760 u28 28),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3184 u64 64),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4426,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1582,(R Z5293 u112 112),Z1582,Z1582⟩,⟨(R u45 Z2301 45),Z7013,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z249,Z3451,Z249,Z249⟩,⟨Z1078,(R Z4767 u78 78),Z1078,Z1078⟩,⟨(R u43 Z1801 43),(R Z5693 u112 112),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2521 113),(R (R Z7430 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z386,Z3660,Z386,Z386⟩,⟨Z1306,(R Z5007 u112 112),Z1306,Z1306⟩,⟨Z1972,(R Z6198 u94 94),Z1972,Z1972⟩,⟨(R u113 Z2720 113),(R (R (R Z7654 u24 24) u88 88) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z3881,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1450,(R Z5132 u78 78),Z1450,Z1450⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6784 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u60 Z2958 60),Z7803,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨Z141,(R u128 Z3241 128),Z141,Z141⟩,⟨Z926,(R Z4535 u112 112),Z926,Z926⟩,⟨Z1605,Z5364,Z1605,Z1605⟩,⟨(R u109 Z2323 109),(R (R Z7116 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z276,Z3496,Z276,Z276⟩,⟨Z1114,Z4861,Z1114,Z1114⟩,⟨Z1858,Z5754,Z1858,Z1858⟩,⟨(R u113 Z2554 113),(R (R (R Z7503 u24 24) u88 88) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z455,Z3712,Z455,Z455⟩,⟨Z1337,(R Z5058 u78 78),Z1337,Z1337⟩,⟨Z1993,(R (R (R Z6457 u24 24) u88 88) u94 94),Z1993,Z1993⟩,⟨Z2777,(R (R Z7674 u24 24) u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u80 Z609 80),Z4070,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1489,(R (R Z5152 u78 78) u112 112),Z1489,Z1489⟩,⟨Z2201,(R Z6840 u28 28),Z2201,Z2201⟩,(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u60 (R Z3076 u28 28) 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z697 u16 16),(R Z4152 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1524,(R Z5182 u78 78),Z1524,Z1524⟩,⟨(R u107 Z2232 107),(R (R Z6947 u24 24) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z180,Z3327,Z180,Z180⟩,⟨(R Z988 u87 87),(R Z4656 u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u128 (R u80 Z1670 80) 128),Z5497,(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R Z7232 u24 24) u88 88),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩⟩,⟨⟨(R u23 Z319 23),Z3574,(R u23 Z319 23),(R u23 Z319 23)⟩,⟨(R u23 Z1165 23),(R Z4914 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1884,(R Z5830 u112 112),Z1884,Z1884⟩,⟨Z2626,(R (R Z7574 u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨Z501,Z3823,Z501,Z501⟩,⟨(R Z1385 u28 28),(R Z5082 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2047,(R (R Z6535 u28 28) u94 94),Z2047,Z2047⟩,⟨(R Z2834 u120 120),(R (R Z7738 u28 28) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u109 Z3143 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u80 Z809 80),(R Z4235 u112 112),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1544,Z5258,Z1544,Z1544⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z6992 u28 28) u94 94),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩⟩,⟨⟨(R u1 Z207 1),Z3395,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1037 u88 88),(R Z4752 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1774,Z5641,Z1774,Z1774⟩,⟨(R u113 Z2508 113),(R (R Z7399 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z354,Z3618,Z354,Z354⟩,⟨Z1283,Z4982,Z1283,Z1283⟩,⟨Z1943,(R Z6066 u94 94),Z1943,Z1943⟩,⟨Z2681,(R (R Z7638 u24 24) u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u43 Z531 43),Z3863,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1407,(R Z5117 u78 78),Z1407,Z1407⟩,⟨(R u56 Z2065 56),Z6612,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u49 Z2902 49),(R Z7776 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u128 Z3195 128),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z883,(R Z4450 u112 112),Z883,Z883⟩,⟨(R u23 Z1586 23),(R Z5306 u112 112),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 Z2309 45),(R (R Z7070 u24 24) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z258,Z3456,Z258,Z258⟩,⟨(R Z1091 u87 87),Z4797,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1827 107),Z5710,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2526 49),(R Z7435 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u80 Z394 80),Z3674,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1314,(R Z5016 u112 112),Z1314,Z1314⟩,⟨Z1979,(R (R Z6302 u24 24) u88 88),Z1979,Z1979⟩,⟨Z2734,(R (R (R Z7658 u24 24) u88 88) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z3885,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1462 u124 124),(R Z5138 u78 78),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6818 u24 24) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u60 Z2962 60)⟩⟩,⟨⟨⟨Z159,Z3250,Z159,Z159⟩,⟨Z932,Z4562,Z932,Z932⟩,⟨Z1614,Z5382,Z1614,Z1614⟩,⟨(R u109 Z2327 109),(R Z7137 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z286,Z3517,Z286,Z286⟩,⟨Z1127,Z4876,Z1127,Z1127⟩,⟨Z1863,Z5766,Z1863,Z1863⟩,⟨(R u113 Z2558 113),(R (R Z7508 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z470,Z3719,Z470,Z470⟩,⟨Z1347,(R Z5063 u78 78),Z1347,Z1347⟩,⟨Z2017,(R (R Z6462 u24 24) u88 88),Z2017,Z2017⟩,⟨(R Z2781 u120 120),(R (R Z7679 u24 24) u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4101 u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1503,(R Z5158 u78 78),Z1503,Z1503⟩,⟨Z2205,(R Z6850 u94 94),Z2205,Z2205⟩,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u43 Z3015 43),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 Z660 109),(R Z4122 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1510,(R Z5165 u78 78),Z1510,Z1510⟩,⟨(R u43 Z2216 43),Z6858,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z164,(R u128 (R (R Z3313 u112 112) u124 124) 128),Z164,Z164⟩,⟨(R u23 Z953 23),(R Z4572 u112 112),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R Z1623 u87 87),(R Z5410 u112 112),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 Z2332 45),(R (R Z7190 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z296,Z3538,Z296,Z296⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z4896 u112 112),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1870,(R Z5774 u112 112),Z1870,Z1870⟩,⟨(R u49 Z2588 49),(R Z7531 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z477,Z3756,Z477,Z477⟩,⟨(R Z1355 u94 94),(R (R Z5068 u78 78) u112 112),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2026,(R (R Z6472 u24 24) u88 88),Z2026,Z2026⟩,⟨(R Z2786 u120 120),(R Z7689 u28 28),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u45 Z3113 45),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z749 u16 16),(R Z4168 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1529,Z5198,Z1529,Z1529⟩,⟨(R u107 Z2237 107),Z6967,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z185,Z3351,Z185,Z185⟩,⟨Z1005,(R Z4702 u112 112),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5598,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7239 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z333,Z3591,Z333,Z333⟩,⟨(R (R u23 Z1171 23) u24 24),Z4924,(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,⟨Z1889,(R Z5855 u112 112),Z1889,Z1889⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z7597 u94 94),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z509,Z3830,Z509,Z509⟩,⟨Z1390,(R Z5091 u78 78),Z1390,Z1390⟩,⟨(R u56 Z2052 56),(R Z6552 u28 28),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z2839 u87 87),(R Z7745 u28 28),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3153,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u80 (R Z826 u78 78) 80) u112 112),(R Z4295 u112 112),(R (R u80 (R Z826 u78 78) 80) u112 112),(R (R u80 (R Z826 u78 78) 80) u112 112)⟩,⟨Z1575,Z5270,Z1575,Z1575⟩,⟨(R u107 Z2270 107),(R Z7001 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u65 Z231 65),Z3418,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1042,(R Z4758 u78 78),Z1042,Z1042⟩,⟨Z1779,Z5662,Z1779,Z1779⟩,⟨(R u113 Z2513 113),Z7419,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3637,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1293,Z4989,Z1293,Z1293⟩,⟨Z1964,(R Z6130 u28 28),Z1964,Z1964⟩,⟨(R u49 Z2700 49),(R (R (R Z7646 u24 24) u28 28) u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3874,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1412,(R (R Z5122 u78 78) u112 112),Z1412,Z1412⟩,⟨Z2076,Z6694,Z2076,Z2076⟩,⟨(R u113 Z2937 113),(R Z7787 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3232 u64 64),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z907,(R Z4493 u112 112),Z907,Z907⟩,⟨Z1591,(R Z5347 u112 112),Z1591,Z1591⟩,⟨(R u109 Z2315 109),(R (R (R Z7109 u24 24) u88 88) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z265,Z3464,Z265,Z265⟩,⟨Z1101,(R Z4844 u112 112),Z1101,Z1101⟩,⟨Z1841,(R Z5720 u112 112),Z1841,Z1841⟩,⟨(R u49 Z2531 49),(R Z7451 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z429,Z3683,Z429,Z429⟩,⟨Z1325,(R Z5037 u112 112),Z1325,Z1325⟩,⟨Z1985,(R (R Z6354 u24 24) u88 88),Z1985,Z1985⟩,⟨(R u56 Z2749 56),(R (R Z7665 u24 24) u88 88),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u80 Z597 80),(R Z4029 u112 112),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1468,(R (R Z5143 u78 78) u112 112),Z1468,Z1468⟩,⟨Z2177,(R (R Z6823 u24 24) u88 88),Z2177,Z2177⟩,Z2982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u107 Z3042 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z688,(R Z4138 u78 78),Z688,Z688⟩,⟨(R Z1516 u94 94),(R Z5171 u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2224 43),(R (R Z6905 u24 24) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z172,Z3318,Z172,Z172⟩,⟨Z971,(R Z4603 u112 112),Z971,Z971⟩,⟨(R (R (R Z1647 u24 24) u28 28) u64 64),(R Z5449 u112 112),(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64)⟩,⟨(R u45 Z2336 45),Z7200,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z300,Z3553,Z300,Z300⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z4906 u78 78),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1877,(R Z5791 u112 112),Z1877,Z1877⟩,⟨(R u113 Z2604 113),(R (R Z7567 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z484,Z3771,Z484,Z484⟩,⟨(R Z1359 u94 94),(R Z5075 u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2034,(R (R Z6480 u24 24) u88 88),Z2034,Z2034⟩,⟨(R u56 Z2792 56),(R Z7701 u94 94),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u45 Z3121 45),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u80 Z753 80),(R Z4184 u78 78),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1534,(R Z5217 u112 112),Z1534,Z1534⟩,⟨(R u107 Z2241 107),(R (R Z6974 u24 24) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z189,Z3359,Z189,Z189⟩,⟨Z1018,(R Z4707 u112 112),Z1018,Z1018⟩,⟨Z1755,Z5610,Z1755,Z1755⟩,⟨(R (R Z2457 u16 16) u176 176),(R Z7249 u28 28),(R (R Z2457 u16 16) u176 176),(R (R Z2457 u16 16) u176 176)⟩⟩,⟨⟨(R Z347 u87 87),Z3602,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1255,(R Z4947 u112 112),Z1255,Z1255⟩,⟨(R u109 Z1918 109),(R (R Z5984 u24 24) u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2670,Z7608,Z2670,Z2670⟩⟩,⟨⟨(R u43 Z516 43),Z3848,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1395,(R Z5095 u78 78),Z1395,Z1395⟩,⟨(R u56 Z2057 56),(R Z6576 u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2852 56),(R Z7754 u28 28),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3180 u64 64),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4350 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1579,Z5276,Z1579,Z1579⟩,⟨(R u45 Z2298 45),(R Z7005 u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3436,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1067,(R Z4762 u78 78),Z1067,Z1067⟩,⟨Z1784,(R Z5675 u112 112),Z1784,Z1784⟩,⟨(R u113 Z2517 113),(R (R Z7427 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3654,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1302,(R Z4997 u112 112),Z1302,Z1302⟩,⟨Z1968,(R (R Z6188 u24 24) u88 88),Z1968,Z1968⟩,⟨(R u113 Z2714 113),(R (R (R Z7650 u24 24) u28 28) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3878,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1444,(R Z5128 u78 78),Z1444,Z1444⟩,⟨(R (R Z2099 u112 112) u120 120),(R (R Z6752 u24 24) u88 88),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨(R u60 Z2949 60),(R Z7792 u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3237,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z922,Z4514,Z922,Z922⟩,⟨Z1601,Z5361,Z1601,Z1601⟩,⟨(R u109 Z2320 109),(R (R Z7113 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z271,Z3491,Z271,Z271⟩,⟨Z1105,(R Z4854 u112 112),Z1105,Z1105⟩,⟨Z1852,(R Z5745 u112 112),Z1852,Z1852⟩,⟨(R u113 Z2551 113),(R Z7459 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z443 65),Z3707,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1330 u28 28),(R Z5049 u112 112),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z1990,(R (R Z6450 u24 24) u88 88),Z1990,Z1990⟩,⟨Z2768,(R (R Z7670 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z605,Z4048,Z605,Z605⟩,⟨Z1477,(R Z5149 u78 78),Z1477,Z1477⟩,⟨Z2194,(R (R Z6827 u24 24) u88 88),Z2194,Z2194⟩,Z2992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u60 Z3073 60) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z694 u16 16),(R Z4146 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1521,(R Z5177 u78 78),Z1521,Z1521⟩,⟨(R u107 Z2228 107),(R Z6937 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z176,Z3324,Z176,Z176⟩,⟨(R Z984 u87 87),(R Z4632 u112 112),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64),(R Z5483 u112 112),(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u109 Z2360 109),(R (R (R Z7228 u24 24) u28 28) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u23 Z314 23),Z3566,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1162 23),(R Z4911 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1881,(R Z5810 u112 112),Z1881,Z1881⟩,⟨(R u113 Z2614 113),(R (R Z7571 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z495,Z3813,Z495,Z495⟩,⟨(R Z1382 u28 28),(R Z5079 u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2043,(R Z6498 u94 94),Z2043,Z2043⟩,⟨(R u23 Z2807 23),(R (R Z7735 u28 28) u94 94),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u109 Z3137 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z764,Z4214,Z764,Z764⟩,⟨Z1538,Z5248,Z1538,Z1538⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z6978 u24 24) u88 88),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩⟩,⟨⟨Z193,Z3392,Z193,Z193⟩,⟨Z1030,Z4743,Z1030,Z1030⟩,⟨Z1770,(R Z5627 u112 112),Z1770,Z1770⟩,⟨(R u49 Z2505 49),(R Z7262 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3615,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1278,(R Z4961 u112 112),Z1278,Z1278⟩,⟨(R u109 Z1931 109),Z6034,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2678 u124 124),(R (R (R Z7634 u24 24) u88 88) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u43 Z525 43),Z3860,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1400,(R Z5101 u78 78),Z1400,Z1400⟩,⟨Z2062,(R Z6586 u94 94),Z2062,Z2062⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z7771 u94 94),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨Z87,(R u128 Z3185 128),Z87,Z87⟩,⟨(R u113 (R u65 Z872 65) 113),Z4430,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u23 Z1583 23),(R Z5298 u112 112),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 Z2304 45),Z7023,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z255,Z3452,Z255,Z255⟩,⟨Z1088,Z4768,Z1088,Z1088⟩,⟨(R u107 Z1815 107),(R Z5700 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2522,(R (R Z7431 u24 24) u88 88),Z2522,Z2522⟩⟩,⟨⟨(R u80 Z388 80),Z3665,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1307,Z5013,Z1307,Z1307⟩,⟨Z1973,Z6214,Z1973,Z1973⟩,⟨(R u113 Z2725 113),(R (R (R Z7655 u24 24) u88 88) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3882,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1451,(R (R Z5133 u78 78) u112 112),Z1451,Z1451⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6791,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u60 Z2959 60)⟩⟩,⟨⟨⟨Z150,(R u128 Z3242 128),Z150,Z150⟩,⟨Z927,(R Z4536 u112 112),Z927,Z927⟩,⟨Z1608,(R Z5368 u112 112),Z1608,Z1608⟩,⟨(R u109 Z2324 109),(R Z7119 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z277,Z3498,Z277,Z277⟩,⟨Z1115,(R Z4863 u112 112),Z1115,Z1115⟩,⟨Z1859,(R Z5756 u112 112),Z1859,Z1859⟩,⟨(R u113 Z2555 113),(R (R Z7504 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z459,Z3713,Z459,Z459⟩,⟨Z1341,(R Z5060 u78 78),Z1341,Z1341⟩,⟨Z1994,(R (R (R Z6458 u24 24) u88 88) u94 94),Z1994,Z1994⟩,⟨Z2778,(R (R Z7675 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u80 Z610 80),Z4074,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1490,(R Z5155 u78 78),Z1490,Z1490⟩,⟨Z2202,(R Z6842 u28 28),Z2202,Z2202⟩,(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z724,(R Z4156 u78 78),Z724,Z724⟩,⟨Z1525,(R (R Z5185 u78 78) u112 112),Z1525,Z1525⟩,⟨(R u107 Z2233 107),Z6954,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z181,Z3328,Z181,Z181⟩,⟨Z989,(R Z4673 u112 112),Z989,Z989⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5501 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7233 u24 24) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u23 Z320 23),Z3575,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1166 23),(R Z4915 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1885,(R Z5831 u112 112),Z1885,Z1885⟩,⟨Z2628,(R (R Z7576 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z505,Z3826,Z505,Z505⟩,⟨Z1386,(R (R Z5083 u78 78) u112 112),Z1386,Z1386⟩,⟨Z2048,(R Z6540 u28 28),Z2048,Z2048⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R Z7739 u28 28) u94 94),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u109 Z3145 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u80 Z811 80),(R Z4236 u112 112),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1545,(R Z5263 u112 112),Z1545,Z1545⟩,⟨(R u43 Z2249 43),(R Z6993 u28 28),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u65 Z221 65),Z3397,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1038 u88 88),(R Z4753 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1775,(R Z5645 u112 112),Z1775,Z1775⟩,⟨(R u113 Z2509 113),Z7405,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z357,Z3619,Z357,Z357⟩,⟨Z1284,Z4983,Z1284,Z1284⟩,⟨Z1946,Z6074,Z1946,Z1946⟩,⟨(R u49 Z2682 49),(R (R Z7639 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u43 Z532 43),Z3864,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1408,(R Z5118 u78 78),Z1408,Z1408⟩,⟨(R u56 Z2066 56),Z6618,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u113 Z2921 113),(R Z7777 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u128 Z3196 128),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z894,(R Z4451 u112 112),Z894,Z894⟩,⟨(R u23 Z1587 23),(R Z5322 u112 112),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u45 Z2310 45),Z7089,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z261,Z3458,Z261,Z261⟩,⟨Z1093,Z4798,Z1093,Z1093⟩,⟨(R u107 Z1828 107),(R Z5712 u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2527 49),Z7442,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u80 Z397 80),Z3675,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1315,Z5020,Z1315,Z1315⟩,⟨Z1981,(R (R Z6304 u24 24) u88 88),Z1981,Z1981⟩,⟨(R u56 Z2737 56),(R (R Z7661 u24 24) u88 88),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z3886,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1464 u124 124),(R Z5139 u78 78),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z6819 u24 24) u28 28) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2965⟩⟩,⟨⟨⟨Z160,Z3263,Z160,Z160⟩,⟨Z933,Z4568,Z933,Z933⟩,⟨Z1617,(R Z5385 u112 112),Z1617,Z1617⟩,⟨(R u109 Z2328 109),(R Z7140 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z289,Z3527,Z289,Z289⟩,⟨Z1128,(R Z4878 u112 112),Z1128,Z1128⟩,⟨Z1864,Z5767,Z1864,Z1864⟩,⟨Z2575,Z7514,Z2575,Z2575⟩⟩,⟨⟨Z471,Z3722,Z471,Z471⟩,⟨Z1348,(R Z5064 u78 78),Z1348,Z1348⟩,⟨Z2018,(R (R Z6464 u24 24) u88 88),Z2018,Z2018⟩,⟨(R Z2782 u120 120),(R (R Z7680 u24 24) u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4102 u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1504,(R Z5159 u78 78),Z1504,Z1504⟩,⟨Z2206,(R Z6851 u94 94),Z2206,Z2206⟩,(R u60 (R u43 Z3002 43) 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u43 Z3018 43),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u109 Z663 109),(R Z4124 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1513 u94 94),(R Z5166 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2218 43),Z6869,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z165,(R u128 (R (R (R Z3315 u112 112) u120 120) u124 124) 128),Z165,Z165⟩,⟨(R u23 Z954 23),Z4586,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R Z1624 u87 87),(R Z5411 u112 112),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u45 Z2333 45),Z7191,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3539,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1144 u88 88),(R Z4897 u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1874,Z5777,Z1874,Z1874⟩,⟨(R u49 Z2591 49),Z7541,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z478,Z3763,Z478,Z478⟩,⟨(R Z1356 u94 94),(R Z5071 u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2028,(R (R Z6474 u24 24) u88 88),Z2028,Z2028⟩,⟨Z2787,(R Z7692 u28 28),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u45 Z3115 45),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z750,(R (R Z4170 u78 78) u112 112),Z750,Z750⟩,⟨Z1530,(R Z5203 u112 112),Z1530,Z1530⟩,⟨(R u107 Z2238 107),(R (R Z6971 u24 24) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z186,Z3352,Z186,Z186⟩,⟨(R (R Z1014 u24 24) u28 28),(R Z4704 u112 112),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1731,(R Z5603 u112 112),Z1731,Z1731⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7240,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z335,Z3595,Z335,Z335⟩,⟨(R (R u23 Z1172 23) u24 24),Z4927,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨Z1890,(R Z5856 u112 112),Z1890,Z1890⟩,⟨(R u56 Z2647 56),(R Z7599 u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z510 u78 78),Z3831,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1391,(R Z5092 u78 78),Z1391,Z1391⟩,⟨Z2053,(R Z6554 u28 28),Z2053,Z2053⟩,⟨(R u56 Z2841 56),(R Z7746 u28 28),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3158,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u80 (R Z827 u78 78) 80) u112 112),(R Z4296 u112 112),(R (R u80 (R Z827 u78 78) 80) u112 112),(R (R u80 (R Z827 u78 78) 80) u112 112)⟩,⟨Z1576,Z5271,Z1576,Z1576⟩,⟨(R u107 Z2272 107),(R Z7002 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u65 Z232 65),Z3432,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1044 23),(R Z4759 u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1780,Z5664,Z1780,Z1780⟩,⟨(R u113 Z2514 113),(R (R (R Z7424 u24 24) u28 28) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3639,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1296,Z4990,Z1296,Z1296⟩,⟨Z1965,(R Z6132 u28 28),Z1965,Z1965⟩,⟨(R u113 Z2708 113),(R (R (R Z7647 u24 24) u28 28) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3875,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1440,(R Z5125 u78 78),Z1440,Z1440⟩,⟨Z2079,(R (R Z6719 u24 24) u88 88),Z2079,Z2079⟩,⟨Z2942,(R Z7788 u94 94),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3234 u64 64),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z908,(R Z4494 u112 112),Z908,Z908⟩,⟨(R u23 Z1592 23),Z5350,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2316 109),(R (R Z7110 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z267,Z3465,Z267,Z267⟩,⟨Z1102,Z4848,Z1102,Z1102⟩,⟨Z1847,(R Z5727 u112 112),Z1847,Z1847⟩,⟨(R u49 Z2532 49),(R Z7453 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3684,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1326,(R Z5042 u112 112),Z1326,Z1326⟩,⟨Z1986,(R Z6362 u28 28),Z1986,Z1986⟩,⟨(R u56 Z2750 56),(R (R Z7667 u24 24) u88 88),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u80 Z602 80),(R Z4030 u112 112),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1471,(R Z5146 u78 78),Z1471,Z1471⟩,⟨Z2178,(R (R Z6824 u24 24) u88 88),Z2178,Z2178⟩,Z2989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u107 Z3044 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z691,(R Z4140 u78 78),Z691,Z691⟩,⟨(R Z1517 u94 94),(R Z5172 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2225 43),Z6915,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z173,Z3319,Z173,Z173⟩,⟨Z972,(R Z4604 u112 112),Z972,Z972⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z5459 u112 112),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2337 45),(R (R Z7203 u24 24) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u23 Z308 23),Z3559,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1159 23),(R Z4908 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1878,(R Z5797 u112 112),Z1878,Z1878⟩,⟨(R u113 Z2605 113),(R (R (R Z7568 u24 24) u28 28) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z485,Z3773,Z485,Z485⟩,⟨Z1360,(R Z5076 u78 78),Z1360,Z1360⟩,⟨Z2035,(R (R Z6482 u24 24) u88 88),Z2035,Z2035⟩,⟨(R u56 Z2795 56),(R Z7703 u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u45 Z3124 45),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u80 Z755 80),(R Z4186 u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1535,Z5237,Z1535,Z1535⟩,⟨Z2242,(R (R Z6975 u24 24) u88 88),Z2242,Z2242⟩⟩,⟨⟨Z190,Z3372,Z190,Z190⟩,⟨Z1019,(R Z4708 u112 112),Z1019,Z1019⟩,⟨Z1756,(R Z5612 u112 112),Z1756,Z1756⟩,⟨(R (R (R Z2458 u16 16) u64 64) u176 176),(R Z7252 u28 28),(R (R (R Z2458 u16 16) u64 64) u176 176),(R (R (R Z2458 u16 16) u64 64) u176 176)⟩⟩,⟨⟨Z348,Z3609,Z348,Z348⟩,⟨Z1260,Z4950,Z1260,Z1260⟩,⟨(R u109 Z1924 109),Z5986,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7609,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u43 Z519 43),Z3854,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1397,(R Z5096 u78 78),Z1397,Z1397⟩,⟨Z2058,(R Z6582 u94 94),Z2058,Z2058⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7757 u28 28),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3181 u64 64),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4351 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u23 Z1580 23),(R Z5280 u112 112),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2299 45),Z7011,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z244,Z3437,Z244,Z244⟩,⟨Z1076,(R (R Z4763 u78 78) u112 112),Z1076,Z1076⟩,⟨(R u43 Z1789 43),(R Z5682 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2518 113),(R (R Z7428 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z383,Z3656,Z383,Z383⟩,⟨Z1304,Z5000,Z1304,Z1304⟩,⟨Z1969,Z6190,Z1969,Z1969⟩,⟨(R u113 Z2718 113),(R (R (R Z7652 u24 24) u88 88) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3879,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1445,(R Z5129 u78 78),Z1445,Z1445⟩,⟨(R (R Z2100 u112 112) u120 120),(R (R Z6781 u24 24) u88 88),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨(R u60 Z2950 60),Z7797,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u128 Z3238 128),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z923,(R Z4533 u112 112),Z923,Z923⟩,⟨Z1602,Z5362,Z1602,Z1602⟩,⟨(R u109 Z2321 109),(R (R Z7114 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z272,Z3493,Z272,Z272⟩,⟨Z1112,Z4859,Z1112,Z1112⟩,⟨Z1853,(R Z5746 u112 112),Z1853,Z1853⟩,⟨(R u113 Z2552 113),Z7474,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3708,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1335,(R Z5050 u112 112),Z1335,Z1335⟩,⟨Z1991,(R (R (R Z6454 u24 24) u28 28) u88 88),Z1991,Z1991⟩,⟨Z2769,(R (R Z7671 u24 24) u88 88),Z2769,Z2769⟩⟩,⟨⟨Z607,(R Z4050 u78 78),Z607,Z607⟩,⟨Z1487,(R Z5150 u78 78),Z1487,Z1487⟩,⟨Z2195,(R Z6830 u94 94),Z2195,Z2195⟩,(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z695 u16 16),(R Z4148 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1522,(R (R Z5178 u78 78) u112 112),Z1522,Z1522⟩,⟨(R u107 Z2229 107),Z6940,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z177,Z3325,Z177,Z177⟩,⟨(R Z985 u87 87),(R Z4653 u112 112),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u128 Z1658 128),(R Z5489 u112 112),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u109 Z2361 109),(R (R (R Z7229 u24 24) u88 88) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u23 Z316 23),Z3569,(R u23 Z316 23),(R u23 Z316 23)⟩,⟨(R u23 Z1163 23),(R Z4912 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1882,(R Z5818 u112 112),Z1882,Z1882⟩,⟨(R u113 Z2616 113),(R (R Z7572 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z499,Z3814,Z499,Z499⟩,⟨(R Z1383 u28 28),(R Z5080 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2044,Z6502,Z2044,Z2044⟩,⟨Z2827,(R (R Z7736 u28 28) u94 94),Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u109 Z3139 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z776,(R Z4233 u112 112),Z776,Z776⟩,⟨Z1539,(R Z5253 u112 112),Z1539,Z1539⟩,⟨(R u43 Z2246 43),(R (R Z6979 u24 24) u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u1 Z195 1),Z3393,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1031,(R Z4746 u112 112),Z1031,Z1031⟩,⟨Z1771,(R Z5633 u112 112),Z1771,Z1771⟩,⟨(R u113 Z2506 113),(R Z7263 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3616,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1279,Z4979,Z1279,Z1279⟩,⟨(R u109 Z1936 109),(R (R Z6054 u24 24) u88 88),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7636 u24 24) u88 88),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u43 Z528 43),Z3861,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1403,(R Z5115 u78 78),Z1403,Z1403⟩,⟨(R u56 Z2063 56),(R Z6594 u94 94),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z7772 u94 94),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨Z88,(R u128 Z3186 128),Z88,Z88⟩,⟨(R u113 (R u65 Z875 65) 113),Z4446,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1584,Z5301,Z1584,Z1584⟩,⟨(R u45 Z2306 45),Z7027,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z256,Z3454,Z256,Z256⟩,⟨(R Z1089 u87 87),(R Z4779 u112 112),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z1818 107),(R Z5701 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2524 49),(R (R Z7432 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u80 Z390 80),Z3670,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1312,Z5014,Z1312,Z1312⟩,⟨Z1975,Z6218,Z1975,Z1975⟩,⟨(R u113 Z2726 113),(R (R (R Z7656 u24 24) u88 88) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z3883,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1453,(R Z5136 u78 78),Z1453,Z1453⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6794 u24 24) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u60 Z2960 60)⟩⟩,⟨⟨⟨Z152,(R u128 Z3244 128),Z152,Z152⟩,⟨Z930,Z4556,Z930,Z930⟩,⟨Z1610,Z5371,Z1610,Z1610⟩,⟨(R u109 Z2325 109),(R Z7129 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z283,Z3512,Z283,Z283⟩,⟨(R Z1116 u24 24),Z4868,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1861,Z5761,Z1861,Z1861⟩,⟨(R u113 Z2556 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z460,Z3715,Z460,Z460⟩,⟨Z1342,(R Z5061 u78 78),Z1342,Z1342⟩,⟨Z1995,(R (R (R Z6459 u24 24) u88 88) u94 94),Z1995,Z1995⟩,⟨Z2779,(R (R Z7676 u24 24) u88 88),Z2779,Z2779⟩⟩,⟨⟨Z615,Z4082,Z615,Z615⟩,⟨Z1491,(R Z5156 u78 78),Z1491,Z1491⟩,⟨Z2203,(R Z6843 u28 28),Z2203,Z2203⟩,Z2997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z746 u16 16),(R Z4160 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1526,(R (R Z5186 u78 78) u112 112),Z1526,Z1526⟩,⟨(R u107 Z2234 107),(R (R Z6959 u24 24) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z182,Z3335,Z182,Z182⟩,⟨Z992,(R Z4674 u112 112),Z992,Z992⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5502 u112 112),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7234 u24 24) u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z328,Z3578,Z328,Z328⟩,⟨(R u23 Z1167 23),(R (R Z4916 u78 78) u112 112),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1886,(R Z5838 u112 112),Z1886,Z1886⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7584,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z506 u78 78),Z3827,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1387,(R Z5086 u78 78),Z1387,Z1387⟩,⟨Z2049,(R Z6542 u28 28),Z2049,Z2049⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7741 u28 28),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u109 Z3147 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u80 Z820 80),Z4274,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1572,Z5267,Z1572,Z1572⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6995 u28 28),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩⟩,⟨⟨(R u65 Z225 65),Z3401,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1039,(R Z4755 u78 78),Z1039,Z1039⟩,⟨Z1776,(R Z5646 u112 112),Z1776,Z1776⟩,⟨(R u113 Z2510 113),(R (R Z7411 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z360,Z3620,Z360,Z360⟩,⟨Z1286,Z4984,Z1286,Z1286⟩,⟨Z1955,Z6086,Z1955,Z1955⟩,⟨(R u49 Z2687 49),(R (R (R (R Z7643 u24 24) u28 28) u88 88) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3866,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1409,(R Z5119 u78 78),Z1409,Z1409⟩,⟨Z2067,Z6620,Z2067,Z2067⟩,⟨(R u113 Z2924 113),(R Z7782 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u128 Z3198 128),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z904,(R Z4452 u112 112),Z904,Z904⟩,⟨Z1588,Z5341,Z1588,Z1588⟩,⟨(R u45 Z2311 45),(R (R Z7095 u24 24) u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z262,Z3460,Z262,Z262⟩,⟨(R Z1094 u87 87),(R Z4808 u112 112),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u107 Z1830 107),Z5715,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2528 49),(R (R Z7444 u28 28) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3677,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1316,Z5022,Z1316,Z1316⟩,⟨Z1982,Z6306,Z1982,Z1982⟩,⟨(R u56 Z2745 56),(R (R Z7662 u24 24) u88 88),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u80 Z592 80),(R Z3978 u78 78),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R Z1465 u124 124),(R Z5140 u78 78),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2155,(R (R (R Z6820 u24 24) u88 88) u94 94),Z2155,Z2155⟩,Z2971⟩⟩,⟨⟨⟨Z161,(R u128 Z3294 128),Z161,Z161⟩,⟨Z934,(R Z4569 u112 112),Z934,Z934⟩,⟨(R Z1619 u87 87),(R Z5392 u112 112),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2329,(R Z7143 u94 94),Z2329,Z2329⟩⟩,⟨⟨Z292,Z3528,Z292,Z292⟩,⟨Z1131,Z4881,Z1131,Z1131⟩,⟨Z1866,Z5768,Z1866,Z1866⟩,⟨(R u49 Z2578 49),(R Z7523 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z472,Z3733,Z472,Z472⟩,⟨Z1349,(R Z5065 u78 78),Z1349,Z1349⟩,⟨Z2020,(R (R Z6466 u24 24) u88 88),Z2020,Z2020⟩,⟨(R Z2783 u120 120),(R (R Z7682 u24 24) u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4103 u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1506,(R (R Z5160 u78 78) u112 112),Z1506,Z1506⟩,⟨(R u43 Z2212 43),(R Z6854 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u60 (R u43 Z3005 43) 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u107 Z3037 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u109 Z664 109),(R Z4126 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1514 u94 94),(R (R Z5167 u78 78) u112 112),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2222 43),(R (R Z6889 u24 24) u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z166,(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128),Z166,Z166⟩,⟨Z960,Z4588,Z960,Z960⟩,⟨Z1625,(R Z5438 u112 112),Z1625,Z1625⟩,⟨(R u45 Z2334 45),(R Z7192 u28 28),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3540,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z4904 u78 78),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1875,(R Z5781 u112 112),Z1875,Z1875⟩,⟨(R u113 Z2602 113),Z7552,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z480,Z3765,Z480,Z480⟩,⟨Z1357,(R Z5072 u78 78),Z1357,Z1357⟩,⟨Z2029,(R (R Z6476 u24 24) u88 88),Z2029,Z2029⟩,⟨(R u56 Z2789 56),(R Z7695 u28 28),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u45 Z3117 45),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u80 Z751 80),(R (R Z4172 u78 78) u112 112),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1531,Z5206,Z1531,Z1531⟩,⟨(R u107 Z2239 107),(R (R (R Z6972 u24 24) u28 28) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z187,Z3353,Z187,Z187⟩,⟨(R (R Z1015 u24 24) u28 28),(R Z4705 u112 112),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1742,Z5608,Z1742,Z1742⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7246,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z341,Z3596,Z341,Z341⟩,⟨(R (R u23 Z1173 23) u24 24),Z4931,(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u45 Z1892 45),(R Z5868 u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u60 Z2648 60),(R Z7600 u94 94),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z511 u78 78),Z3832,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1393,(R Z5093 u78 78),Z1393,Z1393⟩,⟨Z2054,(R Z6570 u94 94),Z2054,Z2054⟩,⟨(R u56 Z2843 56),(R Z7748 u28 28),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3176,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u80 (R Z829 u78 78) 80) u112 112),Z4312,(R (R u80 (R Z829 u78 78) 80) u112 112),(R (R u80 (R Z829 u78 78) 80) u112 112)⟩,⟨(R u23 Z1577 23),(R Z5272 u112 112),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u107 Z2277 107),(R Z7003 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3433,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1056 23),(R Z4760 u78 78),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1781,(R Z5667 u112 112),Z1781,Z1781⟩,⟨(R u113 Z2515 113),(R (R (R Z7425 u24 24) u88 88) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3641,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1299,Z4992,Z1299,Z1299⟩,⟨Z1966,Z6174,Z1966,Z1966⟩,⟨(R u113 Z2712 113),(R (R (R Z7648 u24 24) u28 28) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3876,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1441,(R Z5126 u78 78),Z1441,Z1441⟩,⟨Z2082,(R Z6722 u94 94),Z2082,Z2082⟩,⟨Z2946,(R Z7789 u94 94),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3235 u64 64),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z920,(R Z4495 u112 112),Z920,Z920⟩,⟨Z1595,Z5353,Z1595,Z1595⟩,⟨(R u109 Z2317 109),(R (R Z7111 u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z268,Z3467,Z268,Z268⟩,⟨Z1103,Z4849,Z1103,Z1103⟩,⟨Z1849,(R Z5733 u112 112),Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R Z7455 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3686,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1327,Z5045,Z1327,Z1327⟩,⟨Z1988,(R (R Z6402 u24 24) u88 88),Z1988,Z1988⟩,⟨Z2754,(R (R Z7668 u24 24) u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u80 Z603 80),(R Z4031 u112 112),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1472,(R Z5147 u78 78),Z1472,Z1472⟩,⟨Z2179,(R (R Z6825 u24 24) u88 88),Z2179,Z2179⟩,Z2990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u107 Z3045 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z692 u16 16),(R Z4142 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1518,(R (R Z5173 u78 78) u112 112),Z1518,Z1518⟩,⟨(R u107 Z2226 107),Z6933,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z174,Z3322,Z174,Z174⟩,⟨Z982,(R Z4629 u112 112),Z982,Z982⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z5468 u112 112),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2338 45),(R (R Z7215 u24 24) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z309,Z3560,Z309,Z309⟩,⟨(R u23 Z1160 23),(R Z4909 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1879,(R Z5802 u112 112),Z1879,Z1879⟩,⟨(R u113 Z2612 113),(R (R (R Z7569 u24 24) u88 88) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z488,Z3774,Z488,Z488⟩,⟨Z1374,(R Z5077 u78 78),Z1374,Z1374⟩,⟨Z2038,(R (R Z6486 u24 24) u88 88),Z2038,Z2038⟩,⟨(R u56 (R u23 Z2796 23) 56),Z7708,(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u45 Z3125 45),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u80 Z756 80),(R Z4188 u78 78),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1536,(R Z5242 u112 112),Z1536,Z1536⟩,⟨(R u43 Z2243 43),(R (R Z6976 u24 24) u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z191,Z3373,Z191,Z191⟩,⟨Z1024,(R Z4733 u78 78),Z1024,Z1024⟩,⟨Z1768,Z5617,Z1768,Z1768⟩,⟨(R (R (R Z2459 u16 16) u64 64) u176 176),(R Z7255 u28 28),(R (R (R Z2459 u16 16) u64 64) u176 176),(R (R (R Z2459 u16 16) u64 64) u176 176)⟩⟩,⟨⟨(R Z349 u87 87),Z3613,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1266,Z4956,Z1266,Z1266⟩,⟨(R u109 Z1925 109),(R Z5994 u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7618,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u43 Z521 43),Z3858,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1398,(R (R Z5097 u78 78) u112 112),Z1398,Z1398⟩,⟨(R u56 Z2059 56),(R Z6584 u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z7759 u28 28),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3182 u64 64),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4352 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u23 Z1581 23),(R Z5287 u112 112),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2300 45),Z7012,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z247,Z3439,Z247,Z247⟩,⟨Z1077,(R Z4766 u78 78),Z1077,Z1077⟩,⟨(R u43 Z1793 43),(R Z5688 u112 112),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2519 113),(R (R Z7429 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3658,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1305,Z5002,Z1305,Z1305⟩,⟨Z1970,(R Z6196 u28 28),Z1970,Z1970⟩,⟨(R u113 Z2719 113),(R (R (R Z7653 u24 24) u88 88) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z565,Z3880,Z565,Z565⟩,⟨Z1447,(R Z5130 u78 78),Z1447,Z1447⟩,⟨(R (R Z2101 u112 112) u120 120),Z6782,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨(R u60 Z2957 60),Z7798,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩⟩,⟨⟨⟨Z139,(R u128 Z3239 128),Z139,Z139⟩,⟨Z924,(R Z4534 u112 112),Z924,Z924⟩,⟨Z1604,Z5363,Z1604,Z1604⟩,⟨(R u109 Z2322 109),(R (R Z7115 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z273,Z3495,Z273,Z273⟩,⟨Z1113,Z4860,Z1113,Z1113⟩,⟨Z1856,Z5753,Z1856,Z1856⟩,⟨(R u113 Z2553 113),(R (R (R Z7502 u24 24) u28 28) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3710,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1336,(R Z5057 u78 78),Z1336,Z1336⟩,⟨Z1992,(R (R (R Z6456 u24 24) u28 28) u88 88),Z1992,Z1992⟩,⟨Z2770,(R (R Z7673 u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u80 Z608 80),(R Z4052 u78 78),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1488,(R Z5151 u78 78),Z1488,Z1488⟩,⟨Z2197,Z6837,Z2197,Z2197⟩,(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z696,(R Z4150 u78 78),Z696,Z696⟩,⟨Z1523,(R Z5181 u78 78),Z1523,Z1523⟩,⟨(R u107 Z2230 107),Z6942,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z179,Z3326,Z179,Z179⟩,⟨Z986,(R Z4655 u112 112),Z986,Z986⟩,⟨(R u128 (R u80 Z1661 80) 128),(R Z5494 u112 112),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u109 Z2363 109),(R (R Z7230 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u23 Z317 23),Z3572,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1164 23),(R Z4913 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1883,(R Z5823 u112 112),Z1883,Z1883⟩,⟨(R u113 Z2617 113),(R (R Z7573 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z500,Z3817,Z500,Z500⟩,⟨(R Z1384 u28 28),(R Z5081 u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2046,(R (R Z6533 u28 28) u94 94),Z2046,Z2046⟩,⟨Z2830,(R (R Z7737 u28 28) u94 94),Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u109 Z3141 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u80 Z808 80),(R Z4234 u112 112),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1541,Z5257,Z1541,Z1541⟩,⟨(R u43 Z2247 43),(R (R Z6980 u24 24) u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u1 Z200 1),Z3394,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1036 u88 88),(R Z4751 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1772,(R Z5638 u112 112),Z1772,Z1772⟩,⟨(R u113 Z2507 113),Z7270,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z353,Z3617,Z353,Z353⟩,⟨Z1281,Z4981,Z1281,Z1281⟩,⟨Z1939,(R (R Z6056 u24 24) u88 88),Z1939,Z1939⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7637 u24 24) u88 88),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u43 Z530 43),Z3862,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1404,(R Z5116 u78 78),Z1404,Z1404⟩,⟨Z2064,Z6610,Z2064,Z2064⟩,⟨Z2893,(R Z7774 u94 94),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3189,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4449 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1585,(R Z5305 u112 112),Z1585,Z1585⟩,⟨(R u45 Z2307 45),(R (R Z7041 u24 24) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z257,Z3455,Z257,Z257⟩,⟨(R Z1090 u87 87),(R Z4794 u112 112),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z1819 107),Z5708,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2525 49),(R Z7434 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z392,Z3672,Z392,Z392⟩,⟨Z1313,Z5015,Z1313,Z1313⟩,⟨Z1976,Z6226,Z1976,Z1976⟩,⟨Z2731,(R (R (R Z7657 u24 24) u88 88) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R Z589 u28 28),Z3884,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1461 u124 124),(R Z5137 u78 78),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6806 u24 24) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u60 Z2961 60)⟩⟩,⟨⟨⟨Z158,(R u128 Z3246 128),Z158,Z158⟩,⟨Z931,Z4560,Z931,Z931⟩,⟨Z1611,(R Z5377 u112 112),Z1611,Z1611⟩,⟨(R u109 Z2326 109),(R Z7135 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z285,Z3515,Z285,Z285⟩,⟨(R Z1119 u24 24),(R Z4871 u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1862,(R Z5763 u112 112),Z1862,Z1862⟩,⟨(R u113 Z2557 113),(R (R Z7507 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z466,Z3716,Z466,Z466⟩,⟨Z1343,(R Z5062 u78 78),Z1343,Z1343⟩,⟨Z1996,(R (R (R Z6460 u24 24) u88 88) u94 94),Z1996,Z1996⟩,⟨Z2780,(R (R Z7678 u24 24) u88 88),Z2780,Z2780⟩⟩,⟨⟨Z618,Z4084,Z618,Z618⟩,⟨Z1492,(R Z5157 u78 78),Z1492,Z1492⟩,⟨Z2204,(R Z6849 u94 94),Z2204,Z2204⟩,(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3105,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z747 u16 16),(R Z4164 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1527,(R Z5192 u78 78),Z1527,Z1527⟩,⟨(R u107 Z2235 107),(R Z6962 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z183,Z3337,Z183,Z183⟩,⟨Z993,(R Z4675 u112 112),Z993,Z993⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5593 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7236 u24 24) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z330,Z3579,Z330,Z330⟩,⟨(R u23 Z1168 23),(R Z4919 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1887,(R Z5845 u112 112),Z1887,Z1887⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z7589 u28 28),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R Z507 u78 78),Z3828,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1388,(R Z5087 u78 78),Z1388,Z1388⟩,⟨Z2050,(R Z6546 u28 28),Z2050,Z2050⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z7742 u28 28),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u109 Z3150 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u80 (R Z824 u78 78) 80),Z4276,(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨Z1573,Z5268,Z1573,Z1573⟩,⟨(R u43 Z2251 43),(R Z6996 u28 28),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u65 Z226 65),Z3412,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1040 u88 88),(R Z4756 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1777,Z5653,Z1777,Z1777⟩,⟨(R u113 Z2511 113),(R Z7414 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z366,Z3632,Z366,Z366⟩,⟨Z1287,Z4985,Z1287,Z1287⟩,⟨Z1956,Z6094,Z1956,Z1956⟩,⟨(R u49 Z2688 49),(R (R (R Z7644 u24 24) u28 28) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3868,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1410,(R Z5120 u78 78),Z1410,Z1410⟩,⟨(R u56 Z2068 56),Z6638,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u113 Z2928 113),(R Z7783 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3209 u94 94),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z905,Z4462,Z905,Z905⟩,⟨(R u23 Z1589 23),Z5342,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2312 45),Z7101,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z263,Z3462,Z263,Z263⟩,⟨Z1095,(R Z4833 u112 112),Z1095,Z1095⟩,⟨Z1833,Z5716,Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R Z7445 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z406,Z3680,Z406,Z406⟩,⟨Z1317,(R Z5024 u112 112),Z1317,Z1317⟩,⟨Z1983,(R Z6314 u94 94),Z1983,Z1983⟩,⟨(R u56 Z2746 56),(R (R Z7663 u24 24) u88 88),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z594,(R Z3980 u78 78),Z594,Z594⟩,⟨Z1466,(R Z5141 u78 78),Z1466,Z1466⟩,⟨Z2175,(R (R Z6821 u24 24) u88 88),Z2175,Z2175⟩,Z2978⟩⟩,⟨⟨⟨Z162,(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128),Z162,Z162⟩,⟨Z936,(R Z4570 u112 112),Z936,Z936⟩,⟨(R Z1620 u87 87),(R Z5398 u112 112),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 Z2330 45),Z7158,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3533,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1140,(R Z4884 u112 112),Z1140,Z1140⟩,⟨Z1867,(R Z5769 u112 112),Z1867,Z1867⟩,⟨(R u49 Z2579 49),(R Z7525 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z475,Z3735,Z475,Z475⟩,⟨Z1353,(R Z5066 u78 78),Z1353,Z1353⟩,⟨Z2021,(R (R Z6468 u24 24) u88 88),Z2021,Z2021⟩,⟨(R Z2784 u120 120),(R (R Z7683 u24 24) u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4104 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1507,(R Z5163 u78 78),Z1507,Z1507⟩,⟨(R u43 Z2213 43),Z6856,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u60 (R u43 Z3007 43) 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42161 ok42161)
