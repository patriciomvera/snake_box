import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s31425 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 918834390145531934) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082885) (lf 101164197019656) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389501029) (lf 8781496953679609561138) (lf 8389501029) (lf 8389501029))) (node (node (lf 110510650499205) (lf 774711505823563816) (lf 110510650499205) (lf 110510650499205)) (node (lf 4228177935) (lf 9298059827641410191404) (lf 4228177935) (lf 4228177935)) (node (lf 123709085573321) (lf 10738581518) (lf 123709085573321) (lf 123709085573321)) (lf 1117027414004498644)) (node (node (lf 7600770206283894702214) (lf 927820693310242832) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 136351858475176) (lf 9372062994310682837068) (lf 136351858475176) (lf 136351858475176)) (node (lf 1810635) (lf 801730904363253796) (lf 1810635) (lf 1810635)) (lf 1139548161054572732)) (node (node (lf 101165137297544) (lf 1008898681950502940) (lf 101165137297544) (lf 101165137297544)) (node (lf 125908377215173) (lf 1004417077119418404) (lf 125908377215173) (lf 125908377215173)) (node (lf 8929278100447367282850) (lf 7674647265562168016932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473729))) (node (node (node (lf 1335443) (lf 1116982327450206224) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 9150503881753393463326) (lf 15637749925) (lf 15637749925)) (node (lf 8707800064226900869260) (lf 8781289767206029213708) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298226494919463764140) (lf 9002947957855609290808) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10403045515) (lf 136352529563768) (lf 10403045515) (lf 10403045515)) (node (lf 1089971177395601554) (lf 1008916279908368456) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728659) (lf 130851414065166) (lf 1728659) (lf 1728659)) (lf 2039929)) (node (node (lf 114908697059469) (lf 9297933711458680799248) (lf 114908697059469) (lf 114908697059469)) (node (lf 16845791403) (lf 9372063005305799114848) (lf 16845791403) (lf 16845791403)) (node (lf 8389402717) (lf 801734202898137130) (lf 8389402717) (lf 8389402717)) (lf 1148553160883421374)) (node (node (lf 10478164998020038557708) (lf 116560447045660) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 15503843527) (lf 14161477688) (lf 15503843527) (lf 15503843527)) (node (lf 16443547845) (lf 104464611000356) (lf 16443547845) (lf 16443547845)) (lf 3539277))) (node (node (node (lf 10000375941) (lf 112161125400604) (lf 10000375941) (lf 10000375941)) (node (lf 33538124898317) (lf 9372080983420424912926) (lf 33538124898317) (lf 33538124898317)) (node (lf 113813078204559) (lf 7674584201973245181964) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449976937) (lf 7674728344649111994430) (lf 7449976937) (lf 7449976937))) (node (node (lf 81000834017446539126980612) (lf 1008919579315667022) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7852204053) (lf 1144030865799495764) (lf 7852204053) (lf 7852204053)) (node (lf 974937) (lf 8560027921910960783380) (lf 974937) (lf 974937)) (lf 136905574121656)) (node (node (lf 7748434236364146507923) (lf 8265060158517142978576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107741) (lf 950367282910494732) (lf 8389107741) (lf 8389107741)) (node (lf 1040479) (lf 1098979474886524984) (lf 1040479) (lf 1040479)) (lf 3326221)) (node (node (lf 15100813471) (lf 1135019264605519900) (lf 15100813471) (lf 15100813471)) (node (lf 128106595147973) (lf 1062977069569114216) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 103365233573926) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440993))) (node (node (node (lf 13355835527) (lf 139651063988252) (lf 13355835527) (lf 13355835527)) (node (lf 12684992677) (lf 9371846801737359360040) (lf 12684992677) (lf 12684992677)) (node (lf 6510223439) (lf 103363488743436) (lf 6510223439) (lf 6510223439)) (node (lf 7852679253) (lf 129756331606096) (lf 7852679253) (lf 7852679253))) (node (node (lf 2080514063) (lf 1135030259721961539) (lf 2080514063) (lf 2080514063)) (node (lf 135802505322663) (lf 9298167929425630068808) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568218308758) (lf 8707691946493453205524) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 2072701)) (node (node (lf 10671546515) (lf 774706000279355420) (lf 10671546515) (lf 10671546515)) (node (lf 175926021685304) (lf 1098994317488193556) (lf 175926021685304) (lf 175926021685304)) (node (lf 123709957996704) (lf 1099008062188847212) (lf 123709957996704) (lf 123709957996704)) (lf 3522847)) (node (node (lf 1026915284316102818) (lf 1144052852273938460) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13893214411) (lf 747685508200841224) (lf 13893214411) (lf 13893214411)) (node (lf 1117020816129425576) (lf 103365502009386) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3539313)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 1116992773750194206) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886871693) (lf 103363220307976) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 9002947954557074407474) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13490069641) (lf 1144008874291871788) (lf 13490069641) (lf 13490069641)) (node (lf 1360147564766511142) (lf 9371864818334892130348) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 114912724066449) (lf 9002839848374808018958) (lf 114912724066449) (lf 114912724066449)) (lf 8523817079)) (node (node (lf 927828394254614662) (lf 1134986279256293392) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16845889725) (lf 9371900865823608832078) (lf 16845889725) (lf 16845889725)) (node (lf 2056415) (lf 936838893184614436) (lf 2056415) (lf 2056415)) (lf 2089087)) (node (node (lf 2080612379) (lf 100067101212700) (lf 2080612379) (lf 2080612379)) (node (lf 125907840311429) (lf 1062965521677123622) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258181) (lf 97867541135396) (lf 7047258181) (lf 7047258181)) (lf 3178821))) (node (node (node (lf 872488965) (lf 1144021517400522768) (lf 872488965) (lf 872488965)) (node (lf 15637881001) (lf 8265069173412979130398) (lf 15637881001) (lf 15637881001)) (node (lf 1695823) (lf 747685508469276684) (lf 1695823) (lf 1695823)) (node (lf 1040495) (lf 134152767569976) (lf 1040495) (lf 1040495))) (node (node (lf 13624500363) (lf 139651064447102) (lf 13624500363) (lf 13624500363)) (node (lf 7852204083) (lf 1008918478931624012) (lf 7852204083) (lf 7852204083)) (node (lf 102762089264516544363790356) (lf 765699907515662356) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 13872496543863466164280)) (node (node (lf 114909770817679) (lf 954863186225037328) (lf 114909770817679) (lf 114909770817679)) (node (lf 1126004373065121946) (lf 1004393985495842824) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 6241820701) (lf 1062942981286101034) (lf 6241820701) (lf 6241820701)) (lf 3252619)) (node (node (lf 10551960982613777399822) (lf 139650191573020) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1646665) (lf 1062965523153518652) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 114360215797796) (lf 7449944167) (lf 7449944167)) (lf 3490127))) (node (node (node (lf 13221666949) (lf 116559171977244) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723173) (lf 7600833269868454576168) (lf 59927477723173) (lf 59927477723173)) (node (lf 8191291231262545068174) (lf 6567806579146423091212) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1657385143260479568) (lf 127556100358206) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 95117487743115) (lf 1008922871206674467) (lf 95117487743115) (lf 95117487743115)) (node (lf 7852040213) (lf 1135043457754038392) (lf 7852040213) (lf 7852040213)) (node (lf 581655) (lf 91269397528596) (lf 581655) (lf 581655)) (lf 8389615723)) (node (node (lf 46731190509573) (lf 9150512881256066826256) (lf 46731190509573) (lf 46731190509573)) (node (lf 516127) (lf 14161117196) (lf 516127) (lf 516127)) (node (lf 2089183) (lf 12617777212) (lf 2089183) (lf 2089183)) (lf 3457297)) (node (node (lf 303139) (lf 1117005965339246620) (lf 303139) (lf 303139)) (node (lf 128106595147913) (lf 15839420524) (lf 128106595147913) (lf 128106595147913)) (node (lf 8121032777) (lf 8781695105466144456742) (lf 8121032777) (lf 8121032777)) (lf 3539297))) (node (node (node (lf 1122313) (lf 900809546275553310) (lf 1122313) (lf 1122313)) (node (lf 15906349229) (lf 9298113868637915480104) (lf 15906349229) (lf 15906349229)) (node (lf 5436448841) (lf 8781587004781436207116) (lf 5436448841) (lf 5436448841)) (node (lf 8121131093) (lf 130857453863016) (lf 8121131093) (lf 8121131093))) (node (node (lf 43432789794827) (lf 1144037459110920259) (lf 43432789794827) (lf 43432789794827)) (node (lf 9076626847213796245654) (lf 9372081006510169096264) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 9002857866071852417044) (lf 6510288969) (lf 6510288969)) (lf 14020088513050675347516)) (node (node (lf 12282159239) (lf 927828389891653660) (lf 12282159239) (lf 12282159239)) (node (lf 565315) (lf 122607493185586) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 7674593222366639472676) (lf 1990885) (lf 1990885)) (lf 3326245)) (node (node (lf 1368103) (lf 7527028273677414498334) (lf 1368103) (lf 1368103)) (node (lf 13893197963) (lf 855771899257929736) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 114360618450986) (lf 7315742763) (lf 7315742763)) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (node (lf 57728185999369) (lf 7600959365160463040542) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306960662733) (lf 107761266884616) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127590605) (lf 8781496956978144444472) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1138699) (lf 109964250497096) (lf 1138699) (lf 1138699)) (node (lf 11544101008) (lf 9371900847131911159852) (lf 11544101008) (lf 11544101008)) (node (lf 941365585509941392) (lf 8781505941087655018510) (lf 941365585509941392) (lf 941365585509941392)) (lf 16712130791)) (node (node (lf 44531361898505) (lf 7526983229984559317008) (lf 44531361898505) (lf 44531361898505)) (node (lf 12684976283) (lf 9372062995410194464846) (lf 12684976283) (lf 12684976283)) (node (lf 1728667) (lf 765703206855852070) (lf 1728667) (lf 1728667)) (lf 14093884494345342271550)) (node (node (lf 10671579275) (lf 954857684640038940) (lf 10671579275) (lf 10671579275)) (node (lf 8412634141899923931268) (lf 1062965522482430002) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 8781478931584518651940) (lf 6778560549) (lf 6778560549)) (lf 3342661))) (node (node (node (lf 2483134469) (lf 92369915805724) (lf 2483134469) (lf 2483134469)) (node (lf 10994736873683535806474) (lf 9150539910550412492830) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100949364644900102929465358) (lf 882793497290637324) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773485263) (lf 107764756545596) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 42333143932939) (lf 1144024269602144328) (lf 42333143932939) (lf 42333143932939)) (node (lf 3422855189) (lf 954876382914707534) (lf 3422855189) (lf 3422855189)) (node (lf 134705007206549) (lf 1071944682177413140) (lf 134705007206549) (lf 134705007206549)) (lf 136905775554793)) (node (node (lf 14026940557) (lf 1144014370574942224) (lf 14026940557) (lf 14026940557)) (node (lf 499757) (lf 14161084424) (lf 499757) (lf 499757)) (node (lf 15101305045) (lf 936846589766008882) (lf 15101305045) (lf 15101305045)) (lf 3211529)) (node (node (lf 87421577519247) (lf 1008916274136809500) (lf 87421577519247) (lf 87421577519247)) (node (lf 57729796874249) (lf 14966816828) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 129753378816036) (lf 16577798375) (lf 16577798375)) (lf 3424597))) (node (node (node (lf 1006706695) (lf 123156241842204) (lf 1006706695) (lf 1006706695)) (node (lf 11611234469) (lf 9297933724652820332584) (lf 11611234469) (lf 11611234469)) (node (lf 1712209) (lf 8707628891700623392780) (lf 1712209) (lf 1712209)) (node (lf 202317388120144) (lf 9002947964452679057476) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 112711552868493) (lf 1135023662652096547) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802102669491) (lf 8265060189303468556360) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023635) (lf 6789203541226405904404) (lf 2023635) (lf 2023635)) (lf 16980599027)) (node (node (lf 116558232961156) (lf 9371900831738748370960) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819292319) (lf 1071979316391034894) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 12751994942) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440925)) (node (node (lf 1368227) (lf 1117009263874179100) (lf 1368227) (lf 1368227)) (node (lf 128107132035209) (lf 16376291444) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751456828358694338600) (lf 134151559610406) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309929))) (node (node (node (lf 9740205152082650513412) (lf 954870333990141982) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130304812884109) (lf 900819992575541292) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436448785) (lf 129751768203276) (lf 5436448785) (lf 5436448785)) (node (lf 139104664576213) (lf 134156391448686) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 87420906365067) (lf 1144050657881211000) (lf 87420906365067) (lf 87420906365067)) (node (lf 466985) (lf 8265096220299510841420) (lf 466985) (lf 466985)) (node (lf 1007709) (lf 9002947938064399990804) (lf 1007709) (lf 1007709)) (lf 139105067245805)) (node (node (lf 12416458903) (lf 1134993975837704220) (lf 12416458903) (lf 12416458903)) (node (lf 1613893) (lf 116011631378500) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 6789167521225479897124) (lf 1990887) (lf 1990887)) (lf 3391789)) (node (node (lf 127005875298439) (lf 9371702681051725103134) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928820162629) (lf 1098966279136378888) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 130853293113386) (lf 15906726091) (lf 15906726091)) (lf 3539321)))) (node (node (node (node (lf 1597575) (lf 100066498052112) (lf 1597575) (lf 1597575)) (node (lf 15637749927) (lf 9298059819944828796958) (lf 15637749927) (lf 15637749927)) (node (lf 130305886822541) (lf 127552476479496) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413930598604) (lf 104465953177656) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9597722763) (lf 123157516910627) (lf 9597722763) (lf 9597722763)) (node (lf 1376400) (lf 9298276000423524368428) (lf 1376400) (lf 1376400)) (node (lf 696403) (lf 8781587005880947834894) (lf 696403) (lf 696403)) (lf 17114783975)) (node (node (lf 1225023080250851336) (lf 9297870661063897497616) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16845889715) (lf 9371954912317672259668) (lf 16845889715) (lf 16845889715)) (node (lf 9224371956932425629850) (lf 1044926383753330726) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 140204310388927)) (node (node (lf 33537050976269) (lf 1144008871808172060) (lf 33537050976269) (lf 33537050976269)) (node (lf 5302198343) (lf 950373882933149752) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 8707709969688055742500) (lf 15638241445) (lf 15638241445)) (lf 3490121))) (node (node (node (lf 9463472261) (lf 12215148572) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 9298167906335885885470) (lf 1417261) (lf 1417261)) (node (lf 131405666967751) (lf 6272631652368769122316) (lf 131405666967751) (lf 131405666967751)) (node (lf 131407344877774) (lf 127555966140476) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 42334217707533) (lf 1117004870861127756) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094107669) (lf 1144027567264612430) (lf 4094107669) (lf 4094107669)) (node (lf 1098999269653364884) (lf 6567779561946705330196) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 136905708437736)) (node (node (lf 7674566190327676371080) (lf 9150485859658302554128) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8389107757) (lf 950350790235832332) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 846777895753318456) (lf 16980353237) (lf 16980353237)) (lf 3178765)) (node (node (lf 8191210140627843104910) (lf 927853678659469340) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527523827993837576) (lf 1062965523690389572) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040911047) (lf 93469628776486) (lf 16040911047) (lf 16040911047)) (lf 3424599))) (node (node (node (lf 11208302727) (lf 136352529055772) (lf 11208302727) (lf 11208302727)) (node (lf 103915460059301) (lf 1144014372185554984) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535523155985) (lf 97865930522636) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846315699) (lf 130855037943876) (lf 16846315699) (lf 16846315699))) (node (node (lf 918828891648401546) (lf 1144030866671910996) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 105015642841255) (lf 9371873840927309676616) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826967) (lf 9002812830075578630164) (lf 1826967) (lf 1826967)) (lf 17114816747)) (node (node (lf 1237139) (lf 9298275985030361579536) (lf 1237139) (lf 1237139)) (node (lf 139650796011678) (lf 122606285127700) (lf 139650796011678) (lf 139650796011678)) (node (lf 123709890896033) (lf 13959954512) (lf 123709890896033) (lf 123709890896033)) (lf 3359007)) (node (node (lf 3020234789) (lf 1135030259721961500) (lf 3020234789) (lf 3020234789)) (node (lf 1044949476249747592) (lf 720654014831771656) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835899593) (lf 8707691958588081111082) (lf 136904835899593) (lf 136904835899593)) (lf 3441009))) (node (node (node (lf 92918464454791) (lf 1134996726899245086) (lf 92918464454791) (lf 92918464454791)) (node (lf 7449436199) (lf 1116992774689718316) (lf 7449436199) (lf 7449436199)) (node (lf 6510223377) (lf 747685508603494414) (lf 6510223377) (lf 6510223377)) (lf 139104664461525)) (node (node (lf 113810124972175) (lf 774698303697944592) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639145) (lf 9150593979034708475980) (lf 12416639145) (lf 12416639145)) (node (lf 614427) (lf 130851816718356) (lf 614427) (lf 614427)) (lf 139104664395965)) (node (node (lf 12416360585) (lf 900812289282998300) (lf 12416360585) (lf 12416360585)) (node (lf 97926681115943859833552900) (lf 1728672) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 8781415881189735350308) (lf 1925315) (lf 1925315)) (lf 3350935)) (node (node (lf 8486322021408760414342) (lf 9150359766565317345310) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939109294114947140) (lf 8781397851398063046664) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 8707691962986127622194) (lf 16040943787) (lf 16040943787)) (lf 3391869))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 90117) (lf 90117)) (node (lf 57727112241189) (lf 927841589400289310) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323595) (lf 7231970428395444469768) (lf 130306155323595) (lf 130306155323595)) (node (lf 8389501005) (lf 9002857882564526833714) (lf 8389501005) (lf 8389501005))) (node (node (lf 11342520453) (lf 878296496611885096) (lf 11342520453) (lf 11342520453)) (node (lf 7449600039) (lf 9371846803936382615596) (lf 7449600039) (lf 7449600039)) (node (lf 114912858284177) (lf 6936723447322287325198) (lf 114912858284177) (lf 114912858284177)) (lf 1135041812513980628)) (node (node (lf 927820697673220230) (lf 954842291477118992) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12819341491) (lf 9372081008709192351820) (lf 12819341491) (lf 12819341491)) (node (lf 2056413) (lf 828752502127525924) (lf 2056413) (lf 2056413)) (lf 1139548160517701820)) (node (node (lf 101165808402568) (lf 1116985074618007580) (lf 101165808402568) (lf 101165808402568)) (node (lf 117111478853765) (lf 1044957720103157796) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 8707664933691781955620) (lf 1876069) (lf 1876069)) (lf 3506497))) (node (node (node (lf 1597587) (lf 1116999919636250640) (lf 1597587) (lf 1597587)) (node (lf 101716168319113) (lf 9298077834343338311710) (lf 101716168319113) (lf 101716168319113)) (node (lf 8707854109071898132620) (lf 6051198665889813790732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413527748780) (lf 114361557975096) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 11476787339) (lf 138550680248444) (lf 11476787339) (lf 11476787339)) (node (lf 4094107699) (lf 1135017069474971720) (lf 4094107699) (lf 4094107699)) (node (lf 1744981) (lf 134149948997646) (lf 1744981) (lf 1744981)) (lf 66528306077785)) (node (node (lf 9731956873) (lf 900819990696493072) (lf 9731956873) (lf 9731956873)) (node (lf 855787295240175770) (lf 9372081019704308629600) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510321693) (lf 828755800662409258) (lf 6510321693) (lf 6510321693)) (lf 9408965512754617893054)) (node (node (lf 1302559) (lf 123157516910620) (lf 1302559) (lf 1302559)) (node (lf 13893165191) (lf 14966784056) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 7674728330355460833316) (lf 16443547813) (lf 16443547813)) (lf 3359055))) (node (node (node (lf 11074117765) (lf 112163272884252) (lf 11074117765) (lf 11074117765)) (node (lf 59927477723179) (lf 819749701456068648) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405532717199) (lf 8707601870102859120652) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449976913) (lf 8560172060188781084734) (lf 7449976913) (lf 7449976913))) (node (node (lf 81000834017453136398098442) (lf 1117005970372755534) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4093943829) (lf 1117015865104990304) (lf 4093943829) (lf 4093943829)) (node (lf 729111) (lf 8707601874500905631764) (lf 729111) (lf 729111)) (lf 2056315)) (node (node (lf 1220629) (lf 9150503874056812068880) (lf 1220629) (lf 1220629)) (node (lf 16980091053) (lf 950373879980359692) (lf 16980091053) (lf 16980091053)) (node (lf 778271) (lf 12349341752) (lf 778271) (lf 778271)) (lf 3162383)) (node (node (lf 123705863954577) (lf 1144026463994478620) (lf 123705863954577) (lf 123705863954577)) (node (lf 110514274869385) (lf 15570985064) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 107763280150566) (lf 1908841) (lf 1908841)) (lf 3473761))) (node (node (node (lf 11208417415) (lf 878294296917508126) (lf 11208417415) (lf 11208417415)) (node (lf 11611185293) (lf 9371864816135868874792) (lf 11611185293) (lf 11611185293)) (node (lf 53331750412305) (lf 107761535320076) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867093) (lf 130855843250256) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 43432789811215) (lf 1135030264486920288) (lf 43432789811215) (lf 43432789811215)) (node (lf 7010591510958326464662) (lf 9371954905720602493000) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288981) (lf 9002839851673342902292) (lf 6510288981) (lf 6510288981)) (lf 68727329366077)) (node (node (lf 12282159251) (lf 100066161573916) (lf 12282159251) (lf 12282159251)) (node (lf 21475344444) (lf 14161182740) (lf 21475344444) (lf 21475344444)) (node (lf 106994141370981130044981282) (lf 15839002732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178789)) (node (node (lf 8412490009117514285188) (lf 6346436652957855711262) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15772262603) (lf 765699906710355976) (lf 15772262603) (lf 15772262603)) (node (lf 1049465172316979368) (lf 7674728333653995716650) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 31338833158153) (lf 1135007172259708958) (lf 31338833158153) (lf 31338833158153)) (node (lf 121510062301381) (lf 7231979435594699227144) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127639757) (lf 129754318340146) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 110512261177481) (lf 1144021519279570988) (lf 110512261177481) (lf 110512261177481)) (node (lf 1360147564766511118) (lf 9298086849239174463532) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 123709085556881) (lf 101164599672846) (lf 123709085556881) (lf 123709085556881)) (lf 8121147495)) (node (node (lf 1187857) (lf 1143993478645252112) (lf 1187857) (lf 1187857)) (node (lf 12685041835) (lf 9298167932724164952142) (lf 12685041835) (lf 12685041835)) (node (lf 1826971) (lf 1044925284241702948) (lf 1826971) (lf 1826971)) (lf 14093884496544902529118)) (node (node (lf 2080595987) (lf 900814488306286620) (lf 2080595987) (lf 2080595987)) (node (lf 125908377182341) (lf 14161362986) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047258149) (lf 6936804524210208047140) (lf 7047258149) (lf 7047258149)) (lf 3195205))) (node (node (node (lf 2483101701) (lf 89620801110044) (lf 2483101701) (lf 2483101701)) (node (lf 15637749897) (lf 9150512888952648220702) (lf 15637749897) (lf 15637749897)) (node (lf 61028331806735) (lf 765699906978791436) (lf 61028331806735) (lf 61028331806735)) (node (lf 909391) (lf 104466221613116) (lf 909391) (lf 909391))) (node (node (lf 7453250302387237781643) (lf 918844288233209928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4094058533) (lf 1117004869988712524) (lf 4094058533) (lf 4094058533)) (node (lf 102762974726248130400632852) (lf 801728704534691860) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13872496543863466033208)) (node (node (lf 14026940559) (lf 1008906381753581584) (lf 14026940559) (lf 14026940559)) (node (lf 1126003272882405530) (lf 1004403881100640264) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 8389369933) (lf 1098971778305130538) (lf 8389369933) (lf 8389369933)) (lf 3293443)) (node (node (lf 10551960982613777367054) (lf 918844280247222300) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729796874309) (lf 1071972722408276028) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 8781695104366632828964) (lf 7047274535) (lf 7047274535)) (lf 3539279))) (node (node (node (lf 13221798021) (lf 116553870237724) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 7822194198753371848744) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125297806) (lf 6789167508031340363788) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 202317522370664) (lf 130854635290686) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 112709673787531) (lf 1008922871206674499) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015777091763) (lf 1144050657008795768) (lf 105015777091763) (lf 105015777091763)) (node (lf 974871) (lf 6567806583544469602324) (lf 974871) (lf 974871)) (lf 8523833459)) (node (node (lf 5704491029) (lf 9371873810140984098832) (lf 5704491029) (lf 5704491029)) (node (lf 1040447) (lf 14966423564) (lf 1040447) (lf 1040447)) (node (lf 1826975) (lf 936853186835775550) (lf 1826975) (lf 1826975)) (lf 3522833)) (node (node (lf 319523) (lf 1135020364117164060) (lf 319523) (lf 319523)) (node (lf 128107132035269) (lf 15839518828) (lf 128107132035269) (lf 128107132035269)) (node (lf 8121032745) (lf 127554489745446) (lf 8121032745) (lf 8121032745)) (lf 3228003))) (node (node (node (lf 40134926016521) (lf 900827138461597726) (lf 40134926016521) (lf 40134926016521)) (node (lf 15906218125) (lf 9371954888128416448552) (lf 15906218125) (lf 15906218125)) (node (lf 44535388905489) (lf 114358605185036) (lf 44535388905489) (lf 44535388905489)) (node (lf 8389566549) (lf 134155988795496) (lf 8389566549) (lf 8389566549))) (node (node (lf 2080497671) (lf 1144037463741677664) (lf 2080497671) (lf 2080497671)) (node (lf 9076653869361651826838) (lf 8265069198701746569292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967257) (lf 103364025614356) (lf 8120967257) (lf 8120967257)) (lf 14020088513050675216444)) (node (node (lf 10805764245) (lf 954849988058529820) (lf 10805764245) (lf 10805764245)) (node (lf 1614019) (lf 122607895838776) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 8781397866791225835556) (lf 1876163) (lf 1876163)) (lf 3162407)) (node (node (lf 10847144904496058220550) (lf 8264898036627138740254) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15772246155) (lf 936836692550746120) (lf 15772246155) (lf 15772246155)) (node (lf 7449960491) (lf 127554758180906) (lf 7449960491) (lf 7449960491)) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 89619861569552) (lf 1138823) (lf 1138823)) (node (lf 11342766245) (lf 7822320294045380313118) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301325) (lf 8560226073697495678984) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127590573) (lf 9002857885863061717048) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1006739467) (lf 112163273752652) (lf 1006739467) (lf 1006739467)) (node (lf 1409192) (lf 9150593961442522431532) (lf 1409192) (lf 1409192)) (node (lf 1008921229322190992) (lf 104463134605326) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16712130743)) (node (node (lf 44531361882121) (lf 7600770206279531741200) (lf 44531361882121) (lf 44531361882121)) (node (lf 16845873323) (lf 9372081009808703979598) (lf 16845873323) (lf 16845873323)) (node (lf 2056395) (lf 801732003874881574) (lf 2056395) (lf 2056395)) (lf 115457101795695841518534718)) (node (node (lf 1302683) (lf 1008900880973791260) (lf 1302683) (lf 1302683)) (node (lf 8412670170696942895236) (lf 14161428530) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 9002839860469435924516) (lf 15906709733) (lf 15906709733)) (lf 3408201))) (node (node (node (lf 4630618117) (lf 94568939094044) (lf 4630618117) (lf 4630618117)) (node (lf 11611234443) (lf 9298113863140357341214) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929432590) (lf 1044923083876270092) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773452495) (lf 8560226102284798001212) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 42332338626565) (lf 927853686511222860) (lf 42332338626565) (lf 42332338626565)) (node (lf 7852154917) (lf 1008919578443251790) (lf 7852154917) (lf 7852154917)) (node (lf 134704470204565) (lf 1098966279941685268) (lf 134704470204565) (lf 134704470204565)) (lf 136905775554745)) (node (node (lf 10805715081) (lf 7527172381168909221904) (lf 10805715081) (lf 10805715081)) (node (lf 499741) (lf 14966390792) (lf 499741) (lf 499741)) (node (lf 15101305037) (lf 1044932980823097394) (lf 15101305037) (lf 15101305037)) (lf 3227913)) (node (node (lf 105014032031887) (lf 1117002666804314140) (lf 105014032031887) (lf 105014032031887)) (node (lf 99135754527527676485877828) (lf 950373883335802942) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 130852890460196) (lf 15638257863) (lf 15638257863)) (lf 3473749))) (node (node (node (lf 2617319431) (lf 123151745310748) (lf 2617319431) (lf 2617319431)) (node (lf 12684992683) (lf 9371720700947792756776) (lf 12684992683) (lf 12684992683)) (node (lf 44535523156041) (lf 8781415867995595816972) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577896691) (lf 114362363281476) (lf 16577896691) (lf 16577896691))) (node (node (lf 774698310208405636) (lf 1135023662652096579) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015777091751) (lf 9298077857433082495048) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728663) (lf 6936777493816350752788) (lf 1728663) (lf 1728663)) (lf 16980599019)) (node (node (lf 1237015) (lf 9150593946049359642640) (lf 1237015) (lf 1237015)) (node (lf 17114325175) (lf 14161133582) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348696) (lf 1062957274937262148) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473693)) (node (node (lf 1400995) (lf 1135023662652096540) (lf 1400995) (lf 1400995)) (node (lf 1044949476249747652) (lf 16376389748) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835915977) (lf 6789203553321033809962) (lf 136904835915977) (lf 136904835915977)) (lf 3342697))) (node (node (node (lf 9740205152083120300038) (lf 1008913529518686238) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8707709974640019669132) (lf 927841590339813420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223433) (lf 130851279847436) (lf 6510223433) (lf 6510223433)) (lf 139104933028069)) (node (node (lf 113809185431691) (lf 1144052856904466556) (lf 113809185431691) (lf 113809185431691)) (node (lf 991289) (lf 9150539935839179931724) (lf 991289) (lf 991289)) (node (lf 761883) (lf 114359142055956) (lf 761883) (lf 761883)) (lf 139105067245757)) (node (node (lf 12416376969) (lf 1144001175226662940) (lf 12416376969) (lf 12416376969)) (node (lf 46734412161093) (lf 116012436684880) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 6936741473815424745508) (lf 1892547) (lf 1892547)) (lf 3359023)) (node (node (lf 819747502366670982) (lf 819749700784979998) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535388872717) (lf 10738532360) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 134151828045866) (lf 15906726059) (lf 15906726059)) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 107214598701072) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 9371846796239801221150) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306960629901) (lf 129751499767816) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135037413930598572) (lf 7674728341350577111096) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10403029131) (lf 123157517459552) (lf 10403029131) (lf 10403029131)) (node (lf 11544101008) (lf 9372062976718496792620) (lf 11544101008) (lf 11544101008)) (node (lf 1745107) (lf 114358739402766) (lf 1745107) (lf 1745107)) (lf 17114783927)) (node (node (lf 1225023080250834952) (lf 9371657637358869921808) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12819194011) (lf 9298276022413756923988) (lf 12819194011) (lf 12819194011)) (node (lf 1810525) (lf 1062940782262845478) (lf 1810525) (lf 1810525)) (lf 1148555360443678942)) (node (node (lf 10478020865789331144716) (lf 109963377180700) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13893181639) (lf 1004417078461595704) (lf 13893181639) (lf 13893181639)) (node (lf 16443613413) (lf 8781496945983028166692) (lf 16443613413) (lf 16443613413)) (lf 3391821))) (node (node (node (lf 10000343173) (lf 13087719452) (lf 10000343173) (lf 10000343173)) (node (lf 33538124898341) (lf 9371954882630858309662) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912858267791) (lf 6567779557548658819084) (lf 114912858267791) (lf 114912858267791)) (node (lf 139654017663182) (lf 129754989428796) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 42334217805837) (lf 1135019269370642508) (lf 42334217805837) (lf 42334217805837)) (node (lf 7852236857) (lf 1008922876978135124) (lf 7852236857) (lf 7852236857)) (node (lf 1098995421161226388) (lf 6789140490831622602772) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 136905708437688)) (node (node (lf 10403094675) (lf 9298059812248247402512) (lf 10403094675) (lf 10403094675)) (node (lf 8389107741) (lf 950357387305697292) (lf 8389107741) (lf 8389107741)) (node (lf 16980353229) (lf 936849888300892216) (lf 16980353229) (lf 16980353229)) (lf 3195149)) (node (node (lf 8191210140627843072142) (lf 954875276826345500) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485877768) (lf 14161576004) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911015) (lf 101166210285606) (lf 16040911015) (lf 16040911015)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 138549404860444) (lf 13355786375) (lf 13355786375)) (node (lf 95119232770189) (lf 7527172394363048755240) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412361) (lf 8707691942095406694412) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224480056519836713138) (lf 134153572876356) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 918828891447050372) (lf 1117015863829921888) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015642841239) (lf 8265096218100487585864) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023623) (lf 97866467393556) (lf 2023623) (lf 2023623)) (lf 2089211)) (node (node (lf 1302679) (lf 9372062961325334003728) (lf 1302679) (lf 1302679)) (node (lf 4228358201) (lf 950360686377500692) (lf 4228358201) (lf 4228358201)) (node (lf 123709958095056) (lf 1062977066146562152) (lf 123709958095056) (lf 123709958095056)) (lf 3408159)) (node (node (lf 88255274378863047984037892) (lf 1144037459110920220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1044949476249731208) (lf 720657313366704136) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136904835899561) (lf 101166478721066) (lf 136904835899561) (lf 136904835899561)) (lf 3457393))) (node (node (node (lf 11342520455) (lf 1135014319085289502) (lf 11342520455) (lf 11342520455)) (node (lf 4228210703) (lf 1135007173199233068) (lf 4228210703) (lf 4228210703)) (node (lf 114912858317001) (lf 846764700405825550) (lf 114912858317001) (lf 114912858317001)) (lf 9298276040563618513108)) (node (node (lf 113810124955787) (lf 100065222033424) (lf 113810124955787) (lf 113810124955787)) (node (lf 136901614297257) (lf 9298167931624653324364) (lf 136901614297257) (lf 136901614297257)) (node (lf 1007643) (lf 134150351650836) (lf 1007643) (lf 1007643)) (lf 139104127525053)) (node (node (lf 12416458889) (lf 918826688060915740) (lf 12416458889) (lf 12416458889)) (node (lf 117111747322053) (lf 1826976) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 93469494558756) (lf 1925283) (lf 1925283)) (lf 3375425)) (node (node (lf 1035927981061849222) (lf 9297933719155262193694) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344237589254090412032012) (lf 91268592222216) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15772246187) (lf 8781478939281100046386) (lf 15772246187) (lf 15772246187)) (lf 3416479))))) (node (node (node (node (node (lf 90119) (lf 3359103) (lf 90119) (lf 90119)) (node (lf 31338833174537) (lf 954863187164561438) (lf 31338833174537) (lf 31338833174537)) (node (lf 130305886871749) (lf 7674692286165279014920) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389500973) (lf 103366038880306) (lf 8389500973) (lf 8389500973))) (node (node (lf 13490004101) (lf 100066833752104) (lf 13490004101) (lf 13490004101)) (node (lf 7449403407) (lf 8265060173910305767468) (lf 7449403407) (lf 7449403407)) (node (lf 123709085573265) (lf 6936741461720796839950) (lf 123709085573265) (lf 123709085573265)) (lf 1135043461982748884)) (node (node (lf 927828394321764490) (lf 1008885487810871312) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12819341483) (lf 8265096221399022469198) (lf 12819341483) (lf 12819341483)) (node (lf 1810587) (lf 846766900637040676) (lf 1810587) (lf 1810587)) (lf 9335178535360133824700)) (node (node (lf 101165808386184) (lf 1134999473395925020) (lf 101165808386184) (lf 101165808386184)) (node (lf 125908377247941) (lf 14161313828) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 8781451909986754379812) (lf 7315726437) (lf 7315726437)) (lf 3522881))) (node (node (node (lf 7158066364012550996100) (lf 1135014318145765392) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447385737) (lf 9371864810638310735902) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854107422429315212) (lf 81373255860236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 127555697705016) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 138551552819324) (lf 13624270987) (lf 13624270987)) (node (lf 3825623077) (lf 1144024268729729096) (lf 3825623077) (lf 3825623077)) (node (lf 64327135043605) (lf 738678309751390228) (lf 64327135043605) (lf 64327135043605)) (lf 66528306077753)) (node (node (lf 114908697059465) (lf 918834389206007824) (lf 114908697059465) (lf 114908697059465)) (node (lf 1126004373065187498) (lf 9372081032898448162936) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6241820749) (lf 882798996190953514) (lf 6241820749) (lf 6241820749)) (lf 3162371)) (node (node (lf 10551960965571011592206) (lf 136351656640540) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503777927) (lf 950363987596787772) (lf 15503777927) (lf 15503777927)) (node (lf 15369543845) (lf 8560226089090658467876) (lf 15369543845) (lf 15369543845)) (lf 3440975))) (node (node (node (lf 13221601413) (lf 113262784528412) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964941) (lf 7379472340983537303592) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405532684431) (lf 8781388846397831544844) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449944145) (lf 8560226103384309628990) (lf 7449944145) (lf 7449944145))) (node (node (lf 81000834017453136196747268) (lf 1135020368882270286) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7852236837) (lf 1135030263614505056) (lf 7852236837) (lf 7852236837)) (node (lf 778263) (lf 9002749779680795328532) (lf 778263) (lf 778263)) (lf 8523849851)) (node (node (lf 5704425491) (lf 9371864802941729341456) (lf 5704425491) (lf 5704425491)) (node (lf 16912982188) (lf 1062965519932293132) (lf 16912982188) (lf 16912982188)) (node (lf 1843423) (lf 1044938478381236284) (lf 1843423) (lf 1843423)) (lf 3375377)) (node (node (lf 15100813457) (lf 954876376337989660) (lf 15100813457) (lf 15100813457)) (node (lf 128107132035271) (lf 15571083368) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274537) (lf 8560226090190170095654) (lf 7047274537) (lf 7047274537)) (lf 3490145))) (node (node (node (lf 13356032135) (lf 100066498166814) (lf 13356032135) (lf 13356032135)) (node (lf 15906218149) (lf 9371873823335123632168) (lf 15906218149) (lf 15906218149)) (node (lf 5436465169) (lf 8560226075896518934540) (lf 5436465169) (lf 5436465169)) (node (lf 8389599349) (lf 134154378182736) (lf 8389599349) (lf 8389599349))) (node (node (lf 5301739535) (lf 1144037459110920227) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925158) (lf 9298276015816687157320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385289) (lf 101165002326036) (lf 5973385289) (lf 5973385289)) (lf 68726792364093)) (node (node (lf 10671546503) (lf 900806791724777500) (lf 10671546503) (lf 10671546503)) (node (lf 21475344440) (lf 14966489108) (lf 21475344440) (lf 21475344440)) (node (lf 1892581) (lf 15973220462) (lf 1892581) (lf 1892581)) (lf 3227941)) (node (node (lf 1026913085091496068) (lf 819747501761691678) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13758980235) (lf 828750301493657608) (lf 13758980235) (lf 13758980235)) (node (lf 1117020816129196200) (lf 107763548586026) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 57728185999397) (lf 1144014371514466334) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306155323589) (lf 8560145008904202862600) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639725) (lf 130853829984306) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13490266249) (lf 109963377180707) (lf 13490266249) (lf 13490266249)) (node (lf 1360147564766478350) (lf 8265096202707324796972) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 123709085524113) (lf 7010609502809062080526) (lf 123709085524113) (lf 123709085524113)) (lf 16712130803)) (node (node (lf 9346855575561) (lf 819742003263946768) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685041819) (lf 9371954909019137376334) (lf 12685041819) (lf 12685041819)) (node (lf 1728715) (lf 1098968479770247204) (lf 1728715) (lf 1728715)) (lf 14093884496544902398014)) (node (node (lf 2080595979) (lf 918828887084204060) (lf 2080595979) (lf 2080595979)) (node (lf 8412670172896167502018) (lf 14966669354) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 7674674287159932289060) (lf 7315693637) (lf 7315693637)) (lf 3227973))) (node (node (node (lf 4630585349) (lf 107212987154460) (lf 4630585349) (lf 4630585349)) (node (lf 8560118005452542083208) (lf 9371873817837565493278) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100949364644900102929465414) (lf 846764700271607820) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438291535) (lf 7674728343549600366652) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1155085) (lf 927851487487967304) (lf 1155085) (lf 1155085)) (node (lf 4094058517) (lf 1135019268498227276) (lf 4094058517) (lf 4094058517)) (node (lf 134705007206597) (lf 828750302298963988) (lf 134705007206597) (lf 134705007206597)) (lf 13872496543862660726840)) (node (node (lf 9731940489) (lf 1116992772810670096) (lf 9731940489) (lf 9731940489)) (node (lf 1126004372394033306) (lf 1044957718224109576) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 6241755165) (lf 11409817642) (lf 6241755165) (lf 6241755165)) (lf 3514795)) (node (node (lf 88521357615247) (lf 927851479636181020) (lf 88521357615247) (lf 88521357615247)) (node (lf 44535120437257) (lf 1098994320172548156) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 127554355527716) (lf 7449927719) (lf 7449927719)) (lf 3375445))) (node (node (node (lf 7231862348606289805445) (lf 116561319460892) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59927477723149) (lf 8264916056523206393896) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092566125265038) (lf 6936741460621285212172) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 202317522370640) (lf 134153170223166) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 95117487743109) (lf 1008922877850550356) (lf 95117487743109) (lf 95117487743109)) (node (lf 101717107957927) (lf 1144052856032051324) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038938879508502) (lf 6789167512429386874900) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8523833451)) (node (node (lf 14295408787) (lf 8265096187314162008080) (lf 14295408787) (lf 14295408787)) (node (lf 8523341855) (lf 122606285078542) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 1062953976402378814) (lf 1843297) (lf 1843297)) (lf 3375389)) (node (node (lf 352291) (lf 1144027563506122780) (lf 352291) (lf 352291)) (node (lf 114912455598217) (lf 15973638254) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047028777) (lf 129753513033766) (lf 7047028777) (lf 7047028777)) (lf 3309923))) (node (node (node (lf 9740061023700435124228) (lf 918841536971112478) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 103915460010125) (lf 9372062974519473537064) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223437) (lf 127552744914956) (lf 6510223437) (lf 6510223437)) (node (lf 139104933028083) (lf 130857722298476) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301854223) (lf 1135043458626453624) (lf 5301854223) (lf 5301854223)) (node (lf 9076653868811560468630) (lf 9150512914241415659596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901705) (lf 104463537258516) (lf 8120901705) (lf 8120901705)) (lf 14020088513050138345532)) (node (node (lf 12416376981) (lf 1008893184392282140) (lf 12416376981) (lf 12416376981)) (node (lf 1630403) (lf 116011094507580) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 91270471270436) (lf 1876131) (lf 1876131)) (lf 3162411)) (node (node (lf 100616656707719) (lf 9150341752166807830558) (lf 100616656707719) (lf 100616656707719)) (node (lf 8634004080183119200394) (lf 1044923083607834632) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960235) (lf 8781713122063677227050) (lf 16040960235) (lf 16040960235)) (lf 3473785)))) (node (node (node (node (lf 1204359) (lf 107212047613968) (lf 1204359) (lf 1204359)) (node (lf 12416524455) (lf 8265042151815214858270) (lf 12416524455) (lf 12416524455)) (node (lf 130306155323533) (lf 114358336749576) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307497500845) (lf 103366441533496) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2885787659) (lf 113262785380430) (lf 2885787659) (lf 2885787659)) (node (lf 11544101008) (lf 9298167914032467279916) (lf 11544101008) (lf 11544101008)) (node (lf 1008921229322158224) (lf 107761669537806) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17114783987)) (node (node (lf 10035389073414974177288) (lf 7822131135164449013776) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12819259563) (lf 9150593983432754987092) (lf 12819259563) (lf 12819259563)) (node (lf 1663131) (lf 828753601639153702) (lf 1663131) (lf 1663131)) (lf 140204578889919)) (node (node (lf 1269907) (lf 1116987273641295900) (lf 1269907) (lf 1269907)) (node (lf 8412670172895966150788) (lf 14966734898) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 101166076067876) (lf 16443580645) (lf 16443580645)) (lf 3424585))) (node (node (node (lf 4630683653) (lf 107213926793244) (lf 4630683653) (lf 4630683653)) (node (lf 15772000427) (lf 9371900839435329765406) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644899552838074382) (lf 1062937482385784844) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1144045712696983758) (lf 114361826410556) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 24740957921293) (lf 954875282128011340) (lf 24740957921293) (lf 24740957921293)) (node (lf 7852154901) (lf 1117005969500340302) (lf 7852154901) (lf 7852154901)) (node (lf 1098999269653364932) (lf 10738630676) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 136905775456441)) (node (node (lf 14026940553) (lf 7600959357463881646096) (lf 14026940553) (lf 14026940553)) (node (lf 1024061) (lf 950340894631034892) (lf 1024061) (lf 1024061)) (node (lf 16980386013) (lf 1098976176351641650) (lf 16980386013) (lf 16980386013)) (lf 3293449)) (node (node (lf 8191075032088930599054) (lf 1135017065582231580) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135164195684672269221896) (lf 1071979319612260414) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257831) (lf 134151425392676) (lf 15638257831) (lf 15638257831)) (lf 3490133))) (node (node (node (lf 2617368583) (lf 123158389325852) (lf 2617368583) (lf 2617368583)) (node (lf 11611234445) (lf 1008906383364194344) (lf 11611234445) (lf 11611234445)) (node (lf 53331750412365) (lf 93467883945996) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662515) (lf 127556503011396) (lf 16443662515) (lf 16443662515))) (node (node (lf 918813498284261508) (lf 1135023667417153620) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101717107859607) (lf 9371864833728054919240) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827015) (lf 7674647256766074994708) (lf 1827015) (lf 1827015)) (lf 2072827)) (node (node (lf 2080563219) (lf 9298167898639304491024) (lf 2080563219) (lf 2080563219)) (node (lf 17114325151) (lf 14966439950) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348688) (lf 13154648132) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490077)) (node (node (lf 1466531) (lf 1144030862041055260) (lf 1466531) (lf 1466531)) (node (lf 936859236700815496) (lf 720652915320127496) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136904835915945) (lf 8707664936990316838954) (lf 136904835915945) (lf 136904835915945)) (lf 3375473))) (node (node (node (lf 9740205152083120300036) (lf 1116982328389730334) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 4228210727) (lf 954863188104085548) (lf 4228210727) (lf 4228210727)) (node (lf 53331750363153) (lf 134149814779916) (lf 53331750363153) (lf 53331750363153)) (lf 139104933028053)) (node (node (lf 87420906365063) (lf 711647907975233552) (lf 87420906365063) (lf 87420906365063)) (node (lf 8120639529) (lf 9298113888429124780108) (lf 8120639529) (lf 8120639529)) (node (lf 1007699) (lf 127553281785876) (lf 1007699) (lf 1007699)) (lf 139105067180221)) (node (node (lf 10805747849) (lf 774711497837576220) (lf 10805747849) (lf 10805747849)) (node (lf 97926681079912863791333380) (lf 129756533358700) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 7674611236765148987428) (lf 1892515) (lf 1892515)) (lf 3457327)) (node (node (lf 1035927981128999074) (lf 7822194193255813709854) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 59928820162573) (lf 8781388844198808289288) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846282987) (lf 6936804531906789441586) (lf 16846282987) (lf 16846282987)) (lf 3219847)))) (node (node (node (node (lf 1335435) (lf 1008895936393117712) (lf 1335435) (lf 1335435)) (node (lf 12416524453) (lf 7600977379558972555294) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898132676) (lf 130851011411976) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1067481769849749676) (lf 107764488110136) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11476770955) (lf 123157516910659) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 9372080991117006307372) (lf 12282388627) (lf 12282388627)) (node (lf 1728707) (lf 127552879132686) (lf 1728707) (lf 1728707)) (lf 16577781943)) (node (node (lf 79724190736521) (lf 6346436645261274316816) (lf 79724190736521) (lf 79724190736521)) (node (lf 16845889707) (lf 9372062998708729348180) (lf 16845889707) (lf 16845889707)) (node (lf 6510321749) (lf 1098969579281874982) (lf 6510321749) (lf 6510321749)) (lf 1148555360443547838)) (node (node (lf 10478164998020038606868) (lf 112162400469020) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 15503794375) (lf 1044957721445335096) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 9002857874867945439268) (lf 15906676933) (lf 15906676933)) (lf 3457357))) (node (node (node (lf 11074084997) (lf 109962102112284) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 9298275992726942973982) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405666967695) (lf 6789140486433576091660) (lf 131405666967695) (lf 131405666967695)) (node (lf 139654017630414) (lf 130854501072956) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 80999653353768227677749252) (lf 1144026468625399884) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3825508373) (lf 1117009268035223636) (lf 3825508373) (lf 3825508373)) (node (lf 9003002017000365523092) (lf 6936714443421567451156) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1121531563521933496)) (node (node (lf 12013707411) (lf 9371846788543219826704) (lf 12013707411) (lf 12013707411)) (node (lf 4094009373) (lf 950363984375562252) (lf 4094009373) (lf 4094009373)) (node (lf 794719) (lf 1044936279357980728) (lf 794719) (lf 794719)) (lf 3244301)) (node (node (lf 8191210140077751713934) (lf 1008918473160097820) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135754527527676485861384) (lf 1062965524495695952) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 7010609516003201613862) (lf 16577781927) (lf 16577781927)) (lf 3375457))) (node (node (node (lf 10134610055) (lf 138551552344092) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125925) (lf 7600959370658021179432) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465225) (lf 101164465455116) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 8781695128555888640080) (lf 2007157) (lf 2007157))) (node (node (lf 918828891648401540) (lf 1117015865977405536) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 135802505322675) (lf 9298113886230101524552) (lf 135802505322675) (lf 135802505322675)) (node (lf 1630359) (lf 6936804515414115024916) (lf 1630359) (lf 1630359)) (lf 2056435)) (node (node (lf 1237127) (lf 9372080975723843518480) (lf 1237127) (lf 1237127)) (node (lf 175926021685304) (lf 950362885400789012) (lf 175926021685304) (lf 175926021685304)) (node (lf 1013431976714698912) (lf 1099005863165591656) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3473695)) (node (node (lf 125905692598437) (lf 1135043453861691420) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663051) (lf 81372987424776) (lf 1663051) (lf 1663051)) (node (lf 136904835670185) (lf 7010609518202224869418) (lf 136904835670185) (lf 136904835670185)) (lf 3482023))) (node (node (node (lf 13490004103) (lf 1144003926154002462) (lf 13490004103) (lf 13490004103)) (node (lf 7449600043) (lf 1144014372453990444) (lf 7449600043) (lf 7449600043)) (node (lf 123709085573325) (lf 855771899660582926) (lf 123709085573325) (lf 123709085573325)) (lf 1135043461982863588)) (node (node (lf 113810124955783) (lf 900799095143366672) (lf 113810124955783) (lf 113810124955783)) (node (lf 16711622839) (lf 9371954907919625748556) (lf 16711622839) (lf 16711622839)) (node (lf 1827037) (lf 747687708834709540) (lf 1827037) (lf 1827037)) (lf 1139548161054703836)) (node (node (lf 87970997764232) (lf 927833887449874460) (lf 87970997764232) (lf 87970997764232)) (node (lf 125907840344261) (lf 1004403882979688484) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 6789203550022498926628) (lf 1990851) (lf 1990851)) (lf 3408193)) (node (node (lf 1384489) (lf 9371720695450234617886) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947084) (lf 93467615510536) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 9002839868166017318962) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3441021))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 1008906382693105694) (lf 57728185999399) (lf 57728185999399)) (node (lf 112713566560397) (lf 8560136001704948105224) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 7674728338052042227762) (lf 7315497005) (lf 7315497005))) (node (node (lf 11342585993) (lf 1135001675037114412) (lf 11342585993) (lf 11342585993)) (node (lf 7449600015) (lf 9298077842039919706156) (lf 7449600015) (lf 7449600015)) (node (lf 123709085556937) (lf 93468018163726) (lf 123709085556937) (lf 123709085556937)) (lf 2023543)) (node (node (lf 927828394321764486) (lf 1116971880478375952) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12819341467) (lf 9298113889528636407886) (lf 12819341467) (lf 12819341467)) (node (lf 1827019) (lf 855774099891798052) (lf 1827019) (lf 1827019)) (lf 1139544861982818492)) (node (node (lf 1269787) (lf 1144006672784883740) (lf 1269787) (lf 1269787)) (node (lf 117111747289221) (lf 14966620196) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852597349) (lf 9002812838871671652388) (lf 7852597349) (lf 7852597349)) (lf 3547567))) (node (node (node (lf 1089541) (lf 1144003925214478352) (lf 1089541) (lf 1089541)) (node (lf 12416524425) (lf 7822347315643144585246) (lf 12416524425) (lf 12416524425)) (node (lf 8707854109071898083468) (lf 738678309214519308) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735119) (lf 129754720993336) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476885643) (lf 139650191876222) (lf 11476885643) (lf 11476885643)) (node (lf 3825623061) (lf 954875283403079756) (lf 3825623061) (lf 3825623061)) (node (lf 102762974726248130400632900) (lf 747685509006147604) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 13872496543863466164312)) (node (node (lf 10805715087) (lf 927841588460765200) (lf 10805715087) (lf 10805715087)) (node (lf 1126004373065187482) (lf 1004392885984198664) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 8389369941) (lf 1044928582776586282) (lf 8389369941) (lf 8389369941)) (lf 3227907)) (node (node (lf 10551960982613777399830) (lf 138550679928860) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8486430125394151096454) (lf 950367286131720252) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041038983332) (lf 8707800041680603316260) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457359))) (node (node (node (lf 11074183301) (lf 116553869975580) (lf 11074183301) (lf 11074183301)) (node (lf 33538124849165) (lf 7527046293573482151976) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125297862) (lf 90169349013516) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315726417) (lf 114361960628286) (lf 7315726417) (lf 7315726417))) (node (node (lf 81000834017453136398098436) (lf 1144027568137027662) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7852236821) (lf 1144037462869262432) (lf 7852236821) (lf 7852236821)) (node (lf 974919) (lf 90169885884436) (lf 974919) (lf 974919)) (lf 8389615731)) (node (node (lf 1946329093) (lf 8265069165716397735952) (lf 1946329093) (lf 1946329093)) (node (lf 1564735) (lf 1098994316951322636) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 1098981673909780540) (lf 1827023) (lf 1827023)) (lf 3408145)) (node (node (lf 123156108132496) (lf 1008919572671741980) (lf 123156108132496) (lf 123156108132496)) (node (lf 114912455614601) (lf 1099008065611399276) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121032805) (lf 114360350015526) (lf 8121032805) (lf 8121032805)) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 107214598815774) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12684992653) (lf 8265096200508301541416) (lf 12684992653) (lf 12684992653)) (node (lf 53331750395977) (lf 8707800028486463782924) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121131109) (lf 129757942218856) (lf 8121131109) (lf 8121131109))) (node (node (lf 2080497675) (lf 1144037461594194016) (lf 2080497675) (lf 2080497675)) (node (lf 9076653869361651925142) (lf 9372062992111659581512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901717) (lf 8560136008302017871892) (lf 8120901717) (lf 8120901717)) (lf 14020088513050675347548)) (node (node (lf 12282224791) (lf 918821190502694940) (lf 12282224791) (lf 12282224791)) (node (lf 21475328056) (lf 122606553661476) (lf 21475328056) (lf 21475328056)) (node (lf 1925349) (lf 16375873652) (lf 1925349) (lf 1925349)) (lf 3309861)) (node (node (lf 1026915284114751620) (lf 7379454321087469649950) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772278987) (lf 846764700003172360) (lf 15772278987) (lf 15772278987)) (node (lf 1117020815994978472) (lf 8707800044979138199594) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 7527172388865490616350) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724033677) (lf 104462731952136) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 134152364916786) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7379454313395251101828) (lf 109963377180739) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611218065) (lf 9298113870836938735660) (lf 11611218065) (lf 11611218065)) (node (lf 1008921229322191048) (lf 103363622961166) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17114800375)) (node (node (lf 44531361898509) (lf 7379409277394614468624) (lf 44531361898509) (lf 44531361898509)) (node (lf 16845873331) (lf 9298276019115222040654) (lf 16845873331) (lf 16845873331)) (node (lf 2056403) (lf 11007164452) (lf 2056403) (lf 2056403)) (lf 14093884496544365527102)) (node (node (lf 10671579283) (lf 927836086473162780) (lf 10671579283) (lf 10671579283)) (node (lf 7822338331541218279556) (lf 950373882530496562) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 8707691955289546227748) (lf 7315693605) (lf 7315693605)) (lf 3293509))) (node (node (node (lf 1409392645) (lf 92361661374492) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 8265096195010743402526) (lf 1400875) (lf 1400875)) (node (lf 100948774286038799349235726) (lf 855771899526365196) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523735119) (lf 8560172059089269456956) (lf 8523735119) (lf 8523735119))) (node (node (lf 42332338626571) (lf 1117002671837872200) (lf 42332338626571) (lf 42332338626571)) (node (lf 7852236851) (lf 1144026467752984652) (lf 7852236851) (lf 7852236851)) (node (lf 121510330671253) (lf 1044923084413141012) (lf 121510330671253) (lf 121510330671253)) (lf 13872496542763149099064)) (node (node (lf 10805715085) (lf 1135007171320184848) (lf 10805715085) (lf 10805715085)) (node (lf 1548349) (lf 1062965519663857672) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 828760198708920370) (lf 8389369885) (lf 8389369885)) (lf 3178761)) (node (node (lf 105014166282383) (lf 954873077803057180) (lf 105014166282383) (lf 105014166282383)) (node (lf 57729259970569) (lf 14161510460) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 8781713118765142343716) (lf 16040927463) (lf 16040927463)) (lf 3391829))) (node (node (node (lf 1105927) (lf 123151745048604) (lf 1105927) (lf 1105927)) (node (lf 11068532865973856010252) (lf 9150359772062875484200) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8781650092016033906830) (lf 7674611223571009454092) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 202317522337872) (lf 8707800059272789360708) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 112709673787525) (lf 1117009268907638868) (lf 112709673787525) (lf 112709673787525)) (node (lf 101717107957911) (lf 7600977402648716738632) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728711) (lf 93468420816916) (lf 1728711) (lf 1728711)) (lf 17114833147)) (node (node (lf 14295408773) (lf 9150539902853831098384) (lf 14295408773) (lf 14295408773)) (node (lf 8523341855) (lf 1071972719321268238) (lf 8523341855) (lf 8523341855)) (node (lf 12986944728738600517712) (lf 1071961175657136190) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391773)) (node (node (lf 1351843) (lf 1008922871206674460) (lf 1351843) (lf 1351843)) (node (lf 128106595131529) (lf 15973736558) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500509225) (lf 130853024677926) (lf 66527500509225) (lf 66527500509225)) (lf 3211625))) (node (node (node (lf 79791760605864921497911300) (lf 927848736225869854) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 9372080988917983051816) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395921) (lf 8781713105571002810380) (lf 53331750395921) (lf 53331750395921)) (node (lf 136905641320661) (lf 134156257230956) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 81605370651179753903570950) (lf 1144050655733727352) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1515577) (lf 9298086866831360507980) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 107762072190996) (lf 761931) (lf 761931)) (lf 14020088509751603462204)) (node (node (lf 10805764233) (lf 1116979577059786780) (lf 10805764233) (lf 10805764233)) (node (lf 1663171) (lf 122608298491966) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 6567806592340562624548) (lf 1925351) (lf 1925351)) (lf 3244331)) (node (node (lf 127005875314855) (lf 9297915704756752678942) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679437) (lf 1062937482117349384) (lf 1679437) (lf 1679437)) (node (lf 16846266603) (lf 129753781469226) (lf 16846266603) (lf 16846266603)) (lf 3506553)))) (node (node (node (node (lf 1335431) (lf 878288798419763216) (lf 1335431) (lf 1335431)) (node (lf 11342766217) (lf 9150485867354883948574) (lf 11342766217) (lf 11342766217)) (node (lf 130306960629957) (lf 8781695088973470040072) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127393965) (lf 8781505964177399201848) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2885804043) (lf 116561320263764) (lf 2885804043) (lf 2885804043)) (node (lf 1409168) (lf 9371954890327439704108) (lf 1409168) (lf 1409168)) (node (lf 1008921229187940496) (lf 8560226076996030562318) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16577880247)) (node (node (lf 1225023080250851340) (lf 9150296708473952649232) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12819259547) (lf 9298167936022699835476) (lf 12819259547) (lf 12819259547)) (node (lf 2056347) (lf 855775199403425830) (lf 2056347) (lf 2056347)) (lf 140204578824383)) (node (node (lf 1269899) (lf 1135001672419213340) (lf 1269899) (lf 1269899)) (node (lf 1630279) (lf 950363987328352312) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 8560136017098110894116) (lf 15638241477) (lf 15638241477)) (lf 3457353))) (node (node (node (lf 4630814725) (lf 12214099996) (lf 4630814725) (lf 4630814725)) (node (lf 1053936882281627786) (lf 9150593953745941037086) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912858300559) (lf 10738565132) (lf 114912858300559) (lf 114912858300559)) (node (lf 139654017663206) (lf 8781695117560772362300) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 42333143965709) (lf 954875284275494988) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094107685) (lf 1135020368009855054) (lf 4094107685) (lf 4094107685)) (node (lf 990909030104334484) (lf 6272631656766815633428) (lf 990909030104334484) (lf 990909030104334484)) (lf 136905641238713)) (node (node (lf 14027071633) (lf 8265042144118633463824) (lf 14027071633) (lf 14027071633)) (node (lf 4094009373) (lf 116009215295500) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 11946688562) (lf 14832804045) (lf 14832804045)) (lf 3326217)) (node (node (lf 8191210140627843104918) (lf 1144024264971190300) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135754491495030974873608) (lf 950373883738456132) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16577847527) (lf 6936741474914936373286) (lf 16577847527) (lf 16577847527)) (lf 3539285))) (node (node (node (lf 9597689991) (lf 136350381572124) (lf 9597689991) (lf 9597689991)) (node (lf 15906218155) (lf 1135007172930797608) (lf 15906218155) (lf 15906218155)) (node (lf 5436465229) (lf 8707664920497642422284) (lf 5436465229) (lf 5436465229)) (node (lf 16577880243) (lf 129755526299716) (lf 16577880243) (lf 16577880243))) (node (node (lf 7527046280383705464964) (lf 1144030864524427348) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135802102669479) (lf 8265069196502723313736) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023647) (lf 8707664924895688933396) (lf 2023647) (lf 2023647)) (lf 17114816755)) (node (node (lf 2080563207) (lf 9371954874934276915216) (lf 2080563207) (lf 2080563207)) (node (lf 140200551833759) (lf 116009215361044) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457315920) (lf 1071971071261786192) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522845)) (node (node (lf 1351717) (lf 1117015860944044060) (lf 1351717) (lf 1351717)) (node (lf 1044945627757707400) (lf 76974940848136) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108608430249) (lf 97867943788586) (lf 128108608430249) (lf 128108608430249)) (lf 3408241))) (node (node (node (lf 9731907719) (lf 1116999920575774750) (lf 9731907719) (lf 9731907719)) (node (lf 2886000655) (lf 1008906383632629804) (lf 2886000655) (lf 2886000655)) (node (lf 5436416017) (lf 738678309348737038) (lf 5436416017) (lf 5436416017)) (lf 136905641205973)) (node (node (lf 113809185431687) (lf 756683904920027152) (lf 113809185431687) (lf 113809185431687)) (node (lf 8120639529) (lf 9371900864724097204300) (lf 8120639529) (lf 8120639529)) (node (lf 1007691) (lf 129752305074196) (lf 1007691) (lf 1007691)) (lf 139104664527037)) (node (node (lf 12416458901) (lf 100066832744476) (lf 12416458901) (lf 12416458901)) (node (lf 97926681115941660810297348) (lf 134155385176180) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 8707628904894762926116) (lf 1990891) (lf 1990891)) (lf 3522863)) (node (node (lf 1035920284480454790) (lf 8264916051025648255006) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928551661581) (lf 90169080578056) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 7674674294856513683506) (lf 16040943819) (lf 16040943819)) (lf 3375485)))) (node (node (node (node (lf 1597579) (lf 1008913528579162128) (lf 1597579) (lf 1597579)) (node (lf 11342749833) (lf 7822338308443889827870) (lf 11342749833) (lf 11342749833)) (node (lf 8117504253868195217548) (lf 134149546344456) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930401964) (lf 8560226100085774745656) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 13624254603) (lf 123158390030432) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 918844287360794696) (lf 16308953267) (lf 16308953267)) (node (lf 1990867) (lf 129751902421006) (lf 1990867) (lf 1990867)) (lf 9372063017957968363702)) (node (node (lf 9731956877) (lf 9371702673355143708688) (lf 9731956877) (lf 9731956877)) (node (lf 12013887643) (lf 9372081013107238862932) (lf 12013887643) (lf 12013887643)) (node (lf 6510321741) (lf 11141382182) (lf 6510321741) (lf 6510321741)) (lf 1148555359906676926)) (node (node (lf 10478164998020038606860) (lf 113261912113180) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 13490512007) (lf 1098994319904112696) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 103365099356196) (lf 15906676901) (lf 15906676901)) (lf 3490125))) (node (node (node (lf 13221568645) (lf 109964249595932) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964965) (lf 9372062969021915398174) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532717255) (lf 6936714439023520940044) (lf 131405532717255) (lf 131405532717255)) (node (lf 1144045712696983758) (lf 134153036005436) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 81000833945388945089052676) (lf 954876383787122766) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7852204069) (lf 1135023666544738388) (lf 7852204069) (lf 7852204069)) (node (lf 729159) (lf 7674584206371291693076) (lf 729159) (lf 729159)) (lf 136905708339384)) (node (node (lf 12013723795) (lf 7600977371862391160848) (lf 12013723795) (lf 12013723795)) (node (lf 8389107757) (lf 1004407179904008204) (lf 8389107757) (lf 8389107757)) (node (lf 778319) (lf 1062950677867495480) (lf 778319) (lf 778319)) (lf 3293453)) (node (node (lf 10805829777) (lf 1117004865827602460) (lf 10805829777) (lf 10805829777)) (node (lf 114912455614661) (lf 14966980688) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 8781496947082539794470) (lf 15503777959) (lf 15503777959)) (lf 3408225))) (node (node (node (lf 11208351879) (lf 139648916504604) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125901) (lf 7822320299542938452008) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523123217) (lf 8707709956493916209164) (lf 44535523123217) (lf 44535523123217)) (node (lf 8121131123) (lf 127557308317776) (lf 8121131123) (lf 8121131123))) (node (node (lf 1171471) (lf 1135030259721961507) (lf 1171471) (lf 1171471)) (node (lf 105015642742935) (lf 9371900862525073948744) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023575) (lf 7674674278363839266836) (lf 2023575) (lf 2023575)) (lf 2056427)) (node (node (lf 1499287) (lf 756691601501437980) (lf 1499287) (lf 1499287)) (node (lf 175926021685304) (lf 1062965520469164052) (lf 175926021685304) (lf 175926021685304)) (node (lf 123709958095008) (lf 15570567272) (lf 123709958095008) (lf 123709958095008)) (lf 3490079)) (node (node (lf 774711505958748292) (lf 1144050653250650140) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5302231115) (lf 738678308946083848) (lf 5302231115) (lf 5302231115)) (node (lf 1117020816129425608) (lf 8707709972986590625834) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3506545))) (node (node (node (lf 9731907717) (lf 1144021518340046878) (lf 9731907717) (lf 9731907717)) (node (lf 7449436175) (lf 7527172396562072010796) (lf 7449436175) (lf 7449436175)) (node (lf 114912858316945) (lf 1071944681774759950) (lf 114912858316945) (lf 114912858316945)) (lf 1135043461982863572)) (node (node (lf 711647915559436422) (lf 918813493921284112) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16711622825) (lf 9298276018015710412876) (lf 16711622825) (lf 16711622825)) (node (lf 1810643) (lf 765702107344224292) (lf 1810643) (lf 1810643)) (lf 1139548161054703804)) (node (node (lf 101165808402580) (lf 954855485616750620) (lf 101165808402580) (lf 101165808402580)) (node (lf 112713432342661) (lf 950373881590972452) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 6936777502612443775012) (lf 1990819) (lf 1990819)) (lf 3440961)) (node (node (lf 31338833174565) (lf 900819991636017182) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939109294114897932) (lf 7674674271766769500168) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 101167015591986) (lf 1941613) (lf 1941613)) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p31425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ef27b7c5411edd3e360b381b69f03154c3de88071edf1d644028f6e9ec715047c048818a8a3e32078c19101e206d23a8c751066625d23a8cf6313c62204525875112e93e3e73f83611f0f1f147bdc7c70f053d1619a8f449ef31ef47bbc80710093d8e5228f631eed3dc619d8f449ec72204525865d12ea29260a58f7a948b29142a58e8702ce290a523c7bd1cfd29161a88a429103150432e867514a21b1444084fd0a3614dc2988975148e29341a086eb0ff21fec3ad87bf10123e0c4f18a49037e3d8c2aa48818cea294432e8881030e064c4f18975110714bc1a08f70910319d45288f87149a148433b866f093615047bc865d1102220c19a8f451f061fe452189e30ff61a4c2a5835102ce1efc270855309d229141ce8ebb0b0214642fd83289f0f19d4528865d0a8a25d41a08a431f1e3e1c4f1835102ce3a1a7c7c3410a5e07044f181891ee30d347b84f799ef2292c33a8344949315042aa855308a2130c26084e90e1a1c2c52283470c4a3cfc4f18189034a037c2158e9d14913e36298855e9f171c347c4c805100e1dec1b04f879f063b145264f858c521c3a7c1c34d0a863e062908f451ee61fe426087fb0f7e154a7bfc5451ead3df61cd83d88ffb1fec3fc47b18ffa1ec42554793877a1ebc3fd87929d531bac7548e7e8f631fac3d84f799eda294c4ba832f0ea2278c2a58a43065e25d47b68a530ea2278c1a881671d0e0cbc4ba8f6d14a61d444f1865d1ef11d461a687509ef714a47ba4f79829614a47ba8f77838229327bac49909c612ac7588e7e9ee715043628f450e1a1fe43fd88088ea3150429484990cba06240a5819d0e9e1d443fd87eb0eb61ec40d384c309553dc62a086c51e8a1fe43fd875b10123dbe0d384cb0e193db636d868f0a921c741a98a429ed712ac3d887eb0ea206727b4c5af0e353aa675487f89ecf057c0bf4f65893619dc2fa85809ec711bc48e4f6189f61baa7afc66d0ce616027aec7c70ebd3d6e34986ba9eb31fec3a74f578a6a157a7aac4df0d753d4e3558f518f8a1f1c3f74f4f86c23d363ac8f4b900e1dea7a4c15f0d360b9a7a3c5490d1e1c727a2c6c50dd53d0e3ac8f41900e1d3279fc15b1d0d188e2a2862283b700dc0ed4f3d8a6e0dec25b4f3b8b7e16f42704f398bf218da79bc6db1e3f1a6c38e4f0b83a216fc7854f0983a23c2416b84e10b7e3c7a784c1d103ea0c043488f089e6b010406d4f338b261782798c5950bc13cbe2c9861c9dff047c069427184e23bfa06ec59b0e01036606c800b01b93cb626f81809e57164c2da82190bc13ca62d0867c9e4f17b41394f258b6a086477b4f238a6212e2790c5dd0d793c7e03281f69e3b028c11b4eff8082036c77f8344880f146473e840701b53c6e0ea865505411e3e3dd878e9e331dac3b14f178812106c28c4f158dee0d12789c39f00493c4604a80c49e1f16542f14f0d809212cc0a84f0b80ca07e2784c5bf09c117de02485f69e0f17b430d4f05832e0654012473b8fea1cea781c5770c6d1c9639280069e03167c30d4eff8df61bd473e4e79839e39e277ec417080a1462383c51308451bfe37f85030e0d0e561b583949df701942704ef98b5e1782136c1cf008609b40ef4ef780be07da3b5c7f30ed53bd60e7804b0b4a0792779c36d00c211142dc83a69de31864777c5ef0be21462776c16905d5109e10981cf1dd6078c2b28567084d3bae004800b03ee15bc11b4ee98be608da773c76d0e713b961b5804b0b4a0e42771c36b009616941c9476d8fe61db2213c1f7002608da210c4270a02108239fc7bb0e7d3b8639e878d8fc61e3276fc1cf009616940f147658fc61d923e5c7390f1203140a583788e531ca43e585629dbb028c76dc5f9046d188e298855c8c3f187c2b386229db31d1476bc8070eb1041e2ce86fc820b04140098106927f19543404935926a11dc234893e926b3b5c49f845712693b5e2388465159d365e7118e3506b6391a4a7c94f0cd62562673ced71cd524fe49f845d126533066738cc1058e365a673c2c50592339a76bce6f0c8239c276ac5df0442164c1394ed381521462768c6550b2a19ea767c6890d5a3b361b289e78fd21fac3bf45e78bce279c2e58a168f2f1f743cb4ecb8a8a12342ae45e78b9a17244f645e58bce15942f24ec98a8a3b1e24d84e09d8b15142af4ec38a8a11f41f084489d3b151c74e4ec1813a09540694ebf8782138259fc5f90c712cf659e8b3f09c13af62fa86349d771b7c36e85809d733a3c0de8eb78322009275ac39d073e07ea2fbc36b096616841ca45f58bee17d428c4eb387ce14642fa844e9d631efc757c7fb0f5d3ab63d887eb0ea13aae3a78ea98ff61efa753c3331d4b0bcc1ae4ea387d2113a3d4c54909c21c5428c472d8e5a1ea274dc54509023a6c280855a898b132c262870c9d43151c1cd83e108f6112274fc54509023a761cd844c9d370e6c2a2848108913a6636d871e9d2f151424385330ab518f636a87048c7718f42b7863a9d2b0bf40c14e938e1a3a463af87c7101d0c962fd851886470c9428b83229d1f05840c781bc9d1b182c30885809d1711c405b81169d13183430985809d0f064c0db4e8589b602341eb4e8382fa05fc740c087060139fe29e84e30a3a154a73ec09b013e146273dc57b0ace39e602381e69cef04f41504e758392076a739c04101a9) (ReplayFast.packedGroup 6 0x27cc7a389fd0a4614f41a58ff10efa1e0c3fd87c70e9e1f1480749f391120d1c4f189f714861d4417885230a7a0cbc1ae877d0f061fec3e3874f0f8a27cc1a989fd201f154c73f84c113ea3e2c7a7814314a1290e3a882f10a7a0cbc80789f893c722242a58a4313c5294627d84f10339293e0a1814b1e9e2a32521ca4306a229da521ca430a96278c0c9835514fa148c29e832f0ea20bc41a383610f061f1c3e2855309d213042aa84510ef6201c40287110c4a29440d78a4e9e9f126c7a74a518ea20bc40ad854b036a2944148501b8932139c0a586690a5212aa7d5c49b1f55406605b8459022d3cf624d8f3c9e6f152c1a88f36a02f1e141b3500b8a7a402a807cfd11dbb1f143e3878306cd303e32787db8fba1f6a529c53b0df92226444854914a63ff44f947f98a7a1fe2539c3810969294e36a835503260c9c19481d50a92064c1aa815b037a028c11b85f91d31247634d8edd1f65222648e8a53153627f40c988890daa056c53e8351202a1a4c17e832706520bac14e8a7294a724745298c0f13f13fc61a58364981f1d441788c0f066638545d7817719d6052c4fa8f4f8cea12e2607c3331a9129ce051805f1dd63bdc2b9802494a7294c2a589e393c63cfa529c35114a629da538c77b06c9294e1a881930ea20bc41a38a530521293e5278e9d14e1294e0ad85230a9606fc0da8a5181f2293e2a08a730c5e0d943bd8783100e1f1c40287c50e2213042a94a4d8a761c0a3bbc7870eed24763a8891d152e0bdc29e8fd10f8a1f1c3c1897586660d9a48ec751123a0d2c2a0897513ed291617b8364923b2474521cf6d13c706fc148491d869624724bac2f70ff124762a0875105ee0d943c187c70f8a3f4453b47f99fc23f423bac80d0fba1dd23a8c75112e91d7e2a18f4e8ea31d7c3a88a4f14a20bcc52685451fe2278c0c48543065e29145218f3714a61a241a68e1906c23e2c0bd877b0efa13c40e28c0f100e1fec48e87590e9e06a4086819e8ebf290c1a9875f14a50b9635582e50ff13fc652681c114893e962a180e11f4a0d8a7efc7fd0ef929465218a51201d3b7636d835303263b7480a4e938a823a4a528ca5112e93f0e7f886aa9f1715047c5475f94860d1c1a889e3031229343a88a4f0d12150452281c5123a03840d4875f0f8e203c7e14a518ea2293c3448a4d148a0ccc7ef8a510a5e19947b9834d0382278a7efc3331fbe401e1a58e2a9fbf1b5452685350ea2293c17986890a82290c1a383511d4e278c3bd877f100e1fac80387e909863f7a80ac54b02ce064c0de501389ba136c173501187c21462807ca53201b15247fe5005829a0092526ca43149a15248028f369ea713ac73f86691ea52936529834b0ea2293c526853d12ea402e7e887c50f8e1e0c753500986660d82802c34714860d448024f798a7a14843628f78a00f1d6440281a709f61c32802c9e30ea2293c526853d12ea148c0c48f951d4d400e0a585290cd23daa172c7fb0fcd0b8e17184df05c93a4e74981a6a0031a6c7ecc5491fb13ffe24c866309553ff61a98f369fef069c7f9cf4d06c9292e21e8104948b29142a28a4b0abd3fae7a58362948b25d45268a4513c60624521815f1fd605fc3a88a4f0a7a3f441998ffc9fd71d44527853d1fa21efc3fd874f0a46050c7fb4f6d82be152c7b64a4b8a361d4452789751fe63fac298853513c6292c528818909ce198c7fcc33b1f1b052c7b544fd8a0a13f47c64ff38ea2293c4ba8a4d0a7a3f443df87fb0e9e146c521815f1fe6278c0c48ff914a20cec0ce814302fe25d4528833b0ea2293c526853d1fa2290c0af8ff313c63ff63e287c70f060bbc7fdc34906c13fe6521815f1fe6278c0c4851b0a72292c0a58751149e14f47e887bf0ff61d3c7fbc33303393fd604481829fe713f47b68a429fe33abc3f3407780fe01dc0124fef85e63fb633486aa9fd7290c0b3854b0ea2293c282851b0a6214d40db8a4b14a20d1c1ab833b0cc6294c7f4c6891ee53f9e24c8373094d3f967bb87e49fc71a5434c85809fc33e1c1b24fdf8e0219743554fdd8556340a3c2c7870f093f6e40687a78fba1e9a7ecc6cf0e393f5e06c8fd5816e30da7e9c6650d553f4627585230aa53de63868f790aa53b7676e83289f9f152c1aa8e869f9b13b42e486ac8a9f13a4239854e9f9703e47504fc9893e14627e3c5b50bc53f1673e80249edf16640f04f41833a3d047b744b98a7212e27e1c6290e213e563bd8783100e1f1c3ac87c51f2a069a791c34d0a8218a41b1877b100e1d6440281a709961c426a3c6290c9d34e624d8f228ec31e1c3b04d059a72351c15f8d049f8314cc245855c9edb0d4474347519eda1d4435d869314853efe1628d889f7b1a4434685809e9f3d3c0d34fbb8ff61fe43764fb98ef61e0c40387c70eb21f140d384f30aa53d2e7a588049f233e443ac4fb7887a18e27dac6d90dae160225dc49b09753dee3af8f7b06c53ece2a486db06aa1c8a7d8c0f908913ebe24d853709713eb624d84b89f570dec25a4fa9868e0d8a7d3c47f07c2107a7d2c7831eba06a27d1c5930c353e8624d84b49f3f1f1c3e24f9d8bda3cba7cdc5350e013e662d785930bc53e5e2a180e103553e5626185529f2738146cf8ceb054a05dc70a4f6d85fa290a3a8c7511eda294a7b5c4991ed53aa619a8ea89f0315047c04f91900e)) (q (ReplayFast.packedGroup 6 0x420e216864921031cb43ef507f827606d283ec161004941ee34490798d8a1c3283bc193036941d652886eaa0e7180c3264f8d9f1a0f5a838c5a1072141be1f08446a0db14d42ae46858c5610ca33fc6850ad219fa835c3df085d41a627c842ea0cf162c73a5065859e3ac424c506382c20502830c5bb03f5417e2fa8638a0bb0d1c0de505b8bfe1bfa38fc6cf0e3d1cae3958550a0b318a438850578b2e0e42776c1ed1dd93f467e886a6a0ab14c42ad503f809616940f34fd1898e0eca7dcc6cf0e353e561ef842c9f1b136c35e4f758f4610b27b8c4db0d7d3d9602483909dd70f842244ed586f63aa275cc5330ab53ace313842c9d5317741ed48078d261af23fdc03b007e12da3fac1690fe7016c2704385870a3e823f5c62b0c991fa60a184ba82c7058c01247e38cde3d923eeced50bc91f2e1b487ca8703126c1c047d38a523e323e6c5211d5114f629e8fb88f8f14f47ca47bb8a963ae23dcc51d1ee91e762a38eb28aaf0b1c81f41db8b22076a2a1c52f1ee114fe29e8fd08957074c77541a98a8606a2118c53d0aad07360e6823086eb0da41ba437786d20dda1bcc36906f110be29f842e8933126425544a78932129a2aac53d0aa91c362a0870c834b150c0d241ab8a8606aa387c5410e1d1c2e2a0870a8e27150438944358a7e10d2219c53f086510b629f842c886314fc21847558f8e1d523ccc7c70f31001e3f180068e671f8c399478b8fea1e2a3cdc7dd0f391d263ee8748899b1fac26647918fd61fa23bcc7fb0f351dc63fd87708ee7201c3b947438ef21f4a39ac7790f211c9e3dd87348e4b1fcc39245638fe61d0a2a8c7cd0ac513363dc84cc800f1c9c00341eb8b56072e0e581ea8a9f14f42a741a78a86069a167c53d0aa104fe32a813f059e0a827d5c5371f551c462a0871094e714e45394f698a923da27e0c5451f81414e17e8f669e7f152c79f4f578a923d5a78ec1d31e393bde0e88ef6927f168c49f4eb583a23ad2828c5bb167d3a662a48e989d47151c75141e7839e079a0f2c1cf03c90e361b5838c87270dac1c9465b893e196a0a0c4a1028107860e781e083c7073c0f141df839e077a0fcc1d103f107ee0e881fa8abb15142ae455b8a8a156a0fbc1d103ed07d60e881f483e707440f944bd893612f225bc49b096d0fb61b783ec871f0dac1c7439186d60e42224c547089115862a28560874f0db41d3423783a608da225c5470895111e2a38446889b151c226444f8a8e113a391c5490e451c6e2a4871a8e3f152438f42a183aa0a8273bc1d51ced3a560af8e948377152c0dd41b58a9606d2743c54b1d0d06de2a581b68373152c0dc471d8a921c72390c5490e4140561a89014a09f1b3c7a34f2583a23c92213c251084d3a3e2a58e8ea09b05640be41bd8a9606f2825c39d09c1412623686031cc1411e1cd848307b1411630f86031ac5410e1f084229fcb3f9435544fd86ae13f2539c49b0cf229ca7b4c6991ed12a463678a90a083151c1cd84e0a07f0b041648d8aa07b05fc0c1814d00ed03c62a580f0a0770d440b382e6868319ac1a050398a8a14cc243855ca06f06247fcc66b1ff11ec6400879f8f8e1e7a1a0c4990a5e0d043d850358b32178a819c15f03011ec6375814b0f613fe62978ff89f9f056c7e745538a7a154a817c1c11ed940a62a281c11e7d0b9634486c50a5e0d0433282e50dd54076239864e9edf073c7b750098b961d627fbc1431f593ec63c2835e9f0b1dec1b146d38da61b442c0479588fe10723c3c7eb0f291d5e3c387569f03056c0df808902f920164038541100a1c327b5c5411f093a4e7c084c309823a4a78fc69305fa1afa5cdc54b0736120c7d84a918a960d5c78f4a83819e0092254c499095112d605b819e870312d47d583810c3929de2a18ff68eb3150c1b2877b0efe201c3f587590fd2069c26586ac949f0ccc1b3819d0f8b3d643be474f8f461d122afc55f0e9d1ebe0e28eca8e9f1f143d787511506293c19982f1031229dc8068a97069a40243af877d09961fec7c5874f14a12a262948f6a95071ebc3e28751205e138c27482f1203a40a4349815f05fa40345418a91093619d429c8fab096a1af454483cb17363afa817c7af0f8a1d44814869305fa403481750318d7e16cc270502f8a460624199901d0d76197433a8f8d152140b634786baa0570dcc1d950298a4606241788333203a150c36a8a7d1e8e0d1c7ca835ca03b148c0c4854320553ff60a5819c973711b45cd4a93856a0abc0ce47afa0521ebc2a48ffd14ed1ebe3a887c520522a4c17b8a97069a1a240c483331d4e3e2c3af877d0efe13c426187fb0fd61d3c3d787e9033a40743558143151a197425c472b800e1eec3955029a05240b454d85491ffa29e2816c5230f8a06242a1875120570d347ca900985e2402276dc1d31db512e624d84b8a0531f143a882f70ff30d243fc502782860672812c21117ed408e0c2817d02be0c0280ec49902964072810c4dd02f9407e7ac8746981f1ab431387ed981e1fb23e2c7c50abf14d42af47b58f8e1ed280ec6690955403e2f28d5e8abf15142af8bf9838a0a6a3a5c7870e952fd660b8bf504062fe23d1c8070f453ba601c80d293c7150434489e29487074c77449f78a6a27ce2a281c10abd278e314864f0e2222267bb87d48f8b1b5444489e313ee290c3a882f1065e) (ReplayFast.packedGroup 6 0x13a41185233897e13241678f91034d48c627685c9224d48be230862724561c2c26084c7059e48b6881842ca457203440787a71f3e10b425f82cea45301fc0a7817ca44f176c35e5225807e165c1e7839084b7096c02180daa447172441f4ddf8fb61f0a6ccc5390a760e526bbc3a90bbd35ce2ce85a10dfd34662e58a5e98bf172c4bc4c51801a0352626cbed1a3208046854247986e091c6874c3f98a2317c626823f187d317e1228d7298a3317c6cc823d1bbd310e6218241048e35da621cc510476310a910c1510301487e0d680a101fd48762cf81e2a0cb138c832521b8e961f2290cc47d0ab5485e2d181e09ae7092c6b952158086077a8cac0b5122d041e29c8679020e3e826eac2b319f535be1528d0e98af46543564c49843e077a61dcc49187608fc11e8c569877360c1228c3a989337546b7824b1891484e00d8150a42339f48f080d2a41f3e840a8520da41a483c6c382c11971483e15f82bd19b148366fe8cd1059235f2801c4e72005482e2cf81e0a23701040a841a18b76446a0cdc19b09e60682904c43109de0b3a903c51f059d481628f846d059d480e07e920181f600928ffc04523fb026406a51fb808e012c25b51f98ae615e431c51f78ace18e28fac3470c4a3a628f9c521059d47c60ea81d3064547be27b842ca3db166c33e51eb9d121c0a8f4c67d0b4212da8f3c5030a0a0ca28f2cf3b03f5059626e81650892478e1f48024a3c3010402284b6a3a317247344eb7a3a206ec0dc81651d6d466e021919aa3bf026408151dd832606e28edc4dd07ad476624483daa3af0e8c07b8448a3ab19a46b351d38aee1a028e8c18f02c206da8e7c76906e9418e0c79062a39b14ec30b8702a39710f424951c988aa471e1ef8430a38b1b5419351c381c2045a83ec16520f93ace23483df07323aca8e0c66b159146fe242855ca37b1a244d451bb8c562c228dcc48d0ac146de2e48d5ea36b1e4435651b386e635527e1cfc3094d46c62bb861c87ff14941b983fea35f042424280fea35b1d9439e51ab808e46a62d181e6a34f17244f151a580920e528d1c4f10aa546861e284e0a33f16cc2d884e0a33b147424c479388d21e4a8b8c59522e146368c68fbfa33a3efc702519d855e0acc6cf518d9b6a463471f4d01855e34028cdc59f04de079a8ccc0f90369465e1b984a89fcb19943628fe50e1946567a882cea327195c73b51918caa39da8c7c00b046d34061628d0084bf097c521518d8556383a8c5c2350b01462623c8554a30f148c29f8eab22494616046918385f244d28b5d16b07a5460633186aaa2ff0a7c341517d8d4a31b282dc65d20b545ee3fe86eaa2f33a5c54051778086034a8bac5c31a8d45ce0518024a2e3164c37f4f018be63c028b7c5010ab545b604e8236a2d700fc1ca516986de14628b3cf9f1cfd3e5e1a78f96a2cb1474167516381c204628b0c5c30c9d3ed62d78fb4a2bf137c0de46d78e3a1c8481686bf0db21b5c2d785950b0145762fd80a9046d456e02181e6a2b31a2435545518aa21e3c1ba51578db60c9a87cc0e321f210c28aac5dd0d7d454e07181a4a2a3180c4c647698e6a1da289bc6330c6216023d2cfad1f421bf40a785418b3a0e4227ac71b0e3a18941a3915108650eee2e484ed0d1215041ef83990c4e10b43d287a70776203427a870aa11706240d344cd874e13821ffc4a721160ffa1ddc7910f0e133435683bb02a60bbc89b51518f561d840d4514f8e9a3b5c3d190ffa1fe06928a6ce7d01a5452e07081a8a2933b5c0d451478ae219f28a2c5a10719450e1f28424a28344947558552a27f3e7c2a9513d8e96200a89dc09901a544e63c886aaa26f01a40c1513582be060a899c39b088d44c6746912f8da61bf2896c07b02ba05f2819c2f9206544ae2e582f50d5d41d67ac87fd20e944a627b83fca24f1e443c38fd0a24b06240ce512380f60574884512189be05f288fc4df02fd44761cc8f94a237017c0fd4d3f8d4a34fa88cd0e30e09445e36791158d1e1c6a889c15b05fe021c0c151118bfe1bf232dc29f0cb5443e26e8180a21b176c2c0510b87c2113a884c2ff03011a161cc8684a20f16941ca510589be060a881c7a70f8544060ad8182a1ff132421750fd88aa3e5287dc5c3208d43e627c81a4a1ef0e6c24950f58b861942879c5ed0c3943c61b8865d1f4143be2998ec48f270dcc2928793095143b67e18498a1d701141c850b7a16e2032874ceaf0931439e1b890e5828612da871c513084943860f7869d0b81437e06f81bca1bb19a463a50db8bba176c1c850d98daa1bf286bc6c50d12431286ac35521a71b6c38e50d18cba1aea867c7a70eb943363698518a1971b5428c50c98d8a1c2a863c4cb0d554316313870aa18714d42ad50c189f20fea85fc04101a542f627b870aa17713ec38650b987060f5285bc7a7086142d6344870a86430c8428c50b38ae219ea858c0a31db542be25286a6a15b1a2438650ab8c5e1c427fbc65d1fed42a62fa844307d9429e1cd8448a14b0fdc32650a387ca107a7bcc6891ef1428601f838ea13f0f8c28c416382d2058a84ec80f21373d740d550998d123d4a84bc347212b064c0de4eb19d62129a849c6f50a3142463de8ed70349423e04585dd208d42362548eaf0f7e154a845c79b0f65422606f8430a10f10cc7ed870ea10b12a475787bf059d))) (q (q (ReplayFast.packedGroup 6 0x15f434f92c2a65315ac2b985dea52b15cc1b6857906de4a52993d27303054c9604c9320a647057c175532180ae03fa98fcb8716ca0ac45ca51078096441a98ec04703c94c6e02381e6a6331a7434b8e88a62f07cc0fa80631e754c5669c907125154c4e1e687fb07214c461cf8ec6a36315a48d8530f94ca2f3a986cf7721594c2e983859d0a321b7c30c50578796415a7ffc4e71ffd4c2621b8518a60f16742f88618a60b15bc30c53038dc6399a980c5670aee19f28f6d2fd23d91b9e36286e6a5f7099430f52f584aa4bea66bd2fd25e90b761528cd685b70b7416d84e0a5ff1a6c39046e78dce41ea97ec5690aee1862915c3df08aa18bc9158710a40f115490341e78b3e079a97dc09d01ad4be61198328a5ef168c0f24fe58d123f9297ac59b0cf54bce1d1844ea5e31b3c38152ef8a8e0e6c7634eb189d6147c3348eb0a1ef0f5c87b83daa5db16748d240f3873603ca975c059011d3ac623383731d620b3a974c5a30cf93b4e2a486db1da60ca28e9c56723a5046e1d7811aa5cf13ec0d452e58ff605f2971c7db0f014b8619a83610ebe1df427d92df8ffa4b7619a86650dd54b6e31592d721021932941c6890c520d2c94152d988e218ac96b908120e54b5e31591c69fbf3f7c1b152d58012002c07f52d389023df27f9c0e106923fcc0d54ecf869a4b2c2618ecea5a3433c21752cf86620d9a966c34d0ebe13ec7c551298dda13c489452cb8d120d341b28a770ef613ec40252c98cca4b1e30186e8a58b3b5c7bb81a909f642b2961c36d093a1382960c6070c9941360a6904c828305640a052bfa41607842d186fc9f871a247e152bd83aa074417452bb9c5233942528e1ca5730f641ea859707293fb62738feca56f11c42368457128d3dd6424884d0049317e41d88390049303e2e48c5e80e7189c039864f097e3dd43ea4075a38e420432740738d12303a000c073000201d2354c6a909821aba7b9c6890a56199419a8f72a56b1a24313912b8e223f6c8e347ed8cd2139c2e587ed22554ace0af808705f2060a958c86510ce009243cc87910f600927e1c4ed0a4a0dcc3348fc2a14f120c85352af8d361a5415051978a4a465a931c1d124c512d629684b48f2713943c947cd8cd61f327d2c3491f4936462f98d90a48b118492250658a3a4192927c2c1249d449629191249107062444152a58a924a92886c5a122193cce2d78f32a43314cc90c425b813a096a624c03d1891076e0e481da8cb3195c2bb85710c721964391508589c6147484252ad8c4e47bc387514182964502749c6c5069a3a4a955cf7b0351478e226844b0746478a854c54f08e61f0c3ed8650887f10fc31c4ff98a320294854405b80b60f0c1d343419ff213ec1a052a98326152c36a853b0a314a9e0df815b030603c403b51418a3a138c8a052a5893a0db434784e0a54715cc2b585e0a543021c2f1529989ae1462373c8090ffa1b9a6b5c5311f41305e1b7857906da15cc242929881170dac1b685730ad612341e983d5011617825facc1717ea08241078d6aa53f1224708529d86d615f42b5867d1f414a6e27284ed119d4a4e0469292a53318dc2235297a41a338c1528cc4a52b18dc2274dc9843e078a6d5c5170e05305e60b8dc9040236aa949c36b06da0f5a948c70d251f132c0d3424983ae30fc1248c4286370c6c28c52818daa1c0a459c549093a0db4456c69b1b3522ae455845508ce22b2455c8b308b622aa708c36b06da02241ea4e0184424a026fdc49d06da1a4c6cdc15f09c1364612b861c9b0b36146cd8d91055638426cdc2a50546366a6c2cd851bf60adc70040f381e60fa4224528da48618642f7871aa0e711c4839528b8a6212da886c4b307251bbe2ea910c8daf1a3c36b46e98dd213c43774f918aaa3e440d452898ec220448554b5181da18bc5a85287953a18bc545425f813a097a942c50b0a1215242a59279064d4a0e1b28f4b0e214876021921ca503166402181e29653082c0ff8b28a4ff3b7473f527d971a08f45a5527b824e041293cc2d306b12df62da81f49657092c5e54b27964e2cac5be4b9d8ece1c9c0364b2b9656083c5ce52778e4e1d9a93ac56f0c3948be1ef86c5245d2e0e2dd81f4965b017c0f94b27964e08441058b82964f2cb41068b26a4e701640fb527180b249be2da81f694cb151c2a4862b14c949b6086805100d949ae1d4848ea4d348ac3874a658c522992933d1ad017949962a2854b038d498e0fb80190b0149860f882e8a4bf085c02c925d8b7607da92dc5470a96048c082525980a6072a92bc10b0209495608580d496ab2e3413f8b548c1f183c2c0516589c64592929c5470a9218ea928c5bb1ded493e15c82bd1b39493601983751dc202fa925c02b1ce94926032805f08913c762f982571e393ede2f685bb1f6d491e0188e74a3fb0f347724df98e6a1cda668cdf919a20b0c6be4df9855a0aac65d4df7838a3f026c6c62f0e1d337e3158461086132fe65f8cdf1b1a0ac46fb4d81807204748fe4cbf997e335415e8d80997f0a941538cbe9b0737e415e82a71b0537e66c782b11bf12b3e2368acea48b115c22e8ad0959f11842398acea48717b430c5241996a343c15e8d42a47f33cc6d482bd1c4548f629c86751f41433629d90cca4770f3c2cb803f07250ffe27283fea473164c2cd86b8a46f04ec0508024a46b) (ReplayFast.packedGroup 6 0x3a9c89c8f8b0efa19742788f59278f409c7d64e839d064f1c0438add09d626dc4bc834d05e23fc49f4c77b0f064e9e7bb8f9f274d25d61798974a78f3a0c9e3899b154a0d3480553c782be1a84959817d028617946af93dd181d3a0e80693e905e61a847418153278e266a9f4c14327ba266a9f3c1d503a20bb29f2c3331d4e1a247c593e38efa3d6452853e1869a35429efc51f1f5626728c3d18706b6069a9eec333230d4f6e2e58ecea7b31e0c279913ea7af4f1473f53d5869235429e9cddf0c9d4f461799282a79f19c432d53cd81be3a829e5c53f1cfe27529e4c33706cd4f1e0c4936aa78b1f243c293c386920d929e0c99b201a26da9d0c33727414efe31393bd8c7635929ddd1d71e094ee61a781a8a5931ff496453b7a09a00929dac59d0b363e829d9c45d27630e640769378a6671e8c9994eeb88fe3baa145c62b05154ebe1c3841ea6ff0cfc9bf518189ce46029d6c663160d4eae1b187c5033d4ea64e989b506e627029d3d1a321594e963e28362a74713bc0cf53a18a5a02ec0cf539f86b235429a8d35103514e7632e834911a7234c1b0539b87c211fc21153998f0a0d8a9cbc18906763e929bcc62b26f14e5605a819ea72718949ba5391a01a26729bfc6050dd14dbe02f80fea6cb478406a512987061fec8f091fb00993dee7bd81a68f37180c29780b708e2067c3a987570f36200c894511d88a6447299ec34923b303b495551d58efa0d8a7ffc4eb26f52a4e0a187e78a4e3ffa074c2f30d421f9c6a1936101d247541a68a930cfe359c334936f267a2bd2549c7e723aa0d341798d4326c203a425191d915264cf6275900b0d12269c17c8985267a1aac356865d0b9e4dfa549c34d1aa20bcc34489d903120ccc7538d4922723e2c3be830309e23d645498d36a3b30d3457d900b1381475617986a126ca1f9c6a1936101d22c0c59191d90cfe475458f51d985e62784199853f230e2b343e0814305f21e4479e8faf14de2ba432e85cf0d5143be1bd808923b11f9e877936126ca220417980e915ea2c0c3448fed0fce3abc80d89c09fcb0bcc1a68fe4a71f1174327538d81a210829c5c37b07b54e262e585c914b54e1e3e38362a70714cc9c1538581c64aaa9c1c47d0ab94e06111826ca6ff274c7d589b4a6cb4d849b2900d158a0d2480589a693cf279c1b0537d89e6154a96ec4f709de4b729bdc5210aa548b627b839908b648b28a4d1490ef54de6327908108654dae1a48a76a6cb4d8407490ef201a2ab29b0c34925c1405e17982f50fe3405c3f847b78f0a1eda970c3350cca0bcc1b0877f0f22431c97084f30ebd431e26190c691a7234c3af53558d5e4d8221cc43909c146d626591b49e5312dc7948faca6771df48a7c34906c53fee1a481a887f314ac37684f707f13a7e07183df229e067a074c0e906920cd433282f326760d84469c77f09864d92074c0e911a62b761a4900a91a703a428f84eb0aa61f043c882f30f921e1432f8d43134e2784344834d0d560d846a882af059634da32fd00d134d03a607488810cbd2346199818905e63a9c3af877d0efe132c7ac87910d564d3c0ce46af8b9213b43c886af098e3f32396c1891f49199e39687828cbf0bcc4ec88df11c20ccc562900d164602c4316c4c326a903a607484eb0a3e154c3e487850c5a0bcc19a8ffa8c5b4df4074851f09d6154c3e4878513a60d2475340e98d4219fc9b5937d01d22b7446988d113a613b455f862d016314b40c4833305e61a241a6913926aa3a9c7c5865f0cce05540ab877b0efa1dfc3668f771eb21e44388819d033e1ab42d4814701612c1e2349378816302c43954a8989ce19a454440e9a6f64df458b89d30a5a2afc074862da01a2c7a074c33303120bcc46888d30d120d3489c92cd06c23e2c32f866702aa055c3bd877d0d9a3ddc74f92c51eb21c44583819d0c5a03a40a3872aa6fb1a8433f91d4951306240a5833315114dee350867f26d719946b3506b88aa41aa17ac2f526d501ce1ef80729d9b0d3476653798a4a0dcc2e48796a623057498852cb8992069a766c6892596130c766504b8d3a412a9bbc7fb03014dd634d83530e414dce2ce838c8f2f13b43cb5139869a1a249668361098644e43bf537182be023417c8180a6df19943348b168eeb1dd4145536d87ce3f8a74fc6891eee4b1474f87109fa311a481547a188e202e43d093528f6712042ad4797894e1ecc75787970fce3f429b5c5cb0d513b3676686aa9da71b6c769832926d317ec1f65367869a41ea9b2c791218d4d8e3eb8650a6c31dfc1b3535f873612041ea4f1386da3c4a3d0c1170e961e829aec47125b54d6e07093598e8a045a9abc14325154cc63699330a6ab1a24966516b89020e6c8b592d2a1e31cec39846af8f221e1c35790f107654b7e96f87e6a6a711c405c860707f93a7e06f86251d3d4d4676c8116a69f050c32e8d38a69b0dc432e8d6aa6970dc41fc5349890a188a9a3c07905254d161a68ac6a687198c375534186c21d7c3be84fb1f7501e603c8024a67f19e47d6533d869a3b3299dc52b25c14ce633c86130e094cde3d18434a66b1724234864ea667115c07692d680f3058c0f6807901ee0e8c03353318e061c043388e88a65f15b42bf867ca65b010c97b51478aca451a995ce130586364a668ccd11b1637d41588cdca60b1594982469f8ae6)) (q (ReplayFast.packedGroup 6 0x3ebaa24c44708960e8c07f4cbb99760ad46c954479e761332a22c6cf1f3543ee3d18ed721f5510e28f846f0aa951063ea87df0f463e7c2aa823109de12fc216543f87be116407284310e9f1d3c80c543d8a721b3c37e543b99f638a415e8db4a86f126ca1b5439a0824bbca1bc49f0d0541661a59058a86b07040ad9076a8671774a18c08d25a51b5e1a986d6a85f1a6c39150bd886610c426390bca37f03e48df81c30a02141422484dd03693f6e3888fdb08691c4e0d581a90992132c27c84fb086a3f6c389542d81c606240d2875d0e924062a15c15b038206eaa14c6db0e351f2e2c683f70f95509e014858507ee50961d7837499c709740f34cdd99ba338c1628cbaa8473b748c45421a5661d42a0fc5230aa550760af869305fa4af2886c1ab0352130c88650f98f463b5c87c4dc58eba37143d384bf08654e7e2908554870b19dc1c252d788ae4b5a8dfc1c3237d4676271919c832b06549cf465b8d2e196a983c405260d465e27291968777115c1dd5211893648423d2c5390f491f2e01987ca9d271484749416582c20592893c4ed224d506e33a8faaa833195434154178f7a3e5e1a78f96a51f0d3c314928ea82b0d3431391a2a25b152489652e78b763ce27cbced725ce3e5aa09c34d15814b9e07092e6a82313ec7d2540f9d764042a06c2190531502e23a9234a8130bc41b3540788c215529fac4fb22f745ec3be4805900a1dea947c7bd23473b5c7bb870f0e2213ec94744c5869a1dec3c1853d1eee3e7c8d184c4867f0cfc9fa4f979eee3b5c1a784c51f2d50163de8554a8070a74173540186de0dac21253ff8d8a1bb284dc34f21354ff6250849f05414ab638884c72559426e3628d8d2136203c2618f9f26f5426e6c6880f01da426a9fdc62f27f31b1438753f7a20610ba979c3e125e54fd630286eca7e70d3c6c653f18032007c1b680ff089141a63d18ed701c606ac0d484c920d14d2e2ff934a8fcb13ac3f240f3890603ca8edd1db03014fbe1a48a44a7db0094041910ea7d70bcc9e15169893a45a2915d22b101d4fa623c8230a7cb109421083e109294f7e6bd8db1048a311a9ebc56b0afa1a029e5c07b20654e9e24f8680a73f0a740a0538980fa06029a2c47f26670f84225530d8c2e1c12965c2f31db93f4e1798fd2a56b01a40c0522b9f3e08c2808c547202143fe3d18ed709f613dc87f5209870e12da8dac78b0f9d43e607190f9099210ca8c3c3e108f644ca896c3e10c663f22888c06920653f262c08ebb1f91443627982cea1f7038c87f4dc58eba3b5c3d387bd241136966098da504023712854c5c9215143b63348b069f8b134c0ae8fc4a03b0e84270500fa33e17827abc51f24553b2e99987bc9d07170c3244d1988a241ba56ace7d01b5223e2ce839480e701cc2e48ad5111d341e89684b7070e0092607cf8b27c60d825f4c13d16df011c0a84ad585e6357c1148d42953f2dec28c4a6189da0d243ac4a5d80924432033c1ed00cd296e8568360949f1e0c7cf923491a311cc46847ef88e608c23f2c7e5274e1fba468c7bd2469223e03985c900e60ea4350900e911b172480e480b896e41c47d646a38d460d823fcd13f0f051a8e3af91b50efd18b629d80d10c2e4e6a17ac04703bd01ce07482f50a6a37dc7ab8ecb00e64acc3518aa505e62a7c447888d0c591a8e17a8073256603a429a855d090a11447658f571bee26dc4d589ad1a0e03b495a407385ea03a429a855d090a11447658f571bee01cc0c486a30ff20bdc6fb8f570a6a3b2c2ae8451090a01cc0c489750ef61dfc76b879110161a241a681a709862a2468c86ac90172a2456f47f994c2297452d8689069a189c388880d101e1e9c7ae92cb1f291a8e17980e905ea14d42ae813501d20bd46fb8f570a6a3b2c2ae8451090a01cc0c486a12046050c35187f88c5b02c4199862c8d470d347668ecf0d464e2429688d08ff32b542968a4e80e726dc4bc8c0f135626b417b807285eb3a0c3fc8be905ea46149a281a3273d0bd604486a105e6408c0a182f510162dbc1a693e496df2a2458c4a778efa0d9a405c1890d420bcc405934506023fd40a98a76901703a45398539218e0794044849b0d42408c0a182f302be3fd41a4880b16de0b4c68bcbf31a1e080468f480ba7ca29aa17ac6a10112408c0a182f301d2276c344834d05ea273c27386691fda43b43f284f126190bd64c086d50a72276c34486290b961c44405880d0f221f6c17a864b0cba44425f4c7f91d0602245f48d17230a0bcc1a4818906664dac99e84c3156643ec3ac4d178d420bcc8068d16a27329dc52a8ea7898640225f4c7f9201a268a3fcce831d4e1fe45f48d07135243a68568ff185e60d92683c34d13512fa6044815f1fea05f4177814317d2341c1a68ff1215b13ac9f44d0789d64f2c4ea87bf0a3a19a48744be982be3fd4177834906ca13ac3bd877f0f0614f47bb87911f3e132c35585530cba13c428f8fab215a270a5b7cb6f1a0e2fa2753ce831d4e1fe63fc853f0f7a3b5c0c4808905de3fd40c281530286461a894c68709c13a9e179900d1d4e4f5c4d04ea785e63a0c8068ea6a18f053c8944ea789d60d249e1877f0f0614f43c88f9f218e154c32e93de9a2f0c046a14d079a0e3c241008d169d0703a474189b1154240345718ea715122b6a753c34d0d12062429c82f30666) (q (ReplayFast.packedGroup 6 0x54760c4833b0a464e1a8d1caaf1eda28927f9c1c31ed93e968d181c1144a07144a28fa51fe5468e19d8afd1dba14fa85ec1c111013e9626184cb1f4a2bf429f87c10f223f4a7d2c6e103120cec07481c51f4a2512408c34d23451d863b088110eba1e9c0718627217945be240916f2265546e1998362a2ab1a4c17d91548ed31da40ed5519838e056c84a5517a0fa1382a8ac6931e3e3c3c35d55139f2e1d148b155118732117c21950878c5e421a85dc62f21764592a87c2ff030554363bb87aa949f293c1b2470d83123dec1b184cb0ef61df47bb8f5914a21c32a85c523016a3d4277ec53909363d3c33a923d0dfa012477e8540aa130d1ca83c68f21a51ec63d886ec86430c7c19055058a6611f420f4f218d1e3c8280fd01f0335540e29c85189d2706247495501868e40a288cc343223144be29a855b0cea48f47a7814f29961aec360869120ae165c206912ea9ff3b5c84554fd8c5e3592a7dc1c51efd53e60c9815b037e06daa7bc15b037e41daa7ac53b0c2e51eaa79c1c50ac153c60418180a9df0bcc1b354ed8b2a467c2f14f519ea21552a75c4ff09c153a61b3811905de4ad28e1c0df1f5206f276cd14b1db2470a74fc189016e116474f54e7810e06028a5c34922953d5e1a58f56a9cb165c35c54e38aca16bc34186b8a4d3147c22a9268a9c305640bf54df866645021bfc5150a0a12241bf80cf083d446629d8617223153761f08ea10736107c08e83d4a3ff103c8ff54db887a18ea91bc15b246d403e2cc900ea63b168c98e54d989c20f240c154d783aa074417154258b125092a6ac1930db60d541944da589aa1374267919f04560f242f14d698452178a0ebc1d71ad208246d241d783ae083c6d2474f87be1d3c21754d3983a39a41d78e58a9a31a243884c5785ee173c3448c56a91718a4a4593c2a99f38f46f094cd84f237027f4c5270cc63fa2a65c88102ee34e2a64c69305fa3c7c35d85952831531e315828c8137026c06a54c583aa074c19654c384560612a60c15b03694de60729378a97f19ac57954bd858e0d7aa5dc0a502053b8677080c4a9730ebc92648ad8a9222b23f9c15d0fe5253e4a7866912053f160ac8fc4a96f1a247f6530983664c22a5ac1c5256552ce8568362a9631784a57c69309c152b6097811f036952ae7a18ffca65738546cf81ff1b8141fe0ad8183254e048c83f4191832206d2981c0d90a7639f26fad3031cd5337671f86a51c71155e66e8557265535f61628d7c855f0abc6fe4d8b9b160aa415f8d7e9b17362c1598df4a95308847b752f9804a3c1497c4ffd8a523ff2a53c46521f152960df8fce9de71a3c0ad854b03823b1427f85030a0a138488a8ef30369528e0e08560a9430bfc8aa527b835e49ea8dad1b50ba1527e0b884e09e3300ac92c8f191ce9367610e8d9ca16f09846244e039c064c5a727c58f0496491a6d1ce4f1b4e16346d14e4f8b22163c727470b8c5e039485b870aa93b1e8c7bb8f95098e1c2aa4dc46d0aa952668298e95292f00ec0a854958aca16d434186bca91b1a3473b5481843249ba7b5c6c51ed549a631783df24d125461aa904e929b1a2482c4903a90225441a5948d122a2534481852329270d8c3bd87831eee3e7c2a984c120b13de62758f788ff31fe41b1513f898244faa48c3491251523e1a692e09253062419d8f7a922b2454a408950922b24a448a834d291e51f43bd548f86c652361998902a917468c3bd53db85ee4f6a494d02f125152260e08fcea90f427c2c0542b88fa4cca91bc1c1246e50aaa42c06503ed520e34790d4a46f48dc0db5481a01a24a2a3fc2ff1e4142eea2587bc898b1dec26287c71eee130485d547d8c52468a2d8c7010d821aec2d886d2a8f71b541a187029f0b0d348d18f84a8f31fec40553158a621fec98a54778b261b022a8c3690aa151d63478720a8e70fc41d68374a8e30f2c1c6546f8b2a04fc8074f0b84721872621c2d518853c2609880d89c070b547844d9d84c207826c3c09519b317a40e64c439e1607e403184e0987f004c005808e855b0ab461f8c43058a0aac66c42ad9c060ab46ce82b51afd0ab615682c71b0d380e65c8cbd055e3312621cc3f19a60acc6744c3f85920b0c1588e02987330fc621824d048630e2a36c1c3237151ae0e28ec49e273c4c012807d07a951a630192daa6b3063c0da52d181c643e49ac51bf890a46fa919c0ed069206a491992d081eb05740df80f50369428e044853706f63cf424490c707aa053478980cb214529c61a68f9714e1519ea3382bd056237faa33cce5054a336aa32ccb5056234daa31d46328ca331c1568d88a8cb0b0c1558cdaa8c7367c67582b11c09518660483af1c61517e2ca86b10cf951761f3844ea8b7005400d8102a1230624848855498af13ac62b54599eb21efc2aa4f9183123e42a2bc46f0172486ea218f51a436045a6fcc3550326434c74c84df216206f2000c589075e00046fc83748d4f13ac2e4854f1ea21a9a91bc18302fe015c01d923683cb00f42cc81e4a8ab128424d8150a1271bec84952e5829e4b92a29c05100520434037545188c64e7a8afc00b0205384e7fc915e9bfb384c6c38e03056e37f2709d4511b3a0a94709545185460aac6c9544fa7fa2e4a402c6c5069a062419d8f7b06c6132c402544d89d608c2a25c7a31eee42f28f4c53723d2) (ReplayFast.packedGroup 6 0x34f43448a95038a37dc53f951f150e27ec8df94f720522a2c06f834707320f7c9438fda910f0a4454a8523110e34ae3e4878506662a061a58362910f0a4454a88871cfe154c2aa8a8f09d22a04851846d150d24764cb8921123a34ac4fd8a7b81c206241a48333255524762a68997110e071c53d8351068a0ccc48e9007153934f654c8d3d037e2b744fd4d3d8a7e1ef47bb807313f6056ca528f3f20ee2a741a380f9250e53425ecd00d14f50a465ec8291038a24823b0c4650ec10a464cb810b1a7a27ec0c4829115023b64545839908be038c3b08a9d0d1e1b6c27a4ed985222a044cb810b1a7a27ec0c49219150e11ac742c0b71db10a4608589971a7a27ec7428a8b28660a42742ce97150e11643a74bd99a663f045438a7f0752220454783731aaa2f948508cff20a62f640be4d339a66265a6aec6291cb134f60e08d3392423b142998fd7150d34ae7b68a7a9a4f3ddc3d1862708ca4ab23afc18906661d7a53fca7f23720a5a692c4fb09691d3e071942d09921d3a3b0c34d0ec1348e22b86030d8a4ffc313949d0fed34861b3836305de0d1c91b47618c4e1d84071871294ff3dfc5408ec50a66411453f4d1d88ae037c96d4d159fd61c3a689c6031cd934461ab92fe99ff2f94850818499531214a794ca7a3f646a2652cefb288d30a60c480e1185131e60c491251e86069a63bceab09690c96192832c986b086c9384c3382be4c9a618c4df1d0a02342fb8180985700b4a124c29816e4d42613c087038d06960d287bd09860b3a5f8c68f28ea3ed438e4bed8a922e0c98b850f22292fae1698b8297cb01241c743819dde0e025f1c16d09c12f6e8a4835c97b305c47bf8a7a880f18bca1f426d9dde1bf20e5c045080d035e2cb90ea81a730c468780d30b063552069c1cb048a30c411c8be301a6035c687821d295209b461940d79862343c06b806901a62f8c0e5824504722f546198d3d008646a46ae8bd91cf215a4136821317b60aa46994bdb9cee0c0c882932297b308e402191a91aba34f41608cae97ab08e4a5440d781a62f8c0e582450472348c85b8bd51c022fb2069cbe306e2072c1228c310472035c1d483af0756034c5ed8bd9043a09b40ef803d17a92f666138bdf17b23f1a069cbe5184e2f7c5ec804101a644ec61f8c7704ee34425f2d1ab008e42dc5ea8beb17b2036406984130036483a5edc0d7075e2f8c6188be5194a42dc5ed4be598622f946874befa23e1afa5f2c0d7075e2f8c2ff8bef17e242dc1608be497e342dc5f84bd9825a04c45f540d781ae1f4611c82928f9f04b406c40d783960914618823901ae009c0168d110f9e309c5ef812d227609dc63b47cf9a22091410f827717b1035e06b85ab03960914618823919fe1f3c10e82131a2a30a402191a91a3a0b04154915b194e344c2b491351ced1f3e61881cb048a035c3e785ab1a2201440fe858d0472309c61a837528e60fbc7848d088f9f343c2d58239042630a46548c7881af1f4461581fd0b1a072c12282391a46084c6908c2918f217440218099023e1f3c06b878b1dfd348e6188d0e8fa307f42c681cb048a30c411c82771a461f3c3e8878b0e4e0dd41f78d1100a201bc0858d25042603646134d2581b230a2691c1fd0b1a08e42e88d0f1a4308741098d1518521a9402191a91a39344667f8be104262f7a67fc217043e33f2615c1fd03960914618827718562f6410f8d0e97b308e45ef8bd517b232a60218d1a9857181ca1292590f112f8e0e582431a91160e11c903e839730c467f8239039640fc69241cb8bfe30c467f914d039607f410e82211a4e16141098d110b562f8c1d783711a4608e45f78d2b2a5e1a9402385830ba230ac3e7878b1e69072e6188cff0472072ca548d26839730c467f823905ea45345f18c3119fe08e476f8d251952485461594270f121dac0ef800d242e078469585692a5e0ad469082a1059a344402985ab0412072aa97cca90582348a79ac02d075e0ddca1284a307de054400d8f34aa5b08e401e81dea29b30c467f8c49847231227e3c22705213bfe1f783749ac31bcc37c914c9ab708647e34d1b81323bfa618c23f1a592fbe11c92170b4646a48ad81fd004e012c01e8c3117de52a4109952d1ac2356c68d85ab00a601c439792598ed64962a96c2451a4a349c68883af284e014c61ac7350e6e01c2618c1fd047230d46188bd52952084c2c68c3318520ebc02980710e621e2c3038374aa5712946aa4bef97de09145f14dc9807a3722a94c03f0a8146d626d86b89aa70fcc08989329a531ae4349868d0541160e11c91ab1cf2160c2cf8d289a7f26ec05c89029a5308e4a548029008e34fc0ef81fd042634a41228d5b1aa6358468d85ab00a617443e787d10f161c9c1ba80b900dd34a66948d271a4a3444a1383af0b5646d2a91d523016a02e44df5527843a1b026b0cd5b075e354a69fc2391ac2011c73c85990b3e077c10e8d3e9ac3011c11c82451a5639e42cc81df1a4e08743528d229a7f358469f8d5aaa4b359c6af86a51a85548e4a180bb120d548611c80d8a7473e944e151a381c6062405a81170e8a1d1c87d8f5927453d368a58f4d27853e9619991a31f4a2894a8f872d1289547e0e28072a3473e945128add15f93e964e183331f4a2bf4965853e9f4b3e944fb8b029f4b270c3708fa501d2468a7d2c2f31f49))))) (q (q (q (ReplayFast.packedGroup 6 0x21c4197900290db042435086e1208a0424008849d00460db400f801910e220b419d92b1115a21fc0d2c34b1fd104264368879034a0424008801f0a8a008c00c8dfb256121e60d281090a8a37ec43c48ab8a8a0dbc24e8535219521e608488450af215cc43c88a90c6a189c6b28761038a206a43cc8ab034918fe31c9428867b0cdc8d14109867a0424475863f06a6227a31fc33d034a0424a8388ea82130cf443688730e1206944228579003e15cc00c889f1bf6042431f8b5090db0cf44368cbb034921b60e0886d034a22fc8038ec50022007c29980d5118a3f54449486d867a0694422886d10f206fc46190071efe229441d852b0676348a461c1bf067a230a43cc1bf10f2230e7b6889e90f33f04803889290db0cf4436887911d63a4c45e486d90da21e6a4181a490db0fbc19e88450af215cc2b588eb038618d47bf88f30c3218ac689433d834a21b42a5833d1bf6230a19ec1a5067a21b443c8845117718bc45d8f56969b512ca0248bb88aa147c26084c7059e440c7ca487990f21184422487990f2520c45e4879908a189c384834b10f2155444987bd202a037ca2548798a9a146c278852110de22ea436c33d034a21b443c884508c231fc8fc88bd26ea224a43cc1a5067a21e2450c089030121e642284550a3e21b4765855490db008c0088019003e4ac42bc8573108a21b431c845526ea21fc5a6862710f245943de87a31141406627490b499f31f6c8b04c7f81da18bc1a78dc50e252d3628f922e914343f42638f56867b06944508019067a007c5a68101102e153442280ed038e32025a6c33d117f152c6fd881a914306942a6833d1142071c00c833d003e228408088450022008c0728b4d1bf631fc0a992b1108a0394231854d0022008c00f8019117e424462f4c7f908a22840728019067a007c08085730af24a9431f8c7e914321141b7849d2552401c45288a1200e230e46388a89143152c0ad92c30d0e1b14231854d117e15543de8f7721890cf619e88ab1bf615cc2bc863f108a18ac5e7488b81da4ee219ec0110046007c00c8c5f114222ac42285790ae6406419e863519f10cf647988c329ea222c19e914099f30dac0088023114a189c91e889702a233e280cc8a11156211484d88a8914322840088023003e00649584cf9829633e2455c6db0af215cc31c9114914321142bc8573037e520c31f8f6d29fa22a20d2c1a5114221dc0df9019114322840d288451bee4a7c46e88af09d2116c42c8523059e1ef48a6941511e122860d288a111ba1514455887702b640bca52869e915706940e2884521f215e400f85730032068c084863918fd228642c81a5114221dc0c48845034a22e445088770a3e22ac1ef9232914306fc45050f981be03b4a7b8876a03321dc450cf6d114106964229149203221dc46e882310b2069431288a126ea18bc47841a58a46062423180e31b8a43e40d250199046452443b884501c6006400f81010af215cc42c818922961d743d38749203222e431c84650c563264a888487115d453624e836d115a22828a4c8a1003e00640819014a23f1ef4a2650bb86d60db485d511d91b2198c47948bb91c622ec93488f298ff18ac63f5113837e056c7fa50e586d60db424390bb87a60f5411592a2a16b4814881911ca103038c64b4fdb9b6231c411e8dee9d27070c7e04b8d847e2e326c9c537253935f608181bc9977401c44f4c399b26483415482b3197509261248c38918337f44608d7d1b1523066fe82bb1b1521e61b580110046007c00c8871247a21e245fc8bf10aa14bc29488c0917f148445f48cd837e444a45fc5230a3a22fa463c15b254923160088023003e006462f48c386d6236491e88f291830dac471923d119922fe1b580110046007c00c8f75247a217244ac53510df1b5485a4845912a231446085451bf6230c4228e93118e4394437834d118a23041b58a8913f64d5c45f4e9386da12744568894918b225484088c3108a0dac24e836d0d2622b47ed88c710de3a4c1999141118a48f445f5081a10242ec43790e5912a007c00c90df9eda40540df8102a1774d844625081908a1b5484090b510de0dac54493dd21ca22fa85ac54b032645a2840c8450a7e1efc7578539203622fa822c5312539364e9069297054e0ac46c941e5844a0792803c6931fb7152c0b392c29c23050c8294c5b89ca19ac3e948ab88a238444554c4b8a1e14242704c3d987a312c11f8c5a9b5714146d54115833e04540c390de9faf086c0c14fc784c2485a7dac5391f413d0e2ca94b09e6b094c1494f098b46506277fc2511b913bf60a8800922bd3bee7cf939e9db319ac8ce4eaba6f6130483c4ce19b06338232cc6590541355e07c863a9a7b04ac6ab4d3388c242ea63bcf6d131130a636a8efc97b311c46144a9d8732117431391ef21692a6606f8e8a93f71a2417989fa95172a2c14b4a9583122a3e1998f22951753ec1484a8788ee291e1a591a693f70ccc607499798ee510a48ec5232311221e05b94431d56066a148c291152a221c48e49219022291a148c291038a2a3a148c291150e24844cb80b701b20ccc1a28c60852345e4299855b153a27ec1488a9908a211f42e493b115152a760e08d32910f221c4cb4a8f9a6637dc5438291153229fc8768881151d114e1cc84530c564cd48408f94910f2f6454e88871532) (ReplayFast.packedGroup 6 0x31ac33f8e8928f5253e2728fe690c7505c73f471985fe1afa16dc2db08e211b449b42db926611e456841a185b601740d7812725aa49ec2a3834701be071c86190e520aa0a5c14c92190ab650c42808503071e24ec43187190e36111445684e1034205bca4f867f045a0984131894f19d2354c1d58cbe8e33136c38c844692770bfc18e86be90c7218c47e890f0fba24ea431cad3141e259450b8a1314323a2c301913d10c52b4e61c89b517b22b4a61cc7dd135626bc23886031cc2335c4d986631cc91f7619d818925550b6e3ee81af06b2017493d8547024e3c7c0af81c72186415490c855b09fe37f40c08e53073645ac16d83d30b42169461c4e5380ae4b54047821f0cfe31ae15783031871318e6358c631ca60fd472b4dfd824e06bc0e39055014a4b540a84d539832395472f83ad1aa511062a384cf088214626c5c50d088d253e33f8e5318c6396c6088113129d33a662e8c61057631d265fce231c6a0aec7324c6b98d639841f98c7098d70fc41fb8c6a92474e8c58048c186ca3d2c38747dd835e0d64093855785f20a62157c5570fba493c65e82bf19d102661578d8b1bf901760d78127014a4b541a38297053208ac114822101320c0c1848343060e071c02e85590a6214cc0a8910f2066060495c8153197e23045568a0112522672460c47108d2248a052c015003603fa02ec127035e071c14c92d524f6151c02e835920665154052851880bb049c0d781c724f6151c872851900ba0fa407f42af855e230202ec05d00c21ea2793c6371e723c9a662d3e5092d1f762ab924f056e0aec66247a98f52029621b855a8133049c14c8221045208ac14b927b035e071c3ee818109a6017490f80ff0132028c05282730b26431486f47dd824e06bc0e38299044208a4115829725aa49ec3ee80990146028405282730b264314a2a90de8fbb049c0d7816b038e1f7493d50f9a4ee01c23eec0ff00c2005414b92d50a8e0544a2a8ec90a62467c18e855b0a8e10dc23e8481063603543ee50e58a1e134427f8127035e071c38d8a4b0ab5437e0e39219038e151c78c85590a62111ca24910f2197002c9094f198a321b5477845ad8b5a3c62862c593149642d42ad406d80e211dc03650b58a6614d4921431d8d261a3c1ac431b863a0c6a855c029022601ba84dc3ab16a142460c99156a1030d34a455007871a4514a725003a26e445a7fdc3af06ed13161a684c49887137c6214001805a00025a8c03716a13fa6014926c9e031634a3943798b220de212ec25d1e013f5634786b89f4b17b47d14121824247fa7cac11d26493b2e329945e9d6f0dbc76546dd8dba3ada074c6e101d13e4694a808a982f305c0454e0184c63802137c26f24393de60549368870b14dc1c24f6b8c6244b2683c5371a0d3b4e2808ed29ebb039496c407588ae01d27abc0e526b93b2e9f8808a8fdf13a43f74eb78d2e4f3a1bcc03706f13a7e3278ddf22c9399e34885b50d7d388634885d50d7d3826237921a9bab1d143a48ed70f8644326bec7831ac33e7c8c44d13866e4e52678c0392275196e36e865a994717a404a87890eda07325a8c591239e076a544ce671b62083c60d4915922a46b4727491580620fd408780c091e70ac415a8db491c714dc90448c3980208046ca48b38a96146426981b69163375466348a583a6002c00f80a31d6d227e7048cf1054e388244bc665297d224e2c7924a912331ac730824b1b51158e2b1873890db35946ac86431ac521161a58f6a8e9f0cdc1b1469f810e442231ac3f71c61042676b810081172114084869f0c6a022c29f87bd1dae0624080c0ed1ff5022e084869f01160404471889f1166523c4754101908a042434f808b0c6a068c00f80192a3e0404a8f86a1208a1d3c54489148e9f1a84822886d067614bc74f874f116e224c33188b311063e923a7c86d01c615f4350856b208a19ec3b090e526521d3c459911d19451d3e44b88910cc61d3a436c49d06da1d8447988ad11491d3e2e48e6a8c6b022c34f810910ba0cf4a478860867b403441d408b8dc21a7c084884510da022c806889f1076547c40d8465067a1d3c54594f51125022e2bc85730c6a21b434f81090d422114461862711d621845a8845111623a5c04588bd0e9e20a2458c69f034604243508845003e006499488b10b92547c080882901c632725a8c84502121a7c43685790ae618d4461862711d61a8485d9329116211742e4951f0d3e068c422801f0032040484088289187230c47588610d422d4474b808b217622f441484510e9d2d46350932923a222c2461c689069a42ac4078f5d01da1c4a436c8c30d3e21142308b51201a21b441d4b51908a118434f886d10c1230e34f88ab108922fe05a81169157118463f486d8a4603b41a48f90902f0394647469f902e21b4084854b0d42007c00c815b21be1a7a43fc53910dd21ee1a58f7890f318bc1a5871090e754648ee486d86aa064c00f801902b652946be48638676198c3744817908a205c43984610212218c455887f0c4e13ac416852327a60b3a431c5c910d6170c2e5929310c5205e08482f30a8a21b443d882d066614d408486a106d6004424e801f003221e49eb928b110205dc0ba946b1c2a300440b810106863584645810d18b922ae0088023003e006480692b090f322ac0c3882d0daa14d41b58d6b0e02)) (q (ReplayFast.packedGroup 6 0x402c9f28b1aa7e31974a0152cb8a7e0ccc96553cfa79e5014502941527e150165029405282b52944818523157a0ccc1799422a80b53d414b81bf29f253dc1a380f90c76359480586291639500e1a18d30a7af0ccc9658ffe8f971db43e553cfa79e4f5c9f8cac106960ccc93a8abea7cb0cec93a53d7a90628129e7d3d7279e240c56093dd866644b29e7d4f5279d4f5e4a88a04a79f0a4c4668a04916f0d2445b53cb86762afa910c1f724e6002491053b986660624291938786924e1a9cfc44f01154e56003876f19b14d4680689d495ef18bc230944a95e71efca0f4af186925472541ced72295287e0658a82937702d40cd44fd89fa2bcc9a88a1e916b0d3ca3e44fd916a2bdc27e8af113762bcc50f8333037e240c896c34b225932fe65f8e351c460adc15c8da9263a33ca7f0cfe127d14e2636d8e138326152c1aa90d51c263a629aec65d0b863f529abc6291f092bd6044904695e726ec45a8a9515ed2a9e1999408916f1f1ca8d48b5a01a2a9a27ecaa709fa240c0e288b489fb13f450f8a7b137522d69c484fd143e22d49ae8af6916b13f450f80e915e60bf445b88b50dad13f64fb8af509fa4d5c57b53899efe2bd227ec1c109fa27ca9b4d40329314d7640289baa6af0d2c36293570c5234529abc33b13754d467b68aa6962718a43158b12a67f07040ad817ca66b14cc808444180c2133c28c844129751da63b48378a653119c91a53279812367c1078e38a64b3d7c37f4dd9840637026c7cf1b22bd35c60df9324910b0bc44424c3d9ae2376461e823d1b1d4c960ad80f920ed45a6045854722d14a8e951911a95ab126c8f08ad4a46f48dc6ff8d89057e383a986cd67059232d291bd2371b2a0acc71452ff8daa0caa974c50506554b6e1b6836f088e022a96cc96d01da271a96ad18f03c54b0e3688580929f14944a746d18a721b443388700a55b19a44ea52a58fca4562951c01b001a036a94fc49b2a054a76007802102a14a5e00a800902a14a5627582ce994f14e481f8ca71f6912f629c84bc99c3329c7d042dd85ba33828afd46722be331a8add43b216742cc15f82c1198d42ce67282c91b293f762d1915a986715948594be18b6a30ca5efcbdf04062f82781cbd915593a8e299855c98a353d436a826b04aa1bfc6d5832b1e36006c6284d3b9fba34ba686c0fb1d4534162b88f0294c7298c3018a6e9a07341468682c50576340a686cd41056e3432698c6d50a764c32684cd091a760a94698529382ba4e22943c6db1ed149ee29b8fa0a4ef185c29d93e4a10f039484351438a6e450a77ed45b1df90ff6238860307f91e561f08794a0bb070c7bf433f8a420cfa689c5231a261d3ca85818701be4172860c2ff221206140ad81c68f3f1b6c1964755816e1d543cf90c1096949d61b1877b0f0649c67bb8f9f1d5549b61a5907b9fd641ea934cca505d148de15282a91b6948ce11b915d032e146248ac24b122948be09d8150a43b137c09b8135030535c661e8245049635c2709c4d11c25486e29c933ea42f19a43dc521385e20d7283ac52f20e9483e6b58f651a713ab6199814b1ffa3ab48cb509186aa4242906c057087a049408152098b1a00cc1ba41038146040a57cc47108f22be28ffc34b0692286a8fcc43d092147be2c5820f1ce94796029820100dd477e0048394a3a3159493a51cf8a76108a8d3c11f23bd4676a1b86b8a2f714dc80851798a6e410a8b5c5990442178a8b0c599044217826d3cde718ce08f46d347b18a4651640cd43fd89f213ec3d883fc95a72b4c2f2474d8e9a130ca7f489ba83a226a8afcd95054e36228abc1ef05d545160af8ca505d902668a28098a29b44fc33b86b8a29309d468f514582ee0ab27f3cfe705d944fe2cb85951f41228ea0e88a2a27b0dac952816b096d44ee006808ea25b148c6becd7d06c53f7e7ef86eca23b0a146e050e58d1e40b42ca86be80ef01dc0be50e192be07044c050df80be4792862d17b06cd3fde29786c30a063d643fe819d1fee1baa6dfc27704fe36fa7f3c2f91c053d2617e8f48977b0d847c5913f0f05077615d82b90f71029605281dd17793e560d78129038d3ce62cb94709cab0f348504e5396be2f1c2528bb89bfb33a43b140a587e602926a9cee7018133a63b68cd899af126c25084d3244131ae1658328987300fc4474ad38b2e0f523d4c5ed0c71010602094548e2b126c250949686130ccc38641dd87ee2eda0d0c5650ace18da052c3f51771026e6e88e6b0412307a03dc019003e03fa02ed27b034210dc02e81af024e029496a8547038e156423e8481052e0a6449d8ad309a20c6c04d835905f21a5c170807b0daa0c240ee822d1f2a05d4139931519ae31aa0eec21f1dca4ba48198d6b02a101ee56981af03420174093927b038e0a6449d809b06b20b8434b82f909a20a5c240847d0ab210dc05292d50a8e146490f830700f64f2c1168ee504ca07740a88d6b0e0619f204dc1af24f6151c21d8127038e1564268843709be0c6c14c8297090211f4525805d25aa1ea434c86950e2a487c18b809b060e005c00c805f00f630e4116827302ee3a24405867f055930e613281dd0bfa3f8a569c1af024e06845258ad328520d62569c1af00ba049c93d81a1038e0a6449d82970ab210ec52580a525aa151c0af90e105f24af496184e11d92127c0a89033043e) (ReplayFast.packedGroup 6 0x1f4c35f85c31dd6430c2288ad09dd7541c1a3868f0db61c6c19983630efa1e043ed86250d1e128c81686bf0cba1a0c2e192870aee193c31c84712432288c0a590749d6f43943e9c2ff05311d367fe874d0fa524464888ea983120ccc8dd4ad18c9e1f843c2951a92231a3c36d871b094624ec754891115a20bfc77589191d6e32a4742c5711d093bae17f94fb05313ade34789190d06538c0e28fd52372178a568c93b0d1e1b6c38d8ea9201a2b44a7d890c922324eca83868f0db61c6c7548625068e1b8419d8ad105de0bfc1af87810c961f6c75b85710aee18e490c8ca912213ade312868f0d06538c7ea85c30bc6193c74b845129e62442568c68f0db61c6c49d902d0d7e1a0c2e192870aee18e46548ad09d5340342b285670c7232a44864c5194323a5c5114be1a4322ab2551cfd717c1117e5ec8ab7155a117c74b8aa295a31a3ca1486252a0e0d1c48c833b06c61e0432587db1222193c2288eb892771a3c2a4815b1de60704a5189f328da120427f850509c206d41e38efd267d1d1e3a384e326ba14a42a987c30fb6520c0e38c5108f22b4482791170c4a0a6432785c31275314680694df12192b462518ad11dd52ede1a38d7c95c3219c432913701ca280a463c1892956452a3a3d35d09461d1c0e388c715a35264829813d06a63d22463c74709464b2c88b904f0d1e0a6414b82ff127652841a194f50d7616bc2ed822b0442125c628866d21823adc94e90031d122cfc13947479f660d5c82783330db650bc347815b05fa0baca128f49283a231c2518873053a0a7ca06925f0d7a43048bf8f0d1dfa446c2cd843d088a3df421088ad0e8e25545708afb08ee0dcc5db474781be1a3c25183411d5213943a389371d162b427d9c15b0d1e064c1aa89511f6621cca1690910f3e094c1a2542d8a924ff4270844528b61962965d2cb125650ae3968a06a84b0d5c0ad85bb24a207dc0de80650a2222b2a0bc65d05114d769ae84e30a52154c3e487850d1e434c1a3951a9dd7138c29485530f921e1477583492a35505628881b4a79314140da535da94a0ccc9139345a01a281a965c33b1589422e04390330286422a913c1892377299c7fe508b94ce06727efc14b0cd62a9c83a877c9dd7281c5138a0a99bf039466f4ea7a3ee178a742c5770c712c7607c9344962b03e47754add8b9a193a55ec46d0c99192e301877d0f021ff43ed92c726ba192a53ac6031fbd299e1a493a4944f138c1a043bb8776284e5098a27205e2af2518c62b01ca5442513ca31144e2a5458e4a27a01a2af2509c3bb157a0eec58a8523004e11b42aa87c90e96284c9dc8a3094272c6c80a8a9912050eee5338e8514ea0eec4818a13140a0704a1a80df144e4e0c27e8e8b0e8a3ddc4a68ac0944f07048dd4a1394ce3a1453a948914090eee53a81c51d4e0eec8df848520da2b721ddca751d4e0eeca1a812b29450eee6fb84fd038a2b745138a350a6a0eec5094ea7a94a281253ad51f12061cb41a4833706762f6453a8abf29ea13f2742ca671d0a403481793d114693a16a8f8a7b12052c165ec84fc95bb28d46fb84fd0a5a28cca79833b1a4612145134adb83123e141b192ab0c4a1df406f8ada94271ebc5094adb9eb250ac9e44a67a596299a546c34701be21ca533cabb14ce2a344818adb004e02dc70480df202a489a56dd00d27a22c62546ca67151a2c6c9134a8d963628ba533c1a30312299c48181c701d22a34013846d1d092a3658b83490e5a2f6419b84fd29ea2a32533cadd03120d2456d8a6705ee3a9a56dcadb09fa06244ba877d1eb24e841478a8c95b725d41a481890ef61dfc76b8791020206a48458b0501be132c7508adb05e63f32a02c35510e54f2625a84fca0bf064c36a85350a8a0d547ec8e131d32134434c921920bd1f169e487c527414f3e7bb884486ff0dfc7824ea79d4e4daa9cac3e70bf94de66b1826b186d4d463038290a5433e7ca21528da82e510a8ddc63b1aca3f8631491ba8af715d42bd86389f0f1a3c91c928c9bab02dc70449f5889e1404289870088bf038c1cc845f09e921362d786be90971724423c39926f118b62758fe0867f3e1c7ff428985fa3d6a0c6c08d2181062e2bd802481d70224950402789fa27d44d093511342057c34982fd004e240c23c80eb12d6064c1a8903b05d65324424884d1a6103ae2a681a3069203840e38dd5023201a474a402793424f3c4d082fd0d26057c4258847069218b44e98521115627549ba83531e921894175829d03d216ec19a922106c6021c884877b0efa1f1c0a887730ffa13ec0c5818d004e0a34144833f0dda03ac9ca48ab86920cd493a462d934240344ea93570662264431688ab13894d464e8935127cb0d2c87453cf92d62c6e0df8f6c8d0b03b434249f589fa4ee49e789f527ca403458d53e5a44e3db40df93d7a9ea0a5a913d2cb146127d69e793e505fa1a4ca0289f49d53050c77e9075226e197491349f585fa1a4c0af85230a9a28cc9eb833b26ea0d4c7a482eb053a16eca4c9221038e021c8198151009227d43df854f0aaa284c2288ea893eb050c7ac87fd14a20cfc14789f4a80b532481d53e5a01a4f5c29d82fd0d2650740af886f03263db41a881bf05d634c636a829705320d0c69881ef065208d47af53d78a4628d4199900b8696524a58dcb1b163a4f5c58f4b1b8696))) (q (q (ReplayFast.packedGroup 6 0x2c62254d3c90ab9052e524814a861318a49de414b86661d1c18484a9147e2ab43a38309095228fc0c48ffd1eb21df4565814b296a2a9c53644a986121d1c0a5902f1595052e1998b1302960d2c27185290ff1052e0a58b1306121d1ca6f8a3e82970ccc58984e30a5221dc58983090e8e052c5138b2515962c6c4ad84e30a5239fc3dc88870f7e19745808f591d5e066c25480ad016a0dc488c8a9a96270c243a38a4916412c0e11a82330b02009434e9260955b1cb44ad4aa386921fe254ccc27206529f6233902a94f30c1418582e694ab021c8194a2394de0baa4ddc2f114a924ee05d89408107020c900491186a2421245fca2314ed1d4e7f5887886130c2445f874714fa29248618f7f29f61144199893b0ea61a4c78f814b0b8614d43708a7902ee05ac54c834706c61df43c08f590fb626ec488865095335034175493b866624c448d8289069224ea53ec30913ee22fa53cc29706860ccc67548bf8e8e22fc524852914f2138c53e814b218129f653e8aa294f33aa451d479385fa056c2a581bf254e1e4c0c79198917f29241848747153222fc0a582fd0d2640540ad835105d61ee432e8f250d7922fe73f87c90e96138c3a38529155a24c40a583331afa1ee445f93f114f12ab6a7c834715470ccc3fc4a9982962b1c19988eb11ce064c0ad869305fa0d4480a8b1b05d6037c4ab901f1a622bf253ec349141929e61a3887312622a6455748bf868e21cc53e893101be11e445f49f989c639fc3e4878506960d940ee87f8918f14ec89847958bba528417f8c308ea70ccc36a90c313ee14d47bf86e102961d4c1a1947b0e0233ac132866d1cee3e4a3a9c14b08a22a2c4dd87530e9222fc06f8a0d0312468c55c847d1d362abc7568aa48eb72a9c4f8470d8a763e9a1a0c34d0e190c261a089f906121d1c524875b0946052c1998795118e29023cac333286a070406f901f16064e0c31d8b131dfa32c23adca4912b90d0668e833b13f21d1c3ad902f0f2a0d043968a78868340bc349833b14460d043be84e506c652848ff4a7986763f7c4f84a6f89c23ceca42479593f21d6c817833b06121d1c48d866b0f291d6e19d89f906121d1c4988a6f141a062481b8a2318b6130c3ad877d154a454ca048ab928662962537c33b20520d1c1b18a230ef92926199814b1a9d26ee19b89bb1515288e0a58a4893f30c2425189f90d260bf478f8a230511295e9e787f6944716540af917f20760ba40e38aa293f31d1c19989f89433464c27049ef838a15148df879382b61a4c17e90532932444c250813d24d11d3635d8f0f0d7d199e7e091bf286a40a446680df068e0ccc5568ab714ae4b5c333921286131d1c251874d14f23fcc69e815f05fa37dc0e294b50306414c7fa8d4d00d2050c1a389ef06122c0c537879315d127be51189ef0f262862852c3331a9f0d2c43a93e306c534f63a68a791fe61d1c251815f05fa37dc0e294b50306414c7fa8069028635341a38d1d067614a469e8189274a06726a6c2fd02be1a4c9b44d3d944a27c43c98a1a985f164c6ad4a7994f21d1c3a68acd1bee0714556834b0c5234f41ac8a0b1a9e4d5c31d81a1065e0cdc24292430aba352c6a691e707ea09546174d3d9bee2ab40e291bf286a18ec55b84571a7929e63a68a791a3b1b1419d887494f31d1c53c81a306b207149ea4a799bee283455791bf286a180c68e8ab88e9b1d1c1998a7922820d243a68f230cd62c8a53cc9f90296429453c90c1a82e1ee253cca79163628e2852d0a5144e2c6c52050a5963628ea4fcc529214a27e45628a79829619ac83a8a78a14b2b1c5138acc9e47062479150858d26057c17e94c905cd29e6404884493f3138c43b49ed84f234b249cc62906961b1468a487786961fe243ac629069634523a3c333244e1d1a3cac3490e991d1e3a38795291240345044795a3860ccc0a58a790f2a071c3a389390a52450473f89170f7e11e4a1188871eb21ec484282f1144243040568371141227b44fc918524ed1e56199814b2386138c3a38a79127214a48a08e7f0f7221d443b87bf0f921f0c32e8f591d5e1e143ed836306ce066c254834705de02b41b88a0902be1a6c9ba865b05d618942dd8795214a28823cac53b1d1a10943ca83e30c71470e3a391c1a01a2b0a53cc333029624e43a391c1250e39fc3dc87bf0f9219747ac87851ffa066c0c3815b0666470c05a8a911baa500c53c52878e8e24e45488ac2a03f02dc80f8e8aa383529449c8747152224b2852c46d214929263359074927340343a391c114922b0a27ace97243224e427a89488f2717343c951bba20e38c28cac33b15912b9623e8487161e1a1457246158b9a0ef2307c6150c1d0cde19b833b151543068929195033537565618dd5155513d6076839908ba13d2342c45d0d09410e2998fd788fa410a7d9c34322b93d3674782a09e073ee43068fe29de70d5474c4eeba1aa0d5426f90949d6f0d540c9832c95a300e461f80d493cb0bc44f24a8382f6352249dc65d0e991f4e17e941d1bf61b5a3a3c7d30e8d1d360c4874c922317fca3d47d38fa60624488900d0d1e1b6c38d8625094624ec81690e50d7e170c9438ad1218611443278a830fa92b4634786db0e36541c1a386830aee18e490c93971e0524ee0c482ef1e991f4e488810b0d1e1b6c38d86252a0e0d1c251893b1d6e) (ReplayFast.packedGroup 6 0x207433b88250112120ca1c8f7d07360f540ac86b709663bd46c748258a46541c1a387f909d227fa40ec81d1402126c29b847f07c23ebc80891d7029a053c0cb92b08ddb0ccc376865d104a541c1a383630efa1ff483a8a6d02863cf4500481f829e238a376c81d14023eac37647e98666148c04382ff103e197433786770fd22094a83834706c61fe43be878309d21ff483a8f9f10d621a453681430aaa44dc507910f1a311fa617f80870666148c2ee90ef11323ad41ec84510aaa1efc7ac87790ffa1fa45004899810e08b414791ab207e476a412c3330ddb542429186ec903f0bfc81647dd893614dc23f83e124f640448eb836b1e091bb61b187f90f0613a47cf940714211a7e3c087830fb63e7c32787ef08c228448518a1c828f020c0a386ed06661a7c7918b228d3f051c04186ed0fba0a2432e82fd02be1a4c19987b91106062424d8349267a2c341b1854725de1df4818818d0d3e1d323eecac5100a2b1a376c333147224e451d414781061ee49a2900d03121a3c199810b158a14bc1a48899113a4cf45339491156606740cf815302ae05541b187dd25de050c0a3877d01ce2a843bc87fd000e1cf4376865d14da4dfc06046ed8a5e3ebc55484690dd91f5e315938e8c93192484187d709ee3eea40ec52308da15543df8f590ef21ff43764819a24a31e47ac84c315e51ee60a580830f72009c291818b0666057c17e8819146611b42aa87bf0f923d643c291252812050ca738a689033062c17e80270a461a4c23685550f7e1ff48688a6c8d3f050c34f47b98296020c0c58693145e0bf43dc8b1716321aec32e88828f730bf40af8b170a5e0624349833306a63d24175829d053e52548459220831b0cec83a418b940a2aec5788abe8107020c4fb814b0316020c85e818c8ee7516c747418da05e063468e8abe831b520c0e0943501be22044818b1f0a5e0cec46b88d9038234841fe877b09fa1e8c81c938315be2c247f09510822b3d643fe8f610969020e08a818b0296020c0c686679e9e12ee0a190a4831b240c333818c880f101ca21418d82b62aec199869306a2405417e80df05d607a41a586290ee62a02041c1150316052c25d80831a3a4f74451815b0936064c2a58825125e1a4c0c64543a83a2062217c34b24e9101e21787c8810712ec24d81930a96056c041889b19763474562869306a2405417e82e709c20bac02f829d053e3cec77b89bb19622bec33b84071d762c2c22080fb09624fb2041c15b0936064c2a58955103e207449586c50d260d4480a82fd09c20bac173805f0b7e0a7477b834b1962197433b85431d761fdc2208f77096236348198083128d12ee48184bb0ccf009c695944289772c5c19d87b8885f1e1454041158316052c3338b1302290fee05b80b515fa500c54b41158666052c0c58667290627bc21788cd08de02dc0ad85232886221c3df87c902863d643bc87fd0e9612d427c84fb07f60dc425d865d0dd62b341a88114919b10bca4188cc90e73cec4dd442f82b6148ca4181930a9610bc43980df128a1a4c1a882fd1e3e3c941754945893622a456688a7155e0e1429b874708f224444a88ab890e72edc439442f8936064c2a5895d128a24c44138829070a14dc3a38693202a252c27080df08c210ba4f7c6672906126c0c9854b11d6239c563869302ce06361a8901509c2018417e903b05d60a7479d8a6f196219dc75d8441096206340c08083194926ee24d83850a6e3aeca43495189c210be1cb85230aaa1ef421787be92231a447de8ebb213d10be3d18879085d23362968abd12b9221622a8c5b239121e624d84f907ba3fdc28c4747a0221b7c75d8fbd2039199e19989030cce25443a380b70a5a2c644818d7d151a3822333c9030cce520c3a38b19158214b405b846f110e510c0b3835102861efc3e48f590e96045617e92b502291ee64818911157e2aec297879b87fa009a333c33b29062c7a1fec0b707fa1e6a0c5c7b90316070c82e8ff31a3a199a0c5c7b9029627bc0c583331376148c0ad88cd037e2c6c6b88f3f01e2022c1a3888506c22ef43bd87830d8a3ddc7cf8ab70aa6130443c488585de221481e49bb86662c6c46681bf1ae23cfc4dd834706c21dec7bb8ac527f62aca698c505030e4f1a658c69305f61aea0c5c87f031521de24d869309c20bec8aa9031074d062e33a88771f56062a4f7ccb109fa27bc58d8d7111762ac23b9c77b051b1dcc1464cb187de009c4f7cb1b15751ee63dc89ef0386188c095943493df052c3dc948313de2b02589c6750a72126c2a581930daa21dc38086fd06860e020c5c49b0a723d3c91e8049029a056c0df80f10a96064c36a8d7101ea14640c583ec8f73520c3dc814b162530c6a0e8dfb05fa40f2589c193162630c40ad88cd037e2c6ca7c8d7101ea03c4914834701162abc4538a59157200941788455029a293c7c08aa498b7440c2aa4c3196362b1a614c14d0281309e02583da96272c6c5604abd88da15543df8f590ef21ff43f44aad84ee37023f4d2c70cba1bb630187e90dd929b619d92c694a3115ca344a498892022a3f4c3f914a20dc43f44a278c062af23dcce930f7121de2a5819318511ee60a5815b037e03c446683ef0a9652943a38b792452064c58d94f71ae203d498b808b0c76347c6b287b9024641323dcc02504f2074c6964747804e)) (q (ReplayFast.packedGroup 6 0x62445b40bb804e2b0a041d34d258d009e01380830176062c0a383c3152a19d41d98333028e14c418c872d28d6257218cc14707660ccc33b865d03120c6414c8df7038a384425a43198a62126c1a483630efa41d40a1903326e21fec18c43c383161a4c05d802702be3b2417e85310936151469c8d6b0d7a053c89f83c1233e0f0a25ac52f06761b840ce818d0eae1df440186e9154e298a1fdc16903da0ba21e1c39107f6178a0a3c6930a62126c0af82fd1d92051c14486750cee0ccc1d98a411a9e050c94581810ff60f0c18cc3192629051e349815f1d92151417e85310936051c32e866f096a050c9458f67030207143fd87f507864c540478545243221da18cc6930a8a0bf40af81810fea37eca0e81951e0a00943a383e5194a1464174831905d512d619d818d0efa353c19d838506c60d1c3ad815f0d260bf4175852f0a8a37eca0e94b512360ff45128eed03de117e4dd881f1e090e167d49506828f0cec349815f1d9215146fd82fd283a14c424d8d391ad6051c35e81430b8644fc75f920f1a9e0e121fdcdfb05fa50740af86930cb626ec7828eed03da0c5c17443859bee246c50d847707f60e8c1c244239d760c942c043fb9236286c4238a2c8317009c05d808303160fec211845f0a861d84199834d03120d041b181430efa3d3c7ac8ab7096a2f822a1c8a9159a229c897445f8a6251ac4978543103644ba211c1890a621a3c3cd95070db63b1489e81470e364534a3588a3068e19bc89b845f125d0fee1fd8423272e192a1c2d383070a14c424d8545029e05ac78287468c972014498442387f60cec0c48337100a4cf455c43fb86760624298868f2a0e1b6c762913d028e1c6c8a6946b068e1cb43378543226e4764493418b90ca219c0c5912f1415062e199818b1272283219bc1c52691062e29885450d1e1e6ca8386db1d8a44f48a6905528d60ccc1a3871b08a218940a3866f14162194486913714962b845018363191e1dec3be83070f4621e42184147a99640b205dc0270106052c05d8147031653ec481834907f60cdca7a8b0487f7062ca7d84228317430c78f85c308a20ccc8068a3506960d8c0c58780828f009c05d808302962814a7d8903028e0ccca098189270a2b0456d8ab0828f53ec48195090d9e1cb41978337239a2c1205dc14b0106009c05d814707f606242a28dfb05fa507436b8a8f163d0fee0a580270176020c1fd814688471cb448143fb869214bc19d81890e5a0d8c481877d038a3d648139052828f28cc19d8147076715143e94147927228d205dc0270106052c50280bb157e201456040bba7962814a84868f0db61c6c3128abf0e5a0d8c32589031bee13f2013c1470106052c33380271e9e050c1d980bb06661bb205dcf4f201a050c1998d4f066619d434982fd0d7a170ca0e8f4f247a01241b581430a721b743a689fd01760bc44f890db0bba17543778e8d14360f8c23987ef0f621f0c05680b50fb6108c48d87d708fe28b21d9c0270d3e0ccc8068f4f02860d043a686d5066619d434982fd0d7a170ca0e81891e9e48f4024837102862a5c1a4874f1ef61df43bf84c309923d643c393a103362bf41fd941b12ae2b8c3ee83b308ba2c323a6c5390cea1a4c17e86bd227e507491e836b1e9e1b741a194030c7a3d942e98e888d3f3d3c0a18333201a353c51d40278e9a1ee401381890a4611b42aa87bf1eb20bf40af83330d3e44940a19053026606023dcc74d004e148c23683330aaa1f243c2900d150228d23a6d00d16322a5451746678106051c0a5874d0f72199c7a781430fe60d3419988188fe7148c3cd8f4f02860ccc8928f590efa1efc553891d0aaa1fbc52c893108c22a948478ab88ccf199c3cd8a0c81770ccc7a78143259e1df43c18f591f3e066c3f780bb1436506c51247b98f36199c563479ba47a3d3c33a849b0a921a3c88b943d205a1ae417f816d1d7e3e623a6cabb277228120c5c7db1a8d051e0c58083028e052c3cd93b9201a148c199874d14821ee448c474d838e40341998d49068a08e43a68b7916f61a4c40e815f05fa414c74a82891e3e53640a1814f09661fcc0f2808f110e355468781fd0ed12076199893912351e6e0c58083028e052c0e38b7b0f36126c349815f1d2a0a2478f84e10cee36923cdc33312061cb4517469f8d3e240a3a6ca330a461e6c481418b8296020c0a3818b0e9a4ee41998083028e052c0c5874d0e5a24aa3a6c333140e148c3a6890d141a1ee61a58d7c8e9b281c29183330d1e1b6c4338a0b10ca24346be9189284611e43f483470f7a1efc3e182ef14021c8c3d187fd0fb60e14312864f0b861af432e866f0dd644dc27b8cdf14051a7e4cb8026821306241b08ab302121dea0a3c0830f721a7c0a346eda24a3d643df941f0692130c63c469fa7721bb4199881d10d63c7c2e182fd283a057c34988250e9a1a7c45087e9028621a2435cf1f05fa057c349849b1cce467c17582e906062ec2412c2890cba021c819915502862094434cd4f1481209683a87bf10121fbc4228a1a903b0ccc291881d13ca0d9c3bd87831eee3e7c2aa87ef08da282c42289ff140221f4851481d810e0ccc50585230fd2280440e85550fde114476a89fe903b1ef47bb884514191a7e85192ef144a27a450e8aa70c4e1a7a3f4c52315791bb68068a0b0db61a3c19987e90dda) (q (ReplayFast.packedGroup 6 0x13647e244b58d6e51ba1fec54726110ee62868ed284e3010413841d780d2075a1a0c48329b902ee05d8880867737f492343199cfa4d920c6c19707ca3f2205dc1c1017602dc0c681c506320cec82a85310682121c3d983b90ec2150c57743b9816e0bcc2914341838202ec0c681c506320cec82a84510666062405b83b9069a0d041b18f7b02861dfc2618d390f2219741799158877302dc57482f305c90cee82a8451016e14c419982f303360b94628431992ba2a5448c418d867614bc05b80bb20aa11440e081c5031a0ff418c84b52746486474b82f3096a0cec298854505ca179c56c43198a5e0cec0e281c1017606341fe83b91d2e0c621dcc33b0a5e02dc35089230d8a0bcc33290c48633070405d80b7067614bc82a845105e6199417290c50d8a286a172c0b70a624d520c6c0b70a624d8429780b712360bcc33282e51e8a13b43fb890f1eee1ecc86b8912817702ec0c681c5125e29ec0e08a0a831b02dc35083188283172427683b8817702dc05d86a106321b6c0e090450a62151424d866512ea1df40c681431a723ca4997914726021a5432a84f5218e4c4478281410a3200941f4863e89eb02dc1798665067602dc1b3877f0f221aa42e4872d13fd02ee05b86a106320cec0e081c5017610fc27a89248177486405b86a10176050c69c91e9228e4c0434a863e887f0d2448643198db64114298854509364dd41a9869b115a057c2dc93e706320a7c794814f02ee0bac0328f050a3217d421f454386660bcc0cd4523816e14c40a5c6a10666066c491414783261b6c80a8ff926e902ee05b866505e60cec0c68a76816f02dc0a58027142502de0138523017619240a38aab159614b405b8333069621d427d93aa81770ccc05d85430c921b5429185310936051c0138acb0c960d2c54081930ef640446938ab48c93150c36a8523017614c43248e130666148c325c147004e1cb4504464982164f5a2a1c147004e46540a380271592150c05d893929122b2a1dac0e50769179e071833b0a5e06241b3877b0efa43ec87f8f5910f2431432e8d308a87148c0a3802714124e5c5644523817614c4a358147004e24b225dc49b1e7a3ca432a9144833702dc238852d06ce1df43c18f59033512d619d852f03120d3444186c50cba34e40a18f4083371d54873819a888b05340ca4147804e052c1dd80bb217a051a1dac62f06962a043a98d150ef6131c27b9336828f0ed40138445147a06240a380bb0a4625648a5875d0f4e2b9482a4445867614bc0a380bb0a62126c01384b503120d2439684bb0d36148c410882312524eac1b1933d02a602b43be89491d923fdc1f0847d0746111499a4523817637dc0a344bb8176009c6fb880512b512d619d8027127212d2222d3af1e09051e25d83b5004e051c19d900d1649051e22280bb076a009c0a38a3d15fe06241a48bd912b24cf419b8b0e828f02ec013814714420624396933d12860cdc57641478a5e051c1fe80bb004e148c48b41478176051c291c34909e9051e29784bb017614c40138a3f0c064dd43128337296a1ebc51585e7028e115c32444f58a5e29d41b184fb0efa3d643fe819d269e4b1a25dc33309760ed4013893926ae28f225dd0bd01750ed6013814b076a0eea25ad00d147d0ed605d802713ee0ed425d8df709ea02ec25d84b51e7a0ed44fb85228977009c05d84b50a6a150c90d928b0ab64c4c8198298876b0ccc01380bb096a27dc9458371097637dc79e864b06960d8c3bd877f0f023ddc3c387db004e1cb450b862920b211dc32784c1098e179c88883b48977009c05d84b513ee14d425d85430c974d5c48b4543a96a1ebc0e29479204512ee1a583630efa3d64013935710ea349451044b5888a02ec01384bb096a37dc2a184f592b6245c367869b031213d22a1c4bb096a111405d8e970a4748648068027147e2b9c58881892296433c34244b5897602ec01384b50a6a51ac806895a896b12ec2228027096a0d1c1a49001147d12d622284bb004e403451f8bd91601111681780ba80ef418c03b44418a8e1a7480e43b388c618bc5a643098c5e22120c5cefb0f0501de0ad81bf01e201da0a3ca2b0732285a05dc18b01760c240a383330a46402a0a3c523004e051c51f4309804e2c8454a8a368177062c05d830908820ccc80a80df06a2009c58d815b088a12d423c83b2896b0d2c7159275052e0d0c4ac44458286353a220c15b0a96052c01383bb11e223bc58d895b08f224743de87bf0f921e8c7ac87850e96344c0c990151536037c7458b010a6e53d4592833b10f253a466f814f029a480c58843098176056c2a580270316052c1dd849b11ba236c5908193163640541a886290696254c725863b0342536c2228e4709c22be434e8537281d02ee0c580bb08820c241998027225a24b2184cd71037e0c22220c02715950f0e1b6836f273d0ece48e87c90f0a1d2ca74431982be3f9c173418b86660c64806818b01750c661aa86db032653140ad9095294a15240a580270776126c18c853910fe146422088ad09c21a541d992af1cee1dcc90d936c87671b6c75b8fb321210c6601394a506320d540ad909501be052c1dd900d21aa1a541d991e90666009c6ea802712b21fa44a143b3a1aa1a5436d900d1cee3adc84882531bf10c6601391c08317148c0c58189270d062e0138a08828f) (ReplayFast.packedGroup 6 0x38d2392ce3b0dde1c943af85430a621c946cf81fd0472095463080311c9e1d9c39f878f0fd230243d788119c6a15646a447e98456428471c8e3107ee179c1d580c50c8238d40498e3d241a323a3afce3b0e4a1bbc3f485428e4b098c7728c611c621c941fb89aa8a8720146048de11c7607f411c8d9f04e6224c3af87630ece38f43b6878f19b2024404b80d5191e011421e8e310a8638d2402cde1043e085c1398dc11b021fee13b8c8e8fd307f411c8251046609546cf8c610062393c3b3873f13e63b142ad87e918121fd4647852326de017471e8dc1050638aa3f4c175264251e464790a101261fa471847f58126043405e47af8f5e1fce08988fe8fe30b348c647e987ee03123eecaad191d1c9610f82210f6d01b60fe8227043a08a410a8c091b3e38e46e08053005618fc3b3872700e201b41d487248d9b0fd41f986cc8faf3c7464747d3887a2cfa3e2c05d1a910a6e11c829a8f7337041428e3c8f6f518471c47b18a6a4bc23d7c47108d223f23c0c63b1c7a1dd631487528ebf09ac71d86411c725034a664563a48a2b5c2348aea81df158c077475988d2250238dc4931c6a4adc38d4105820a1d623adc27f1bc104160828c8f01c203b4480475992d223d408288168eaf4b8c1b1475584fe323a3a9c62b13991cbe92f8dc08e5b264c4de890501b202e4630472b8dda2722297c61f0a5e38ea392c4971c691c6e4a0849315d6119471a46ef926a124471a46cd9c764dcc71846cb8a564ffa351c2191b811a5e314890a8b9f16a45458607138116a630291508b0f38546cf932b0416497c604452f8a5e4d4457d453f93b2180c4de452f8c0a180c5424529a32233aa27ace672a290d7681f8ce0866711fc1f093bb20210c661a7928911150bde3038c7085cf05dc91b429f8c3a17c489941a7827a446a0cfc49b063106760e2888083370c1c18682e6831314cc13482671fad055e27a818282ab3aec38d4149893621ca0a0c697053e40ea05dc62f08b2039489540b78d3a455a058c16325dd01e67738cd8805f0be454c8f66804f0ccc013853f0f921e14a7780b6804f009c03c80b705e60ccc058834d031202dc34480bb1f160d849668c0f11a613c436686cb0ef61df4261815502ae050c32e8811258a3d6435185a9033e161c017809309723aa446488cb0e5502c61a68805031202dc05d88df11c20ccc754875f13f6234c58b84c3028619740588faf15f5039e32e9016804f1d4c07382f900f202ec013834b016e1a2419982f30292071c0a08f66829302dc3448a550283050c60740e78176009c07389ea8213071c6a140e780f202dc17b86890666066a03cc3330212403439681090a5e069c0fe80bb12ae23a44728189016e0d2499e8f7b06c64aac58684c9099605540ab877d0efe039c7ac87910f0e01e458c8529275606740a1814926e21c94571872f1fd2050203cc8eb11ce2954179814d029e3f3403c80f315c5069e05d8a6b016e0bdc05d895703120d245ed835d01da1dec5868ed7034e130c3ac85c30b9e2bd4571452f8212009c05d86ee82131cb43a987550a5e021c05d8349016e0bcc0c4936b0212130c3ac85c30b92411c550475581760d2405b82f3031244e23a9c0bb004e281a396c333004e1cb405d802728551cb605d872d0ddf403451d45578d1218f2013c6ef004d14be05d892a89773a0408a40278ea6009a08ad229276d009e08a94a507ba009a05ac0b5127510c606c853724210456013811507bb08e414b4115963610c2013c75307ba009c58d900d017602dc54b834306660bcc2ab8e14804f0d4458d81930a96403405d8333016e009c4ab8b2305e6199445f852f06ce2c643be849b0ffa045483a86eb2746050c36185371f5e40448f4869709750f761ee94a5086302ec56343dd866602dc17980bb0326152c05b83670ef61df43c087a31d5e1d24563892b0db6501406f8e8b15520f7480d8aba87bb126c29b851920220f74559862b08ca10c23a9c53f0f921e144ba80b68e9f0bdc804474d88ba052e2e4814a8d5742845f2933e8c7b41647a58a808283139c2e490af0281114e0e18fce887f119442543378fe21aaa172d3f506c502ee05b82f3066602ec01383bb06ce1edc80d419ba0b20d2c7c4414b8c4e193c3ea87a31eee2a7205dc6ef0296066c0af80bb0dba403405b90bd0dc214c424d854506660bcc17281892a3e209c414833727461f145458343087e24f48258e89273a18f221fc0bb0dc202dc85e819b02960bcc1728189201a0cdc9d187c515160d0c298951f066611a43578e150efe0be4553891e866f052c0cd900d016e42f417982e52a3e062474b893d0b922982172d00d0a62246c3d78df7066e286c9d184531459052e199872d0336403429880b705e60b940a5419b817602dc298819b2a3e1d341798189217a1b54199855b087e4cf446989270cba11f43d987a48e9b29ec0cdc19b217a14c4a35890c83370ccc298874d016e42f4179819b1401052e0a580b68e9b37dc9eb80ba85cb42f419982e51d2e286a3a3d0590c521dd238dd18b06511bbe9e880b685cb11dc17246ed8a56348a1dcc51507711b5e96d91e28d3f16247fd468581262452333c12b2395192e2698c428c931b6c75b463f805647ba2f3c3f72411047608e8cf08a8700b4780453f8a7e02da013c6a1004d148e0958a4a89eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x302471d806d01ae0ddc14f40d780e2318471d83a90b1e1c6c71840d580be040a038ce3b00da01c4098811f025a38d46478c0901aa096c1318e011bc238e41d882771b82084c76f8e3107b60fc44d540d59b3e035c11c823f1bc2027476d86431c7901c671d806d0a9a036412a82631bc2367c0388d810072201406a8ad1013e1ca471a846f079238e4101872f09690f2671a806d244a0f24718844907e226e423188fe88df23dc237897a80e303641318d9f0472153460480d7005638d432588930ece1c9c4118c8f00a2125c1d480709047036412a8de10cce38f413c8dc11e4a20863208e38896b12d4647481d9506385240dcddf240920663ad8e3c902f0b4c71547f385ae1382394c039025a4bd46f087dd1c721d0439447dd87a218d20e5c4790395192e6cf8c09175e2ec40fe93270402082c6e08e150926125c2da864b0736205c27040d79b3e30245d78bb108a21f7471880450fe607f499382010416035c1e08dc11c2a4ae42da864b1d8e205e16b93168fe71144604802b11261d9c39384790fe6165c408c6471c711fce60490eb075201bc027805100a6323c6e08f251efa469a3eecd9f18122ebc5d883ad07e22d440fe93270402082c6e08e150b6a192c5be81f7059a01947a1918c817b02f423780c48f6f367c6308c09005216741b583a90fae1edc0898e35015e0f2c2c58e388faf367c11e8d911bc11ede63085431b3e00a405e873d0eca1ccc31f8e390f6e323c79291e51b811ede6c88de11b3e3184a29827f03fa08041058e3d1b82385477c85af21e607445f58bf11e4d163e6cf824b181200a4036854d0b1e38d41e58e390c7e1d9c39f87f5191e199c394458f9b3e092c2c78c0900522ebc5d8811307ea190c0638e3d0e7a1d9473a81fd264e08042c385971df216bc6e0864b0d6a3afa3d7c59f04ca37223c0c58d00da15343968641012638f43338c8e8edb09448584757821e17aa16fcbaf176209e46e0827d042e3bdc5968e2b05be3cea3a0c66724be1f72396c0331dc20dd2394c6411c791bbe132837129520f6a057c06d0a9a1bbc71c863f0ece1cfc3fa8c8f0cce3c746a48e3d1bc2017405746ef8a8601b42a68baf1762164c6c88de10dde02f439e8765249607f4100820b1b82385479585b50c961ad48d046ef821604342498c8f087a3c94377472582260fcc926471b9b3e302401983f70bce092c5a88735264e08043a08dc10fea3c9464746618b5e089481a41cb88da072a2f5c3ab0bd518d609a84968bd70fcc2e2c589249916162c283f72971150e04a80930fae378214fc54d092e38d408983f5039711cc499410587620eb471c80d71c6101b614f806d026238d4096811f020a26f45d78bb108d2115c4d889c7214e1404289851507ce150c1358f2f03960f6a2a1c1051c761c0c29f429f853e01b4297c1331a910a7e0368377020a26f46308e3507ea38ec1f98e310b3a14bc0368457138e150c879829e8a8730245d78bb1051e09944c08d9f0402082c6e08e031c2914be2978105136226f40368469026a38d2297c105136226f403684691c6a150c4c9852f0c0e38ec2e290f31c7a04ac6478d910eb517166b985930f6d150e4d88137051e26042e68e390bca3a544d144b584fe38f2082c06d020a0dde09b8d48820b53cc03640b387ea0fdc71a83cd1c6102be13e8e2a80db2ebc082884f137a214c482872d0e3611c411c8e35092e0ea40368981096a0f341e88e311c7216242e285cb13ae150c12b826b04ca37846308d9f015e02cc101820d1b82385492f8e3d0bd607343b7878d0e520ddc3308e3f0d6605cc8204543930226f471d853f07ee190437f8c611c7a4cb492f8dd91b3d12d64c089bd08e238d460484b504d609946308d9f264e04341008c8f1e4a370225acc09130226f45d78bb11c7614fc36a86ff1b5651ec29c8543065618d463082631b3e4c9c10584b51c2918d671d80ad07ee46ec139454384a209549938c61079618d2036c105137a24142388e35092e0234082872d03fa26f448284711c6a08e438d8baf17623024036825704d609946f08c611b3e04343d78d49191e38c40e38f9501fa479c3f9406d820a1cb44de82390e3638ec29f86ff00da318412a82630a8501b61fb8d491c62071c2fb815b00da0602082c105052d1bbea668e3c8d9b30246cf93270402164c6ad8dc0820b0a6411c81fd0e4a095c13582651bc231846cf80950d9a1e0429a853123ce4c1404686ef111e167400490b51c7a45bc13c81051b820d440fd46ef9c624d7c0ed87a90ec638f43b685eb03991b366f085ff03fa2ebc5d886ef0d9a30243d78e310a824dcc004888120aa11443ab8531191e1fce02e921f06521b54985475784fe193413d87568f5f00c404a81db0ec61d9c3b6873f039a1fd406285eb191e0fcc71e843d1c691b360188de1012a07f411582171c7237042c592470ece09dc39f8c8f018a533c21e90550d9a38d2392ce3b0e4a1ebc40287810a06141429a853106561fcc10e822104c6441c7848e151f1a31847188e3f19ba27741fb88968fe720146048de11c7607f411c8d9f04e6224c3b1876d19b2024404b80d5191e0024022935f234d1ebe39283a91c7607f412882551b3e318472787670f1e179c71887af18121e0440887e987ea1fca3c0c7b3020a4e243c047af84560f3471c875f8c8e) (ReplayFast.packedGroup 6 0x191471a418d820604146cf83d1050638f478e8c8f04be45746308145042e49cc2df844f031a38d421581d912f9063609a8294828b38e403683ef18124c9c08680b3076251842068e348207367c1e8828300da0514a67806d0506367c1e881451b8238f478e8102828b164c71e8f251ab6323c8c3808b0eb63cac2da821903a2164c2f98fa324c62df47af865a820b367c141806d07de051471c858b031a37840e48dc104060414630827d879246b4923410587de105420c81051c69072614181c9181238f41e882170ea2083470a827f191e09f440b8b2c839301b41f7863f0ece1cfc3c783c9185607220c6cd9f028a0f441418e3d1e3a323c0c6911c839338c420c8c60831b367c71c858b00da0fbc5d78bb104be290c6308013012200c4062873d0eca39d40fe820d03ee07cc70a85bd05aa29ba0a2c1451bc2533c16f8e3c828b0a0c71e8f1d191e063461a911c800f1e340e4836906f2001c0a2817919d5063603682831b3e0f442f98fa30a763c7464781d30b2638f45d88c0907e608043668dc1230e16d4045818d14850fce3a882850d450f461418e3d00da0fbc11c826b04ae31846f083c90e7a1d9413f94cf191e3c9471c858b0c7e491c60481fd050d0a0e14182391c7a38ec1e883f31bc209146308e011041104e0fe81de87e738ec41084271b8201b470082211dbe1084081812b05290f466cf83d11b8238f471d82830496318411c8103023e0a5a1e8ce3b1b3e38f44108283047238ec11f8de10496318404e82370af215bc2b381d3175e2ec410c8b7d095607dc0b1806529610a0e71e8e3b050620821e4c0311e210f1e12a916c85070a0c1bbce3d06ee08841288f6e850738f471d8283181230d46e08103078b08ac143c12305310a0e6cf8e3d050e318414183c51b810a0e1428283191e1f1471543c59b3e00ac5d78bb11e4a08642da8c8f03ee2df43fa806500c61cf43b28e4f041652c470a85950fe10a1e71e828706ef3784a6782df9e4a1d52143c06d175e2ec412a82871b82190c1418e351c564574209831a850f09547928219191e1d445be820b1c2a0b4c1438e2a820b426c7184103850a323a06ec11d191d02f61e88660816700a4049945321e202fa057cea10c7101c618d8e2a80db01c405787af00e202bc0818c610a86367c06e8e35016602f40828e3900da08f46f08f1d191e043c3ab8e310b3a43cc71e8e9d085614bc480406d817a037471a806d08da2632082c0dd1c6a02cc1d48d9f00e202bc0818c610a86164c9128d911c62378411e8104817b037471a80b30752367c03880af02063184018854300da2ebc5d8823904ae02f46f0873d0eca041471892251c72162c92381fd040608346e08e1524be38f413f8c8f1dee05cc79d41058b220fcc39640dd9b3e01c4057810318c201b42a68451026a18d424983c7020a187c06e88ff11f208f46f08f1d1b22166c539890322ca1f0c3ed92c10c4a27d206ec0711b3e041430f80af00da153431a83cd1c62040c63080dd047a02e46f08d910b3629cc71f84fd1a9212940ba8cea81bb0414057806d0a9a01c431a83c7026a124c22885ff131a0374312864d25421f7a06ec61f1c7a0b7c227945d0a02144c06e861c85bf3c7416f8de0820b02bc036854d00e2095c6f087411c7a0b7c3aa410384d61f3a057c071181202bc2cf826521e638f40818c6106ee38d496d83c50dde38c48838edf0442084c1ec8dc1073a09e408285f31bc10dde03880af04ca40fc1bb8071015e0994036854d096a52a487b41038b3e0994879825b008609bc6f08d1b042636fc64740af981201c40368d9f015e38d40818c610a8611bc71c83c907521edc71885910e4911be60480af1c6a040c630811300e2150c6cf85eb08de38c42ce87d68793164c6ad8d91039637046f082791c7a3e741478f98820702bc038826b01b2047c647810307920f6c022859d01b643cc04e88188793323c71a807100da3e7471e8e9d085611b44dc4103820602be6048d9f005601c41e48c61096a0ea43db8e310b2202bc11c823d0fae46c46f0859b0b263c7471f8e39264e323ca2987310e6e1e2c3a182bf05921a7c334918d1c2a33ac2e88e77059a16ac6e044b580da15341bb849688df00ac933863e879304c413580d8878b3b9471883f3075a26aa082c59f039e4b0c31040b380da02cc239806c820738d4604810500da02ce23689aa811f3bd47184071816614bc0388e3b18c2023c71a83f500da035e23c88fe816738ec0478e351022302405980d70752023c71a807118c2044c71d87e900520fd411081031c623b7c11c8251018e378414fc739012a33a2081c58d0e4a024c64781271a9102ce71d807118c2023c71a83f500da11cc4d5408f80e2318471d806d0a9a040c09a87dd1c7202cc6cf821f007a47f471883f712f6023c1d48781047237242d186ff0b522702047c08f00b23704103881c816701b42a681030fba38e40388c611c76092c14f83a901660f343c08e30853f153431a410386ee040c0388c61181238ec1e283a9053e323c08688ff07ee38c41e481fd1de90f2601494530e621cec30387f4853f0a7c036854d0cce38f471c86411c750f16036854d092d0a7e0818c0900e2318471d806d175e2ec41108f25053e37041e583c51c620fdc4bd82051a923854a4f81710d6a403a081c07118c2)) (q (ReplayFast.packedGroup 6 0x16164b594a71389158e013852709ce198c3f382df2302129c80b86e90d52050c36486c70d1600d42c685c9206620bc2a84543868a009c483896f134a009c19793750c4a453c3bd94a703122722297d375202a18948444523a6c223d220ac36725921df2041c7fd0106105225ac02708de26740e28e948827009c40187850826258a255c2db12cd11be52b8410889f009c817899c8857009c49c89c2882b009c20892c70cd62752041c6030ffa020c1fcc7790ffa0fe2209c34d06c5104630186ca87e71e442e484770d5e4ab435443d18fb219421e4c6c50d124b7c7e943798a5613f21bbc97326c227821b4c027291e23d216fc52726850b6e7cb877b15010a564ef862f1391069601389b7136626d40d289ae85070a0c11f823d18dd04460888c2102263262143cded18a6092c6bc42839b5e0914622411182220434634426b84ca482a061c0c304d50a0616a87f284f7009c428426f804e275a135ce33180a0ebc71641eb959e158a0b0c16126b1078e1b6836f1491076e26981808367166ca3b418d8c263c0a082c10517cd05ce94b912282df08e411b4005804e00120b1c6cf239905161319176823b0ea424b410f80562e744494105985a043463d4103807a4bda02bc05300ad03fe0f081df0ace463a06ec5030e0d031e28190e2807304b401c92ea818b11dc16d40c3818a38bc1d88c02815f030c05740c587560eb460340c38186320c13a8c8481870a0413d8db6817f02f46bf82a7197902f615282bd19a502be6468dbd04ee377204bc3f70e5902460b784e0811f121475340718cde1aea037c54b2a2d01b60b182e88007030c00180c680af00a40374055975a2e9c2528b5c805b0ea41c84007821603fa002c103000a001c3d782650b3e3024a548e39005a07f410481e31b82002492e402d820600140038265295238e43d78c0900da0fbc02a8c610a8600a40168dc100a6015c2068e3502260ec405f90f100dd015e03683ef000a001c13287af295238e402a8c610a8638c4a308589249a042c14b40558f5e30241f784191c0209bc7188e39042630ac6e087890b564962003c103000a01b45d78bb11b3e001c0fe858700aa302492f8dc1040638e42c98da51e661ad40b984e080ab367c2f6806904024c9c3668dc10b5e3c9405740079b3e0014081806d07de001c60480551c6a015c6f0807118c200c411e83c90e7a1d9473a81db0b1638c471c822b079e3e62038d25f1b821fec135811c80af0014081806d175e2ec412b8f1d04be290c01b8c8f18c2024429d8417021e3e9471885eb1c710156002810300da0fbc5d78bb1081a10542088e3118c200dc6f0823d079246b40ed40378bda095c91986d50db6068430d400780d2001c6e080371bc209dc1418c8e806f0014081806d175e2ec40e982571e3a097c521915d191e318400f80a7028a164c2d790cd1f49001e0348103000a17b403685bb0f5218dc1f08007249240340fd4007800a040c2dd87a900da10547db847b18c2323c6178144800b001471d80071c7200dc604875f043e013e09a8298806f38ec0038e390ebe001c71c804f1b8201b40818e3b006e31845d78bb100aa323c049810d0b0a38c4200840b04ee0a040388de080ab040c0368e3b000e38e401b8c61005200141f78baf1762148ca6d876d1bc20ddc39e878d185609d47188e2b0802102c0d987170a31013e03681031c76001c71c803718c200141099251084e323c6f08097021a16140474005800e38e40818d9f000a4c9c101872e800b01b40818e3b000e38e401b8c610062092c1f78e4f0ec61d9c3b5873f079203140638de1000a024c647804f1c6a044c604925f03d63702027c5230fa6536c2db90d4806f00dc6cf804304c6104c01b8d9f04c607246f0804f1812497c6e0827701b9013e01b8d9f04c6010c1f7802d1b8207246f082771a36323a016c0690b76084c0fb8edf009e38c4a308c2b005a1cd439b818d00dd00de0e48de1047e00dc604925f1b8207246f08277191e015c8d3843d0ebd00de1f7863f0ece1e3c6158e310c8e103c71a40079c76040c03685af020a370416f8c61006e001c8b580bd020607f42cc83791bc2091404a806d07de00a403c8376800f00dc0fe8103020a370416f8d9f040230240038de104e609dc64781230529001e0828dc1006e367c1008c0900da040c16f8c61006238ec125858703fa16bc1f78b3f050e323c75080550126178c06285970e7a001c718403780da040c0828dc105be31842d78e3b006e367c2cc822122d60de46f08369017b302405e83cf08410da603683ef00a600a41b4873d06ed0de612885f925a90dde04a824501890da61d4878d0e66179c8558e31079638d201bc06d020604146e082df18c216bc71d83ef049600c472787670e7e0f2406380c51bc2024c59f8c8f087a45e471a8421022648ec6044007806e001a16fc1c91bc21fec0e482831bc10a1611482988507352402e82751c5507262fc83c6820b040c2d78baf176208645c181f700ca018ca5881a10d3629ba081ce3d0506040c6e08285191e3c74a674103820a38e414181030f5e099403683ef042609bc76f8c611c6251842a18589249a06360858294820b0ddc081c2831c7a01b46cf8105020638e40c68c8f1e3a07220c6c7b91c7a040c71c8d9f020a0a0c036818d0393378411e8c61082a) (ReplayFast.packedGroup 6 0x67c02d900d11f6038c01a805b034a4034197899d134e258c4d2852b2a0e0d1ca088a74834b4034a4189a481c70f74071819f8dc21612071c05b201a00d4197939105e610544d34083a02a3d3202dc027010653ec0cf89a900b6038c041419f80b6020c01a832f1952038c1a589a7096a021c2b140e3a8d613fc0e291b90a8a3c7c144815f296a53b206ccbbb17920fdc5a4408381060d0c14b408381c60cbc041890908de242a041c0e3065e03640cf89e1034a25cc041933a834b27843018035294627cc2408531136e275435583731cae09a430f419f81b2038c02d8035065e067c0d2832f08e2104430187ff08261f6c87a8f1e834b151419794a3205250d40ad89f3068e10ec27f84e10d0e41e440487fd0821067e2c394a3286a27cc24091f90a624ea43558d5c81b3038c06c855113c1036619780e300b6036401a844f0dda150a06cc9cb01b2189ca1a80df00ea170c78f89a68297080c5fd40e381c600d44e1803511fe27dc19784aa81c70cbc01a842b01c5016e013832f006a016c0a5890729f626fc4ee81a513bd052e02d8035065e076412794fb065e00d402d81d9049e067c0ce83790296547c4b9414b838a46e4039814a849f23fc47a890b069a1a241b482f3121214d486184510b7a3e2c1b089030daa13ec27884f70efa234c3bc865d1ad64d2c37e41d980b600d419781d91fe626a4a3681c311024174127846f1339093e4da89e11382274c1798fc283b300d447f890b13ee2424a808f72834b32a4395419f9212547c2c740e3806a2702048ccb52a56359a02dc05b021600d42a2802713be26fc048853513ee430c4b780e313a21d844e486d5068612040cf87a5132a1bdca9182f681c7009c4fb896f069a430c0858035137e0cbc3b0836313921df41a184810ee23abc4ca89b3129e465ca9186070592093a048c05b004e277c2cc8035004e26fc197846e80b7016c04880e3004e415444081c112e60bcc0d289b709da00d49d185310a8a0cbc36a83430f4a2b544cc8ca70cba02e4179802718ba0cdc623817b02ee46f40ec9033130d0696370803527461144013832f090227341b383df0ef61df487d877909e64d4c2c240e38122009c02d888103820dda048c05b01c602443708881038214c401a85450daa0d0c3d28ad51516197437b81a501720bda0d2c02712ce06261798ecc81231b8444081c10a62415401a85450902024436a834315aa2a2c05c860718e21bdca658d6b18ea31741e5917c81c7016c0718881038200d40c481a50a56052c1a68f728297009c0a58964834b009c4d5896709da3f920c4c88103820cbc16d858e81c722040e090550902036401a832f089e0d3483d40d9804e17442c7405b804e00d402d80d9274627544db80e308d60d0c4cc80b90cd2181c1ff40e3806a4e8c01389b713aa4eb44f040d981c627dc370810b006a0cbc1a180d91516062416d842c83131a240c480b921ba139c32e858a8313009c2de896681c70cbc02d80e2829713b41e440e3950e069202dc027006a016c9d189d50a4a052c370853513ee1ecc4b989cd07be038c3d085848297009c02d89d513c2198c01a93a3065e4b1c80b8801130e26a43da8a9326e1024601389670ec226e202dc32f0aad00d601380910a6651ac80688fb0122403490c899f0122016c01a85330ab61144197814b0ef640341c289a4812314cca3593d700b614cca35832f01224d5c485409180b6486419781890122272a0c4c32f0ec2453c3bd8753294d016e01a92190a66156c22889f328d63a5c19782df12de25a402d868f050e0e64a839429068e1894072843327321eaa02dc969076a25ca01ac0270a66156c228921913e651ac74b832f006a016c80682f306ce1dec47d900d133e052e83491f5294d016e16f843f050d00d601a86e10a66156c228921913e651ac74b814b29ea2a2c02d88fd12021d34485405b85e64b3c3bf879107e61a243b08fcd135900d635085330ab6114490c8ec513e651ac74b83ef065e179c80682f3134e062401a805b0a45179e0a585e712120da448545e785e60d9c3bd877f1eee179c9b383f387e626da2f3cf770f4626d44e58a9d13c110fe21f89688ba31d844e545bd85e60d344f394b68b57277c2d4d00d1349166601389dc8b23009c4e5458f804e25c22c5c2f3066d149e01389a486f3149c1bc458982be0be40bf458785b625c22c2c3431515158e36280270ac61bb4208897d10060bc47d84563804e26e44bd862705e23e24387444f804e113c4e185519eba2732227c551089e211404188088aa3009c4b386ed12d1020e23880828a87009c4dc89cd08e2020c1a691d4812324e44e6405b82ea151424d91e9251615c434a805b0121052e4b9896902962592291c0271341129e0138840885b009c4b542df804e23d2143c02712c90a0e01388fc81e70a0c14340b181e602c20c4c6e1004e150c29183ef004e0cbc0c482f306ce1dec3be877f0ffa1e4401a86650dd21aa42e185c90c820b7c96985870b090b7e013899a806b0d9c3bf87910efa1ff475780270a4e139c33187e705be460425386e90d521b24363868b006a163441b85c90aa10626179869b0dc2057c9ba8625068a0fbc013832f06ce1dec3be877f0f463abc3fe87910ac6199496e86e90d52170c2e48647031216147648397085a26b42c3c4872715))) (q (q (ReplayFast.packedGroup 6 0x17040f880250a16141c25b803902463cd405544b7970e2f141078b3287f71a740af802f0a72126c1fd86f30dee12dc40584cd261e1382266c15f005e14e426a85bf00ce0c1c0bb834301a61d4225bc69d07f61bdc0af85750ae600bc24d840709c20e9425b814d0966009450f9142896f057c24d869d0aea15cc1fd86f7080e13841d2802f085621b409791cf07ca029a233c02712bd10ae09a81372041101e2838b7b026e04bc8e743fb8a721b1c0af869d0aca00bc25c8fa1029a3d941f6831f96f605dc18f43ed8aea15cc29c849b09c20e9401283e521b23c14849438182ee2dea18fcba317a60afc5c343078d3a075e175830305d1029e222802480cf126c0af84411ef21a742ba85732096138428c880b074a029c802402f82be14e424d814f103e431c8fd802f03ae019c22090c3000a07ac6d482c319e5019e007814f085612e4338801100ce14e401786c883af019c017814f097219c421585390022003c364849b02be14e497290c7103e110424781c50921051e0eb8c1480cf14e40af870705f24b945fc853902be1c1c17c814f1e9e431c40f900d00ce02be2af8751132626344ca8999060e262a033c14f0a72057c383802f028e47ec972800f28c60b2c166806703260c7c0e38127066202ba183c51f08ce315a017c1470a72057c383814f001e00bc1a8819300cd00be0a784b90a72057c3838343201a00d432e82ef1e9e478440f802f004e25b44eb8ecd13b50b865eb8c47041e31b20a3c539218e207c2a38545091e07ac5df40678a72431c40f800b001212dc1b5921b0dba1b540af849b253e019c2c0842307ce0b4426640678ade11041f6402f8e1e051c033854d06061b5429c830722d216f40e38445194e126c0af85a7253e041c0998137052600bc17c814f07f6136c34e82e1045a177c1ea85f707021bf21fdc49b07f64af417480251e760fac20345bd8936057c3498675247a3d3c17e86bd00920ba486d85a714dd019e3878067028d09b617882f31305019e2a681c7201a11142de85a704da065c1868133024e0a4c01782f9029e404ca6b80670049169e653815f09ae169c25c817714f21c9e93e8b868b4f1bdc1f4cb8716562d2a136c6d5298a15340e3900d0b7a111436e8ca702be4a7c1f4826d0dee04dc1498891005e0be405b81eb029e12cc20383eb1e2509b636a85390936057c25c8fa1029e09b4203856520960e42136c539093609b2203c6dd0daa041c2c043e98a72126c1f3844107d2160433c913f276a169c90d8049268d051e29c849b065e009c4c684071332051c4b08353004e413c4ca82f309d64f149024407804e26341bc89611636101c47c470f865e3db43878027131a258428f87270e524f844cc4729804e413c4ca82f300e6508c47c47279eda009c4b0834706a6266416d837711f2484ca10470f8daa329c0838d0f186e1c3c11e8d911a591c9633a82888e470fdc3b4471ba01a26622fec63b0bf91c5e15f8d668e1f343c6b1824b186d05262a5819302911c1e0a793768467065c11992fe8cb719bc32d46ef916a23420e5c4731335031606281cb0eb224da05eccd1017a0ae41518cb88ddb1a4442646e981c203944b440978b1a025a36fc53926611b3603d83c28d97056478d46c98da647aa363cef523f64bdc7d046b5804e23ea357c027120d1aae73381f48d4f22d423c911e841736ec5fd820b1ad91a8e0ff8bf68d3f4a5c0c046959b5a38941058c188d1718a46a38889219119ae96b950d298d19860fa8b7d262e1594348919c8cb3307c60884a517b9192e7f190d28c43270c30189e08c3b15a4150461b83ea07cc2b880150541185600f80130016006c2f9460780f63e422a1c6930a8517ce8f892f88b7b3e4409485bc883f107412f841e8bd7005489d45e798961c8a2a8d0d50d323bcc80694a506aa064c59f85510f3d1746353905b215116f62b985790c6e4b6a2d6c06b0c2912ee17e8806849f064c0ad81bf01e22c6c81e80f5097503ee0ad854b202a0bf43498351088a03f407d82eb004a093c0a794f0876703941d9458b8b863c7a2c3c5150895113e2a784730b9a4f4a0ddc1bb1aae392a21fc15b037e03c42a5844f1bf610fa2c2cd6f1a6d158e2a58b2d282a4c5a2abc49b22f515463b986588a87093c17545338a762c5426790108a4b337470a40b3821a02ca272c4e51fa1139e1a58746898b00d471c41e3a62639520b4c0351c2905960f18164818b042c06240bd856e02f2014c0290fe9019e0b48066885719e421544b58382440201cc217007101c63468070895700d4a22446f83a62c0a235c4d11221114e0df907e8613147c184444f82be30c221fd41d0f250c9636f83248877091465141478a96051a219c2010b5910ae1c584bc851703941454379869a0de21bbc34d06ed10561a594b2882714745514411804e21521ffc02713450fce013897287931fdc9388800876b31541258d7a870b009c4b6437986c60dde3bd84c51dae3ddc27984f125210da601389e0867f3db44b74337804e26a217bc1d322e61eea127c49b14dd0766230862b1d3d0696074896c833f0cfc1b340d381a6358a01ac0270069038e67f91b280b7089c35f403581c653ec01a805b01c640342298345134e2674301819f134a3e1c147826129e62fb44bb81351b6237341008c1a833f547c4b140e387ba) (ReplayFast.packedGroup 6 0x9c42e88430cca180c33e8e6e80330e446c98011804e15f41c8856b04e619ec2b9823710b200442ef92231cd500461c880110116120485d401188220cec27580270236004431280191086206c5134019804e0d02008c02704e621741e192db072209cc2b5811b0af2186419d857d0cf6022c2b9801101f2120c09485df00e6339c331887080230e44139841104860cec2b5811b0af21864013857d0cf60044011801f00323dd41e1807b09d64b6c22882cf0f7a3ddc3318e6f0c06211477988bc8677046c208839104e6022c1b585790ad6233c47688b909c6186482492050c061ef43e18e571eee1f6c1b98845144e22bc478862509063bcc366411b8af215ac139811b0bfe0e4420882430afa19ec0458573004e08dc19d847f25b60cf431b433b84aa022c1e484792152399423d883e84ab0e440138858848709cc28e852111a9046e08d8027046f09cc1c880110046007c00c885d10b2198c7ba411b872209cc2be856b0cf639bc11b825504720dac72d858d07de10441218df302360a64133826103fa31d46da809506750956045836b08fe4e3208dcdf304720dac72d8e6f072215cc1e4829903fa046c1319161043e31d47358c1f087630aa08dc36b1cb60e442b9856b049236d40568b510ed20ea423a91650bbe1f24735874b0235090e1c882730afa15ac33d8e6f046e08e41b58e5b07de1044045857304a6094412a8db508425004228847f08f6146c14c85df03fa39ac5a8876925360ebc8b28c1f0f7e089c7578e29249e126211bc39104e615f42b5867b0af2007c03f83451c7e090c11b8df286832174139c02706da0d0413980110046007c00c88611eea20b442a8863102a0e4442c80731242189496d812907850db61398c170c0e0d061a0889508210d0613980110046007c00c802710c23dd41c8802710b213ac73f87c10f220d02139c37f004e0db41b7849d2552210c01180190022007c7ba88551cfe1f0c3ed808b0a3a0e4442c836b0afa15ac236883b1a224054312868101be10f407c864d0cd209cc1fb8e5086ff0db4013885500460064008801f1eea39fc3e48785105a0e449f5885886db022c1c884450956197401a80270d9e0044011836d003e006442c8f75107e2c1c421837f1d86473468d44458a6a1eca203c02710c10fee1d58c0c8793009c40a4391804e022c2a38dfb11890e0679686be86ff022c1b5836f2a0909ce40a8f5110a90926139824900fd0b96172938686fb0ddc1a68ea486c30ddc1a6836086cf519468743418d123fba14bc4e30a3a0a462a987c90f0a11146be418b866a385203fc027131201fc1a5871a816311840c5836680ff01fc4c98a8b0dc200d414b80b10916187c2e783351c7502c603f899301622a2c01a83351c6902c603f899315160fec4cc80b112c20cd49ab40b1852e070c8df8a7f08ba263a03fc07f080e26540588291068226644c483c90a420e421a0c07f080e2654058834508a20a5c41a88330db611844c7846d08e626344c583e122663a848eb90b106fe0ca41a989888163114414b88351066118423684730162263c4c6898b12c214ec1f091332836475c1a0862507020dfc1be89211ed62662203c07f052e118c4b0807308c211b4239898f131a262c0938ea081630a5c230846d08e6263c4c68fcb131501fe2038297106a20cc4c4846312c231fc4c7846f09c613ac2748381132a262c34980b109060e6c03f90b888df4a3c1184463852e06fc63b444583ba0d92215c6c50f99101e4cc83fba01a26221f6d3f31d221c4a1d9c46306960ecc27884ef210e131c38543918522505c7a24381804e2642170c69b02be0b82183c02710b6215c970882a85c30d4c9f34293804e26f2100c027137107c629c933883df25e44be89830e9a261a057c0271061029e0e9918a8073057c29c849b0072412c284850b014e0be41498343015e095ca3d40af86520b2c97f40a78072029c653829303de02342eb822c814f00bc01c849b02be412c2848445015e142c1ce869d0ae615c42b28539014e0b649298ba30b82175c9298bcf0d8e0a645c3808916522992057c69d0ae6057c05b82eb03e20a4c1a185f280cf30641008dca8073019c01c8298814f0d0c23792fe80cf00e40af80af05f202dc0f78067014e087c0e383071a92037668782b71a8502be17c815f06a202da053c2f9226a017480a81c680cf019c0af80390936110429c947b0c2e12448614067852e00e634e815f093600e414782f903de02dc04392b3194e0ba4093822d062a467c2d78b55179d00e60338f4f015e00bc29c880b00721a740af80a70e06312c21580dc815f04bc096902280cf00e429c928100ce029e30b829280cf14e4a35814d0072126c0af84410d3a15d42b98565005e0e448e88d91091e07ac7d08bbf0de213841d285f31e0a4bfc1658cbe80731c942f2853902be1a74017849b007216ec2dc84e1014e019c25c86f7080d029e0af880b00cf0e04183403980ce111401c406780ce12e437b802f0a72202c2ba8573074a10ac05380cb07ca473a033c3fb0d3a3ee439280350a721b1c0af85750ae6126c017814d007213541d285bf004a0c1c0bc83ed0de61bdc2598e7d22860d0c03380af15120b8412283b487db05340af869d0aca00bc29c8fa107da3d9201cc3fb0d3a14e4363815f0aea15cc017849b09c2)) (q (ReplayFast.packedGroup 6 0x9c197836113bd03c601389b28197160c21240c7864a1b32001c0270006189458e87748007000c74980c713b61484065847f01f24ccc1f08b15173616e44db863708e6113c2f68e61130e181414740cb8c7627342308e63026e3592063c003039e064c0ad80cb0a424f3c3d687bd0a9e06fc07a81b501e2037c07c863b018e04a439d89af1cc6049408a41298912428c3998e6281973a4c1a580cb06a2268a065c1bd024e06ea063cd33135a3e040a18ed880073a4c063802713b22784001851b0a6e27e44e94003839e032c063802713c218a40e7812918e6000c1a28e3d049a0904736825d1be1000e4f0862918e6042c1f7826504a2000c736829f1be104a631d81a11a0a2c549cd83a104661602063c12904c2031a094c02702520fbc12f86d5032606c42998583021642dc5ea863b0eea31cc6f88e591cd2534c04a85c484bf0cc400240c78b9e034438780c7051e3bd20d8c6d32336294a065c0cb019e15cc39841298b7e14ec33186d503264aa429984d30c7604a43808703175e183412f8bcd16c62d240cc87748253198c1828583212a06c4094841e8e7b1cec4e3845d13611cee239846113591ce63288ddf04611cce23089c48e63064ca56472f8ae606d2396c0270ee915f62be8ec688b3316461282b518e908e611c845886ff08e41bf4273847209ca119c2391e0d01fe119807e83e307c403f45bb8b7601fa053c0a700fd185630a807e81ff08e407f416382c601fa395c2391cf10d7611c835c8e5308e490a471b847242fa218c239086105560aa807e8b03160403f4717a6f201fa0c6c18d00fd1c4e11c8a428e1f473403f470b84724a8a36fc23926051b4e11c8fdc8d9b08e491946c98472329a351cf2700fd0bd611c82f48d3b08e47b7469584723cba33dc2391e2919a611c90f28cc708e48ae464b847246a20f3c23903cd187e11c931a8c2f08e48d845098a1201fa309c239257d183e11c920a8c1b08e48d546078c1a01fa2f9c2391cf50996132807e84d309a403f426184c201fa1a1c34300fd098e131807e84cf099c03f425984b201fa128c25100fd095e12b807e846b08d403f425384a601fa0f0c23903c1077e11c81de81b708e406d45df8c2601fa1a2c23906890a3e147807e8193032403f40cd819a01fa2e7c61700fd16fea7a807e8ab753ac2ad45b18b6201fa068c0d100fd116685f8041219614dc73e40bb88b202ec26390868323064401245bd8afa1af21bfc12d1dd109ce76f920b242a0dfa08dc11b054e09ca0a4c5f90889004600881488b77004436f45b180221b22053c011014d01de008807681f7004407d45a78022480a2c6c0110c95093e008824e85ef004417b433380220cca036c01100d901be008806e88bf004422f41558022055208ac0110229108e00884228b030044307446b802211aa0c6c011031915fe00893248afb00447de45798022400a2bac011118d15ce008907c88a70044229456b80223c4a2afc0111f9114fe0088d068a13004498c44ef802244da26ac0110da513360088f5e893b00443f1449980223f8a248c0111d7511be00887ba88c70044746444580221602012c01100490ed67ed93df047e0ed219fc33f134910ee4bc90a312f51076269818288231a54208820d041e3002208d0251b29055e008812d019e055a203c425026210721bfc0c7257d0abe1bf82ae8793009c4b343c3804e14fa1c8c3a90bc50dfe0b58d0286e7031491f40eb81d606040ac815f1e350dbe178897686db00d4197895f130e26147c1898086d72e8c5c382a517290d061348344867b350c19dc7171a1d0c8e8a48d50860f36d411e8c7485cf31b46d6823d1bd5082e73b92368363477445981b11d0d081610588c3040a1a8a11dcd0f047634b216ec2b51a810ab667b82a71c1509ce65b8cc3048a308a08dc11b05620af46c1823f1ba5046e16e823f199a0a9466540bf96fe2e0428c4021806a3e6a00ecddb1c4e091462e4017847a3652007c11b004e02fc007801726c220aa00bc87b004e068c00b400f804e003a00bc1d303aa09cc42f400f8042003c00e8017055a317a139c649105502fe05f82ec836734b4687823d186d02fe05f81b3004e046c42b882b004e074c0ea82730c92217a139c2f303a6075436a819325fe0cb4197834714b506ce013811b039e0754173827310ae0bcc0d98839201a217c1be8307065e197404c41b385e6009c0e781d50366217c1be8d01060d06ce01381b2860f13ac1a692a485cf046c05f802710ae21241798f530d1206cc42f4273839e075433a8f4f05ce09ca176c02710b50b860af82ec859f009c41542ada83a215a139c1cf03aa09566878d370566359a121cedd27d108de01388568237009c08d81b385c220e208dc237036609ec08d80271056090c139825510ad09ce01a81cf03aa0bcc7df8ecc84ab00d40e781d528c6463433a929c8487009c183941d1071046e0e08881006a073c010800f03aa054408d82ac846f009c42f41b383a6075413d8035068e0c8a0c4c8f3116102fea0e8027107102f605e80be823715fc2b68f7f0d05022e15b82a31b1101eea01807e804715948fb401f8022074c8b9401980221bfc0d985350b610046013801f0022006429c886f1059007e013833d080e004400c853904aa0dac7d0865d031100662b580190af2186412a83910afa) (q (ReplayFast.packedGroup 6 0x99430f80550f5e076a04bc055012e1ebc0ed80970c3e099204bc49b09422dbc24d804f1dc6015404b84ff03ca143c0cc87031e11077e0138287136e24844d84199893612845b781990a22143c0ef90b7049a168c77f832a83bf01540ed419980aa01040ed8c4904c5025e02a90b703b5015602a821d0e52098a02ac21d04d601541308fc7216e0bd434e809703be127c25084cf09a2134c0cc830b06060a841668b8b167a09d459c40978936013c771849f09422ee404b8b2f1ca62f0415082cd075e2e241048a5e83bf015410e826103be002c6ce8567048a05bc5c54055843a09ac24d84a105722dbc02a42b98a1e13fc2d1873280ab143427f849b009e3b8c10e826b084a1444287849f0942093402a82a104a231aa126c4ff0a22126c0278ee30a1e143421280550499013e02782b90577160c13042b98936013c2d2849f05760ae4341804f0936441c287870e85770aec027821d1de90aee5d0800505762f4215cc583009d0936128832a80ab143c27f8705004e129402a8e53057209345a344a5893613f44e9860906722ea215cc0551ca6093459a84a51681079602a81e516c20ae45cf41e585760b1c5ad4199966a2d1c15a8b3a812f2d7c5e382b51721013e24d84a116de1cec267804f07ae0f545ea822104c209441328b8b012e04dc14c409787522cdc5ba8b7116da2d5c04a8199012d013e10f84cf03ca013c1e9473b899e38041318c4907ad1cce38194368173088435f40b5816a26f405c89048e63009c4ef4725970a2e1c28c47199b2a36d4296c6a51b5914ae296852b13b10dbe1d8836f1c35032e3318713019515ce74388a50ae5187601a8535250107860ef81e1001a1872389c7130016338a11dc23b1a9111561078b84821f0f7c22a834901da043c0d5910d09924fda38acd4b149631f2376d37b1d56130c84e46eba22e40b4376863109991b6628f949a8da7116c9158d8c8a671b6429946cd89d229f213ec23d04f916f600785bc8b5b11dc2d6452785e6149a365c67b04d105260e9814880ff0d0c03f42d185a2464a0eac1d50caa11120aad1f102a911ae26b846a8c5f0d2c84343ed81da18bc1f645c589aa1c0a2d4cf790641162628192e88b0b070c19f4581804e26b22bac0271369153e01385a889eb009c4ef890714e225ba20fc34907d70d2c1f9436d98b20a9c61241498b5e0522111c2232a59086e0138976833708e4a9040c78622031a087ced70f7a1d743d39207097e41aa081c02706d902ae029810e80b305fc17e815f01561a4c0eb8103226a414c02c803b28aa153c53741038d26057c17e81d702fe00d40e38133030204dc78f84f524de0e7c00a8f0d07a902ae98e810303010166187829d0caa1a4c17e815f0336075c53c800f226a414ca4c8059007612c438a8677004a086c283826724b602aa10dc5191e760fac222417f883e05fc17f821b1e3e155e78d919129c1154e01380b112c5153e5b38b6b054a2da210dc261083e14f20bfc41f0baa1adc2ee916b0a7a1adc358817f2322057c89a821b03ad05fe35b817f0b121b2a29ec5851a8514ce2a485f5222910e63498718883f00d414781c68827379c62783f71bc50eae17f86bc86fb05ec1214379893250a21b7c3af07562ffa1b0c6f703110d7e6d68cf5059239aa0dbcd7b199e0b246f9413f827e0c3418181b6864b009c058895e85cb0b94a2742b39b6638341598e7085cb2e141598bd0853f151c21c4279972a2e1c1598bd284db359469682791a3d097e0a7804c846705dc12a4189831236241198e0e84bb39346d082c919d9090e9868d0e848336a473282c919e508ce1648cda8397143c9fe832c837b11b423082008377009c39e4187816200d40dd818708ba28520ddc47308c228420c3c035016228a2092cb6716b20ac45b440f5804e09b2073c6c9127d02c601a80b30162009c197900d26ae276a059c0b1201a06ec013832f01664d5c4f040b3816602c40738693004e0cbc1bc834906c61e0c7cf8e7f0fde27544db867528fd039e0738027065e0de44c340e7816202cc0dd8027065e0bc41b089e1024a1e0c7cf8e7f0e4a2752059c0270166061c07a81bb030e06f436a80b30162009c007832f09d60df44c381250f063e7c73f855313aa147c01c86dd2746041c0738574837b009c197859906fa2782059c0b1201a02c417c81fd0376068c0138035065e06f417984eb06fa350c4f081c70686021c9678c010f062a8c093812f1f3e147c6458c5d0fde02ca0dec027065e0de44ef41bb8162009c19781bb201a4d840e589de81eb260c17880f4837702c417e86930a420cbc1a4938706c613ec3be87fd21a21baa0c3d00d01630d2401381bd134e08cc36d803507fe148419781bb12ee0dbca048f8f01621fe43e389a1133e130c0c385572682180c4ce41bb804e06f44d381bb04660bfc01a83ff0a420cbc120865d05c909060138f21133613a45514233806a0ffc013832f1352072e1a49274837b06ec01a83ff004e0cbc0de8379135106f601a83ff004e0cbc3cd89a109c6104a0ddc027006a0cbc0dd83ff134a13ac17981bd09960d2429e835e837b0bcc01a83ff09d6009c007832f1ea626841a48aa306be147c3c1899d1f3e428c0e5944c8377009c01a832f07fe269447d81b189d60bcc1214129806a0ffa092c32f281104560a6802481eb) (ReplayFast.packedGroup 6 0xd14134805b01d639dc2b485710aee1a342f186bb02ee05b4820863910da2dec8d040eb817e0c0c12e830b036e0a2402d861b04ea33246b682c91ba1031e01a81c7048502fe043834504c1029601980951b0e0fdc6a9408780b61f441a1406581620faa02dc2ff00ca016c3608f55030208948ad405b80ca079417f803500e2016c884838103b613640ad822102fe071c1a2812f0df21bdc37980c701d5016e032807105fe00d403480870456023402d90b7038e3c7c268868d0d1e00448af8193061e0a841818e8f0ee604a406f8479023248fc3a484970f86404428d855480e30bfca618bee80cb029403881e505fe003c05f8f1f1ee21afc8c884df09a2135c3478345051e0984133817f004e064c062822d03f6437c00a817300ca3c34258849d07ae1e7408840c582ea14f205fc0a500e2003c0f285db09221ac410c865d02860bfc1978345051e05fc129819302b6046c0eb8011004e4644094832d08f241941a380bf13a63d8c4ea40bf84560bfc0528071068a05fc8808253001e07942ed849103260864358815b03ae4644196805d023600d4013854b04ce0a3c2ee8a5d04420d0412f814d0962127466286d70221029617f82890d761b043468221041501c617f80350cea1be437b86f302ae0294288850b0a2a04ec1868f0d02a210940238795018a01c405f8cc4818b1be437b80a50a2a0bfc33a86f302ae04ec786842502a2011c3ca850b0a2200d406280bf86d60a3a038c50b0a2202fc14780c700e102fe17f8193053d029637c82ff0cea1bcc0ab86f703ca003c26680a507c6109452e80492942515494c40a58df20bfc33a86f302ae4a5c33986f703ca003c266865d028600d42fb879507f6088411586b1014a0e9c24781eb09fe0eb405f8f470a660c0c5c782a5173102962a383e70a3210740528137198902962678449014a049c14984fd018a419227fc79503ca00d41d3848f03d60eb444882530bf90eb628685070bf613841d6815b02fd0fee3ca86f905fe19d437981570ce61bdc0f2800f099a00d435f84d109ae14642fd83e7091e07ac1a183ad8e5601c216ec6fb1ddd0aa61548c151c820ebc72242a98552302c1d88e4285530eb41fd42a785ba0aa465982a71a690aa615482c1195512961a28258893f00d4058838488bf00d4a024445806a009c058838512de0fcc84c842c886b087417a443181620a1a16ecd2f05ba32b2215c3ed02dd0fc67d0922e834f3e840d343ed8d92432a1ddc63b1cc5046e1a18ecb21a903ae61e859501d6046c61d43a5825e034a1b5c0c7076902a60cb8e7d0a3202a41da434f89364e9a0a7c36b17962e1c1858b8c822b053c08a432b827a0c0c957871c86130b448904011804e0042183c54b060d04460088035037612543ba811118290c1e01a81c716ee2d9c15f8b6a85c30e1423683c88573284c4e842b58776268214fc035038e34220abd0cb001e099c385871b025e055a135c2ef113e0b041548cd48497009c4df40b98a321c941648b62812f02e404b40719b4e09ac125807084d73104633823f189d098e33c867100721112008c011121509360138980818f0c1418580c683cb0bfc71040198a6a00d471080190cda16c2032c00f0cde19dc2be83a50889018e0328063295e4c5a015c02b21f2492a0cec3071be506662f6849882d70d3c1f6403d807a309a0a4c0390d01051634986be81e7082467e40559212015448540bd9b5a35b41048bf6817311641228e6f1c160ad467b40979bae333c15a8df2811f0b84180408b9b6637c411e8c7280e335d41228c4080c3023c14c82ff0d1e023c14c80b9001e03cc36d91150c6201843198097243200d487286bf09de0754a0685dd00e2401c0458561028a0ba405e90cb1ce6009c631899c81171a3c007808f05321b6c88a80f321ca13bc038921900c218c4319809701b250dc0ea80b900b600d414f843d028a00d405e90cb1d2a39cc04581050d69022e0458d3a828b05ac05ec0bd19a102e610e80b881e7009c347808f05321b6c88a80231d0a189401a9483201a0bfca5086bf1c42170c11081490f52092405680f308a23ae449a40f381e60a0c16f93b1120103ce37481170e8a1e8c0798965146225a2079d2d1133d016e115805a81b300d43d840978d1e48e4030800f24323e1c3368578811f067465486db29f6018488a8e8500461a0a030cfd5205a018411480970a0644547b480d90ac246e404740d9838a0182059c7a70869025ea358061a05a0a147ea405580aa22ac16f40558d6a0154013887b120d0156215800f1206059c349854b1d8e009c80a83510cb6018417e80fb0a8602dc480845f117623fa027c0b11219004602a800f004e02cc16f815b009e242443d8907012e240447d90150d260bf406f814103ae10ac4818011061223fa04bc02711f6015405982df004e013c484887b120e003c07d842b1205013e02a80b305be009c007832f0d6a025c480834b082a0d8c483878301f6013a04bc05501660b7c35a901501be0d0c36a81930a961c242148d3315ee118431389030faa193424d80390d9214e494f84310bfe3af433180f280ab00d40138904809f459c4814043809e025c021821f025a30fc0a24043812e010c02a8cd6812f013c24d8ee30332025c28684ff084a13f4027849b1dc60362052c0a516822d141f88b428333))))) (q (q (q (ReplayFast.packedGroup 6 0x90402681bb07b608a406081950ad5000e1a28011010e160c38680030dee108409b80d28007004400183450a7609cc10e8bd50b061b5402d86fd0c22182c30f84bd00f20c0c0274003a94a000a03cc01100760a9c09b91db030e01961358e22809f0d1429d8273002200ec007858d000640cc0324011814a027c1a286d5009e00d40e38193012a009c008815b00b201e4043800f015602d4177852701ea0d4480a8141016e0cb406f9457137e14ec23183b501ce1bf205ac0ab012a004404f80a5068a0cbc013805900f2021c967927f0f060ae47cf86c92886502c1da89bf13661bdc7d540ab812a0044052832f0361029604f83450daa013c01a81c703260254013805924ca01e4043826f13b60bcc96786890efe1e447f689cf0d924a7c1da86f709723ed40bb8405016a317204fc343065e00d404a802700b2027c4eb89d924da276a04fc32f012a016405282f3013d0296197809500b2027c1978095014a10541b440a5865e067a04fc731085e166204ac04f006a071c79b86db02b6499401d8087065e02540c9845f06aa192486a8ef303960cac95781810ee60bbc22185190a36508c79b8128812b013c01a81c71e6e1ad202bc2bb010e09841228de517aa37aca1387350e6e0ebc0fe821300ae36e2048c03b010e2ff41228c1a809f01e401d8087186e34b45f9804f021a320404881b31a1e09a46b18d870ede1d94727863f1a2e3c946af409181220982027c0111f9e40340274091810e0d14069858317aa0a6c37b861f043a1b0425e80912a4a0ae203cc3dd04cd01de01d8bf717ba0b2460f403b8076099c85b803b00ee029403c812d068a0dfca90814f032e1b5404f86df0a7608e439282bd16c501e601d812d216e00ec03b8095068a01e437b8306812b42dc03b8094814b42dc01d8077010e2e8c6ed8d95047e389c0968079012b1b2c8ad4079868a1bd40cd403ba16e00ec03b8c5d188e0af46128175186d01de02c8227060201dc0bd938102f2021c6968367059a0b2c1914077807605ec61b403b807605e403b8087216e00ec1138079006a071c6968367060601646a88301059a452203bc03b02f200ec06d817b027e42dc1b3403ba16e00ec062915e807702541a1809500f200d401d80db00b219540ba90b70cfa19fc2d091e900ee03d4046863506e501de13480871c4e376c70e8ce50bd202aa01dc0db012a09a40528079216e00d403b9241007604f478681510212128c6af8d551ac6343c106872280ef036c7b6807681b742dc06d817906f9036e85b915b02ea0cf2065c0870339025685b8087015a0ed403c829b044e1b2c04a915b047a05d468740a584560a6403cc0a5216e01e411e81331a1d030602c830080f3029403c82690246327c13f8e6d24be09dc6e640a580f242dc05680871bde09a409981b2812b021c6bd8df3036e0afc0bc8dda80f342dc0438123026a029403c8d7b190e37a434286431be2497c6dc820303fe37ac6ed8597079e16bc6b44079826a04cc03c83f51ab101e604a90b7010e02b42ff83b500f242dc04380ad0bfe0ed4099810b018200c468740a5a16e048c09980cb010e02b42ff83b50216029469640cb810e379464a827f04ee396492f8dc2815339ac1608cf4813b396c1608cee810f021c129408f97a61c941648b64810f023c33d8086811f021c047864b0b46002c0b7857700b219f434086f906b9023e3318311060a0c2c00783450df20164047809d078e159c2b7857723a60d3c21191e101b63b04203812f09660492047c34500b21be4331831306220c2c1f4929f23a605bc865931f020602a2043c059010e0c2c04782a70232032c12c408f8232096421a811904b2088c043830b060a109c10e9121011d021e08c8259010e032e2f9842b068902fe27e80350526485c4df40878232096438980cb023602b42c1830b060a02fc21382e3027604dc1a28c63097a021c27e413b82320c2c12c811b084e0c1405f82e30196160c1a28027006a0cbc25e8d3f016a149c93f40cb823209641a2811b015a046412c853b0195046e08c8313061604ec08d8a532336116209dc4a50231046e08c830b04b6116208cc30b018f031c0c441118bf21632081cb93170a0ac45b140ff854a0af42948e0481d700d417d843922e2006205fc21d01fd026e01a85350b89021e29392ba80cb149c222405b8442549a02cc06500b6026c043834500b1026e2a9805b8136016c032843f037e01de09f855680b7016c03b8298815702543e581cc80ef02fc055800f05fa01dc2a940ab810e02fc03286b305fa02ac86a855281570d140b6817902ee019402d931d0d6e0bf405582fd00ca197402d810302f205dc98e86b7096e198468b40ab84d2042c6b885630c76009c3ba8db31b9e30747368bf5015502fe02d80bf0d56026c0328fc7001e457c2298325040a04cc29e40bf8136019402d86931e3e10fc0af82e900b216d41a2927324de19d434f409b80b60a62032c09b00ca02fc063c233246d026e03280bf0311019605f828900b60c0ca8380eb0d821ae4694869105a200540fc80c7013653e4032825c81370b442f5802712ee026c1af40c780b60a2407586b90d2234a400a81f90d820b4418180bf02220d7c0638f3f02f6086c04dc0bd01360b241078bdc822303ac35c86c1236a0224184813707b103ae043828927fa) (ReplayFast.packedGroup 6 0x1242a0807b06ba0cec96741b3804e066c0d941b780d2544a0cac027135e1c2431481de8253065409441b39eda266a0cfc47116a1066e0cf81c1033e066c0e28283050e29c4013899b03660bcc07841b3804e20f4198819505e206c6075804e833f066c0138709008203d40788629033e0a1c0ef88b5135e1ef436c89ab0662065433a807a833f009c07a80f10082066c0df8283076605fc2c0899b004e20f407d81dd135d066e0cd8041033b0d2c31e8875098213c43fc419b804e066c47e81c326ae0a1a0cdc1c105b60a1a094c027127226d2061c4cf0a1a2dcc0618bb281eb4f9402040af8a3a0d2c2718290812b22d49ad404f809e0934013819d130e0d2c04a8467015e23dc7cb928d0d4e03843de897b13061bb473f940b02522612057c09508ce013c013819d130e093405788b50c521ef449086d90fde10ec4bf40958436009c0ce89870696013c1268095130642b407a8364812b009c0ce8987009e093421f88f7076625f417e869302ce152c1a580af06a203ec511897f172e077404a412992f2506c4bf404f804e066c0cf897b009e261c3e88128809f067c4bd8df711ee153402790e10ec248644be404f833e25ec38481b120724e0c02741b1833e25ec0cd854d00c23dfc90c89871bee25f447b876121c1067e0cf81a782160a620cfc19b033e23dc24290c2833f066c29a819f28d623da0cfc97d033614d436a80ab0bfe3d5a0cdc19b033b403410d419b930a261c19a8938812f066c04b418b8316061a0cdc2c900f1065e19a8908832b0cd42ba418b858a0b0c67d41879b6a011c1638cc682ff0d2c314836511821e0c2788d6082e7057c0ac82a081d303a409fc34d21d103a60b9802700e6242c27593e913521ef476b80e906d2068c20f829901c2452c0d584f30996461409f89b682e713ac01381a3038e0d24147898727de4f643a741118692293a02bcef306aa044402b416f89aa02d2061c05d0891027e59f809c810f00ec0438641013d000600080c281ff000407f416d8002062a0b1c0010b11055e0008a4c82ab00048e2415180020aba0a7c00103e1053600085ba829300042d8413f8002174209ec0010c2904ee0008524820b000408241298002058a092c00102a9046e00086d0823300042bf410980024bc2081c0010d450266000809881cf000484840db8002518a069c00123e1033e00083b8819700046c240c580024a12060c00122e102fe0008d968173000466040b580021c02058c0010e0902ae0008702815300045d540a5800238da04fc0011c7902760008248812f0004675409580022e92048c0010651023e0008326811700046304087800238e2041c0011c2901e60008e3e80ef0004647406d80023522032c0010475016e2df805986620016000800480af0004a6a40558aca15c40a4404f804e07ba026c0011811011e0008d9e8087015448240318062419a020c027136100f61d48a5c8077000471d4035804e403447d401d804e40bc47d401780023512008c0010dfd000e35e88072919000602c8027002e000c00083430022003c12794f91ae219fc18187750002098431d82b2802f000ca528010800701640008343004e00f4058849f0b1e21ec1f9900d0aa50006043834500060134000801d006a005c01d86f70c3e1c9c0659237057e0c345c282dd00b21a542968027007b02c44b7403b806a00040a1804d00060d1436a8011010e003c1da858307da0bd430680470426016c37e853917d200ec036921d18c6009c05f403b8002013404383b50c1a0bd402d80350a4e005a01ac001009a021c01a800102ee0134043861f0365007600881bf0002013400880871f9e3db402c8527002e35c400e8035886a0ed200ec001009a187c0274017810e007462e8ddb0c3e005a000c00100f200040268003010e00d42f88f0b0b3e06ca01ac001006a0d1418686f70df61b540208043153d00061a280010dee00ec0088003006a00f403b81370482021c02686d50df60c3402085f10d2a0b9c1d8812706063c2c30b859d01060f6c218403d868a1bec186860f0b3e010c10e8f0b1dde13640c04001806a01640268003068a0044085803b010e0ed42c18bd5024e04dc631803d097a13f432c800103c2403480a8445064a08440544001810e0ed45ea858303fa087400e809d000202a201ec64b0df247ec49f4035809a000c1a286d50022042c043808b006a0ed401e8fc7043a00741b6809100ae0ab201ec087012d00d601a86fb0dee0d8430981e70b3e08745ea8127026e19a4785803d0be2112c0f5806481170d1436a80790df61bdc1b08613043a0a9a03cc08701a5013603c804d002101e6001834523361bdc03c831f04e101e6008812f068a466c37b82428083023c045851880070d1436a853b000601e48cd84090dee01041b0830d011e3c5c045c0b917a10106001807908320d1437b919b0022033c29d86d50082069c1f882791e2d01e60088003009b021c1d24003868a1b54008808700060ed437b804d011601e491b832b009d01e60088345009a022c0438003076a182c3088078811714ec36a800f0e1a0124a2a833280f30d1404383b50dee1c9c007804f201a0de424c82e50f5216e45f1404f810e18ec396808a809b000c1a28087076a1bdc06587270a761b5401d800f006a42cc1b0830d01720f84201840507ca)) (q (ReplayFast.packedGroup 6 0x33a087cf6d0b1d033e4e086d90f921d2c3c2847900ba033c1b4810f0b1e458c9e189a700d20bbc89a410f80ba3f3a067c6d90f861f6c3de8f7708f225346a389a70b1600ba02ec05d134d02fe0e2801c80bb02fc00e81bf0b1e07144ec805d0082197c3778368817f02fc02e865f06d2043c02084770382163c34982fd1f2e1f54067410f80ba01044ec940b0f861f6c23a80bf0d260bf432f8369019f45d435f40bf8cbe0da405f801d005e01745438040817f00bc32f8369038a06fc4ec813f0b1d017632f8369030e163c1a680cf005e017400e81c513b20ddc7f8405d8cbe033c01781870b1e0da408581c71d2e1d849ed89c10b22013c23884811d360be402e80be819f197c1b481870b1e057c349810f003a071c3b0859107361204067410f8d26061c2c7815f05da07144ec81cd13a6428c97789c1021e16420e6c1c513b2061c2c7865f06d2072e3148920830f07044ec8187005e197c9f28368830f07044ec81bf003a057c32f83690d26061c82083b30b21061e0e089d9037e007432f8369093602bc4e94097830e062c04b41bd88e211944dc41bb8b6616bc22641b3804e258a0d8c07305c106a61548094833b091c03641998a3a42320cbc10b07b906561eb8040832306f4149845702d7009c4e3400187b6000402040fb82c20642053c3d90081010e1cd8040806b0184017401d803a009c021803512161a5c47d902f1f0a0b7a00ec027032e007401388fb006a242c19880a681ab170c2e494310081029e01388130086029c84082de814f0bcc17881b1005d007600e8043806a010c0ca86d5006a009c485890501aa0b7c34b8921014e240a06ac193032a1b5401a802712162414409815b11f61a4c17e901506a20bac04880d525ce1a5c07d834b033a05ac70b4195805e00d4179802712161a2448284eb0daa0d2c3f28f5322b2240c32e8539016905ae0ee8902829f0dbc70f4129804e25a2079c0d90956166c7ec81990e3d038e01389cc819f15142ad40c3989a083c0794043804e010a053c5390cea02d204dc089008102561ed804080af1a6c0b39040805f00bc02b812919520a6404d80a70129026e017802712de070419f4095804e241c04a80c30136017402b8129005e1204020847d0496220407182b88137030c013802f00ae04a423e824b019e009c0708b53034600bc02b8129046e277c1ac8629116a057c2208ca10faa18dc0d090730bda026c4ee40c381c20d2464980270692015c094843d1c9618a474c89de814f009c0534095804e015c094802f053206a4a18809500f605ac0ca80a785f2269204ac16b004e00bc4ef834b0c5202542cc86c5294623041778194812b05ac013890700ae04a44ef834b018618a40178299035250c402083dd0a8e08dc29a855d038225bc27a9357116a544c04a82ef134a1eb43ea8069015a057c22090331a8e19340a183af0bfe410c125919705721c1c15186d521b21b740a7826320e2029c9ca85f505520c5c70341a982d60a640178285045612d40cac027120e25bc070802f0ac202fc02e8c9a82d7009c4838195005d03b604680408177465c4a782c1297900be13780570252009c05d896f005e1b6473f81a904960ae44ee83e109364aa2017c027017625bc3de8f7701da00bc2cc88450b5500be013802f069616aa017c027134a009c05d896f0d5e064c1378057025208dc80a835102aa0a7414b85a7005e0ae205dc02704de0d2405d836302d616640d487bd116a16aa0d4c521004e08dc36c87ef1cfe462412580410572428c48340bb8692015c094877b0f063b5c7cf86d90fde02ec12593cd008105ae36a826f004e08dc0b582b90662053c4d28039029905ae73f87c90f0a04060ee93c281db009c02b812901f240544d240cf86a6269205dc1ab0352130c9be40b3869203b4230862b1b8a06ac080910d099213e49fb4057804e015c214854f052a277c0b584fb0165015e013805712de10a414a86251de5015e013896f0176015c0e581b304de009c0dd8489049622ec06789de8377009c0e5845104de10a435784930a760ecca2081bb13bd072e0d9826f085216642a88731069622ec9fc824b101e12247cf94510d5d015e05d826f004e25bc214823708c20eec731802300ad06ee3f585ff0211033e1aa81930d9e11842a58429004e0fbc1ef80cf253e0ae48b287bd0f4614bc4d241b384de010403d845b09d21cc41a586d3245a08c205dc02712de528c0138451017606cc48380e52a22471c0208487049502ee3d3880d0f461f54228802712de06cc48380bb090e010403d839913be18bc3f588450d8617fc0ab89dc8177009c483824b004e039452889dd0f461f543d587770fd617fc06c89df069602ec14589a50d8608bc0c98351012106ce013858512dd02ce076816b11160c6427b875d098e02ca0cdc47b1ab10656238847704963a5c0204129804e272207ad133008103c636a80aa80f703c482f80f500f60ffa07aca9101e101ee03d80f1804e03c432f407ba94a01ec02080f50b9211cc91a87c30fb6193c9c986b481eb010403d940b0f861f6c07a8625111903d61aa871e81e303c4a4490d50d360ffa078c3551d321894020807b1ffe1f0c3ed888c80f7520c0138f371349010601393c10252066c7bf81290336010407a80f103660a1c0ca83770a7219d491e8f4f21b2) (q (ReplayFast.packedGroup 6 0x17401785cb1be9009e01392d88387009c37441a5804e18820cfc027034900a60138028833b009c4e24191804e273a0b1c02713a9055e01389da8293042c0db81950bee1af2089c4370cce1464268872081bb0cd402e40d182723562067c0ed00c9032e826853e810b1cb431d80ca80fb021403e40c58386157428080f908921374254407d80fa0092058c5010a2602c2036c56523bd01960a480a680a7103401640338b5e0e42018c22b034d00ae02c802b006215846ac803300ba014c0df80650322010c044814d031a01b41ff846d021101b65bd8b79019d0196068851302ad014e23c84710b7e0a4a019c33500d900c62b0806d1ab211dc239845d08d205ac14983e101a2017419c81bf009e17346af80c5072216cc2d7906e805700bc6ac802b00b241b40188d5f0c8e172c6b1804f041a06fc23c8471052500c6015906d00b2356401885ff041a06440298f2b00ca09940198043009e11341e28d1680a700ac0188d590bfe030402c8ef900671c5c0df822b02262fca018c02b018201646ac886d1df206fc02d847908e21584149402b805e01740188033018a03744368d630b5e3be43028601046e45840fe822b0432343c5f98d1f00a600aa06ec05d005e00c401980c51e56347c06e8ef900b2359412b89ec81bb01b4110822901b9019623b81f1008301640df4037837e013a019cb7b16f235646af86470b9619142e485c71ac6013c6b280371a5a00cc1f780410832016461b82650476343a020cd55012a087c687806516a100ce921805925f616740df8d0f033e3552018c02f0ac235640b18d5f0c8e172c32285c90b8e358c0278d650062064492180430b3a0102018cd5f07de106c20b8c371aaa02540198375043e1e3c0ce8d0f0ece00c20b1c50100ba01b40b1886d03920fbc29b841b082e355411e8059186609946b382c51a1d08f606282370bc245840fe819d16a2343a0e4c86d00ba15846ac8191260a111c11b804282c7017406285611ab216bc2f081632486358c30283c308f206fa0b1c5af00ba03142f081fd046e0fbc29b816300b2105c6aa8b5122c2343a0b1c5af00ba03142f0806d1ab2358c30286e3045606fc6b38bf31da2044c0b181c9186d031603685930b2a031211bc5611ab211dc23984691aee0a4c2c98597046e358a11dc02704f903166b186e31acd023e16b82cd05a60b5462580c50502144404741ef8086075c0f740898082022405342378bfe181411b42138086075c22640bb88a245943df87c91d5e1e1405d81d681a301640688212847316840fd423781a21082119c6570541047602184488217042c08e42038216080a0e3c10b092504e608581c6803b04e400e41db83b600720ebc1d700390206040801c8137026c00e40d181a20072118c48b00390896242801c826f04dc00e412f825e0072095c12b003904c6098801c823f047c00e41338266007209ac135003904b6096801c8387070c00e41bf851e007207bc0f7003903e607c801c8193032400e40cd819a00720d8c1bf0039048e091801c829f053c04a40d78362035a00cc0590031030e03480c281ff0adc07f419989c6066202ac055228d088e0e98572824f0114093421d86124412075c05901d5086e28f852a842708348e7421180b214220abc20d02ad083e02c8606841b01642e7420b80b2177a101c3a9092907fe1d4838c83f70ea41c941f987520e3a0f8c3a90bc901061e9804083df0f5402041eb870601020f3c47b008107961e5804083c30f3402041df86f601020edc4890081075e24180408103020402041cf878201020e6c3bf008107162eb8040831b174c020414d8bb2010203ec07d00810216042804082970e7c0204149873a0102084c0271339041e01389c281ab01640a440bd80b206340844067817a019c107814a8073016436a8039020e053203dc5cb01a9015e02b807a837b1cb49de41b78bba01020cdc041091a0072075c00f01d5018e03181f681ab035402741878b92131204fc7a9013d05ce17f86ea811b121c020407f80b20532025d1071dca012c2d28d99039e022402c86c7011a3eb4338821d03024a4c0ac817300fe00920bfc5490d321382046c04b0b4a36642fb817e811300fc04485a5220e3b946cc808d0d8d022601f818720e202340448298830f489402c80110c0e177c61c95290972022404683cd02f205d402781870c4600bc06b87191c46083472f4151a46e054450c41878cea16f20bfc6d5016904fe206888e824f103c1ca40d7803a11c401380d70525043e01381bc80bb009c02e40cf82be52c2039c1270039017602e80730b22197c9df836880e7197c067801d00ba0da41a5813f13b2354408789c108fe0f846ac847300822e6c750858f024601cc1ac8e95005d043e36c87bd021e269a09fc3690c52033c00e805d237e12142c78ea3116a420403989c10faa00bc09f82f1009d04fe847828f008211a496040cf827e0da406789d9134e0d2c087877b06ca0bbc0af805d270627042388f6d0b1e06dc0c1410f80ba22d4087413f819e276402e813f0b1e01ec81c8481138211c46ac413f821601740d1834901c2269c9c189c108e24dd41a987148223120402040cf8cbe033c088804128161ef402e836900da0d6c6a888b50b1e0d444d34111822205fc1b44111808211e403d81110b1d033e23c805d0336) (ReplayFast.packedGroup 6 0x5448ad400785420622002c0130bfe008c0f08015027e00240058005000e00d2002c40d002a4bb409f8013006207842a38017039a0904027815b000a00fc01e84e0807f2d8c1618b84807b0034819823301b500562ce8013006210340e68015009a186401e849b0a8e008c0ad84e1001e12641089095068e00fa026c5ed28b900fe2ce857d005e149c316928302ad00f600a85ff0046004c0f0803582721c5c5f9810d1901005600981e103ca00c401181a7048210340f58437006a08b433382570936151c2ce81cd007a0054686800f00de00fc25684af012d00fe24d8ef10a32046c10886f11f5a05dc73b8254802b141428b80150b4e0ff4069403d827209b200ac0a1002a00fa01ac1a70a8e167412081d1042a017c01e80350142009401fc18f000d00f625684af22b500d624d8f18806310340e38022802f004c0f281e10482005c033402d881a103c04e40178482004c0f081cd03ca07f420884b7002e2f0c22a8b308047008c00981e103ca04dc12081bf009e31340618bde804706fc0278137002607940f082410046126c0168b27226a4c5a016c0130046126c0df81d7039a005c2a5854924a61cb420f92791769008e01181bf026e00b400981db03c209048ad91a50aca44d40fa402d837e004c0ed81cd011e07cc03681f4804706fc00981db03ca07340f082410b4200b41ca80090046023c0f9402d802606fc0f281cd03c2090424d804f004612dc00b40238822013a00bc281262d004e00981370026008c1208017005a00c409c81fb0ada07e42cb82390406069c01a843d1dd6068201ac20300a6103c04e8401081604e42a580350b4e128419080c6806b442c26d83ab005e17240264031848200c4205840d009200b400b8023002604e40ad845106e2069c884802f012e197401a80f1010900c6011810a805b008c0168387021500b6011810b00a6004c0118241081e102c200809d093604e40ad802d0a960c6c84a402d83a6126c09c854b014606b428c83210db630a4a6d80310049005e01f8241002605d40bd915b0b4200b4120803f00a6103c04e84010816008c009817b02ea04e42a5915b22be08e424d83208027018c017803d0482172403b8013005a415c2d0835e802701dc0298063005e172403881d309da004c01e802308a209041b8840b002e01ac04385ad0456013c0348097019608e2043c02f0f0e1f64078864f00ba0ffc0cf8f370c52055a035c02f0b92114404b84ed06e21974035912700ba1f048f94017805e17240df81f1002d01de031802f007a008c228824106e201dc1c380970cba00d402d8085805e172489387c109da017400291f30dca1e5c0c8407780c600f4011810b037e00fc811407180c600bc009803d00461144120837100ee011404e85ff081a00d408585c9037e07c405c406380260904031807100ef014c04e8131081e4952038c03d00c6008c1208009008a00fc04e859d081a042c0ff81bf1e9e013c98285cd03ee0e446264063807a0904038806307120e1c04b805b2832036a031c071007e00240118241021606fc02785cd00c63ce40ff856503ee3132031c0230216090401e807104ae49ac03b81d31e9e0e2c0428063083e001467682c31b41018e24d81bf0a8e3a6427786330cde0e44031407780ee04ac0c9803d048206e4042c31501b501de0c9854b00e208d40e9803d004609040858203081610041c481a70abe11ac1d08077087a41dc0dc84d3063501de2ea85c1042a4902038c241007a01c406d90531e36090a038c07106ce0c54a83808480e3088c18a90628063042c10180fd25e5004e01e82410026002c01881bf026a013c2e680170b2e52040f8905703f6081435b8fae802f342c65782c3002d00c60058053007a008c120810b081e027405181a700e200c403b407180e246dc017407799022fcc0868c36807b00f4024840b095e07e201ec02300ee042c0248077005a15940fc9057007a014c86c80230482126c935854700c706fc09a804f039217340318c4c80ef00f4024805321b201740118241081e100403b81bf026a013c2e6803d000a37d42cb83910b6a345a03bc0770405021620f8d5080ef151c04e825516f20c82029c59d00a501366368c9d021a3062011c02308a20dc402685ff0b3a083401681ff00923d3c69c802f0cba00d2035c5a100b600b2026c61d004500d62e4923107a1008e06e805d08a20dc401a8231044a008c016803f009206fc02785cd009a180c1fc9362809b173410093b3267e0f22011c59d0b2e00ec3018201037e013c01185cd0c56029201ac08500d602a40b4804d006a00b4004800b008a0124045810d00ee4cfc8d740358aca159c2ce8597010e131431b85c9006905a62ac922503c6089c2d0813b048d02a61208085015200fc72a802d0a6216847d68179067902a602e808500d602a401d860323060422054c5450b3a4c1c30c802d03fe17bc004800b008a126c2988519020a064c8d7406b809e1734035804d244a1312042c1a704821034207809d0802102c23e808502d208a417f8187005d02162a282ef05e600bc030863b0e5a0214054832080cb07140324249887a071a123c6c1005d09162fb86c08483012c11fc05d047b0cd4002404b80b6012a11dc72d077508de0398d588393072400241cf8d7a073c270422b876e12fc1de41c9809e)))) (q (q (ReplayFast.packedGroup 6 0x22a008c05f047a00e402e400d80020102001c1d701e900060d38059001a003c000801100ba14d44fb841f00061b5401080ab0416083c1328019005e0bcc70c8d9501060d64155805503aa37fa006c00f0002004402e8535001a11c403080d901e602f401785ff068e1894179864d25c60d92001c2ef05fe0be4017801306b201ec0014011801a180c3708471034e0cd401d8011005e0bfc00d865d258e1ffc3ed86510b860cd4370816d028a016c07f804680370bfc029805b22b648dc7ad8e7680231b843508665009a01e2006c00100220184017800d00d64d84011401180460cd403f800d05b601aa006c001205e0052005c01f029a06340b740039c3208a47244001834e0044017800b0272056c2a5802d00b20bfc01e8181000600343f787c30fb613a400d84790002170c39c864f0bfe088401a40018016004401782ff003600f40068479182a04e40ad854b005a06040018001029e0cd40ee803100ba48f4291403d801a002c008802f05fe006c23c8175043e48fa008c2f3002100d66d18da9182a08642198dc68023003423c801b001604e40ad862d068e00442e185c9019e03b4053809509b6010c0a58241006a027c2bd91a7008a11ba01ac72104750046a2687c30fb61f043c884eb0e72193c35686a90bfe189434386890cba1c84008806280370164002800b010e021402180ed032a04e40ad854b005a08a42e1800d08f200bca2687c10f2213ac17986ad174244a2005c00d08f201646ac8085010e0014021800b034e03b488082290329002e00684791ab2021c042804300b200140d380ed2306065400581b7006a00ba006c00d00ce11c401e80d1034e021c0db80ed010e016400d403d801a152c1ff8167034e00b4043806708e200c617e869302ce064c1a88141264602dc0cb82170432049460a88070b42053c000835b0351000e17f8049048200f40018076805b0bfc0db80ed2212016400d80a7012a136c267802d039d006e042800500860652006c3ff005e019c00d800d04360174034900d02ae1a24941834b0dce1a94345400d87fe006c006835106a60e1409c80d102ae03840428629190210f46b2400d8daa0ffc017827b0dc2008c02c801b027a02240c990150122055406f822f053a0bcc01c80310322055c876937500fa189400687ed009e0be40328b9900ae2cfa044c38502724f52011c05d0112005403380230117403403f4023a05e01ac0af854500361d84011808b005e0bf486180eb0222013c0a280c100120bc45d0408b869a01ec4f14089802a0174806807f00be00e4057802a801b00341244087801a042a042c00d038d01fe006810680ef00340fc4071801a0222037c00d01ad01b600682e080d700341e44069801a0f0a033c00d0525018e00681a480bf0034253405b801a4bea029c00d25f9013600691ec807f00348d2403d801a436a016c00d0bed00ae00684fc80470034100401b801a11dc23884790526043c00d845103820f240118107005600bc861805d0212010c2a3815f0d26138428680f50c4a0cd47c2402b80f60bcc7674023801a11c423c829308a20184861802f26c2017200fc0c10cda063406a401b88a200aa00bc165002e06d4003c515000d005e0b280fa802b00340844013a4ae070c20f83590e5a18ec648400d80b608fa004d19f0721001e1d180f70891001600980050336069c002801303360444046854503ca07340f082410012005417c8007009205dc2fb945517c6087412a4007801e066c088808d0a8a07340f0933f24ae070c003817d001a16841a7949f0ca61a0433e807f02fe16dc00b400d8ab2151469c818927fa527c32b82a10036003492a813f0b520272003c159003e15a42d08006803f05c4088819b03c24cfc92b88811efe049c33f818b0209005601784b5045a495c0e1801509be057c0ae90612852005e3968ca0802b06042fb871902760adc1628c888013151403082ff0e5a18ec25a92570386107c6488b4f06b20c746cd4005802607940e681e104820dc40118017000a013c00a81390a96056c00f8009005e0bfc884822d02860664001824503ce00b4828819d0766039431581630d1e13842f38f95169d000e25980030131002600f801503ca07340f08451289a1f243c287bd1eee04e40ad8371129a002409081af035a02740e980a3007a050c0248177033208b402f82f7022a128429188ad02c500f606f8451289a1f243a5878502b6152c819818129d20cdc17786db066a039c02e93fd00b613840e381130d0e14e47a98522801304e40ad800903020bbc84b836480131a842a58371028605dc0cc901500120ad200fc0150272056c2a581e5039a078413d83ff20660be4024822d03d207b400f802f007a071c2fb803f01be11bc16c8098807f09ec0ad8451007e0274056812124aa045c2378d0d0e8a0d1c312828c807f056c117803102ae22b41ab84a105ed00f601781e7005a41440b5822f1a2203940ab80318d12139a00fc04903ca073425d86930bee13840f3802d094241440b5801f01ca18ac5a7401583c2460c1ff81e1230600540e6845106e200c401a802f05fe06148828143029206640ef81e7085a02cc0ce40358c5a51340d982ef0f7a03840c18ed702a606aa018c15b2202543c177862d005d00561a38f3f0015002624d84b30011002e1a481b28013) (ReplayFast.packedGroup 5 0x2e00780130692068c00e8021001600340274021847e02cc01587bd0f9222d43c280e3278640343cd82f31569007602c8001006e0d240d1800b000e02cc015819d0f92138c3c281010ff1002e000802702d60084315800b07fe081c10485cd0b96026c01782fd1801003e02c823f0002004c00181d708a200140078025005e48f41a4800d009e00a40ab81910c520072014c34908a2001c27486ef149e1fe40ee8162803b173456e87d50fbe3ddc3cc8711098e0072012c05901d2291c0ab400f847e000400181d7004a00bc88b868f001e18c43198173099a046435c820b0065009602c800308a200040eb8349004a1f843c28a45006d00962e483490c9e1894012937507fd00961798a4e803f08fc0018451222e1a3c31286310c66007a009c23f0002004a008c0bb0021008e45d8010804319ac008401d89ca004200dd0190021005e87e8010802b3ac4008400b80ea0042004ceb30021001e28f80108007000400380f900e61584001806d1ab1001e11e8059037e017400380430016084c08e807103763ccc79880b0800f08f40088007025e04cc02c81bf009e0174001842908d217340048015018200ca00acc651826325c0288029012603ba004c23d002201640df804f0b9a11a4003812f026601742a3802d089a137426d8a6f0012005472e4009889611340168547006200242ca80b0802b00442e68469192e051c1328251048209fc2094007802215840118011000e0074001838504f6005c0108080800f08f40088059037e013c02e812d019a41b4003851f0036113c00a86250b0e530200dc0430016084c312801a802b004400182cf0a3e173422793290c4a1f0422686d70f0e0e5c82686cd0859001e001838500b20334064801502c209ec01280070e5d002626e85930011000e008800100b206fc027800308d2173472f823d0006000402c81bf00ba00d40608030806b0044001800108d208da001c23d000201640df804f00ba010c01a8071029a063400581231dee047c0f7804b0076000c2808513040a1adc05a403b847a0174025805902061e6c0078631007e133404b400b847a01740218071023a1404007800a806b08f401a8043000201640df805d034600bc01e803b00e100f60378d588077010c000813300e62b4c01d4035847a00d201dcef9042500d6861805c806306ec1c8402d899e362a015c6d90021008e2368d58804311a46ac401f899a046435c85ff1d05006e008846d0a3e00bc11e929500ba1f0c67c80708033029c0028194802b08940624011847a008c00a801103623db2008c0110002019c11e805d002702fc7bf401180d60054008802b0396)) (q (ReplayFast.packedGroup 2 0x4a40018005247a10b420f8010800f003c1c2806d0002026c0068129000e008c1f94007847e01640038001001a04a488b879b0c4a10b48b287bd03b21e8c00b400780b200040068129000e00bc94a87bd0f861e8c3ed862b0c9e005e00b85c3072e0062007c0010362056c83b8fcf01f206f2006c1d70005) (q (ReplayFast.packedGroup 1 0xbc0d98039002a10b2000c23f001e0e1400387ef0f861f6c1678001003e445c09486250035000611f8059001e0e1400387ef0f7a1e8c00083f30012) (ReplayFast.packedGroup 0 0x2c009823f001e0e1416780070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31425 : (runProg 6 (evenMask 217) (s31425,get4 s31425 0) p31425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h26 h27 h32 h56 h64 h76 h78 h87 h88 h90 h93 h108 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := (R u93 Z1466 93)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31425 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z992,(R Z5250 u27 27),Z992,Z992⟩,⟨Z1970,(R (R Z6847 u64 64) u128 128),Z1970,Z1970⟩,⟨(R u56 Z2745 56),Z7702,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z180,Z4254,Z180,Z180⟩,⟨(R u23 Z1165 23),Z5479,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2080,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2080,Z2080⟩,(R Z2996 u90 90)⟩,⟨⟨Z348,(R Z4761 u78 78),Z348,Z348⟩,⟨(R (R Z1461 u90 90) u96 96),Z5836,(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u109 Z2315 109),(R Z7296 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z5083 u78 78),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1771,Z6328,Z1771,Z1771⟩,⟨(R u113 Z2521 113),Z7438,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4038,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1028 88),Z5289,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1992,Z6898,Z1992,Z1992⟩,⟨Z2785,Z7757,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z231 65),(R Z4504 u27 27),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1304 u90 90),(R Z5675 u27 27),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7171 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3052⟩,⟨⟨Z383,Z4811,Z383,Z383⟩,⟨(R u93 Z1510 93),Z5867,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2332 45),(R Z7321 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z697 u16 16),(R (R Z5132 u27 27) u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u107 Z1827 107),(R (R Z6566 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2556 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4158 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1103,Z5312,Z1103,Z1103⟩,⟨Z2035,Z6940,Z2035,Z2035⟩,⟨(R u56 Z2841 56),Z7797,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z270,Z4656,Z270,Z270⟩,⟨(R u26 Z1323 26),(R Z5697 u27 27),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2213 43),Z7197,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨Z455,Z4878,Z455,Z455⟩,⟨(R u26 Z1538 26),Z6074,(R u26 Z1538 26),(R u26 Z1538 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7360 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3380⟩,⟨⟨(R u76 Z810 76),(R Z5170 u78 78),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1866,Z6674,Z1866,Z1866⟩,⟨Z2626,(R (R Z7538 u64 64) u128 128),Z2626,Z2626⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4188 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1132 88),Z5389,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u56 Z2057 56),(R (R Z7008 u64 64) u128 128),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u26 Z2956 26),(R (R Z7839 u64 64) u128 128),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u23 Z308 23),Z4703,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1404,Z5809,Z1404,Z1404⟩,⟨(R (R u107 Z2241 107) u108 108),Z7253,(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,Z3158⟩,⟨⟨(R u107 Z551 107),(R Z5058 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R u32 (R Z1648 u16 16) 32) u64 64),Z6226,(R (R u32 (R Z1648 u16 16) 32) u64 64),(R (R u32 (R Z1648 u16 16) 32) u64 64)⟩,⟨(R (R Z2486 u108 108) u128 128),(R Z7393 u16 16),(R (R Z2486 u108 108) u128 128),(R (R Z2486 u108 108) u128 128)⟩,Z3467⟩,⟨⟨(R Z931 u90 90),(R Z5192 u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u109 Z1918 109),(R Z6765 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2676 u120 120),(R (R Z7604 u64 64) u128 128),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z999,(R Z5255 u27 27),Z999,Z999⟩,⟨Z1979,(R (R Z6855 u64 64) u128 128),Z1979,Z1979⟩,⟨Z2754,Z7721,Z2754,Z2754⟩⟩,⟨⟨(R u76 Z185 76),Z4366,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R u23 Z1170 23) u24 24),Z5487,(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨Z2088,Z7135,Z2088,Z2088⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z352 u87 87),(R Z4766 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u93 Z1496 93),Z5842,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2320 109),(R Z7301 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3211⟩,⟨⟨(R u45 Z622 45),(R (R Z5090 u27 27) u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1776,Z6386,Z1776,Z1776⟩,⟨(R u49 Z2525 49),(R (R Z7443 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4048,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1033 88),Z5293,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1996,(R Z6918 u16 16),Z1996,Z1996⟩,⟨(R u56 (R u23 Z2796 23) 56),(R (R Z7768 u64 64) u128 128),(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4512 u27 27),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1311 26),(R Z5682 u27 27),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2177,(R Z7175 u16 16),Z2177,Z2177⟩,(R Z3074 u64 64)⟩,⟨⟨Z388,(R Z4843 u27 27),Z388,Z388⟩,⟨(R u93 Z1516 93),Z5976,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2336 45),(R Z7328 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3322⟩,⟨⟨(R Z748 u16 16),(R (R Z5137 u27 27) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1837,Z6586,Z1837,Z1837⟩,⟨(R u49 Z2576 49),(R (R Z7478 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4166 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1113,Z5320,Z1113,Z1113⟩,⟨Z2044,Z6960,Z2044,Z2044⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7811 u64 64) u128 128),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z276,Z4673,Z276,Z276⟩,⟨(R u26 Z1327 26),(R Z5705 u27 27),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2223 43),(R (R Z7214 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u45 Z3113 45)⟩,⟨⟨Z477,Z4886,Z477,Z477⟩,⟨(R u32 (R u23 Z1580 23) 32),(R (R Z6098 u64 64) u128 128),(R u32 (R u23 Z1580 23) 32),(R u32 (R u23 Z1580 23) 32)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3395⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5175 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1873,(R (R Z6698 u64 64) u128 128),Z1873,Z1873⟩,⟨(R u56 Z2645 56),Z7558,(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3764⟩⟩,⟨⟨⟨Z141,Z4218,Z141,Z141⟩,⟨(R u88 Z1136 88),Z5406,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u56 Z2061 56),Z7024,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u26 Z2962 26),(R (R Z7847 u64 64) u128 128),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z315,Z4707,Z315,Z315⟩,⟨Z1410,Z5816,Z1410,Z1410⟩,⟨(R u43 Z2247 43),Z7263,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u107 Z558 107),(R Z5066 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6252 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),Z7405,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3496⟩,⟨⟨Z936,Z5200,Z936,Z936⟩,⟨(R u109 Z1931 109),(R Z6771 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2688 49),(R (R Z7622 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1009,Z5278,Z1009,Z1009⟩,⟨Z1983,(R (R Z6868 u64 64) u128 128),Z1983,Z1983⟩,⟨Z2777,Z7738,Z2777,Z2777⟩⟩,⟨⟨Z194,(R Z4480 u27 27),Z194,Z194⟩,⟨(R (R u88 (R Z1248 u87 87) 88) u96 96),Z5498,(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R u88 (R Z1248 u87 87) 88) u96 96)⟩,⟨(R Z2098 u120 120),Z7149,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u107 Z3033 107)⟩,⟨⟨Z360,Z4776,Z360,Z360⟩,⟨(R u93 Z1500 93),Z5851,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2324 109),(R Z7307 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u109 Z659 109),(R Z5096 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1780,Z6518,Z1780,Z1780⟩,⟨(R u49 Z2532 49),Z7450,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4126 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1067 u29 29),Z5300,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2020,(R Z6925 u16 16),Z2020,Z2020⟩,⟨Z2827,(R (R Z7781 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨Z256,Z4620,Z256,Z256⟩,⟨(R u26 Z1315 26),(R Z5687 u27 27),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2200,(R Z7185 u16 16),Z2200,Z2200⟩,Z3080⟩,⟨⟨(R u88 Z395 88),(R Z4848 u27 27),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u32 (R u26 Z1530 26) 32),(R (R Z6026 u64 64) u128 128),(R u32 (R u26 Z1530 26) 32),(R u32 (R u26 Z1530 26) 32)⟩,⟨(R u109 Z2356 109),(R Z7347 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3352⟩,⟨⟨Z761,(R Z5160 u78 78),Z761,Z761⟩,⟨Z1856,(R (R Z6600 u64 64) u128 128),Z1856,Z1856⟩,⟨(R u113 Z2603 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4170 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1122 88),Z5325,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2049,Z6967,Z2049,Z2049⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z7821,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z289,Z4685,Z289,Z289⟩,⟨Z1390,Z5791,Z1390,Z1390⟩,⟨(R u107 Z2233 107),Z7238,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4893,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u93 Z1610 93),Z6160,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R Z2457 u16 16),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3454⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5180 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1882,(R (R Z6710 u64 64) u128 128),Z1882,Z1882⟩,⟨Z2652,(R (R Z7566 u64 64) u128 128),Z2652,Z2652⟩,Z3799⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4232,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1141,(R Z5445 u27 27),Z1141,Z1141⟩,⟨(R u56 Z2065 56),(R (R Z7033 u64 64) u128 128),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2978,(R (R Z7852 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨Z328,Z4728,Z328,Z328⟩,⟨(R u32 (R u26 Z1424 26) 32),Z5823,(R u32 (R u26 Z1424 26) 32),(R u32 (R u26 Z1424 26) 32)⟩,⟨(R u45 Z2300 45),Z7281,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3189⟩,⟨⟨(R u76 Z597 76),(R Z5071 u78 78),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1731,(R Z6266 u16 16),Z1731,Z1731⟩,⟨(R u113 Z2512 113),Z7413,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3528⟩,⟨⟨Z982,Z5207,Z982,Z982⟩,⟨Z1955,(R Z6777 u16 16),Z1955,Z1955⟩,⟨(R u113 Z2713 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4002 u27 27),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1022 88),Z5283,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1988,(R (R Z6877 u64 64) u128 128),Z1988,Z1988⟩,⟨(R Z2781 u120 120),(R (R Z7747 u64 64) u128 128),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4493 u27 27),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R u88 (R Z1252 u87 87) 88) u96 96) u120 120),Z5506,(R (R (R u88 (R Z1252 u87 87) 88) u96 96) u120 120),(R (R (R u88 (R Z1252 u87 87) 88) u96 96) u120 120)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7160,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4782,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1505 93),Z5856,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u109 Z2328 109),(R Z7315 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3255⟩,⟨⟨Z688,(R Z5101 u78 78),Z688,Z688⟩,⟨(R u43 Z1789 43),Z6546,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),Z7457,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4142 u27 27) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,Z5305,Z1095,Z1095⟩,⟨Z2028,Z6933,Z2028,Z2028⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z7790 u64 64) u128 128),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z263,Z4640,Z263,Z263⟩,⟨(R u26 Z1319 26),(R Z5692 u27 27),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2204 u108 108),Z7191,(R Z2204 u108 108),(R Z2204 u108 108)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨Z401,Z4873,Z401,Z401⟩,⟨(R u32 Z1534 32),Z6046,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u109 Z2361 109),(R Z7353 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3372⟩,⟨⟨Z774,(R Z5165 u78 78),Z774,Z774⟩,⟨Z1861,Z6638,Z1861,Z1861⟩,⟨(R u113 Z2613 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4180 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1126,(R Z5362 u27 27),Z1126,Z1126⟩,⟨Z2053,(R (R Z6991 u64 64) u128 128),Z2053,Z2053⟩,⟨(R u113 Z2937 113),(R (R Z7831 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4692,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1397,Z5801,Z1397,Z1397⟩,⟨(R u107 Z2237 107),Z7246,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4901,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z6172 u16 16),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨Z2476,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2476,Z2476⟩,Z3460⟩,⟨⟨(R u26 Z894 26),(R Z5185 u78 78),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R Z1888 u108 108),(R Z6732 u16 16),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2668,Z7593,Z2668,Z2668⟩,Z3828⟩⟩,⟨⟨⟨Z173,Z4246,Z173,Z173⟩,⟨(R u23 Z1161 23),(R Z5451 u27 27),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u56 Z2069 56),(R Z7054 u16 16),(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z2989⟩,⟨⟨Z335,(R Z4753 u78 78),Z335,Z335⟩,⟨(R u76 Z1447 76),Z5829,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2310 45),(R (R Z7291 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3203⟩,⟨⟨(R u76 Z605 76),(R Z5079 u78 78),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1756,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z7420,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3613⟩,⟨⟨Z986,Z5219,Z986,Z986⟩,⟨Z1964,Z6803,Z1964,Z1964⟩,⟨(R u113 Z2720 113),Z7693,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z993,(R Z5251 u27 27),Z993,Z993⟩,⟨Z1972,Z6849,Z1972,Z1972⟩,⟨(R u56 Z2748 56),Z7703,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u76 Z181 76),Z4256,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u23 Z1166 23),Z5480,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2082,Z7086,Z2082,Z2082⟩,(R Z2997 u90 90)⟩,⟨⟨(R Z349 u87 87),(R Z4762 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u93 Z1493 93),Z5837,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),(R Z7297 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z5085 u78 78),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1772,Z6332,Z1772,Z1772⟩,⟨Z2522,Z7440,Z2522,Z2522⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4040,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1029,Z5290,Z1029,Z1029⟩,⟨Z1993,Z6902,Z1993,Z1993⟩,⟨(R Z2786 u120 120),(R (R Z7758 u64 64) u128 128),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4506 u27 27),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1308 26),(R Z5678 u27 27),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2155,(R (R Z7172 u64 64) u128 128),Z2155,Z2155⟩,Z3066⟩,⟨⟨(R u88 Z385 88),(R Z4840 u27 27),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u93 Z1513 93),Z5868,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2333 45),(R Z7322 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3263⟩,⟨⟨Z724,(R (R Z5133 u27 27) u78 78),Z724,Z724⟩,⟨(R u107 Z1828 107),(R (R Z6568 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2557 113),Z7468,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4160 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1104,(R Z5315 u27 27),Z1104,Z1104⟩,⟨Z2038,Z6942,Z2038,Z2038⟩,⟨(R u56 Z2843 56),Z7798,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z271,Z4664,Z271,Z271⟩,⟨(R u26 Z1324 26),(R Z5699 u27 27),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2214 43),Z7198,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3105⟩,⟨⟨Z459,Z4880,Z459,Z459⟩,⟨(R u93 Z1554 93),Z6078,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3382⟩,⟨⟨Z812,(R Z5171 u78 78),Z812,Z812⟩,⟨Z1867,(R (R Z6686 u64 64) u128 128),Z1867,Z1867⟩,⟨Z2628,(R (R Z7551 u64 64) u128 128),Z2628,Z2628⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4192,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1133 88),Z5396,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2058,(R (R Z7021 u64 64) u128 128),Z2058,Z2058⟩,⟨Z2958,(R (R Z7841 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z309,Z4704,Z309,Z309⟩,⟨Z1407,Z5810,Z1407,Z1407⟩,⟨(R u43 Z2243 43),Z7255,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3176⟩,⟨⟨(R u107 Z554 107),(R (R Z5061 u27 27) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R u32 (R (R Z1649 u16 16) u24 24) 32) u64 64),(R (R Z6230 u64 64) u128 128),(R (R u32 (R (R Z1649 u16 16) u24 24) 32) u64 64),(R (R u32 (R (R Z1649 u16 16) u24 24) 32) u64 64)⟩,⟨(R u49 Z2505 49),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3488⟩,⟨⟨Z932,Z5193,Z932,Z932⟩,⟨(R u109 Z1924 109),(R Z6766 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2677 u120 120),Z7612,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1003,(R Z5256 u27 27),Z1003,Z1003⟩,⟨Z1980,Z6856,Z1980,Z1980⟩,⟨Z2768,(R (R Z7729 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨Z186,Z4368,Z186,Z186⟩,⟨(R (R u23 Z1172 23) u24 24),Z5492,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨Z2090,(R (R Z7136 u64 64) u128 128),Z2090,Z2090⟩,(R u43 Z3007 43)⟩,⟨⟨Z353,(R Z4767 u78 78),Z353,Z353⟩,⟨(R u93 Z1497 93),Z5845,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),(R Z7302 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u45 Z631 45),(R Z5093 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1777,(R (R Z6446 u64 64) u128 128),Z1777,Z1777⟩,⟨(R u49 Z2526 49),Z7444,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4122 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1034 88),Z5295,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2006,(R Z6919 u16 16),Z2006,Z2006⟩,⟨(R u56 (R u23 Z2797 23) 56),(R (R Z7775 u64 64) u128 128),(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨Z244,Z4592,Z244,Z244⟩,⟨(R u26 Z1312 26),(R Z5684 u27 27),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2178,(R Z7177 u16 16),Z2178,Z2178⟩,(R Z3075 u64 64)⟩,⟨⟨(R u88 Z389 88),(R Z4844 u27 27),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u93 Z1517 93),Z5992,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2337 45),(R Z7330 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3325⟩,⟨⟨(R Z749 u16 16),(R Z5157 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1849,Z6590,Z1849,Z1849⟩,⟨(R u49 Z2579 49),Z7480,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4167 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,Z5321,Z1114,Z1114⟩,⟨Z2046,Z6961,Z2046,Z2046⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7816 u64 64) u128 128),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z277,Z4675,Z277,Z277⟩,⟨Z1387,(R Z5706 u27 27),Z1387,Z1387⟩,⟨(R u43 Z2224 43),Z7216,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u26 Z478 26),Z4888,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u32 (R u23 Z1581 23) 32),(R (R Z6100 u64 64) u128 128),(R u32 (R u23 Z1581 23) 32),(R u32 (R u23 Z1581 23) 32)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7371 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3399⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5176 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1875,(R (R Z6700 u64 64) u128 128),Z1875,Z1875⟩,⟨(R u56 Z2646 56),(R (R Z7560 u64 64) u128 128),(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3769⟩⟩,⟨⟨⟨Z160,Z4220,Z160,Z160⟩,⟨(R u88 Z1137 88),Z5411,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2062,(R (R Z7026 u64 64) u128 128),Z2062,Z2062⟩,⟨(R u26 Z2965 26),(R (R Z7848 u64 64) u128 128),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u23 Z317 23),Z4708,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1411,Z5818,Z1411,Z1411⟩,⟨(R u43 Z2248 43),(R (R Z7264 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u76 Z592 76),(R Z5067 u78 78),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6256 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),Z7408,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3498⟩,⟨⟨(R Z960 u27 27),Z5203,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u109 Z1936 109),(R Z6773 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2694 49),(R (R Z7626 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3978 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1016 88),Z5279,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1984,Z6869,Z1984,Z1984⟩,⟨Z2778,Z7739,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z195 1),(R Z4484 u27 27),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120),Z5500,(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120),(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120)⟩,⟨(R Z2099 u120 120),(R (R Z7151 u64 64) u128 128),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u107 Z3035 107)⟩,⟨⟨Z366,Z4777,Z366,Z366⟩,⟨(R u93 Z1501 93),Z5852,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2325 109),(R Z7309 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3237⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5097 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1781,(R (R Z6530 u64 64) u128 128),Z1781,Z1781⟩,⟨(R u113 Z2549 113),Z7451,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4130 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),Z5301,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2021,(R Z6927 u16 16),Z2021,Z2021⟩,⟨Z2830,Z7782,Z2830,Z2830⟩⟩,⟨⟨Z260,Z4624,Z260,Z260⟩,⟨(R u26 Z1316 26),(R Z5688 u27 27),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2201,(R Z7186 u16 16),Z2201,Z2201⟩,Z3082⟩,⟨⟨(R u88 Z396 88),Z4868,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u32 (R u26 Z1531 26) 32),(R (R Z6028 u64 64) u128 128),(R u32 (R u26 Z1531 26) 32),(R u32 (R u26 Z1531 26) 32)⟩,⟨(R u109 Z2357 109),(R Z7348 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3353⟩,⟨⟨Z764,(R Z5162 u78 78),Z764,Z764⟩,⟨Z1858,Z6606,Z1858,Z1858⟩,⟨(R u113 Z2604 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4171 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1123 88),Z5326,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2050,Z6968,Z2050,Z2050⟩,⟨(R u113 Z2921 113),(R (R Z7822 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4687,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1391,Z5794,Z1391,Z1391⟩,⟨(R u107 Z2234 107),Z7239,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3139 109)⟩,⟨⟨Z512,Z4895,Z512,Z512⟩,⟨(R u93 Z1611 93),(R (R Z6166 u64 64) u128 128),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7379 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3455⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5181 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1884 u108 108),(R (R Z6712 u64 64) u128 128),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2662,Z7578,Z2662,Z2662⟩,Z3800⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4236,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1146,(R Z5447 u27 27),Z1146,Z1146⟩,⟨(R u56 Z2066 56),(R (R Z7035 u64 64) u128 128),(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z2983⟩,⟨⟨Z330,Z4732,Z330,Z330⟩,⟨(R u32 (R u26 Z1426 26) 32),Z5825,(R u32 (R u26 Z1426 26) 32),(R u32 (R u26 Z1426 26) 32)⟩,⟨(R u45 Z2301 45),(R (R Z7282 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3191⟩,⟨⟨(R u76 Z599 76),(R Z5072 u78 78),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1742,(R Z6270 u16 16),Z1742,Z1742⟩,⟨(R u113 Z2513 113),Z7414,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3536⟩,⟨⟨(R Z983 u87 87),(R Z5210 u27 27),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1956,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1956,Z1956⟩,⟨(R u113 Z2714 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4004 u27 27),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,Z5284,Z1025,Z1025⟩,⟨Z1989,(R (R Z6880 u64 64) u128 128),Z1989,Z1989⟩,⟨(R Z2782 u120 120),Z7748,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4494 u27 27),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R u88 Z1253 88) u96 96) u120 120),Z5507,(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R (R u88 Z1253 88) u96 96) u120 120)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7162 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4783,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1506 93),Z5860,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨Z2329,(R Z7316 u16 16),Z2329,Z2329⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z692 u16 16),(R (R Z5129 u27 27) u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u107 Z1815 107),Z6548,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2553 113),Z7458,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4144 u27 27) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1100,Z5306,Z1100,Z1100⟩,⟨Z2029,Z6935,Z2029,Z2029⟩,⟨(R (R Z2837 u87 87) u120 120),(R (R Z7793 u64 64) u128 128),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z267,Z4644,Z267,Z267⟩,⟨(R u26 Z1320 26),(R Z5693 u27 27),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R Z2205 u108 108),Z7192,(R Z2205 u108 108),(R Z2205 u108 108)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4874,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1535 32),Z6058,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u109 Z2363 109),(R Z7356 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3373⟩,⟨⟨Z775,(R Z5166 u78 78),Z775,Z775⟩,⟨Z1862,(R (R Z6650 u64 64) u128 128),Z1862,Z1862⟩,⟨(R u113 Z2614 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4182 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1127,Z5382,Z1127,Z1127⟩,⟨Z2054,Z6997,Z2054,Z2054⟩,⟨Z2942,(R (R Z7832 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R Z298 u78 78),Z4698,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1398,Z5802,Z1398,Z1398⟩,⟨(R u107 Z2238 107),(R (R Z7247 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4902,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u32 Z1626 32),Z6194,(R u32 Z1626 32),(R u32 Z1626 32)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z7388 u16 16),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3462⟩,⟨⟨Z906,(R Z5186 u78 78),Z906,Z906⟩,⟨(R Z1889 u108 108),(R Z6748 u16 16),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2669,(R (R Z7596 u64 64) u128 128),Z2669,Z2669⟩,Z3829⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4248,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u23 Z1162 23),(R Z5452 u27 27),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2076,(R Z7059 u16 16),Z2076,Z2076⟩,Z2993⟩,⟨⟨Z341,(R (R Z4756 u27 27) u78 78),Z341,Z341⟩,⟨Z1448,Z5830,Z1448,Z1448⟩,⟨(R u45 Z2311 45),(R (R Z7292 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3204⟩,⟨⟨(R u76 Z608 76),(R Z5080 u78 78),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1768,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1768,Z1768⟩,⟨(R u113 Z2517 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3614⟩,⟨⟨(R Z988 u87 87),Z5220,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1965,(R (R Z6805 u64 64) u128 128),Z1965,Z1965⟩,⟨(R u113 Z2726 113),Z7694,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3880,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z997,(R Z5252 u27 27),Z997,Z997⟩,⟨Z1975,Z6850,Z1975,Z1975⟩,⟨(R u56 Z2749 56),(R (R Z7704 u64 64) u128 128),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u76 Z182 76),(R Z4266 u27 27),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u23 Z1167 23),Z5483,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2084,Z7098,Z2084,Z2084⟩,(R Z2998 u90 90)⟩,⟨⟨(R Z350 u87 87),(R Z4763 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u93 Z1494 93),Z5838,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),(R Z7298 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3209⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R Z5086 u78 78),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1774,(R (R Z6346 u64 64) u128 128),Z1774,Z1774⟩,⟨(R u49 Z2523 49),Z7441,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4044,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1031,Z5291,Z1031,Z1031⟩,⟨Z1994,(R (R Z6916 u64 64) u128 128),Z1994,Z1994⟩,⟨Z2787,(R (R Z7762 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z233 65),(R Z4508 u27 27),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1309 26),(R Z5679 u27 27),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2175,(R Z7173 u16 16),Z2175,Z2175⟩,Z3067⟩,⟨⟨Z386,(R Z4841 u27 27),Z386,Z386⟩,⟨(R u93 Z1514 93),Z5872,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2334 45),(R Z7325 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3317⟩,⟨⟨(R Z746 u16 16),(R (R Z5135 u27 27) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1830 107),Z6570,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2558 113),Z7474,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4164 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,Z5318,Z1105,Z1105⟩,⟨Z2041,Z6943,Z2041,Z2041⟩,⟨(R u56 Z2846 56),Z7803,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z272,Z4668,Z272,Z272⟩,⟨(R u26 Z1325 26),(R Z5700 u27 27),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2221 43),Z7200,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u26 Z469 26),Z4882,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),Z6086,(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7365 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3392⟩,⟨⟨(R u76 Z821 76),(R Z5172 u78 78),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1869,(R (R Z6688 u64 64) u128 128),Z1869,Z1869⟩,⟨(R u56 Z2635 56),Z7552,(R u56 Z2635 56),(R u56 Z2635 56)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4206 u27 27),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1134 88),Z5402,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u56 Z2059 56),Z7022,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u26 Z2959 26),(R (R Z7842 u64 64) u128 128),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u23 Z310 23),Z4705,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1408,Z5814,Z1408,Z1408⟩,⟨(R u43 Z2244 43),(R (R Z7256 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3178⟩,⟨⟨(R u107 Z556 107),(R Z5064 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R u32 (R (R Z1650 u16 16) u24 24) 32) u64 64),(R (R Z6232 u64 64) u128 128),(R (R u32 (R (R Z1650 u16 16) u24 24) 32) u64 64),(R (R u32 (R (R Z1650 u16 16) u24 24) 32) u64 64)⟩,⟨(R u113 Z2506 113),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3491⟩,⟨⟨(R Z933 u90 90),(R Z5196 u27 27),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u109 Z1925 109),(R Z6769 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2679 u120 120),(R (R Z7617 u64 64) u128 128),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1004,(R Z5257 u27 27),Z1004,Z1004⟩,⟨Z1981,Z6858,Z1981,Z1981⟩,⟨Z2769,(R (R Z7731 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R u76 Z187 76),(R Z4477 u27 27),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R (R u23 Z1173 23) u24 24),Z5494,(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z2093,Z7137,Z2093,Z2093⟩,(R u107 Z3028 107)⟩,⟨⟨Z354,(R Z4772 u27 27),Z354,Z354⟩,⟨(R u93 Z1498 93),Z5846,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),(R Z7305 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u45 Z633 45),(R Z5094 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1778,(R (R Z6448 u64 64) u128 128),Z1778,Z1778⟩,⟨(R u49 Z2528 49),Z7447,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4124 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1039,Z5297,Z1039,Z1039⟩,⟨Z2017,(R Z6923 u16 16),Z2017,Z2017⟩,⟨Z2804,Z7776,Z2804,Z2804⟩⟩,⟨⟨Z247,Z4596,Z247,Z247⟩,⟨(R u26 Z1313 26),(R Z5685 u27 27),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2198,(R Z7178 u16 16),Z2198,Z2198⟩,(R Z3077 u64 64)⟩,⟨⟨(R u88 Z391 88),(R Z4846 u27 27),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u93 Z1518 93),Z6012,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2338 45),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3337⟩,⟨⟨Z752,(R Z5158 u78 78),Z752,Z752⟩,⟨Z1850,Z6594,Z1850,Z1850⟩,⟨(R u49 Z2588 49),(R (R Z7482 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3707⟩⟩,⟨⟨⟨Z87,(R Z4168 u78 78),Z87,Z87⟩,⟨Z1115,Z5322,Z1115,Z1115⟩,⟨Z2047,Z6962,Z2047,Z2047⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7817 u64 64) u128 128),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z285,Z4676,Z285,Z285⟩,⟨Z1388,(R Z5707 u27 27),Z1388,Z1388⟩,⟨(R u43 Z2225 43),Z7217,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u76 Z489 76),Z4889,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u32 Z1582 32),(R Z6108 u16 16),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2435,(R Z7373 u16 16),Z2435,Z2435⟩,Z3451⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5177 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1876,(R (R Z6706 u64 64) u128 128),Z1876,Z1876⟩,⟨(R u56 Z2647 56),(R (R Z7563 u64 64) u128 128),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3773⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4224,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1138,Z5416,Z1138,Z1138⟩,⟨(R u56 Z2063 56),(R (R Z7030 u64 64) u128 128),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2973,(R (R Z7850 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u23 Z320 23),Z4724,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1412,Z5820,Z1412,Z1412⟩,⟨(R u43 Z2250 43),(R (R Z7271 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u76 Z594 76),(R Z5068 u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6258 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3517⟩,⟨⟨Z970,Z5205,Z970,Z970⟩,⟨Z1939,(R Z6774 u16 16),Z1939,Z1939⟩,⟨(R u113 Z2708 113),Z7627,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3980 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1020 88),Z5280,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1985,(R (R Z6873 u64 64) u128 128),Z1985,Z1985⟩,⟨Z2779,(R (R Z7740 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z200 1),(R Z4488 u27 27),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u88 (R Z1250 u87 87) 88) u120 120),Z5501,(R (R u88 (R Z1250 u87 87) 88) u120 120),(R (R u88 (R Z1250 u87 87) 88) u120 120)⟩,⟨(R Z2100 u120 120),(R (R Z7157 u64 64) u128 128),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z375 u16 16),Z4778,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1503 93),Z5854,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2326 109),(R Z7310 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3250⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5099 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1782,(R (R Z6532 u64 64) u128 128),Z1782,Z1782⟩,⟨(R u113 Z2550 113),(R (R Z7452 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4132 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),Z5302,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2022,(R Z6928 u16 16),Z2022,Z2022⟩,⟨(R Z2834 u120 120),(R (R Z7786 u64 64) u128 128),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z261,Z4626,Z261,Z261⟩,⟨(R u26 Z1317 26),(R Z5690 u27 27),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R Z2202 u108 108),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z2202 u108 108),(R Z2202 u108 108)⟩,Z3087⟩,⟨⟨(R u88 Z398 88),Z4869,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u32 (R u26 Z1532 26) 32),Z6034,(R u32 (R u26 Z1532 26) 32),(R u32 (R u26 Z1532 26) 32)⟩,⟨(R u109 Z2358 109),(R Z7351 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3357⟩,⟨⟨Z772,(R Z5163 u78 78),Z772,Z772⟩,⟨Z1859,Z6620,Z1859,Z1859⟩,⟨(R u113 Z2605 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4172 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1124 88),(R Z5358 u27 27),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2051,(R (R Z6970 u64 64) u128 128),Z2051,Z2051⟩,⟨(R u113 Z2928 113),(R (R Z7826 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4688,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1394,Z5795,Z1394,Z1394⟩,⟨(R u107 Z2235 107),Z7242,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u43 Z525 43),Z4896,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u93 Z1614 93),(R (R Z6168 u64 64) u128 128),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7382 u16 16) u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3456⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5182 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1885 u108 108),(R Z6715 u16 16),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2663,Z7584,Z2663,Z2663⟩,Z3826⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4242,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u23 Z1159 23),(R Z5448 u27 27),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2067,(R (R Z7036 u64 64) u128 128),Z2067,Z2067⟩,Z2984⟩,⟨⟨Z331,(R Z4751 u78 78),Z331,Z331⟩,⟨(R u26 Z1428 26),Z5826,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u45 Z2307 45),(R (R Z7286 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3193⟩,⟨⟨(R u76 Z602 76),(R Z5073 u78 78),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1754,(R Z6278 u16 16),Z1754,Z1754⟩,⟨(R u113 Z2514 113),Z7417,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3540⟩,⟨⟨(R Z984 u87 87),Z5216,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1959,Z6790,Z1959,Z1959⟩,⟨(R u113 Z2718 113),Z7688,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4030,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1026 88),Z5285,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1990,(R (R Z6882 u64 64) u128 128),Z1990,Z1990⟩,⟨(R Z2783 u120 120),(R (R Z7753 u64 64) u128 128),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4495 u27 27),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),Z5508,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7166 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3045 107)⟩,⟨⟨Z380,Z4784,Z380,Z380⟩,⟨(R u93 Z1507 93),Z5861,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2330 45),(R Z7318 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z694 u16 16),(R (R Z5130 u27 27) u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u107 Z1818 107),Z6552,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2554 113),Z7459,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4154 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1101,Z5310,Z1101,Z1101⟩,⟨Z2032,Z6936,Z2032,Z2032⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R Z7795 u64 64) u128 128),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z268,Z4648,Z268,Z268⟩,⟨(R u26 Z1321 26),(R Z5695 u27 27),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2206,Z7193,Z2206,Z2206⟩,(R Z3102 u108 108)⟩,⟨⟨(R u65 Z440 65),Z4875,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1536 26),Z6070,(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7357 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3375⟩,⟨⟨Z776,(R Z5167 u78 78),Z776,Z776⟩,⟨Z1863,Z6658,Z1863,Z1863⟩,⟨(R u113 Z2616 113),Z7531,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4184 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1128,Z5383,Z1128,Z1128⟩,⟨(R u56 Z2055 56),(R (R Z7000 u64 64) u128 128),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2946,Z7834,Z2946,Z2946⟩⟩,⟨⟨(R Z299 u78 78),Z4700,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1399,Z5805,Z1399,Z1399⟩,⟨(R u107 Z2239 107),Z7248,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4903,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u32 (R (R Z1646 u16 16) u24 24) 32),Z6198,(R u32 (R (R Z1646 u16 16) u24 24) 32),(R u32 (R (R Z1646 u16 16) u24 24) 32)⟩,⟨(R Z2483 u108 108),(R Z7390 u16 16),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3464⟩,⟨⟨Z922,(R Z5190 u78 78),Z922,Z922⟩,⟨Z1890,(R (R Z6763 u64 64) u128 128),Z1890,Z1890⟩,⟨Z2674,Z7597,Z2674,Z2674⟩,Z3830⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4250,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u23 Z1163 23),(R Z5453 u27 27),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2077,(R Z7060 u16 16),Z2077,Z2077⟩,(R Z2994 u90 90)⟩,⟨⟨Z344,(R Z4759 u78 78),Z344,Z344⟩,⟨(R u76 Z1449 76),Z5831,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2313 109),(R Z7293 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z5081 u78 78),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1769,Z6312,Z1769,Z1769⟩,⟨(R u113 Z2518 113),Z7434,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3615⟩,⟨⟨Z989,Z5221,Z989,Z989⟩,⟨Z1967,(R (R Z6817 u64 64) u128 128),Z1967,Z1967⟩,⟨Z2731,Z7695,Z2731,Z2731⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z998,(R Z5253 u27 27),Z998,Z998⟩,⟨Z1976,Z6851,Z1976,Z1976⟩,⟨(R u56 Z2750 56),Z7712,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u76 Z184 76),Z4362,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u23 Z1168 23),Z5486,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2086,(R (R Z7106 u64 64) u128 128),Z2086,Z2086⟩,Z2999⟩,⟨⟨(R Z351 u87 87),(R Z4765 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u93 Z1495 93),Z5841,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),(R Z7299 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3210 u128 128)⟩,⟨⟨Z618,(R Z5087 u78 78),Z618,Z618⟩,⟨Z1775,(R (R Z6348 u64 64) u128 128),Z1775,Z1775⟩,⟨(R u49 Z2524 49),Z7442,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3620⟩⟩,⟨⟨⟨Z35,Z4046,Z35,Z35⟩,⟨(R u88 Z1032 88),Z5292,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1995,(R Z6917 u16 16),Z1995,Z1995⟩,⟨(R u56 Z2795 56),(R (R Z7765 u64 64) u128 128),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4510 u27 27),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1310 26),(R Z5681 u27 27),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2176,(R Z7174 u16 16),Z2176,Z2176⟩,(R Z3073 u64 64)⟩,⟨⟨(R u88 Z387 88),(R Z4842 u27 27),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R u93 Z1515 93),Z5972,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2335 45),(R Z7327 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3321⟩,⟨⟨(R Z747 u16 16),(R (R Z5136 u27 27) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1833,Z6574,Z1833,Z1833⟩,⟨Z2574,Z7475,Z2574,Z2574⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4165 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1112,Z5319,Z1112,Z1112⟩,⟨Z2043,(R (R Z6945 u64 64) u128 128),Z2043,Z2043⟩,⟨(R u56 Z2852 56),(R (R Z7807 u64 64) u128 128),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z273,Z4672,Z273,Z273⟩,⟨(R u26 Z1326 26),(R Z5701 u27 27),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2222 43),(R (R Z7201 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u26 Z476 26),Z4884,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1572,Z6094,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7368 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3393⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z5173 u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1870,Z6694,Z1870,Z1870⟩,⟨(R u56 Z2639 56),(R (R Z7556 u64 64) u128 128),(R u56 Z2639 56),(R u56 Z2639 56)⟩,Z3763⟩⟩,⟨⟨⟨Z139,(R Z4208 u27 27),Z139,Z139⟩,⟨(R u88 Z1135 88),Z5403,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2060,Z7023,Z2060,Z2060⟩,⟨(R u26 Z2961 26),(R (R Z7845 u64 64) u128 128),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R u23 Z314 23),Z4706,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1409,Z5815,Z1409,Z1409⟩,⟨(R u43 Z2245 43),Z7260,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u107 Z557 107),(R Z5065 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R u32 (R (R Z1651 u16 16) u24 24) 32) u64 64),(R Z6236 u16 16),(R (R u32 (R (R Z1651 u16 16) u24 24) 32) u64 64),(R (R u32 (R (R Z1651 u16 16) u24 24) 32) u64 64)⟩,⟨(R u113 Z2507 113),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3495⟩,⟨⟨(R Z934 u90 90),Z5199,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u109 Z1930 109),(R Z6770 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2680 u120 120),Z7619,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1005,Z5277,Z1005,Z1005⟩,⟨Z1982,(R (R Z6862 u64 64) u128 128),Z1982,Z1982⟩,⟨Z2770,(R (R Z7732 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨Z190,(R Z4479 u27 27),Z190,Z190⟩,⟨(R u88 Z1239 88),Z5497,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R Z2096 u120 120),(R (R Z7144 u64 64) u128 128),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u107 Z3031 107)⟩,⟨⟨Z357,Z4775,Z357,Z357⟩,⟨(R u93 Z1499 93),Z5850,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u109 Z657 109),(R Z5095 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1779,Z6510,Z1779,Z1779⟩,⟨(R u49 Z2529 49),Z7449,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4125 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1042,Z5298,Z1042,Z1042⟩,⟨Z2018,(R Z6924 u16 16),Z2018,Z2018⟩,⟨(R u23 Z2807 23),Z7777,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z251,Z4612,Z251,Z251⟩,⟨(R u26 Z1314 26),(R Z5686 u27 27),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2199,(R Z7183 u16 16),Z2199,Z2199⟩,(R Z3078 u64 64)⟩,⟨⟨(R u88 Z393 88),(R Z4847 u27 27),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1519,Z6014,Z1519,Z1519⟩,⟨(R u45 Z2339 45),(R Z7343 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3351⟩,⟨⟨Z758,(R Z5159 u78 78),Z758,Z758⟩,⟨Z1853,(R (R Z6598 u64 64) u128 128),Z1853,Z1853⟩,⟨(R u113 Z2602 113),Z7483,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3708⟩⟩,⟨⟨⟨Z88,(R Z4169 u78 78),Z88,Z88⟩,⟨(R Z1121 u24 24),Z5324,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2048,Z6965,Z2048,Z2048⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z7819,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z286,Z4684,Z286,Z286⟩,⟨Z1389,Z5789,Z1389,Z1389⟩,⟨(R u107 Z2232 107),(R (R Z7226 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u76 Z500 76),Z4891,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u23 Z1592 23),Z6158,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R Z2456 u64 64),(R Z7374 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3452⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5178 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1879,(R (R Z6708 u64 64) u128 128),Z1879,Z1879⟩,⟨Z2648,(R (R Z7565 u64 64) u128 128),Z2648,Z2648⟩,Z3794⟩⟩,⟨⟨⟨Z164,Z4228,Z164,Z164⟩,⟨Z1140,Z5417,Z1140,Z1140⟩,⟨Z2064,Z7031,Z2064,Z2064⟩,⟨Z2975,(R (R Z7851 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z322,Z4726,Z322,Z322⟩,⟨Z1413,Z5821,Z1413,Z1413⟩,⟨(R u45 Z2299 45),(R (R Z7277 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u76 Z596 76),(R Z5070 u78 78),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6264 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),Z7412,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3521⟩,⟨⟨Z971,Z5206,Z971,Z971⟩,⟨Z1943,(R Z6775 u16 16),Z1943,Z1943⟩,⟨(R u113 Z2712 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3984,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1021 88),Z5282,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1986,Z6875,Z1986,Z1986⟩,⟨Z2780,Z7745,Z2780,Z2780⟩⟩,⟨⟨(R u1 Z206 1),(R Z4492 u27 27),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R u88 (R Z1251 u87 87) 88) u96 96) u120 120),Z5502,(R (R (R u88 (R Z1251 u87 87) 88) u96 96) u120 120),(R (R (R u88 (R Z1251 u87 87) 88) u96 96) u120 120)⟩,⟨(R Z2101 u120 120),Z7158,(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4781,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1504 93),Z5855,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2327 109),(R Z7312 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3252⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5100 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1784,Z6538,Z1784,Z1784⟩,⟨(R u113 Z2551 113),Z7456,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4141 u27 27) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1091 u87 87),Z5304,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2026,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2026,Z2026⟩,⟨(R (R Z2835 u87 87) u120 120),Z7788,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z262,Z4628,Z262,Z262⟩,⟨(R u26 Z1318 26),(R Z5691 u27 27),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2203 u108 108),Z7189,(R Z2203 u108 108),(R Z2203 u108 108)⟩,Z3093⟩,⟨⟨(R u88 Z399 88),Z4871,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R u32 Z1533 32),(R Z6038 u16 16),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u109 Z2360 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3359⟩,⟨⟨Z773,(R Z5164 u78 78),Z773,Z773⟩,⟨Z1860,Z6630,Z1860,Z1860⟩,⟨(R u113 Z2612 113),Z7492,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4178 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1125 88),(R Z5361 u27 27),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u56 Z2052 56),Z6988,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u113 Z2934 113),(R (R Z7829 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z296,Z4690,Z296,Z296⟩,⟨Z1395,Z5797,Z1395,Z1395⟩,⟨(R u107 Z2236 107),Z7244,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u43 Z530 43),Z4897,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1617,(R Z6170 u16 16),Z1617,Z1617⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7385 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3458⟩,⟨⟨Z883,(R Z5184 u78 78),Z883,Z883⟩,⟨(R Z1887 u108 108),(R (R Z6730 u64 64) u128 128),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2664,(R (R Z7587 u64 64) u128 128),Z2664,Z2664⟩,Z3827⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4244,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u23 Z1160 23),(R Z5449 u27 27),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u56 Z2068 56),(R Z7053 u16 16),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z2986⟩,⟨⟨Z333,(R Z4752 u78 78),Z333,Z333⟩,⟨(R u32 Z1431 32),Z5827,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u45 Z2309 45),(R (R Z7289 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3202⟩,⟨⟨(R u76 Z603 76),(R (R Z5076 u27 27) u78 78),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1755,(R Z6288 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z7419,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3543⟩,⟨⟨(R Z985 u87 87),Z5217,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1962,(R (R Z6792 u64 64) u128 128),Z1962,Z1962⟩,⟨(R u113 Z2719 113),Z7691,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4032,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1027 88),Z5286,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1991,(R (R Z6883 u64 64) u128 128),Z1991,Z1991⟩,⟨(R Z2784 u120 120),Z7754,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4496 u27 27),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),(R Z5672 u27 27),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7169 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3047⟩,⟨⟨(R u88 Z382 88),Z4798,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u93 Z1509 93),Z5862,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2331 45),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z695 u16 16),(R (R Z5131 u27 27) u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u107 Z1819 107),Z6562,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2555 113),(R (R Z7460 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4156 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1102,Z5311,Z1102,Z1102⟩,⟨Z2034,Z6937,Z2034,Z2034⟩,⟨(R Z2839 u87 87),(R (R Z7796 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z269,Z4652,Z269,Z269⟩,⟨(R u26 Z1322 26),(R Z5696 u27 27),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2212 43),Z7196,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4876,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1537 26),Z6072,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7358 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3378⟩,⟨⟨(R u76 Z808 76),(R Z5169 u78 78),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1864,(R (R Z6672 u64 64) u128 128),Z1864,Z1864⟩,⟨(R u113 Z2617 113),Z7536,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4186 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1131,Z5384,Z1131,Z1131⟩,⟨Z2056,Z7005,Z2056,Z2056⟩,⟨(R u26 Z2950 26),(R (R Z7836 u64 64) u128 128),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z300,Z4701,Z300,Z300⟩,⟨Z1403,Z5806,Z1403,Z1403⟩,⟨(R u107 Z2240 107),Z7251,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z5057 u78 78),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R (R u32 (R Z1647 u24 24) 32) u64 64),Z6218,(R (R u32 (R Z1647 u24 24) 32) u64 64),(R (R u32 (R Z1647 u24 24) 32) u64 64)⟩,⟨(R (R Z2484 u108 108) u128 128),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,Z3465⟩,⟨⟨(R Z930 u90 90),(R Z5191 u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u45 Z1892 45),(R Z6764 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2675 u120 120),Z7601,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3831⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4252,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u23 Z1164 23),Z5473,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2079,(R Z7065 u16 16),Z2079,Z2079⟩,(R Z2995 u90 90)⟩,⟨⟨(R Z347 u87 87),(R Z4760 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u76 Z1459 76),Z5835,(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u109 Z2314 109),(R Z7294 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z5082 u78 78),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1770,Z6326,Z1770,Z1770⟩,⟨(R u113 Z2519 113),Z7435,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3616⟩,⟨⟨Z991,(R Z5249 u27 27),Z991,Z991⟩,⟨Z1969,Z6842,Z1969,Z1969⟩,⟨Z2734,(R (R Z7696 u64 64) u128 128),Z2734,Z2734⟩,Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31425 ok31425)
