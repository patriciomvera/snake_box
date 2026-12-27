import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s28740 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138551552344104) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 112155286634524) (lf 1368103) (lf 1368103)) (node (lf 936861435992506508) (lf 9298167918430513791028) (lf 936861435992506508) (lf 936861435992506508)) (lf 17114833147)) (node (node (lf 10268844169) (lf 1135014320964337722) (lf 10268844169) (lf 10268844169)) (node (lf 4362477609) (lf 1008893184392364062) (lf 4362477609) (lf 4362477609)) (node (lf 1777815) (lf 127552476479496) (lf 1777815) (lf 1777815)) (lf 3424537)) (node (node (lf 10035389090457605750792) (lf 9371720687753653223440) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105565331554456) (lf 837768490630152232) (lf 105565331554456) (lf 105565331554456)) (node (lf 9003074085041038983332) (lf 134151425392676) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408207)) (node (node (lf 6715326495144419672198) (lf 1008889885857480728) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 13758931077) (lf 112162400469046) (lf 13758931077) (lf 13758931077)) (node (lf 7315726417) (lf 114361021104176) (lf 7315726417) (lf 7315726417)) (lf 107212047712272))) (node (node (node (lf 1335443) (lf 13087752250) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 13825064988) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532684431) (lf 9298077847537477845046) (lf 131405532684431) (lf 131405532684431)) (lf 16980599021)) (node (node (lf 15944059559947) (lf 1135023662652096579) (lf 15944059559947) (lf 15944059559947)) (node (lf 92487031319405306755432466) (lf 123155906297886) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15101272217) (lf 93467883945996) (lf 15101272217) (lf 15101272217)) (lf 3195173)) (node (node (lf 10109040946669330530323) (lf 9297969740255699828752) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 1126004372998013082) (lf 954865381221548072) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7315742763) (lf 130853695766576) (lf 7315742763) (lf 7315742763)) (lf 3408225)) (node (node (lf 3959660571) (lf 138548666662936) (lf 3959660571) (lf 3959660571)) (node (lf 15637995717) (lf 123158187999296) (lf 15637995717) (lf 15637995717)) (node (lf 2007157) (lf 130857453863016) (lf 2007157) (lf 2007157)) (lf 878296495538143256))) (node (node (node (lf 13221601413) (lf 837768497676632116) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 927841584031383580) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223377) (lf 9298077849736501100602) (lf 6510223377) (lf 6510223377)) (lf 17114603713)) (node (node (lf 918828891648401546) (lf 9297843639466133225488) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64324987297813) (lf 7822239229252087496734) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272273) (lf 8707800028486463782924) (lf 15101272273) (lf 15101272273)) (lf 3506485)) (node (node (lf 83417800140907063963435012) (lf 7600923328666862616592) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115691405471) (lf 1144037459110920232) (lf 106115691405471) (lf 106115691405471)) (node (lf 8389500973) (lf 134154378182736) (lf 8389500973) (lf 8389500973)) (lf 3277173)) (node (node (lf 1302559) (lf 9297996766251510611992) (lf 1302559) (lf 1302559)) (node (lf 1044949476048404616) (lf 139654889193596) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 139104664461493) (lf 1597468))) (node (node (node (lf 13355835527) (lf 954870335600754742) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577741) (lf 1135020364117164060) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531287650886656020) (lf 9298113889528636407886) (lf 1531287650886656020) (lf 1531287650886656020)) (lf 3514795)) (node (node (lf 7600770206283894702214) (lf 7600770206279531741200) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11437512784544503480342) (lf 9298113863140357341214) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1990819) (lf 90169885884436) (lf 1990819) (lf 1990819)) (lf 3473729)) (node (node (lf 1677910035) (lf 1134990677302804504) (lf 1677910035) (lf 1677910035)) (node (lf 175926223028272) (lf 7527109346167288709164) (lf 175926223028272) (lf 175926223028272)) (node (lf 1957999) (lf 129753378816036) (lf 1957999) (lf 1957999)) (lf 3473789)) (node (node (lf 1351843) (lf 774706000279355420) (lf 1351843) (lf 1351843)) (node (lf 59928551710733) (lf 7600923348458071916596) (lf 59928551710733) (lf 59928551710733)) (lf 17114783927) (lf 10940039198)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008913530458210348) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126456052375714) (lf 138546786926620) (lf 126456052375714) (lf 126456052375714)) (node (lf 61028197523471) (lf 7527109351664846848054) (lf 61028197523471) (lf 61028197523471)) (lf 17114816755)) (node (node (lf 2885804043) (lf 927847087293972544) (lf 2885804043) (lf 2885804043)) (node (lf 12886352044) (lf 6641602572536254922782) (lf 12886352044) (lf 12886352044)) (node (lf 135254427353238) (lf 8560027915313891016712) (lf 135254427353238) (lf 135254427353238)) (lf 3391773)) (node (node (lf 97316511015049) (lf 105562780467216) (lf 97316511015049) (lf 97316511015049)) (node (lf 1531963) (lf 1008905279020367912) (lf 1531963) (lf 1531963)) (node (lf 16577798375) (lf 114360350015526) (lf 16577798375) (lf 16577798375)) (lf 3391829)) (node (node (lf 1261056275853262868) (lf 6715389545532692463640) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 117111747289221) (lf 138550679928886) (lf 117111747289221) (lf 117111747289221)) (node (lf 1657385143260479568) (lf 8560145030894435418160) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 878301992559493136))) (node (node (node (lf 1409359877) (lf 13826023502) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532266470469812234) (lf 17046683676) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1071971074416623758) (lf 8265096208204882935862) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1720444884832141422)) (node (node (lf 42333143965709) (lf 1144037461594194016) (lf 42333143965709) (lf 42333143965709)) (node (lf 102816485367955) (lf 6862999530218191224862) (lf 102816485367955) (lf 102816485367955)) (node (lf 1007643) (lf 130851279847436) (lf 1007643) (lf 1007643)) (lf 3211559)) (node (node (lf 12013756563) (lf 7527091316375616405520) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244535) (lf 918839882200645672) (lf 35738356244535) (lf 35738356244535)) (node (lf 16846266603) (lf 127555295051826) (lf 16846266603) (lf 16846266603)) (lf 3514795)) (node (node (lf 10671579283) (lf 8264952076524132401176) (lf 10671579283) (lf 10671579283)) (node (lf 15637995657) (lf 116561923440716) (lf 15637995657) (lf 15637995657)) (lf 8389566565) (lf 878307490654584856))) (node (node (node (lf 7231862348606289805445) (lf 918833290969448500) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416805) (lf 1144014369366392860) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101206735) (lf 9298167921729048674362) (lf 15101206735) (lf 15101206735)) (lf 139654889996480)) (node (node (lf 17043571204107) (lf 9663905808) (lf 17043571204107) (lf 17043571204107)) (node (lf 12148170901) (lf 7084387480700872769566) (lf 12148170901) (lf 12148170901)) (node (lf 1925349) (lf 130851414065166) (lf 1925349) (lf 1925349)) (lf 3424567)) (node (node (lf 117108257235091) (lf 9371864802941729341456) (lf 117108257235091) (lf 117108257235091)) (node (lf 140200686117023) (lf 105564659515436) (lf 140200686117023) (lf 140200686117023)) (node (lf 139104127639725) (lf 130857722298476) (lf 139104127639725) (lf 139104127639725)) (lf 3408249)) (node (node (lf 1288063580368977934) (lf 9371810764144247308312) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1663051) (lf 7822239241346715402292) (lf 1663051) (lf 1663051)) (lf 1135041812513980596) (lf 102265520603164))) (node (node (node (lf 1122313) (lf 1135007172595253302) (lf 1122313) (lf 1122313)) (node (lf 8707655931444491223180) (lf 1144030862041055260) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 134154915848340) (lf 9372081013107238862932) (lf 134154915848340) (lf 134154915848340)) (lf 3178765)) (node (node (lf 927828394254614662) (lf 9664004112) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16577388723) (lf 11543085096) (lf 16577388723) (lf 16577388723)) (node (lf 7315693605) (lf 104463537258516) (lf 7315693605) (lf 7315693605)) (lf 3178821)) (node (node (lf 2080563219) (lf 86871619387416) (lf 2080563219) (lf 2080563219)) (node (lf 1581233) (lf 9371954890327439704108) (lf 1581233) (lf 1581233)) (node (lf 140203773452495) (lf 96768163708966) (lf 140203773452495) (lf 140203773452495)) (lf 3383707)) (node (node (lf 1351717) (lf 837756396002066460) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531386436) (lf 9371810779537410097204) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 206716105818216) (lf 1335336)))) (node (node (node (node (lf 1335429) (lf 13087703092) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 837764092583575580) (lf 26940786663461) (lf 26940786663461)) (node (lf 12322920481182758518798) (lf 9297996782744185028662) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 16846250171)) (node (node (lf 13624254603) (lf 1135014321366990912) (lf 13624254603) (lf 13624254603)) (node (lf 105564995944592) (lf 9371720695450234617886) (lf 105564995944592) (lf 105564995944592)) (node (lf 5973385241) (lf 8560081958509419560968) (lf 5973385241) (lf 5973385241)) (lf 3522845)) (node (node (lf 114910844559501) (lf 123154966773776) (lf 114910844559501) (lf 114910844559501)) (node (lf 11585104749883086422042) (lf 864791188308672552) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16040911015) (lf 1392682) (lf 16040911015) (lf 16040911015)) (lf 3359063)) (node (node (lf 10268893321) (lf 98966247473176) (lf 10268893321) (lf 10268893321)) (node (lf 12027736546106338197510) (lf 113262180548666) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1657384043480219696) (lf 107764890763326) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 878307490117713936))) (node (node (node (lf 2483200005) (lf 16912449571) (lf 2483200005) (lf 2483200005)) (node (lf 1053944578930204834) (lf 918833285130780700) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5436465229) (lf 9371954895824997842998) (lf 5436465229) (lf 5436465229)) (lf 14093884496544902529086)) (node (node (lf 95117487743115) (lf 5829855753602429288464) (lf 95117487743115) (lf 95117487743115)) (node (lf 6863008549520194945170) (lf 7822230222052832739358) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2056347) (lf 8560036924712169029644) (lf 2056347) (lf 2056347)) (lf 3244331)) (node (node (lf 46731190509587) (lf 9297978747454954586128) (lf 46731190509587) (lf 46731190509587)) (node (lf 69823350956087) (lf 1008918473160097832) (lf 69823350956087) (lf 69823350956087)) (node (lf 16040943819) (lf 1900648) (lf 16040943819) (lf 16040943819)) (lf 3309923)) (node (node (lf 12550627467) (lf 7084369463003828371480) (lf 12550627467) (lf 12550627467)) (node (lf 15638143173) (lf 116562057658446) (lf 15638143173) (lf 15638143173)) (lf 7852564533) (lf 1135014318682636312))) (node (node (node (lf 4764852231) (lf 1008913530995081268) (lf 4764852231) (lf 4764852231)) (node (lf 11068532859376786243596) (lf 1008908577555300380) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027432081) (lf 7822338327135587500096) (lf 14027432081) (lf 14027432081)) (lf 3195139)) (node (node (lf 87420906365067) (lf 918813493921284112) (lf 87420906365067) (lf 87420906365067)) (node (lf 16443154597) (lf 9371783745845017919518) (lf 16443154597) (lf 16443154597)) (node (lf 1925351) (lf 90169885884436) (lf 1925351) (lf 1925351)) (lf 3391803)) (node (node (lf 117110136316053) (lf 83565568294936) (lf 117110136316053) (lf 117110136316053)) (node (lf 140200551833759) (lf 123156845821996) (lf 140200551833759) (lf 140200551833759)) (node (lf 130307497500845) (lf 91270471270436) (lf 130307497500845) (lf 130307497500845)) (lf 3506553)) (node (node (lf 104464276209814) (lf 9371864807339775852568) (lf 104464276209814) (lf 104464276209814)) (node (lf 13893214411) (lf 7084387492795500675124) (lf 13893214411) (lf 13893214411)) (lf 2023543) (lf 112163272884252))) (node (node (node (lf 9740061028098951421958) (lf 918841538850160698) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1450033) (lf 10603528222) (lf 1450033) (lf 1450033)) (node (lf 974937) (lf 8559919828922833928200) (lf 974937) (lf 974937)) (lf 3522833)) (node (node (lf 44531361898509) (lf 864770297587630096) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282290327) (lf 12885426216) (lf 12282290327) (lf 12282290327)) (node (lf 15638241477) (lf 91270471270436) (lf 15638241477) (lf 15638241477)) (lf 3211591)) (node (node (lf 10671562903) (lf 7822131139562495524888) (lf 10671562903) (lf 10671562903)) (node (lf 1614019) (lf 112162266251316) (lf 1614019) (lf 1614019)) (node (lf 139654017663182) (lf 96768432144426) (lf 139654017663182) (lf 139654017663182)) (lf 3506559)) (node (node (lf 88255274414891845003001860) (lf 1008893184392282140) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12249124497688531337228) (lf 9298077846437966217268) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 206715971502168) (lf 107214866432040)))) (node (node (node (node (lf 1335431) (lf 13087719478) (lf 1335431) (lf 1335431)) (node (lf 57727649128487) (lf 12214255644) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912858267791) (lf 7822284278442500816950) (lf 114912858267791) (lf 114912858267791)) (lf 1711436586065756268)) (node (node (lf 11476885643) (lf 1135019269370642508) (lf 11476885643) (lf 11476885643)) (node (lf 63225878470707) (lf 105563719991326) (lf 63225878470707) (lf 63225878470707)) (node (lf 15101272277) (lf 134149546344456) (lf 15101272277) (lf 15101272277)) (lf 3473695)) (node (node (lf 936845489248256140) (lf 7084360451406527102992) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 138001260109995) (lf 1135007169977434152) (lf 138001260109995) (lf 138001260109995)) (node (lf 860263) (lf 104465416306736) (lf 860263) (lf 860263)) (lf 3391835)) (node (node (lf 972861642219094152) (lf 112160387203096) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15503843527) (lf 139650460008506) (lf 15503843527) (lf 15503843527)) (node (lf 16443662515) (lf 127557308317776) (lf 16443662515) (lf 16443662515)) (lf 1144003925214478352))) (node (node (node (lf 11074084997) (lf 17046986878) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 1135006070465789980) (lf 1417261) (lf 1417261)) (node (lf 5436465169) (lf 7822284280641524072506) (lf 5436465169) (lf 5436465169)) (lf 17114718399)) (node (node (lf 112711552868493) (lf 6715299469142098378768) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 6863008537417445982238) (lf 1482805) (lf 1482805)) (node (lf 193520556769360) (lf 104463000387596) (lf 193520556769360) (lf 193520556769360)) (lf 3227955)) (node (node (lf 46732801155093) (lf 8264979093723850162192) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823216705567) (lf 1008922871206674472) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224444023324234301610) (lf 130854635290686) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3441009)) (node (node (lf 156132597514260) (lf 9371765728147973521432) (lf 156132597514260) (lf 156132597514260)) (node (lf 15638077577) (lf 138552693194836) (lf 15638077577) (lf 15638077577)) (lf 139104664576213) (lf 2684641308))) (node (node (node (lf 11208302727) (lf 878304194132918326) (lf 11208302727) (lf 11208302727)) (node (lf 95119232770189) (lf 1008911876090232860) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 9372081002112122585152) (lf 1744981) (lf 1744981)) (lf 3293443)) (node (node (lf 113810124972175) (lf 86871082516496) (lf 113810124972175) (lf 113810124972175)) (node (lf 1499191) (lf 9371810767442782191646) (lf 1499191) (lf 1499191)) (node (lf 1990891) (lf 104463537258516) (lf 1990891) (lf 1990891)) (lf 3350935)) (node (node (lf 954862087250813074) (lf 819738698689249304) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1581121) (lf 7527082324569524437036) (lf 1581121) (lf 1581121)) (node (lf 1067481769849749676) (lf 8560081973902582349860) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3375485)) (node (node (lf 303139) (lf 9298167903037351002136) (lf 303139) (lf 303139)) (node (lf 13893197963) (lf 8264979113515059462196) (lf 13893197963) (lf 13893197963)) (lf 8523800631) (lf 123158389325852))) (node (node (node (lf 10268778631) (lf 1008913531397734458) (lf 10268778631) (lf 10268778631)) (node (lf 35737416605713) (lf 864777994169024542) (lf 35737416605713) (lf 35737416605713)) (node (lf 974871) (lf 91268592222216) (lf 974871) (lf 974871)) (lf 3277077)) (node (node (lf 26939175837705) (lf 1143993478645350416) (lf 26939175837705) (lf 26939175837705)) (node (lf 12282405017) (lf 15033172008) (lf 12282405017) (lf 12282405017)) (node (lf 15906676901) (lf 104464611000356) (lf 15906676901) (lf 15906676901)) (lf 3440973)) (node (node (lf 12282159251) (lf 10200875032) (lf 12282159251) (lf 12282159251)) (node (lf 11953940561512599404548) (lf 138550545711156) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449976881) (lf 8781505956480817807402) (lf 7449976881) (lf 7449976881)) (lf 711647908310794256)) (node (node (lf 1026919682631049378) (lf 98959536488476) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114912724033677) (lf 9371873829932193398836) (lf 114912724033677) (lf 114912724033677)) (lf 8389615675) (lf 123156241842216))))) (node (node (node (node (node (lf 90117) (lf 11544059948) (lf 90117) (lf 90117)) (node (lf 10847144904496058220550) (lf 113254932480028) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1062963875027697804) (lf 9371954894725486215220) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16980599027)) (node (node (lf 684626317392527492) (lf 1144021520219095098) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288670225) (lf 1134993975837786142) (lf 3288670225) (lf 3288670225)) (node (lf 2023623) (lf 6125057697579801018376) (lf 2023623) (lf 2023623)) (lf 3490073)) (node (node (lf 10035389090457605734408) (lf 98965710602256) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12215287960) (lf 864790088797028392) (lf 12215287960) (lf 12215287960)) (node (lf 7047274535) (lf 96768163708966) (lf 7047274535) (lf 7047274535)) (lf 3457359)) (node (node (lf 1253401) (lf 1134990677302902808) (lf 1253401) (lf 1253401)) (node (lf 15369674949) (lf 113261912113206) (lf 15369674949) (lf 15369674949)) (node (lf 7315726385) (lf 127555160834096) (lf 7315726385) (lf 7315726385)) (lf 13087408144))) (node (node (node (lf 1597587) (lf 12886237248) (lf 1597587) (lf 1597587)) (node (lf 57727649128457) (lf 14227767324) (lf 57727649128457) (lf 57727649128457)) (node (lf 1071971074416656582) (lf 9371864823832450269238) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16980549869)) (node (node (lf 24740957888523) (lf 1135023667417153620) (lf 24740957888523) (lf 24740957888523)) (node (lf 102816619602099) (lf 138549069316126) (lf 102816619602099) (lf 102816619602099)) (node (lf 1777817) (lf 96766418878476) (lf 1777817) (lf 1777817)) (lf 3227941)) (node (node (lf 10403094675) (lf 9371756716550672252944) (lf 10403094675) (lf 10403094675)) (node (lf 1126002723126591642) (lf 1008908577555300392) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8255299691) (lf 134152230699056) (lf 8255299691) (lf 8255299691)) (lf 3440993)) (node (node (lf 2080595987) (lf 139648178307096) (lf 2080595987) (lf 2080595987)) (node (lf 13356277897) (lf 138551351017536) (lf 13356277897) (lf 13356277897)) (node (lf 8389566579) (lf 130857722298476) (lf 8389566579) (lf 8389566579)) (lf 13087473688))) (node (node (node (lf 11074183301) (lf 878304193998700596) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964965) (lf 954863182198259740) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027448525) (lf 7822347331036307374138) (lf 14027448525) (lf 14027448525)) (lf 16980385985)) (node (node (lf 918828891447050372) (lf 9371630615761105649680) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1387172460461703188) (lf 8264961087021922041886) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101264080) (lf 9003074034455920082956) (lf 15101264080) (lf 15101264080)) (lf 3522869)) (node (node (lf 83418980840614172431630340) (lf 8265006115321614434320) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 140200686117051) (lf 98967589650476) (lf 140200686117051) (lf 140200686117051)) (node (lf 7315497005) (lf 129757942218856) (lf 7315497005) (lf 7315497005)) (lf 3309941)) (node (node (lf 1288046537603203086) (lf 9371783742546483036184) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1044953874094915720) (lf 6863008549512073887796) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 139104664330421) (lf 98966985670684))) (node (node (node (lf 11208417415) (lf 1008906383028650038) (lf 11208417415) (lf 11208417415)) (node (lf 130303739076749) (lf 1144027563506122780) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704470204565) (lf 9372081009808703979598) (lf 134704470204565) (lf 134704470204565)) (lf 3547567)) (node (node (lf 927820697673220230) (lf 8264852992934283558928) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12819292339) (lf 9298167906335885885470) (lf 12819292339) (lf 12819292339)) (node (lf 8929278100447367282850) (lf 93468420816916) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506497)) (node (node (lf 2080579607) (lf 1143997876691763224) (lf 2080579607) (lf 2080579607)) (node (lf 21475369008) (lf 8264979109117012951084) (lf 21475369008) (lf 21475369008)) (node (lf 8523735119) (lf 134151425392676) (lf 8523735119) (lf 8523735119)) (lf 3506557)) (node (node (lf 1368227) (lf 10603446300) (lf 1368227) (lf 1368227)) (node (lf 44535388872717) (lf 7822284277342989189172) (lf 44535388872717) (lf 44535388872717)) (lf 16577781943) (lf 13087522846)))) (node (node (node (node (lf 1106053) (lf 12080021539) (lf 1106053) (lf 1106053)) (node (lf 126455045701766) (lf 139646432772124) (lf 126455045701766) (lf 126455045701766)) (node (lf 12322920481182758551622) (lf 7600896327959819272246) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 17114816747)) (node (node (lf 9597722763) (lf 954870336271843392) (lf 9597722763) (lf 9597722763)) (node (lf 11879678096) (lf 6862963501421172195358) (lf 11879678096) (lf 11879678096)) (node (lf 1777753) (lf 6494001586253917896712) (lf 1777753) (lf 1777753)) (lf 3440925)) (node (node (lf 114908697059465) (lf 112159850332176) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638576115755) (lf 1135006070465789992) (lf 34638576115755) (lf 34638576115755)) (node (lf 15638257863) (lf 127554489745446) (lf 15638257863) (lf 15638257863)) (lf 3424597)) (node (node (lf 1261056275853262856) (lf 6862963498122637312024) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 125908377182341) (lf 139650191573046) (lf 125908377182341) (lf 125908377182341)) (node (lf 1657385143260479536) (lf 8781505959779352690736) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 837759150552727568))) (node (node (node (lf 2483101701) (lf 14228676692) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431499) (lf 819754091852234780) (lf 102815948431499) (lf 102815948431499)) (node (lf 1071970524325265550) (lf 9298113876334496874550) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1720444884832141374)) (node (node (lf 42334217707533) (lf 1144037463741677664) (lf 42334217707533) (lf 42334217707533)) (node (lf 133603213615283) (lf 7084360459103108497438) (lf 133603213615283) (lf 133603213615283)) (node (lf 190223699492890) (lf 134149814779916) (lf 190223699492890) (lf 190223699492890)) (lf 3309863)) (node (node (lf 801725406134829203) (lf 7600878292670588829712) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 35738356244511) (lf 927847081589604392) (lf 35738356244511) (lf 35738356244511)) (node (lf 15906726091) (lf 1556542) (lf 15906726091) (lf 15906726091)) (lf 3539297)) (node (node (lf 10671579275) (lf 9297969744653746339864) (lf 10671579275) (lf 10671579275)) (node (lf 14564335813) (lf 123158993305676) (lf 14564335813) (lf 14564335813)) (lf 8389566549) (lf 918841536568459288))) (node (node (node (lf 1006706695) (lf 927840490224205876) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416781) (lf 918836583665713180) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027448465) (lf 9371954898024021098554) (lf 14027448465) (lf 14027448465)) (lf 17047486656)) (node (node (lf 17043571204103) (lf 810727101253779472) (lf 17043571204103) (lf 17043571204103)) (node (lf 16443154611) (lf 7600896314765679738910) (lf 16443154611) (lf 16443154611)) (node (lf 1990885) (lf 96766553096206) (lf 1990885) (lf 1990885)) (lf 3506487)) (node (node (lf 117110136283283) (lf 9371954874934276915216) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911309471) (lf 112161729380396) (lf 105015911309471) (lf 105015911309471)) (node (lf 130307900154029) (lf 134156257230956) (lf 130307900154029) (lf 130307900154029)) (lf 3424633)) (node (node (lf 10551816850382935736334) (lf 7600977376260437671960) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 5302231115) (lf 8264961099116549947444) (lf 5302231115) (lf 5302231115)) (lf 1135041812513849524) (lf 107214866432028))) (node (node (node (lf 22541666230281) (lf 1135014320695902262) (lf 22541666230281) (lf 22541666230281)) (node (lf 1062946280693907596) (lf 1135030259721961500) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1098997070629994644) (lf 76974940848136) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3293453)) (node (node (lf 1187857) (lf 810727101253877776) (lf 1187857) (lf 1187857)) (node (lf 12819292327) (lf 12080021544) (lf 12819292327) (lf 12819292327)) (node (lf 7852564549) (lf 129752305074196) (lf 7852564549) (lf 7852564549)) (lf 3227973)) (node (node (lf 2080563207) (lf 6641539518842936737816) (lf 2080563207) (lf 2080563207)) (node (lf 565315) (lf 100067638165556) (lf 565315) (lf 565315)) (node (lf 1144045712696983758) (lf 8560081975002093977638) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3408255)) (node (node (lf 29140078370853) (lf 918821190502694940) (lf 29140078370853) (lf 29140078370853)) (node (lf 12248998395249496195084) (lf 7600977391653600460852) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 206716105818200) (lf 1597480)))) (node (node (node (node (lf 1597573) (lf 12214255651) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 918828887084204060) (lf 22542605918217) (lf 22542605918217)) (node (lf 12322920480632667160590) (lf 9371783759039157452854) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 9372081034555501134010)) (node (node (lf 10403045515) (lf 1144021520621748288) (lf 10403045515) (lf 10403045515)) (node (lf 1466419) (lf 98966650126366) (lf 1466419) (lf 1466419)) (node (lf 794713) (lf 104462731952136) (lf 794713) (lf 794713)) (lf 3359007)) (node (node (lf 114910844559497) (lf 138548129792016) (lf 114910844559497) (lf 114910844559497)) (node (lf 105015911211163) (lf 927841584031383592) (lf 105015911211163) (lf 105015911211163)) (node (lf 16577781927) (lf 127554758180906) (lf 16577781927) (lf 16577781927)) (lf 3424599)) (node (node (lf 10268876937) (lf 100065759117336) (lf 10268876937) (lf 10268876937)) (node (lf 1695943) (lf 116560715481146) (lf 1695943) (lf 1695943)) (node (lf 7852679219) (lf 129755123646526) (lf 7852679219) (lf 7852679219)) (lf 918841536031588368))) (node (node (node (lf 4630683653) (lf 16912769148) (lf 4630683653) (lf 4630683653)) (node (lf 1053936882281627786) (lf 927840484519739420) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535523155985) (lf 9372080996614564446262) (lf 44535523155985) (lf 44535523155985)) (lf 17114816759)) (node (node (lf 112709673787531) (lf 684626310882066448) (lf 112709673787531) (lf 112709673787531)) (node (lf 8929043885775664726162) (lf 8264952079822667284510) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16778870938) (lf 93467883945996) (lf 16778870938) (lf 16778870938)) (lf 3457325)) (node (node (lf 15944596496389) (lf 9371765723749927010320) (lf 15944596496389) (lf 15944596496389)) (node (lf 69823350956063) (lf 1135019264605519912) (lf 69823350956063) (lf 69823350956063)) (node (lf 16040943787) (lf 1933420) (lf 16040943787) (lf 16040943787)) (lf 3342691)) (node (node (lf 837756402512576650) (lf 7527091320773662916632) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15637979273) (lf 123159127523406) (lf 15637979273) (lf 15637979273)) (lf 7852433461) (lf 1144021517937393688))) (node (node (node (lf 4765048839) (lf 1135006070465789987) (lf 4765048839) (lf 4765048839)) (node (lf 97318390292645) (lf 1135009369000722460) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085556881) (lf 8265060184905422045248) (lf 123709085556881) (lf 123709085556881)) (lf 3227907)) (node (node (lf 113809185431691) (lf 1008885487810871312) (lf 113809185431691) (lf 113809185431691)) (node (lf 16443154581) (lf 7527136360068471586846) (lf 16443154581) (lf 16443154581)) (node (lf 1990887) (lf 91269397528596) (lf 1990887) (lf 1990887)) (lf 3506491)) (node (node (lf 117110136283269) (lf 774702701744455704) (lf 117110136283269) (lf 117110136283269)) (node (lf 864796144299327646) (lf 138550008840236) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 139104127393965) (lf 8560036937906308562980) (lf 139104127393965) (lf 139104127393965)) (lf 3539321)) (node (node (lf 104464276209806) (lf 9298086838244058185752) (lf 104464276209806) (lf 104464276209806)) (node (lf 15772262603) (lf 7527109350565335220276) (lf 15772262603) (lf 15772262603)) (lf 1040503) (lf 116559171977244))) (node (node (node (lf 9740061028098951421956) (lf 927843788759089210) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 35737416605737) (lf 810734797835272222) (lf 35737416605737) (lf 35737416605737)) (node (lf 729111) (lf 78074452492296) (lf 729111) (lf 729111)) (lf 3391763)) (node (node (lf 26939175854089) (lf 918813493921382416) (lf 26939175854089) (lf 26939175854089)) (node (lf 16577388711) (lf 13690830888) (lf 16577388711) (lf 16577388711)) (node (lf 15638241445) (lf 93469494558756) (lf 15638241445) (lf 15638241445)) (lf 3293511)) (node (node (lf 10268893319) (lf 8264852997332330070040) (lf 10268893319) (lf 10268893319)) (node (lf 1630403) (lf 113261777895476) (lf 1630403) (lf 1630403)) (node (lf 139654017630414) (lf 127554758180906) (lf 139654017630414) (lf 139654017630414)) (lf 3539327)) (node (node (lf 88255274414894044026257412) (lf 1134993975837704220) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 130305886871749) (lf 9371864822732938641460) (lf 130305886871749) (lf 130305886871749)) (lf 2056315) (lf 105564055535656)))) (node (node (node (node (lf 1597575) (lf 12482723875) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 12482723868) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967695) (lf 8265006136212335362102) (lf 131405666967695) (lf 131405666967695)) (lf 208915598884980)) (node (node (lf 13624500363) (lf 1144026468625399884) (lf 13624500363) (lf 13624500363)) (node (lf 92484965266054652776169490) (lf 112160789856286) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1777877) (lf 78074720927756) (lf 1777877) (lf 1777877)) (lf 3490079)) (node (node (lf 936845489248256136) (lf 7527082309176361648144) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 855786745484361882) (lf 1144014369366392872) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7047274537) (lf 114361021104176) (lf 7047274537) (lf 7047274537)) (lf 3490139)) (node (node (lf 1269787) (lf 113259898847256) (lf 1269787) (lf 1269787)) (node (lf 13893165191) (lf 112163071557696) (lf 13893165191) (lf 13893165191)) (node (lf 16577880243) (lf 129756331606096) (lf 16577880243) (lf 16577880243)) (lf 1144021517400522768))) (node (node (node (lf 13221568645) (lf 17046683715) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 1144013269854748700) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223437) (lf 8265006138411358617658) (lf 6510223437) (lf 6510223437)) (lf 1148555360443678910)) (node (node (lf 112711552835717) (lf 6862873421732043227152) (lf 112711552835717) (lf 112711552835717)) (node (lf 29140480991253) (lf 7084369466302363254814) (lf 29140480991253) (lf 29140480991253)) (node (lf 23623114840) (lf 114358605185036) (lf 23623114840) (lf 23623114840)) (lf 3277107)) (node (node (lf 29139004465157) (lf 9297996761853464100880) (lf 29139004465157) (lf 29139004465157)) (node (lf 69823216672799) (lf 1135023662652096552) (lf 69823216672799) (lf 69823216672799)) (node (lf 1941613) (lf 127557308317776) (lf 1941613) (lf 1941613)) (lf 3457393)) (node (node (lf 156132597514252) (lf 7084387477402337886232) (lf 156132597514252) (lf 156132597514252)) (node (lf 15638143113) (lf 139652204838996) (lf 15638143113) (lf 15638143113)) (lf 139104664576181) (lf 10939072540))) (node (node (node (lf 13355786375) (lf 864791194952532022) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125925) (lf 1008918473160097820) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327135043605) (lf 9298086866831360507980) (lf 64327135043605) (lf 64327135043605)) (lf 3318163)) (node (node (lf 113810124955787) (lf 6641539514444890226704) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638307680295) (lf 8265060166213724373022) (lf 34638307680295) (lf 34638307680295)) (node (lf 1925315) (lf 127553281785876) (lf 1925315) (lf 1925315)) (lf 3375425)) (node (node (lf 954862087049461892) (lf 837753097467166744) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 175926223028272) (lf 8264952087519248678956) (lf 175926223028272) (lf 175926223028272)) (node (lf 1135037413930401964) (lf 97867541135396) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3391869)) (node (node (lf 319523) (lf 9371954879332323426328) (lf 319523) (lf 319523)) (node (lf 15772246155) (lf 9297996781644673400884) (lf 15772246155) (lf 15772246155)) (lf 17114783987) (lf 138551552344092))) (node (node (node (lf 84122371432581) (lf 1135009369000722467) (lf 84122371432581) (lf 84122371432581)) (node (lf 4362477613) (lf 918821190502776862) (lf 4362477613) (lf 4362477613)) (node (lf 1540295949652901910) (lf 96766150443016) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 3293461)) (node (node (lf 44533509398541) (lf 94567664025616) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953510041) (lf 16912449576) (lf 12953510041) (lf 12953510041)) (node (lf 16443547845) (lf 107763145932836) (lf 16443547845) (lf 16443547845)) (lf 3457357)) (node (node (lf 10671546503) (lf 810731499300388888) (lf 10671546503) (lf 10671546503)) (node (lf 11953940565910645915652) (lf 139650057355316) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449944145) (lf 97868346441776) (lf 7449944145) (lf 7449944145)) (lf 711647910458277904)) (node (node (lf 1026915284114751620) (lf 100059182333980) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130306155323533) (lf 8265096207105371308084) (lf 130306155323533) (lf 130306155323533)) (lf 8523833459) (lf 123151745310760))))) (node (node (node (node (node (lf 155653) (lf 13087637548) (lf 155653) (lf 155653)) (node (lf 127005875298439) (lf 116553870016540) (lf 127005875298439) (lf 127005875298439)) (node (lf 1062962225558880396) (lf 9372080995515052818484) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16980599019)) (node (node (lf 1006739467) (lf 918839888039215168) (lf 1006739467) (lf 1006739467)) (node (lf 4362477585) (lf 1144001175226744862) (lf 4362477585) (lf 4362477585)) (node (lf 1630359) (lf 6493992579054663139336) (lf 1630359) (lf 1630359)) (lf 3522841)) (node (node (lf 79724190736521) (lf 100065222246416) (lf 79724190736521) (lf 79724190736521)) (node (lf 12886392984) (lf 918833285130780712) (lf 12886392984) (lf 12886392984)) (node (lf 7449927719) (lf 1359910) (lf 7449927719) (lf 7449927719)) (lf 3490127)) (node (node (lf 1261021641035644936) (lf 1143997876691861528) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 14295801989) (lf 116560447045686) (lf 14295801989) (lf 14295801989)) (node (lf 7315529777) (lf 129754184122416) (lf 7315529777) (lf 7315529777)) (lf 810737552788455440))) (node (node (node (lf 7158066364012550996100) (lf 13087801408) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 15033171996) (lf 1400875) (lf 1400875)) (node (lf 936862535504150670) (lf 7822347328837284118582) (lf 936862535504150670) (lf 936862535504150670)) (lf 139105000128748)) (node (node (lf 15944059559941) (lf 1144030866671910996) (lf 15944059559941) (lf 15944059559941)) (node (lf 100617462112403) (lf 139648580960286) (lf 100617462112403) (lf 100617462112403)) (node (lf 1007691) (lf 1146892) (lf 1007691) (lf 1007691)) (lf 3260709)) (node (node (lf 12013707411) (lf 6863008529720864587792) (lf 12013707411) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 1135009369000722472) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449960491) (lf 1458226) (lf 7449960491) (lf 7449960491)) (lf 3473761)) (node (node (lf 2080595979) (lf 6862999526919656341528) (lf 2080595979) (lf 2080595979)) (node (lf 15638077639) (lf 139650862661696) (lf 15638077639) (lf 15638077639)) (node (lf 7852679253) (lf 134156257230956) (lf 7852679253) (lf 7852679253)) (lf 878300893584719896))) (node (node (node (lf 13221666949) (lf 864790095440904244) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964941) (lf 1008906378532012060) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085573325) (lf 8265096210403906191418) (lf 123709085573325) (lf 123709085573325)) (lf 17047716064)) (node (node (lf 918828891648401540) (lf 79167521783824) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1387172460461588500) (lf 9297978755151535980574) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 106994141370981130044981282) (lf 96766553096206) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359031)) (node (node (lf 83418980840616371454885892) (lf 8265060158517142978576) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106115691372703) (lf 100067101294636) (lf 106115691372703) (lf 106115691372703)) (node (lf 68726792233005) (lf 130857453863016) (lf 68726792233005) (lf 68726792233005)) (lf 3252619)) (node (node (lf 1288063580369010710) (lf 7822284261949826400280) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1044953874766020744) (lf 7084369478396991160372) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 134705544077493) (lf 100066497314844))) (node (node (node (lf 13356032135) (lf 1008913531129298998) (lf 13356032135) (lf 13356032135)) (node (lf 792728653582860428) (lf 1008922871206674460) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 134154915848388) (lf 9298167936022699835476) (lf 134154915848388) (lf 134154915848388)) (lf 3178761)) (node (node (lf 927828394321764490) (lf 9297870661063897497616) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12282388647) (lf 9371954882630858309662) (lf 12282388647) (lf 12282388647)) (node (lf 7047258149) (lf 96766955749396) (lf 7047258149) (lf 7047258149)) (lf 3522881)) (node (node (lf 1677910023) (lf 711652306692849688) (lf 1677910023) (lf 1677910023)) (node (lf 1581247) (lf 9371864818334892130348) (lf 1581247) (lf 1581247)) (node (lf 69826438291535) (lf 8781505953182282924068) (lf 69826438291535) (lf 69826438291535)) (lf 3539325)) (node (node (lf 1400995) (lf 810734797835190300) (lf 1400995) (lf 1400995)) (node (lf 59928820162573) (lf 8265006135112823734324) (lf 59928820162573) (lf 59928820162573)) (lf 1144050111280365750) (lf 954849988058570782)))) (node (node (node (node (lf 1138821) (lf 12080930868) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 11543085084) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12322785372643846045710) (lf 7822257256844736544822) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 17114816699)) (node (node (lf 10403029131) (lf 1008911880586788928) (lf 10403029131) (lf 10403029131)) (node (lf 105564995944592) (lf 7527046288075924013086) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510288981) (lf 8560036922513145774088) (lf 6510288981) (lf 6510288981)) (lf 3473693)) (node (node (lf 97316510998665) (lf 113259361976336) (lf 97316510998665) (lf 97316510998665)) (node (lf 11585104751532957909018) (lf 1144013269854748712) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15638257831) (lf 134151559610406) (lf 15638257831) (lf 15638257831)) (lf 3490133)) (node (node (lf 1261056275853246472) (lf 7527046284777389129752) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 8412670172895966150788) (lf 105565599039546) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1657385143260282928) (lf 129754318340146) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 878304191582781456))) (node (node (node (lf 1409392645) (lf 15033720928) (lf 1409392645) (lf 1409392645)) (node (lf 129205167038635) (lf 837768490630152220) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 9371900852629469298742) (lf 1712209) (lf 1712209)) (lf 1720444884832075838)) (node (node (lf 42334217805837) (lf 1144052856904466556) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816619585683) (lf 7527082316872943042590) (lf 102816619585683) (lf 102816619585683)) (node (lf 2056395) (lf 90169349013516) (lf 2056395) (lf 2056395)) (lf 3326247)) (node (node (lf 1220629) (lf 7822239221555506102288) (lf 1220629) (lf 1220629)) (node (lf 69823350956091) (lf 954868679756480552) (lf 69823350956091) (lf 69823350956091)) (node (lf 15906726059) (lf 1605700) (lf 15906726059) (lf 15906726059)) (lf 3162467)) (node (node (lf 12550660251) (lf 9371756720948718764056) (lf 12550660251) (lf 12550660251)) (node (lf 15638077637) (lf 138552156323916) (lf 15638077637) (lf 15638077637)) (lf 8389566517) (lf 954870333587488792))) (node (node (node (lf 2617319431) (lf 954870335466537012) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 927843783054671900) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085573265) (lf 9372080998813587701818) (lf 123709085573265) (lf 123709085573265)) (lf 16913268928)) (node (node (lf 43432789811215) (lf 819734300642738192) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702322573461) (lf 8264979101420431556638) (lf 134702322573461) (lf 134702322573461)) (node (lf 1876163) (lf 114358739402766) (lf 1876163) (lf 1876163)) (lf 3522871)) (node (node (lf 99516071190661) (lf 9372080975723843518480) (lf 99516071190661) (lf 99516071190661)) (node (lf 140200551866551) (lf 113261241024556) (lf 140200551866551) (lf 140200551866551)) (node (lf 139104127590605) (lf 134156391448686) (lf 139104127590605) (lf 139104127590605)) (lf 3449251)) (node (node (lf 105014032031887) (lf 8265060162915189489688) (lf 105014032031887) (lf 105014032031887)) (node (lf 7181279307) (lf 9297978767246163886132) (lf 7181279307) (lf 7181279307)) (lf 1103514964915290292) (lf 105564055535644))) (node (node (node (lf 9740061023700435124228) (lf 1144014371850010678) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062944631225090188) (lf 1144037459110920220) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134154714382484) (lf 6124949611188743929864) (lf 134154714382484) (lf 134154714382484)) (lf 3408145)) (node (node (lf 9346855575561) (lf 819734300642836496) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819292311) (lf 12214255656) (lf 12819292311) (lf 12819292311)) (node (lf 15906709733) (lf 134150351650836) (lf 15906709733) (lf 15906709733)) (lf 3260741)) (node (node (lf 3691241495) (lf 6715326495137909162008) (lf 3691241495) (lf 3691241495)) (node (lf 581699) (lf 102266661453876) (lf 581699) (lf 581699)) (node (lf 139654017663206) (lf 104464745218086) (lf 139654017663206) (lf 139654017663206)) (lf 3441023)) (node (node (lf 88253503491431971867082756) (lf 927828389891653660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12249124497688531386380) (lf 7822338320538517733428) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1693418338862825560) (lf 98966985670696)))) (node (node (node (node (lf 1138823) (lf 12215148598) (lf 1138823) (lf 1138823)) (node (lf 57727112241189) (lf 1144008871808172060) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858300559) (lf 7527136373262611120182) (lf 114912858300559) (lf 114912858300559)) (lf 2072701)) (node (node (lf 11476787339) (lf 954875284275494988) (lf 11476787339) (lf 11476787339)) (node (lf 32439284441139) (lf 100066161770526) (lf 32439284441139) (lf 32439284441139)) (node (lf 6510288921) (lf 114358336749576) (lf 6510288921) (lf 6510288921)) (lf 3408159)) (node (node (lf 792713258540826760) (lf 139647641436176) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 138001528610987) (lf 954863182198259752) (lf 138001528610987) (lf 138001528610987)) (node (lf 15503777959) (lf 129753781469226) (lf 15503777959) (lf 15503777959)) (lf 3490135)) (node (node (lf 14563877013) (lf 102264782405656) (lf 14563877013) (lf 14563877013)) (node (lf 1892551) (lf 123157785346106) (lf 1892551) (lf 1892551)) (node (lf 8255332403) (lf 130854635290686) (lf 8255332403) (lf 8255332403)) (lf 1008913528579162128))) (node (node (node (lf 9463472261) (lf 16913031292) (lf 9463472261) (lf 9463472261)) (node (lf 8633913990596238000266) (lf 954862082686615580) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6510223439) (lf 7527136375461634375738) (lf 6510223439) (lf 6510223439)) (lf 17114816703)) (node (node (lf 95117487743109) (lf 83572547584016) (lf 95117487743109) (lf 95117487743109)) (node (lf 8929061900174174208146) (lf 9297969747952281223198) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1843297) (lf 96766418878476) (lf 1843297) (lf 1843297)) (lf 3162419)) (node (node (lf 29139004497941) (lf 7084387473004291375120) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576148511) (lf 954876376337989672) (lf 34638576148511) (lf 34638576148511)) (node (lf 16846250155) (lf 1949806) (lf 16846250155) (lf 16846250155)) (lf 3285391)) (node (node (lf 15944730714125) (lf 8264961083723387158552) (lf 15944730714125) (lf 15944730714125)) (node (lf 15638143185) (lf 139651802185806) (lf 15638143185) (lf 15638143185)) (lf 68727329169461) (lf 89620801110044))) (node (node (node (lf 9597689991) (lf 1135014320561684532) (lf 9597689991) (lf 9597689991)) (node (lf 97318390292621) (lf 1144016568389681180) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206673) (lf 8265096213702441074752) (lf 15101206673) (lf 15101206673)) (lf 3260675)) (node (node (lf 87420906365063) (lf 1143993478645252112) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702322458773) (lf 7822284265248361283614) (lf 134702322458773) (lf 134702322458773)) (node (lf 1892547) (lf 96766955749396) (lf 1892547) (lf 1892547)) (lf 3522875)) (node (node (lf 810731505810817156) (lf 10200776728) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1144019871287689398) (lf 139649520484396) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1135037413930598604) (lf 93469494558756) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3187075)) (node (node (lf 104464276177038) (lf 8265096191712208519192) (lf 104464276177038) (lf 104464276177038)) (node (lf 13758980235) (lf 7600896326860307644468) (lf 13758980235) (lf 13758980235)) (lf 974951) (lf 116561319460892))) (node (node (node (lf 84122371432583) (lf 954870335869190202) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055115281) (lf 819741997224230942) (lf 26941055115281) (lf 26941055115281)) (node (lf 974919) (lf 78074452492296) (lf 974919) (lf 974919)) (lf 3178773)) (node (node (lf 44531361898505) (lf 1008885487810969616) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653868811560468630) (lf 13825065000) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443613413) (lf 96768029491236) (lf 16443613413) (lf 16443613413)) (lf 3375437)) (node (node (lf 12282175639) (lf 9297870665461944008728) (lf 12282175639) (lf 12282175639)) (node (lf 1663171) (lf 116560312827956) (lf 1663171) (lf 1663171)) (node (lf 7449976937) (lf 129753781469226) (lf 7449976937) (lf 7449976937)) (lf 878285499884830736)) (node (node (lf 99517413499013) (lf 1144001175226662940) (lf 99517413499013) (lf 99517413499013)) (node (lf 130305886871693) (lf 7822347327737772490804) (lf 130305886871693) (lf 130305886871693)) (lf 8523849851) (lf 116561319460904)))) (node (node (node (node (lf 1204363) (lf 12483584058) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 12885426204) (lf 26940786647049) (lf 26940786647049)) (node (lf 113813078204559) (lf 7600977392753112088630) (lf 113813078204559) (lf 113813078204559)) (lf 208915598884972)) (node (node (lf 7453250302387237781643) (lf 1008922877850550356) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031319406406334308386) (lf 113260301500446) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14564368537) (lf 78074720927756) (lf 14564368537) (lf 14564368537)) (lf 3522847)) (node (node (lf 936845489248239752) (lf 7600869285471334072336) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1126004372998078634) (lf 864793387331960872) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 860201) (lf 127555160834096) (lf 860201) (lf 860201)) (lf 3318163)) (node (node (lf 2080612379) (lf 116558433779736) (lf 2080612379) (lf 2080612379)) (node (lf 15503777927) (lf 113262583201856) (lf 15503777927) (lf 15503777927)) (node (lf 16846315699) (lf 130855843250256) (lf 16846315699) (lf 16846315699)) (lf 107212584484888))) (node (node (node (lf 10000375941) (lf 17047249022) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 837769590141796380) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395921) (lf 7600977394952135344186) (lf 53331750395921) (lf 53331750395921)) (lf 17114833121)) (node (node (lf 774698310208405636) (lf 7526956208386795044880) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64324987412517) (lf 7527091324072197799966) (lf 64324987412517) (lf 64324987412517)) (node (lf 23623114832) (lf 129751768203276) (lf 23623114832) (lf 23623114832)) (lf 3309875)) (node (node (lf 46731190509573) (lf 9371783738148436525072) (lf 46731190509573) (lf 46731190509573)) (node (lf 11732696719070832541726) (lf 1144030862041055272) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 8389501035) (lf 129756331606096) (lf 8389501035) (lf 8389501035)) (lf 3482023)) (node (node (lf 1279038238836817932) (lf 7527109335172172431384) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1044953874766020804) (lf 138553498501216) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 134706483601589) (lf 13086556188))) (node (node (node (lf 10134610055) (lf 878307492667850806) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125901) (lf 1135019264605519900) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531287650886656068) (lf 9298113888429124780108) (lf 1531287650886656068) (lf 1531287650886656068)) (lf 3326211)) (node (node (lf 113810124955783) (lf 6715326490739862650896) (lf 113810124955783) (lf 113810124955783)) (node (lf 11437512784544503578646) (lf 9298077834343338311710) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1925283) (lf 130851816718356) (lf 1925283) (lf 1925283)) (lf 3408193)) (node (node (lf 954862087250813060) (lf 918817891967795224) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 21475369022) (lf 9297969755648862617644) (lf 21475369022) (lf 21475369022)) (node (lf 9298226494919463764140) (lf 104464611000356) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3416479)) (node (node (lf 352291) (lf 9372080980121890029592) (lf 352291) (lf 352291)) (node (lf 8634004080183119200394) (lf 9371783757939645825076) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16577880247) (lf 139648916504604))) (node (node (node (lf 9731907717) (lf 1135009371618508858) (lf 9731907717) (lf 9731907717)) (node (lf 3288702993) (lf 927828389891735582) (lf 3288702993) (lf 3288702993)) (node (lf 1777863) (lf 1114120) (lf 1777863) (lf 1777863)) (lf 3375385)) (node (node (lf 44533509398537) (lf 6715389541134645952528) (lf 44533509398537) (lf 44533509398537)) (node (lf 12953493657) (lf 17046683688) (lf 12953493657) (lf 12953493657)) (node (lf 16443547813) (lf 114360215797796) (lf 16443547813) (lf 16443547813)) (lf 3490125)) (node (node (lf 12282224791) (lf 819738698689347608) (lf 12282224791) (lf 12282224791)) (node (lf 14295867589) (lf 102266795671606) (lf 14295867589) (lf 14295867589)) (node (lf 7449944113) (lf 104465416306736) (lf 7449944113) (lf 7449944113)) (lf 79167521841168)) (node (node (lf 1026919682161262724) (lf 102258474024988) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130305886822541) (lf 9298113875234985246772) (lf 130305886822541) (lf 130305886822541)) (lf 8523833451) (lf 123158389325864))))) (node (node (node (node (node (lf 155659) (lf 878301994438541356) (lf 155659) (lf 155659)) (node (lf 100066766635142) (lf 123151745089564) (lf 100066766635142) (lf 100066766635142)) (node (lf 1062963875027648652) (lf 7084387493895012302902) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 16980598971)) (node (node (lf 2885787659) (lf 918841539252813888) (lf 2885787659) (lf 2885787659)) (node (lf 106114751766673) (lf 94568603549726) (lf 106114751766673) (lf 106114751766673)) (node (lf 2023575) (lf 90169080578056) (lf 2023575) (lf 2023575)) (lf 3375389)) (node (node (lf 114908697059469) (lf 102264245534736) (lf 114908697059469) (lf 114908697059469)) (node (lf 12886376600) (lf 954862082686615592) (lf 12886376600) (lf 12886376600)) (node (lf 16040927463) (lf 104464745218086) (lf 16040927463) (lf 16040927463)) (lf 3539279)) (node (node (lf 10330573011789929414664) (lf 94568200896536) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 125908377247941) (lf 123157516910646) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047094321) (lf 134152230699056) (lf 7047094321) (lf 7047094321)) (lf 819744752043212816))) (node (node (node (lf 872488965) (lf 13691805772) (lf 872488965) (lf 872488965)) (node (lf 10994736873683535806474) (lf 16912449564) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1071971074416656526) (lf 9298086854736732602422) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 2089087)) (node (node (lf 24740957921293) (lf 1135030264486920288) (lf 24740957921293) (lf 24740957921293)) (node (lf 133602945179827) (lf 6715425577628246376478) (lf 133602945179827) (lf 133602945179827)) (node (lf 614427) (lf 129751768203276) (lf 614427) (lf 614427)) (lf 3162407)) (node (node (lf 12013723795) (lf 7084369458605781860368) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 1144016568389681192) (lf 1564735) (lf 1564735)) (node (lf 16040960235) (lf 104465550524466) (lf 16040960235) (lf 16040960235)) (lf 3490145)) (node (node (lf 3959676955) (lf 7084360455804573614104) (lf 3959676955) (lf 3959676955)) (node (lf 14027382921) (lf 113263388508236) (lf 14027382921) (lf 14027382921)) (lf 7852679221) (lf 878304192119652376))) (node (node (node (lf 13221798021) (lf 878307492533633076) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 1135007169977434140) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858316945) (lf 9298113878533520130106) (lf 114912858316945) (lf 114912858316945)) (lf 17047716032)) (node (node (lf 1171471) (lf 774698303697944592) (lf 1171471) (lf 1171471)) (node (lf 12148170917) (lf 9371765731446508404766) (lf 12148170917) (lf 12148170917)) (node (lf 1892581) (lf 1163278) (lf 1892581) (lf 1892581)) (lf 3408183)) (node (node (lf 99516071190675) (lf 9298077826646756917264) (lf 99516071190675) (lf 99516071190675)) (node (lf 140200686117047) (lf 102266124582956) (lf 140200686117047) (lf 140200686117047)) (node (lf 139104127639757) (lf 134155988795496) (lf 139104127639757) (lf 139104127639757)) (lf 3375481)) (node (node (lf 1288063580369010702) (lf 8265006119719660945432) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1044953874766004360) (lf 7527091336166825705524) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 1135041812513980628) (lf 107214597963804))) (node (node (node (lf 7305658333200028598407) (lf 1135007169977434147) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062946280693907620) (lf 1135023662652096540) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 118761551593620) (lf 9371954912317672259668) (lf 118761551593620) (lf 118761551593620)) (lf 3211529)) (node (node (lf 927828394321764486) (lf 9371657637358869921808) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12282388631) (lf 9372080983420424912926) (lf 12282388631) (lf 12282388631)) (node (lf 7315693637) (lf 97866467393556) (lf 7315693637) (lf 7315693637)) (lf 3547567)) (node (node (lf 3691192343) (lf 6346391613663047041048) (lf 3691192343) (lf 3691192343)) (node (lf 12953575601) (lf 9371900847131911159852) (lf 12953575601) (lf 12953575601)) (node (lf 140203773485263) (lf 93469628776486) (lf 140203773485263) (lf 140203773485263)) (lf 3359103)) (node (node (lf 1466531) (lf 819741997224149020) (lf 1466531) (lf 1466531)) (node (lf 59928551661581) (lf 9298023803242437673012) (lf 59928551661581) (lf 59928551661581)) (lf 1693418338862825560) (lf 954849988058832926)))) (node (node (node (node (lf 1204357) (lf 12080144436) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 810742494416699420) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12322920481182758551566) (lf 8264979114614571089974) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 16846315707)) (node (node (lf 11476770955) (lf 1008913531800387648) (lf 11476770955) (lf 11476770955)) (node (lf 12886352016) (lf 8264916051025648255006) (lf 12886352016) (lf 12886352016)) (node (lf 729173) (lf 96766150443016) (lf 729173) (lf 729173)) (lf 3490077)) (node (node (lf 114908697043081) (lf 116557896908816) (lf 114908697043081) (lf 114908697043081)) (node (lf 11585104751532957843482) (lf 837769590141796392) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16040911047) (lf 96768432144426) (lf 16040911047) (lf 16040911047)) (lf 3539285)) (node (node (lf 10268893333) (lf 9371720692151699734552) (lf 10268893333) (lf 10268893333)) (node (lf 1630279) (lf 112162668904506) (lf 1630279) (lf 1630279)) (node (lf 1657385142991847472) (lf 134152364916786) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 864780748316999696))) (node (node (node (lf 4630618117) (lf 15033983072) (lf 4630618117) (lf 4630618117)) (node (lf 837764100167843978) (lf 864790088797028380) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 53331750412365) (lf 9298167919530025418806) (lf 53331750412365) (lf 53331750412365)) (lf 1720444884563640382)) (node (node (lf 81000834017446539126980612) (lf 684626310076760080) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 133603213631667) (lf 7600869293167915466782) (lf 133603213631667) (lf 133603213631667)) (node (lf 1663131) (lf 6494001588452941152268) (lf 1663131) (lf 1663131)) (lf 3162411)) (node (node (lf 15944596496403) (lf 8264961079325340647440) (lf 15944596496403) (lf 15944596496403)) (node (lf 35738356211743) (lf 1008911876090232872) (lf 35738356211743) (lf 35738356211743)) (node (lf 16846282987) (lf 1704016) (lf 16846282987) (lf 16846282987)) (lf 3260771)) (node (node (lf 12550627475) (lf 6863008534118911098904) (lf 12550627475) (lf 12550627475)) (node (lf 14027366537) (lf 139651667968076) (lf 14027366537) (lf 14027366537)) (lf 7852564565) (lf 1008913529116033048))) (node (node (node (lf 4764803079) (lf 1008905283517022260) (lf 4764803079) (lf 4764803079)) (node (lf 11068532859376786292748) (lf 954865381221548060) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 15101206733) (lf 7600977398250670227520) (lf 15101206733) (lf 15101206733)) (lf 3162371)) (node (node (lf 43432789794827) (lf 837748699420655632) (lf 43432789794827) (lf 43432789794827)) (node (lf 12148056213) (lf 9297996769550045495326) (lf 12148056213) (lf 12148056213)) (node (lf 1876131) (lf 8781587005880947834894) (lf 1876131) (lf 1876131)) (lf 3359035)) (node (node (lf 117108257235077) (lf 711652306021744664) (lf 117108257235077) (lf 117108257235077)) (node (lf 140200551866527) (lf 116559775957036) (lf 140200551866527) (lf 140200551866527)) (node (lf 139104127590573) (lf 6494001601647080685604) (lf 139104127590573) (lf 139104127590573)) (lf 3473785)) (node (node (lf 87421510402190) (lf 9298077831044803428376) (lf 87421510402190) (lf 87421510402190)) (node (lf 5167996939) (lf 9371765743541136310324) (lf 5167996939) (lf 5167996939)) (lf 1135041811574325428) (lf 107215269134364))) (node (node (node (lf 9740061028098481635332) (lf 878307492936286266) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1062946280693858444) (lf 1144052852273938460) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 729159) (lf 6493884492663606050824) (lf 729159) (lf 729159)) (lf 3457297)) (node (node (lf 26939175854093) (lf 837748699420753936) (lf 26939175854093) (lf 26939175854093)) (node (lf 16577454263) (lf 12482723880) (lf 16577454263) (lf 16577454263)) (node (lf 16443580645) (lf 9003074038853966594068) (lf 16443580645) (lf 16443580645)) (lf 3342661)) (node (node (lf 10268893331) (lf 6862900447727854010392) (lf 10268893331) (lf 10268893331)) (node (lf 614467) (lf 105565196386356) (lf 614467) (lf 614467)) (node (lf 131407344877774) (lf 134151559610406) (lf 131407344877774) (lf 131407344877774)) (lf 3473791)) (node (node (lf 88255274378863047984037892) (lf 954849988058529820) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249124496039062568972) (lf 8265060178308352278580) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 206716105719896) (lf 102265520603176)))) (node (node (node (node (lf 1204359) (lf 12214362166) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 12080021532) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405666967751) (lf 7600923349557583544374) (lf 131405666967751) (lf 131405666967751)) (lf 68727732084845)) (node (node (lf 13624270987) (lf 1008918479804039244) (lf 13624270987) (lf 13624270987)) (node (lf 32439284424723) (lf 102265185058846) (lf 32439284424723) (lf 32439284424723)) (node (lf 729113) (lf 127552476479496) (lf 729113) (lf 729113)) (lf 3440927)) (node (node (lf 936828446616682632) (lf 6862999522521609830416) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 102816351084699) (lf 1008906378532012072) (lf 102816351084699) (lf 102816351084699)) (node (lf 1908841) (lf 1441840) (lf 1908841) (lf 1908841)) (lf 3359067)) (node (node (lf 14563877001) (lf 105563317338136) (lf 14563877001) (lf 14563877001)) (node (lf 1630343) (lf 138550948364346) (lf 1630343) (lf 1630343)) (node (lf 16846332147) (lf 134153170223166) (lf 16846332147) (lf 16846332147)) (lf 1135014318145765392))) (node (node (node (lf 10000343173) (lf 17046683683) (lf 10000343173) (lf 10000343173)) (node (lf 1053944578863022218) (lf 1008905279020367900) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53331750412305) (lf 7600923351756606799930) (lf 53331750412305) (lf 53331750412305)) (lf 17114783935)) (node (node (lf 112709673787525) (lf 6641512492847125954576) (lf 112709673787525) (lf 112709673787525)) (node (lf 8929061901273685835922) (lf 9371756724247253647390) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 193520556769360) (lf 8560081960708442816524) (lf 193520556769360) (lf 193520556769360)) (lf 3195187)) (node (node (lf 46731190542357) (lf 7527109330774125920272) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823216705591) (lf 1008919572671741992) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772246187) (lf 1998964) (lf 15772246187) (lf 15772246187)) (lf 3375473)) (node (node (lf 1279038238836817932) (lf 9297978751853001097240) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14564335753) (lf 123159530176596) (lf 14564335753) (lf 14564335753)) (lf 112434676543674628493180980) (lf 107212987154460))) (node (node (node (lf 10134560903) (lf 837769597188259894) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577771) (lf 954868679756480540) (lf 130304007577771) (lf 130304007577771)) (node (lf 1008921229322190992) (lf 9298113881832055013440) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3285391)) (node (node (lf 113809185431687) (lf 711647908646338576) (lf 113809185431687) (lf 113809185431687)) (node (lf 1098977826827436180) (lf 8265006123018195828766) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1892515) (lf 1212436) (lf 1892515) (lf 1892515)) (lf 3244351)) (node (node (lf 954846693886673028) (lf 810731499300290584) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1144019871287656606) (lf 6862999537914772619308) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1135037413930598572) (lf 96768029491236) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3219847)) (node (node (lf 855771350710796430) (lf 9298113859841822457880) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15772278987) (lf 7822257255745224917044) (lf 15772278987) (lf 15772278987)) (lf 974903) (lf 123156241842204))) (node (node (node (lf 9731907719) (lf 1008908582051905594) (lf 9731907719) (lf 9731907719)) (node (lf 3288703017) (lf 837756396002148382) (lf 3288703017) (lf 3288703017)) (node (lf 581655) (lf 90169080578056) (lf 581655) (lf 581655)) (lf 3227925)) (node (node (lf 44533509398543) (lf 1134986279256391696) (lf 44533509398543) (lf 44533509398543)) (node (lf 12953510069) (lf 14227767336) (lf 12953510069) (lf 12953510069)) (node (lf 15906676933) (lf 1343524) (lf 15906676933) (lf 15906676933)) (lf 3391821)) (node (node (lf 10671546515) (lf 9371657641756916432920) (lf 10671546515) (lf 10671546515)) (node (lf 1613893) (lf 123157382692916) (lf 1613893) (lf 1613893)) (node (lf 7449976913) (lf 134151828045866) (lf 7449976913) (lf 7449976913)) (lf 107212047613968)) (node (node (lf 810742502000967812) (lf 327708) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 130306155323589) (lf 9298086853637220974644) (lf 130306155323589) (lf 130306155323589)) (lf 8389615723) (lf 123151745089571)))) (node (node (node (node (lf 1597579) (lf 12482797626) (lf 1597579) (lf 1597579)) (node (lf 57727649128485) (lf 13690830876) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405532717199) (lf 7822338321638029361206) (lf 131405532717199) (lf 131405532717199)) (lf 208915598835820)) (node (node (lf 1155085) (lf 1135023662652096547) (lf 1155085) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 116558836432926) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1843417) (lf 81373255860236) (lf 1843417) (lf 1843417)) (lf 3178789)) (node (node (lf 3422724115) (lf 8264952072126085890064) (lf 3422724115) (lf 3422724115)) (node (lf 1126004372998078618) (lf 918836583665713192) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15638249700) (lf 129754184122416) (lf 15638249700) (lf 15638249700)) (lf 3375457)) (node (node (lf 1946378251) (lf 123155503644696) (lf 1946378251) (lf 1946378251)) (node (lf 14027382981) (lf 116561118134336) (lf 14027382981) (lf 14027382981)) (node (lf 1126035163149394098) (lf 129757942218856) (lf 1126035163149394098) (lf 1126035163149394098)) (lf 107212584583192))) (node (node (node (lf 11074117765) (lf 878301994975412276) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416811) (lf 918834384642424860) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436448785) (lf 8265060181606887161914) (lf 5436448785) (lf 5436448785)) (lf 17114833089)) (node (node (lf 918813498284261508) (lf 8264825971336519286800) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64324987412501) (lf 7600878300367170224158) (lf 64324987412501) (lf 64324987412501)) (node (lf 193520556769360) (lf 130851279847436) (lf 193520556769360) (lf 193520556769360)) (lf 3391797)) (node (node (lf 46732801187861) (lf 7527136352371890192400) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691405495) (lf 1135030259721961512) (lf 106115691405495) (lf 106115691405495)) (node (lf 8389501005) (lf 130855843250256) (lf 8389501005) (lf 8389501005)) (lf 3506545)) (node (node (lf 156132597465100) (lf 8264979098121896673304) (lf 156132597465100) (lf 156132597465100)) (node (lf 972891882010476680) (lf 139653010145376) (lf 972891882010476680) (lf 972891882010476680)) (lf 139104664461525) (lf 1335324))) (node (node (node (lf 11208351879) (lf 918841538581725238) (lf 11208351879) (lf 11208351879)) (node (lf 97318390243469) (lf 1144026463994478620) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522401300) (lf 9372081008709192351820) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3350935)) (node (node (lf 711647915559436422) (lf 6862900443329807499280) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11437512780695877238806) (lf 8265096195010743402526) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1990851) (lf 134150351650836) (lf 1990851) (lf 1990851)) (lf 3440961)) (node (node (lf 1237015) (lf 1008889885857382424) (lf 1237015) (lf 1237015)) (node (lf 175926223028272) (lf 9371756731943835041836) (lf 175926223028272) (lf 175926223028272)) (node (lf 1135037413527748780) (lf 127554355527716) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3441021)) (node (node (lf 417827) (lf 86864103194652) (lf 417827) (lf 417827)) (node (lf 1679437) (lf 7527136372163099492404) (lf 1679437) (lf 1679437)) (lf 17114783975) (lf 139651063988252))) (node (node (node (lf 10268778629) (lf 1135009369000796218) (lf 10268778629) (lf 10268778629)) (node (lf 35737416572945) (lf 954849988058611742) (lf 35737416572945) (lf 35737416572945)) (node (lf 2023641) (lf 104462731952136) (lf 2023641) (lf 2023641)) (lf 3408153)) (node (node (lf 10035389090457605750796) (lf 6862963493724590800912) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12886393012) (lf 819754091852234792) (lf 12886393012) (lf 12886393012)) (node (lf 15369543845) (lf 127554355527716) (lf 15369543845) (lf 15369543845)) (lf 3359055)) (node (node (lf 12282159239) (lf 837753097467265048) (lf 12282159239) (lf 12282159239)) (node (lf 15369609413) (lf 105565330604086) (lf 15369609413) (lf 15369609413)) (node (lf 7449747505) (lf 107763951239216) (lf 7449747505) (lf 7449747505)) (lf 79169333821456)) (node (node (lf 8412526040113556504708) (lf 105557411561500) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1062963875027697860) (lf 9371900851529957670964) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 8523833403) (lf 138549404860456))))))
set_option maxRecDepth 524288 in
private def p28740 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ce6254862a9e6f062472385ea9e6b04fc2d98e709e671d743a44f318d1e1ca43b147098bea174c24785ab0e113cbe09b81631ce53cb62fc8f2b8b5a186a6e3cdc703893ca62d584609d6f125c2d58eb69e4f174c1968e909e4b1a6c0e24e5d9cba0d7a384c4610e121c343ae87290e921dac3b18f238bce18a42ba86189e43378c3a4407580f601d40124f1f8ba639da736c4931cd91b1e16e830d0d8e1b463ae86d09e3b1da43624f1b8e9217aa78ccdb30b663a0a78bce9b0e8d1c463b4871108f53c562ed85df09c53a8675083609e2712a474b4f11893a11a2787c57d0bdd1b9637386e49e1b1dbc381c73d0e053c2e09b85ab1ce53c2609b81889ddf0cec7774f078152329a782c5c308d136e62eb8db89e07124c25d4f018bae17fc19b862b1d3a12ea700ce0106413bfe194835c9dfb0a546e14efb869e36ea77cc15108d13bde06c8dd09deb02440124ef38bea3a5a778c13503713aa627981f89cab06742fa8339037239547544eef8bea3b7676e8dae9ddb121c775c3411b753ba63b487671d313b9e74981630e56071434ec6e70d393b9622984c28d931d343644ee3892a3a4c0c48ee18e463b7e3a686809dbb371474b4e619cc2071276dc75d0eb6187276cc6e30e521c9c25d4e8f86623a3c74c4e5d9cba1d9a76bc6db06b53abe75786929dab00f40aa801d01853a7e304859e8d371a6c74f835e9da718341a7863a9da303642124ecf86fa1192766c44707a21002765c09f02293b2639487269d8f1254762cea309753b0e0d081b89d8306e475fc6890cfd39660ce81631cb207126e5cdcb03113af60b18e809d7705ec75cc39709113ade09b8e709d6b0a8c18d4eb38bf2186a758c2a3063d3abe3b4871e9d5b0d140be81d09d5712ec38f87691d531a4c3b38dd29d4f1d8c394868f03713a960d580d1039d39ce2488e728d9b1b9c3664ea386ba3a863938e9f8e521b8a74ec71f1d371da43b34e998bb20cc43154e978bb20cec3154e95869605f46dd4e93892a12ea748c62b1d1f1d9c3b48e8d8db60d72745c1a70bf23a260b68295066a0c34368875d0d2a0712743c39307893a163ae875a9d0737942304e818656069c0e24e7f8ebe1c2c2304e7d8e1a1ca43b1861a8e171d343854e7b891a39e62308de51b6539de2fa8e5b0c5639d63ad875d0ed539ce23081890e121d7433f4dd39ba60712738c4610e161d34737c68b037139b630d84bb1bab37543ad4e6b8e521a6a734cdd703711a263ae86889ccf17ac732c7270e521d42731c32f1b7a39861ae8e5f8d2639763b486da9cb717d430d4e598372395e3498e558ed21a1a729c1711b7539460d581d09c9f0df42334e4d892e062a725c08f1bfd1a9e03686a70eaa199228ac5150a261222106c1e30a2a083271dc1e305fe0bcc24485151c7504a626c84dd02520ad2724c4dd09a201641054e478ea21a0e39486829c8b1ad434f400583b20a6c00281f2818b026425940c1818200340624e438a5a08c271ec1e71c79390627d85c89c7f2bb457582a315dd38f609282cd1c0d1a9633c87350d4938ee032820a9c7302541194e3783ce0b2c2cc82b29c6b0494719c03d02a938c628484e29c5f0e5c0124e2d86d6116c1bd4aa786560ca45534e2b824a056a714c50b0a3d389e24d84889c4b13b428f4e23808a118c0ad4e2189de147a106c065041914c602285309c3f06c40d780248c9f193c0044e1d835e0c7a328c6510011386e27c8556871b0dc41fe838c9c33126c23443f387e612ca33ac6750d6b1d5435a46858316198e33186848e8712b4201465b8b6e051432d87429c2f1ae43a286b09c2b0dc41c647418e6a1d02709c05f041538461038209002a134411b4e0f8eaa1a9a706c1e1008e13fc0fe47338a0e147a32fc4c50cbe1cca295c5550a5314a429584b28d7714b411946af823e0a6a32bc6570d7519a635786688cf7050c32dc65b0cf51abe3aa86ae9c1714b42ac4e098d521ade3ab86b68cd71c7433546eb8e8a1baa703c599056938160f0804709fe07ea351c7450d4500c6274803103e5380e29b809b0469380604a8dff8a6608ca2afc4990985156e2ad84c90abd37f63b4869281cf11ec34b874d0e250396072801501cd37ee0268503040537e604d84b29bef025429682369beb174c2f78df386c237c63a5874d0dbd37be24f8455098537b624c8488991308641088c888763023c12a80bc87430ec41d084889bd714cc2b74de98c22183c2714de78a9a075c1e3c1ab00490f061e3847d078114c61b8846309f60e32297c5310a5e12ca6f2c7211bc71d743844de1836e377e3858ddd8e9a1a2a6edc1b71bb312e46ebc6891bab1d743904705891218cc25946618cc21c126e9c4790c5537461c983d108861092214c449072610a26e7c393089210926e6c6070c4915ce29982368ae315cc26885709b971a4c3b4867c9b93069c2ff81c71b8f18ac6e2c69b0e521dc26e1c1a106190c7629b84b286370c74258831a8a9b05dc0d481d68a8f151c2a684e29b830a1421f8dbf815203fa6dec19d1b3d15262a4854f09c536ee0d681d09b730a5416e4db7852a0b0a6dac4970bd5367e1978dae8af715ec2bb8d9e9b67123425d4db183a206a40aa4daf82da07126d6c441096f125425b4091811a02442594dab89ba132402181fe9b53049415941ef83b207ba6d3c03d017d) (ReplayFast.packedGroup 6 0x1a8237dc73d0df51ace39e86b28cdf1cf4337447b8e9a11ea37bc74d0e951bc63ae86f082431d7409046f38eba1bda35fc75d0d7d1bbe3b486f28d9f1da436746d98db21bba1c8c71d072119e639a86788e2b1d5438a464f8eaa193a262c72f09891c5639684c48e271cc426244ab8e3612aa379c71709551bc638c84aa88f71c4c23d46738e2a11ea1c8c6f3072119763788390824319cc09040098cba002232ac6550011194e3298008a00f174c7aac5ff034e3d52093c2cb0b32049c17382b29d9f126c767500582e207426dac5d71b693ef62518fbc9c73079471c4e1383c6384a725c1e51c9537de0f28df69c0f079c70350038a2237aa2b9c1e50ae507fe0f081fe83fb07840fe41f983c207e20fdc1e103f507de0f081f6841f078c107422f83ca08ba105c1e3041508260f18208840f078c10343dd86ea0f727f5c08d1b4d08de0f2823684630794118423583ca08d2119c1e504650ad60f382b4856f079c15b42b383ce0aca158c1e7056136a60f38da89e8f127c7f54e9f86963d1a2edc5db1d3d380e0f28e02a00305bc0cc4fff872a12227fec4a708193fee1c9844b07893fe60b38ee1892a062c77084b69fef12543428db29feb0f4420146858d0a1caa7f9cf170bd53fc627785c71fdf134c28f4e018b7e38027d1c1391f453fb61c984889cff16d473f4feb889e130a7f4c2830b1d3f9e2da8f949fcb06747774fe38ec61bf639486fc9fc31c343b14e7f8c3604fc73f4fdf86ee16842324fdd892e16ac7a48fdb9e4217b27ecc0d101aa00927a4c4971e9138a61e083bf09de38a27ebc1711df53f5602283c09e13124c7844fd38bae17aa736c5f91cd93d6e0b18f5a9fa30ddc09684669f97062c7dcce470bdd3e2622283fe9f0f174c2fa85ad1e133ccc30d4ea98e92179a5b3c16303892d8e09b8ec28d0307847544101969204047c3863d16a10a4628e869282032d240808ae905221a043938b63093e3ee25b1c49f16c51a065a38f27131e0a0428e849706c61b7c3a6874b0d0217bc2f884790b423c240c48b67120304b4234429189462d247e58f8915d23c9c5b482811bde0a444804fcf865639842398692920324042614fcd8a3a34c27e5cf89169204045748b63050237bc1488d169f93181430184e29f8f12c43124fc59dc206127e1c6df06b93f063958ec30d231b9c3484fbf826e061475f8ec29f7b05c47ddc08103313ee65b48f278bfe3c9a7dbc5ef0e8e1d9e3b487670c553ed61968ec48d731d1435c4fb39cca17ba7d8c5ff066e17643154eab8bfe068419c8dc79d5611cc2388dc69f5f17fc19b8efc9f5b124c2ff83391d553b461c9844b1da13e2e2eb85ee9eeb12747c54f3b815206ea080c10116923cec0ce8ae90c7a3dd45aa4fab88ca3b3c1c185589f5304d47d3cf7106c53dd619982811e4a11cc7ba4fa5826a3e8e2d98e729f4304dc7394901889e03044808ca28d270d8436d86df0ed21d34349874b038a3e7e23c85ee9f3b06e47cdc6890db91ce62c8874b0e9a1ce27ccc28106c13e5e31184069f2b04fc7384f93827e06e27c8c2bf03713cee7c48b50951f0ccc2e98163092e2a3c79d4f8f8b423c4232cc0090e3a19627c6c19d1dcd3e2e2e18ef89f132d247c3c72715d13e1618d8f83836237fe0f28dfe9f03058c0c447279e061c9c39486e31eff0a041b14b6580d6062a480c90101522d927bec12d03713dee19d8dae9ef306640ba82fe9eef128c040811d0236022c0618041007a0efc362c485033104063628101150d3d762f785630e9f3d743a7470d8e521c32338c6e70ce13d7e03080e28dff1da437f410182023d7a758c6071d613dd628e8df49ebf3a5418246bb806a02f2080cb49035a181c57484a102e23a5472984c3039e0c9c21680c705120a0435d88fb06c20bfc25986e1012e105439e80e30cde006402a81011ebe066410982cf19e91aee74a82ff02e206b4303810b01a2066416982c90c4a0c8c0c6c1e50d7506160c6847303093dce25481b89ee306247b7cedf0dbd3db6247813f1ed716cc2304f698dca0d8a7aec58f0e771cf439d480382ce3b8a362c803150e1b145a84e0187061192362c607069e06b418f81e71c020c841498ae91ed23c0c391874d0d021c9c39487510e3e1da43628ae909262d144c385d71eba17ba7b4c1e7035a0d3c0b881d7012a3c0c39387290ea2124c11985331da6174428e85ee9ecf170c70c4e018bc238047694f6589223c227afc1cf1a06017c103480396aa2d244018a871d2a3d7a7b1cf031ec31c9c39486e306c53d7e7298304951f1da436d87470cfa0d842f782230315200e401834b150d200e1938803151e3a8e7518f0290070c9c0d6880316a23b1c4c34803864e05c457481cf100623ec5a8827f18f33a8478148038ba60354574880316a2081c2498f030e4e1ca4371875106c217bc1118219010231e27aec16705be086c0c54f5b8bf2174c7aa4f338bd61d6e799875a9cbf0cac0b1835d1cbe3a027acce850db93d5e09a8ef11d7e0622700c60d069a06b47008f469eab0ce46e34f37892e3cda6eec0a90d0237740db4f53892e04dc7a8c5ab1e9f11847a6cf210bd53d2e2fa8f429e9304dc794414b82a6052c0124f4782fa3d160d681d69e8716b47364f4183423bc279fc0a9036d3cf61e884b29ccf124c6d985b31ccd3cee3498767038a)) (q (ReplayFast.packedGroup 6 0xb0a8acc7211d25115e20d8456a2af00d405f5155885e454e1e5840ea2a3168479b5033891e40ca8a7d0870d2d44f689c913d20cd45360d782b2a2971674159500d82f640327d7cfaf0da21dac7d8514982ce058c4f34a498bae174c52446738ce617ba7a6c5ab1e993f762eb8fdc9fb73f6c2305147833a2d9a8a2c53f0c39450e29f85f90c3945062e98f529e9b3d3422e513982da44e289fc3dd096544f673586caa27716b47365139866a36e289bc4ab0ec539f62d58e7d08c11b06305863a85871b0416151358a8a1872899c2651bee09ba898c5d70ba630ca874c5ad21d144b62d685ab17f5449e893912f225a35c2897c23b048e32ca896c2411969449e6ab91271aa944ae11d82491ae944a61218d84a24f08f4656512589a61732891c043224313f40ff511fa23e2a5419c8b7ca23f0cdc19d8a9693ab124c4ea4dcb82c6372c5b3511d808a385288dcf170bdd2756247849713a944661da83a50911445e2858509091144567908460a2271bcc1f650f9a1f234da86ad0d5097144462e985d71265443e0b38188a21b123c885c5b31e9d44262d98920a20f0cec5c24ff38bea3fcc31551058ba6175c61651038eae17aa880c5d30bae26e287fc5d30bae30c287ec4970dee3b7c2f78479031143ee0068232a1f3349415e8cf6a1ef09740c650f5807a09ba366c6cd0ee53d462478f50a1e7059c79b46c18e1a1b02878c3371b71275e2d985ad13ad43be6da90ed9e2e3ec2875c5ab179943a67998f2ca1cf175c7a950e58bae3fcc7d850e3834206ea639cc9b18e603e466250e1888212f286fc493211543761978ec4a1b73c0c86ccdd720f542e685c83bca1af04d40c450d58ece1c7a4c5c729131506166f28f6c82bb01ac0c2415982ba003c0ac50d3887a02a46ed50d1826e3b8a867c5ab0bd543362d5861a8db33acc742869486f33a1430d40a1826a3b8a004c0a901420de436c8008a19700fc05e50c9812a0092863cdb30e42378c7a450c58a7e0fb2861c7150dd13e0e151860d214a178418d8f830c75386e2968e1a9cd304dc0ce8e691d2543066eb8e92a17f1bdc6da50bd811e08ca85dd02f0e3d42e601d8e14a16f0dd425950b58b5a17aa3b4c7691cca36ca6e2cdc50c5d36be19a81a70e3e37f46d750b38a6e026c11950b18d961b247358f138eda3c4a857c1ad1d6142b627c90ab807e07fa854c5d30bd5429e0358ee0a14b0a8c851c60d063d428603590810ea21a0c0c54f238bea174c7915065819a4194207509f819a070a7fbc06b1fed3fe60358ff8a13b15a42b384e2a13706ac06d81ce9ef706747bd50998ab634ca82fc5630bea3a6c82f862d018e0c9c0ea50978dfa1dc284ac05501c519ce3398750a1271a1c6fe86ff20db41b40e1509189a6172236ac30d0daa1d92847c69d0ea5423683d908b9bae12ea844c08b0179421e37b85eaa10b183431d50838726108a840c51d0be141fe3908f9f8d123a147cf507d894a0fb283dc19d037141e63b18ec9097941de23f8487033141d62578402a097412c3125073869a18ea838ceaf09714026157859e9a13176480444ff89fe385267ecd3b1a12085467e506f8e061c92836c477081941ae2b09069885e1d52833c335034e36ba832c4a70385418e1c98456a0c30efc1bb845ea0bf3a6c37f85f50ac618a423a8410a0bb0c9c82dc5610c7541660549036a0af059c7b2505586a20742829c4ad0c494146066871aa09f16746d4504d9fc21862825c4ad0809412604f8404a08f17841a8863a83af031c0eb504587da410e37d868ca08317d481dc5d320753ae602e8eb8a07f062481ec4790bd540ee2b18628a073145c1e150378d121bcc0db83eb894e0faa81ac03d017940ce7b685b31e990a9e2ee82a70b3d40c62528628a05f37f474d8f139e263dea816c5a108d13e1e24b8f868c230c7c18d86111c7140ae2fa90298ba618a2813ce971e2e36d2812d0171c8e3e2a811c01d02a9408626985c69e0305e47804dff812a37fa2c6c53b0b19407e2ff901d8ba618aa480c5a11201107e297841f07b9406e1c9842487cf0f9c2c6501987aa100280bc1670315405623a85e6a02713d42ab472f82fe1cba7cbcecf06fa3e5a808c163033a070a807c4bb033a1c7c6fe81c29caf395c0e14e119e3a36e239fc5b31c211986330873e9e373c6c31d500d82ee0092805c5d3201317d43154fad839e06b41aa4f9f9ee6186a7adc53f0b193c6e2b084109e030a9409545cf9e4211722e5c5cf0996172a741c4910b5611847398de308f23c6a721c5ab1c233a0c25c4dfb82ee04aa6e4c6590e25322676f86f7092e3e7c7b245898a7e16223b4c5ab1b691d7602384ff03fd1d5e73284be8eab0f2c205474d8d123bc23a5c6ff08151d1632886668e7b0e4c1de4735806e00ec233405b80b61222398c12d08d51cbe0bc80248deb0fa420586ff0de91cb60d38f5a8e53069c7d6471d89263c0238dc3391b911c660f28e108e2f079472146e7842e3222357c1df0d5d076610d8dfa80630764018429f83be0a7a14ec1df05390a860ef82a08537077c14d420383b6080a113c1dd044d08a60ee822886f30dac1bc437b86d60dea0f9c1d903e507c60ec81f083db07640f646d58dce1b52361c6e70d8512ae39484aa8ce71ca4339468f8e521a3a329c7450ca519de3a286768ca31d5c32846a18eae) (ReplayFast.packedGroup 6 0x486a7aec3c5077e13c470a47d38ed61b44186474b8fa61f5401247378f8e1f1401244c58ac601cc2c7846f0e961cda039c5d31eb901c632b84c4800301c400080728bd317a423885f0a4a3174c840c5630c5e3c348a9474f8b66123c140851d0e9e42022e7c5cf0be14136247904ca49f24944958931228617e40d383cb226d49360b980790331492e1968e76a493112c80d4e778ba616ac73b5247893e1124261510b892e04e48855245889a130c23e8481084a12bc0e751d783c6475a8ddc5d7236123fe8dd88fe9d13069c74450d782ce435a921c49716c9490624b9080a04b125c812473f89261cfa12bc52d04ad48fe2778732a47b05dc0e75129847644a2852c34d214948ee24b8f8aa02f125c80b465d86da197291cc5071c49353e0478d4ea46f00e40fb5235812a08ba82ac17d20a942be1a590ae8b37166c26c84d30ade167431d522982e23baa90cc49908cd448e16a91229c03126c70045db8bfe0cb480e42ab8556176a73fc48f1cfd45fe2b1917f0c5939ae09f92288da70c3436986d11cd61dac90c52338d36071a918c73b0b2148be2fc81a70ddd107e2598097083d3cce2e98f331cb51bd61e586f4a42310f41f89211238d39fe7f384a91cfd48b60d681cea4531234846522186e20dcc26a84cd0936488242ad229109a16ac42a522b89aa133428f52298b6616b44514e7d891a39f2913c76b1d0a186284bc431212d3e261b883751f11489624c84649aa70dd426d837309aa11346a9522386e20dcc26a84cd093e1154910c51f0779487e1b884df099a1274233846502a2172290ecfe10c3d41362d5904c9aa715b42114c918ada10aa646c56310791b9e6418c910dce354c10e8c8ca4370dc41b984a3078548660d38dd38672374a90bc47903890c4e18984b2a42b0dcc907c5e1241d484e30384b2a4231bec3924d6b86e20dcc6acc08109460efa648cc83192235641098d6aa41f05d4244425784ae15621ecc5d31ccd034e06983d90849413682684609eb710fc7ad4e438926390a906ce931d3a3ec2876c49721da3e2a905c4970bae059c7c587471e3a0b7a1c6c04109ee0e32904c00b240f00340744833906620d4271520584660c8a901c1e703ca0c8a87bc08f21ed07660ed81d89db33b641b051bf807e46fa900c08f045d47fe27991fd807e07ea8fdc50d041147e62c982a0a3ef143417582088cef19dc35851f5834e2d9a8f9c4f323e300e40fd51ef89a215628f6c50d1c4947ae2868059041d47a629082269f97096c3124e4582c63f2a0f9c29b1c8a07ca8f3c5110411479619d8b88a3c7017c10351e186660cec5bf51df80b2082a8eec059040d476e2b18af4a3b329c457c8afd22fa2bb28ebc20b0036138a8e7c04d239d4756288820aa3a70d6432545258a4a089a8e8c6150c89473e28282028a97152c27151cd812a15ca8e5c19d036d472624984bea38f123425c51c58a22384a8e1c06500be10928dcc4a11dc93c5e29385549b0b05f41a281d488171dbc3b887031d92102c23784b880f7127403d814f033135d665a8d57049a36126a2cd491a42160c6a24d4f84b200fc0614c8b8ba63c5a642c73b0e49320e642821f0432088c6414c85990a088410a8c8a990b353c6424d739ae6357c11d8d8299033204685821319fd32ce6ba91b91966090c65651b9848a46e26baccbd1ac209046ba51c18016005c0ab4b61892610ec8814a11842a08646ab48ff91fe28440548b608033006400d8f14a37f13e40fd47578ce21caa2f6c4930eae17b28dec4fd03f146ee8dd80ad014e24da361c5b30d8546ee46780ab149546e61268d54a0e341c40e151b7812240d28dacdd703751b0e7b6813f0e1e1b0c16251b38a6608c26a7c21b1a9d46c6249851d1f6612ea8d7d0c11e8146b613b81eb19e946ae04890c3017946a6232815a9e6b123c79a51a781b215ba8d2c4f903f1468e01e815aa34302b40de519f8a1217928cec6272201466e2d689c0a333110421d88bc8c2306b43085197825a45c28cac3491fb1464e21d84b8a3230da468b518f811e02fa8c6c04308d9462e021804708cd462626a84db0add461e7d984b8a30b133c00884e102aa17242345183899215ba8bec493217742ec25d50f38dee3b7c8be4e4f89363b3c72785a1025a43ca5f8c1db03be0b7a5aecb5d0a8214fc5ac4b5d97e2150c5ae5113a2261c828c0c497031145f624b917d1b6945fe252840aa2fb24040c44fdf8bea14fc24c855f085a0f2c820876b0de63a141f48fdf0c31425e1e5856307da425c3145177893245d42cc8da922ed43ce2eb90f28c2318440e9517b89ea17228b9c46522e611a28bcc57d1a6945de2e484fb08cd45d62348465024a45ce02281549b8b0cec6e28f7a9e2f17ac78b8628890b12140bd842507b200928b8c49b1c9d430e01e804108cd3f668b38fd8a09f0c84827831a9fb33f641e3d16703aa074c0bd83c68e27022c071439187960f343888713009e0e421bdc3ed07e20f34861837aa2df12b41ff516d868206b418f516b835a074a8b4c481090a0f0a732cdb51cca3a4a878cd2519ae0aec67b46cd82da3ec436690f0a2cf06a40bb81d0a27316d473d4dfb835237ea365c33502da44e40d386cb1cd6072a8b2c34103a5458e0bb8eeaa2c317ac3ad861ea2bf058c050515d8aa61012004c0a50011456e7b6813f052a))) (q (q (ReplayFast.packedGroup 6 0xc1a067c0cf0e9e04ec51a8e6317922c1c0b58bff069a1784842853f0a3a0a042b0927f0b1505ae2e983330bea3a4209dc0cf0e9e172c2d6935f176e04ec3839283050a161c49684551a8104ee1ac8647094605d41a685e1210a12247f68561071e49ac38392830a3a1d642c3936b1669033e3a78c6517fa299c0ce8e6318562cec0678c69069a178484285610a3a0a041b186dd0dc21a2439d81bb0b160f942c740cf833a227c45085d30666421c937835d1d22169c2d8816902d61b6c36e85fd1d3610a493186890c5e31840dc8565019e04ec6e4474f8e9e16ac8a7c5cb1a6d1d3e9ba848f0e9e4da451c8bcd1b7a175c8a75369891e4df49b48a468e9f128c0ba8b79091e4df4504908714de0d342f090851fda158453084310e9d4df60ce8f94a6f70d649bcc4b50c994dde2eb832f05414dd62d98b78a6e7311c9b8c32b06b94dbe1938360a1bb124c86e536d86560cbc5e144c587960a0428e84c48d370cbc0b6869aa6d71bfc3aa5369865e175c24785eb0ea61b941ae536782e64b7a9add347096544b69ad912d18013ffe2f18ffea6cb09fc57c53638bc20d34842533b818e4cea9b0c5d722c14d7e197816d24f94d761c9844b1eb9421e19985d324de0d7423990870dbd4d6e15c912d0b6631929acc5c10b76138a9abc5a10a7637329aac1a706564d449a9c4731cc14d4619581a706ba398499e86dea6630e4c224849f21720ef427d93310c4910a62e98e9b24c610a4317534f8a86329a9a6c51d0bd14d2e6f985eaa6930cac7598f5906b94d1e3068df906424d1629b83dca6870a141b15341850a1c1a99fc1a706563acc3ac8dfd245e0f240d281c6a67b1bdc81e5279865649e299dc27102294ce62d685ab16e94cde24c8468a66b127c1c98449077d38be1b98e2ea61716b49855333825a486293fd27f06c542e62248393093e42e4743533189ee13b41de52eb8e5e4bac7f652718dbe0d8279cc4970ba60ccc79c4707a4e249aa380c7010e0e3a1434e8f2b0952070a214c0c70ac210a20d2c0c71b9d068e1bb81418b424892028c0510346069432a867902814cbe140851d1f9d4cb60b68e60a6571b7c150c6f71dbe1b2491d8db52302393416e82e10b26047c15046a783b20134353532984f62d42993c5a1248138261408af885430a8470481d88d6f0ccc5df46a98d521adc15053258bbe18ea991c17f25bd4c861978b86a63f16fc2a78624a4cb37f474d9264a63b175c24b86db0dbe3c7437b8edf05ba36d415f8188a637133c27085c8a633047420d8114a62f2e8498ac32b17294c4e01f92a2a123131c84846d58daa3aca988c4cd09be1722987c515041d4b0e26392c2a61b135426f85e524b54c2e2d58bfe992313541b984db06ea32427a7c48f1e9d4c267458c28a60f015406f53059d3618ba27fc04709fd4c0e28e92fca6030f2c97fc6f10ed54bf62e985ff06723eda97dd2d7181d4be626484d10a3d4bde16792f5808607f2979c5430b214bc6858833b05b93ce62f587471bfa3a6c79c8b669c8b01ac72241ff808607fa977c12505694bae2f185dd0a9140762e992eb2039156626784dd0ab14bb688b8e24a5d7147488d52e9840e08240318514a5cf467c88c52e5a0ce2c6a971c60706ca0c7a970c09b046d4b7e1cb8e26a5bb0cec5c352db9d36407296cd2d906720cd461852d998960cec60752d780d64b5628e9024a5a70a0c28e8590a46348c43b052a18a3a17bc9508750a5a3049416482b2a143125c0b190a0a59f049418f52cd891e3ca2965c4ed2586389220ac415096517c637b85f0a59313e40fe52c78a5a1552962c4ef2122147a961c4d10aa94b062968236a57f058c79b52bd899213642e452b1a56245ea95dc0550105489e2fa9226a573175c2e98b1aa56f17e42fa8b26a3fb13f412f91fca53f4ac494f52b582c6427a913d22720154ace27a84f708d94ac626584d90aa94abe7458b22a55b16b494852ab885e12e20ffc4f903fd4aa606b811aa54f08ac19052a59c1a0f02951c4fd03f94a863418f80a17f42fc3af529f89ea171a789c6971e253d562e98f54a53b0e4c713529b9baa3aca94cc5ab0b5a2f2294bc5f922694a560fa826ea5270ce480f5291892612ec39186f71dbe40fa947c0d903a5418e1e1906307810e361c683c081a70e4c06946c19e2e1b042aa4df98c1a37e4190528d8a2e0f12945c6251f57126c7d552898a76168431252878e6a0662942c281050a23da941c5ad24d64a063ad85e8a4ff1cec3704f5582c63d5293ec35d1cc21b742548e851e5549ee1ad8f590c3d3e8e88584791f4549e68a192779eb20d7a743c49f08923a1a34dc69b039149d6140828511651d9e199876708e637d27e7c1a71f9d49ce140827b15d149c67ac83629d1b0ccc74692679bfa3a6c933526f866639842548e90a4db41f430e43998bc60e646f647678ba60ccc1b08f250db612a43b3526b8b5a49a629f861ea4cf0ccc932d01d09522d9a72ec32d1cba176a931cdfd1d36071c254901ca4c3125c2f74e45892e391292fc75b0c312f9e5f385ad0b562f8a5f3cbe70b66315a92ec235099207fa92dc373091149663008090a4af02c405a8024a00312740a490008b9f123c2e751ef9c4a13b48f752558552365e0b7812a9b2305cc0334ce999d2364422d8d968d8b11f43625253872e019a90dc0812456) (ReplayFast.packedGroup 6 0x11a42d085bd075e400415b93490d5d38de73184550abe303449b8c1e9b3f068c352c2f9019d00c60d18183019e0ae40f8803100a20be450c40518b56123c2eb832f02da3f4c7a68f510e8e0dac0198dfd1e3a1c446cf81c917e20142018cf47019e07c40ce8e630061173e1bb85ce806311642d5848f1ce204c4018429b8a82329a018c3091a6e0ae494f82cb05a2349467b8d3305361ad434f8541006107c60f88a2303e2068c0678e6305f22e120f8c1a3019e0ae40c181510abe128490c8469075e0be48008e3705a20eb40f8432384560c8a0f8cd2518fa335c67b8d31023e00a4272822102861a940f846af9cc6349463e8cd70d5e047c014867b8cf61af2740c27906bd38a63138b349c2f3c2c51441a39e8e068a6f8c0a70375068e0d18b3498b709ec1b14c218a82187a0d1cc210346287a610c1a3184130f61978a18984314fc69992cb1f9a27da39ad0c3017d0f861c287352186462c02441a3833a068c1f08c211d6e2ea2610c3e11331307629f80a9087e06ec34686910df61d949364937833a0cac93c914304e21d643b18dfd0d1e071c0dd80c7013e04621f0c1a307c2067475b8def0d37227c4874675828619d414f43e1833a37bc44f88b48347068c24c855f033a0f8424b8e5f0c2e04b423485a108aa491c60e89370d3630f260ec499092e185c09684670abe398c0b1819d1cc20c9c067846908aa0e7c1c292470b423084494869b1839308624c846706e217846f6817f18b90f862af8499033a115445e828506c61b74344907b025a491c23489cb0b421a6a0d1c55f085a126406783e1064e068c24b8617025a11a42d085c518b6308262ec2a3214a0c6c0f28e1e8347157c21687070a7e068c36e927506c5316e2e8853f22c1185e7c08ebf20f50f860ce8e6106ba1b6c36e86df0d123a140d186f70376098430b83e098431b0448e4b338926499c533c71f0975033e0678b3494a737cc2f44a2d9d9e0df404084511c51228605c811c8e9f04b486d470f86562db2380c4450985033e06785b082d30e1c91240cf9e8e05a40678b708d370a1406683630db61b7c6fe86f704c2070a0b4c1690b611986249910282d3033c0b486611e8e310434d9355227a16842d98c2118ba17840ba855f244a0e7c6f6469b9882397c4e746619e8e04ec0b480cf0e0212842af842d08aa11244a38c5b050a0334330869b184119861a685e102ea42142448b330ac20e3c28e858f0cc21042380cc5d0b4e29720b4c0cf0b5a4d540b48f47171d11be7b48752879f1b9438741698b5a453c0b485ad019e1c1c7a388d1050a28041e6c3631be24d3213fc56f21090986239903c82d316b4067914f033a299c0ce8def0abe0d640b4826105fe17840ba8e27074e1b1409685fd037109862af844f121505a61938d411cc637bc0b48261210a17847a389b284c3157c2168d410ac2098413f847308de0f347a389ca879b0334380841084ff10b46a085ad089e272c14283630db61b7c6fe86ff0dee40f48324261888a26620b4cf471179033e3a78b790e9e033c1308a37092612ec38f87211bfa1b3c74281690e9e498c130c0cf0e9e067452985f921262dda067d26f0e9e09fc06788cb145a0a1493c40cf84fe033c2af842d24de1d3c1309371033a1b6c36e922f0d1222840d1426187be245c054853f050a329484c8d3304c2345a113c32b1d4505a60d3832b0bf248bc74090671d664a5c186830f079a0f3c0b485a3053e385c113526384fe28b2849c49309761c7c39086891d0a0f840dd4a5384fe1d3c5b643e18dde0f8430e474f84fe424c529909324de09fc0ce92630e9e124c25d8ea30e420cac3448f3b1275498e0ce85ad18c24d5498a849309761c8434481bb0152241a849d26f04fe424c51385ad26aa4d044675093819e49bc13f819d2126498c44f893a94a749f4535849309761cac372937114a549f62d69355143539062338e4108d11d3e731819d189230bc195935506ba1d3c695526f86b2193438380cea4c70cac533d35314cd424e1ef85ad1a6e4ac448ec53f1a6522861f081ba84ff09fc4508a1683471bcc74290910346187a450c27f1142033c2d8819d0abe1264216891d0b4211a4912812d06ee06e434686910df61d9429f90918c3a12941f4491d8abe10b40ce8707089214fc44f861f123a1d8c1e5868f0dfa0fa40dc837726651c1e22a855e84ff2cd41ac93791142318413f9321019e157c45084550e0d421e06683cb212606ea383d35f0e0e105e142890484ff2284067834d0bc242142d8855f04fe06746a08ec10dba0d8c843844d082e37b40ba9274a10f0d342f09085093249ac3b1868f037204b42349045a1223d5e95e856e84ff3d5c1b1855f08aa27dc13f88c89eaf1b74760ce8524d531862d6927d18c20d726a0c19d02c6125c7ab4c618dbe11cc99e48a1a6f62ef44508a26966b0d643234a67833a12641ae8e610dba1b7c23c86890dee17ac48081b8914337bc489819d113f02a40dd85fd8d121b749a140cf819e17f42e58b750b5a34da067c0cf0bfa311c5fe832b034e299c731937326aa34ac615874f8dba0b8c3448f911a4917f62e585fd0b5634da2fec0cf16f2123c2d993510b4e294a067d37b019d16c61ac864c8b4f123c2d9937c8acb02a48228f3a88533b048c040cf819e04ea1f2ca1702d704dc4c8413b86b2)) (q (ReplayFast.packedGroup 6 0xa460ce82f9264238243578f25162e11cc14852b1944a07160e2864a9e3304b46ed41c583e23e7478c932d05fe3c64781871f1bfa36f4392873b0e461bdc0ce84a30102173c99d814d20ee06640af81c5064e4214576856125614cee90d85cf1e061c7c6fe8dbd0e561b943908689033a128c040860726d604b40a3818f0592472c04f937318f24cec0e35373864e0c7c5768815036246c471785d109114dae6de819d0946181c067924d0332057c0e28327102a387c0128c5b064208ac080532d83e23e7478c932ca6d3128c0a783e0a65b437450c4f19894602042e7817505f20664096927f21b6124c99689f91e322812996ca17265a36cc511532d8e461bdc9968a22a4ff05d41a685e11f42421425192150c0e380471392df00f63fb41ca8e1f0a5e49fc15784e2a6a73df4234532d8b664d327d0c1e703c60bd2206c115023a031c216840c9f3b07c47d08f9d01024d4c996832b034e128c730835d02be1b740cc8689245d4cb619581a7265a29129a9cf9d0656128c0408175033204b49a9835d0dba1a247615353a65e281a7ceca511f3a4d4a9afc35d0ba63a449abc6dd0d123dca9a9ca511cc6303a7cec19d094602040ba8199025a3e7498b835ca6a3174c8d84fa1844e3e829a4ce0d21f13e860f88fa121ba2df2835c32f16f93e86251808102ea066409690db14351d9e140851d0ecd07c66f781f0951f170c99b42578b424cda0f8c1f1133e07c424b825702c628945bb8e091f51095e0f88257177e2a3c57c4257a0d6173c0f8816304ae3824792819d1449095e303832726422894417882d05463ac42f0831b0362421429982331c123e8415586250aa6153c12b85490a0e34749a0c51d15f13e860b185a10b863e845db533fa47248fc6e6506b83e2267c0f8931702c6397c8358e60a67b16e48045333842e473a94bc28114a71474529506b833a29420f8c1f120d6173c4c889551e06169c86d87230e56267409686f70dca126c23483630b42188c2f485831a6541ae83581f10c963c0c392873b0e461bdc38f8dfd0b9e4a5c99989931b7a2552999c2a3069a3ac42f0831b033612bc84281c5038e057c06382f52492400a94bc327252e1784842856112f24ac628e82810bd24d5c2c55297865e264a835c1f109261b4c4ca505b818e3742599c51d0502163a0f8cb33252e07c482d8a2902c602845bd505b8b9e3a4c0b184930e463b7c7c0905b20d602848688b74a0d7285c09c8a22a0b7124c0b187231dbe062c0348f81025a1bdc38f86ff0c0e126c879917108d216842f585e90ba211d428b8ffb20b602847c683270c762dc48358b72a0b71c7c37f8a19143e28841a6905b20d14a7e0f381e5063507c694b8b3302c6124c2e781f1253e28a48688bbaa53f3d9c0968f811dbe1c8c74941f18b9e3c0c15c830902c6124c38f87231bfa1bdc76f8f81031604b40348f6703e24a7c5c290d114314a7e7b3860702c60a8c2f0834d1d620c6c31d819b095e06c40f281c3018e49248018deb23120bd4283872f22d2011c88185a1248227dc8688af6a52f397c94b8163143602845b652979cbe3c0c0b184930b9e1c8c76f8f81025a3d9c50d90d11725228622888a0a51b170c3125283949a10bc525510385460b5a2e7c5cf220549f617c8b2f24fa2f9284cd1b91741173e2e7909923721932917c12d1d8548762d686f71fa53ca6344907a8b9f00c45cd864d213248bc2d584a108aa020429f8f290d8a4a342e74f29891e16ac79445cf8d8a173c1df4f29825a48747945279a4f24d3293fc5e1069a421417a9003064949f67b68f21269949e67608748a4ef3f847b6526fa0020092936c51d0bae3eca933c4f709ea1192931c12d20f5433e2d68fd2a13342648675255807a055a84cc031174642640ce8eb7245f48bc0188707173d410e75f8f809f0b0d3485282a31f0a42122a2c545125a410c83e524fa2e20b4c767522f80624de45d045458a8a24b48b0cf310c39440e0188ba2a19f00c44cb509980622872849c5d716fd40f619a8ee69f9f13442ab4f698ea23d367648f029de716ac7364ec59de60de43b54e71891e433a71bc48f0b563f4c6cfc75b1d6501c6038829e8d270d7c7cd81ba8cf7058c0b689b6819f06bc92a40319c521a4c067867b034e00c47e786af0d4b147458c4693819e19ec19581a7006239840b682811631033e06782f90cf600c472f89a08cf719ec34980310d491abe197816d1e491a967318b888d271a9433d86af033a00c46cf8f2508e6058c349851d13051abe35785b100622f0419380cf054600c42f090851b3e0c6c1ac8afb0a3a37bc1478d1d0a0e491c6f54bad9e8e2eb26cfc28115f524de229855e925b02b40dd46d386563b12357c031172d19ee0188a268be3069c36945bd8b563aca223c11f0cf50e1e266802483e3058c9bb41a38b8a0e1c2364031806216c2028c3d1088e100a018c5bd0062068c0c180cf057207c402882f9147a16ac9a445bd80623d1c731819d0346033c2de848f0b560be46cf85f1125a3074927933f124917c673186af0a7e24dc30f8b0f0ebe14742f846af9cc61aba6cfc0cf034616f42d5819d05f2398c22a892d183a1124927492d981224a41958eb3050a49da357d349181116f6731819d0346033c6cf8e370d5e16f42af46af983e307449645bd8942060c15c81512432) (ReplayFast.packedGroup 6 0x5b44d582fb1799104e209862b08f61db2209c4a901ce072a0e4c43720c249920e3c1c9038e11dc23c84a70952104c7868630a70f05c40ea5385827e327a7cac1a11f294e0e197816d033a3c925a6cb4d16a92d2e1ac8615169623ec2ad828d0a7e0a1468f527b850a3d848704b4d969a15c42b18d20a44f14b471c4fcb892643a25a7cfcb22fa2d545a7863f16a52d3e5a18a0d1e061c846f182fd130e3d245a7849b141a3c0c3908de316860bf44c38f49169e1c8c0b690f29f97124c93d8fcb16a63c0c2d687230dee3f4c9134fcba4f6261c506863f16aa124c25d87230dee174c3908689030a2d3c24e8fcaa4f7457c5064eafa0ce3abc7815227a44e2d1249bc641126e2d52913c2fb130d439630a8b4900622a1c5a5853f21ca2d3c2d592270e923a147598619168e17d47eb8b54a1cb2d2c30a90e5168a49ec2d085ad1686054499b864ca4f7175c5a4853f0c2a00c45438b6116a2191c7eb8b47065249ec1428def11f5439630a8b4900622a1c17c8e9516862d1c79685ad0ebe1bdc87252278b5643969a68ae8926f3d1c3218b5321ca2d3c49b8b4b0a7e28342ad8b4b1e0e23ea872c64316a616ac24782fb168a489c543922921ca2d1a913c33b244e14fc7a38b4a926f157c49b844d27032d2c7ef8b4ca6ff2d3c384813714193c1e0608f06a6fb158c664537b826e3962830c6ff1bfa4182970c7211d0a4342926c48d08b940262ee9008a47b128c9265185835248f229bc53725c140fe0109184890b125c81f417782ee12129abd29b0975485e0668bb49ba7069c74d8dfd0bfe374a7d2c0cd086e3ff425e83270e3e18ec6fe86ff0ac23e927fec437097a3ff438f437986f21b72316cdfd1d3618b431784a9242d4cfe13592c904c94cee1258caca64716d461052658e3e12f2231c46324c94c5e89181ff0c494c161ba8371080945fe317847522fd3fe62208ff8a5e7125485d5265a02610127fec6ff1bfa03340e481c708ee3ff27b5c4931ed5307e5e38e67183d299e249926514cd034e22580d28b83124c7c04291852216ec27185c105214ac622084bea5434c1438f52999b4a35dc11f8d86884f0f44213527d8aa61892931c5b31fa545466ea861c98c30cac63050d9a53230ac2d98bcca0d70cac83550d18bf242662a0861ca0db10dc06686ff1bfa12a4252906ca1170e242335065a2e23b3c09691509f4b3e94832508387a608ca832c43720c94186066906087e309f4979437b8a7e0fc41b5837a8b1b15842c65061a0ca3e9623b84108b2309f42c84f7987a2110c8414f2187963156066906c965b14749ab4a5989264a8252bc5b31eda3c842f44a2f855a04aa516d0d9097127fe84591ca838b07147d282fe838b3e9451685cf1ef246e40e289ff17ca31542d9927d14b127fe2e78081094605d40cc812d1f4a3de42288a2d038a124c4ff819d09761c7c3908dfd0d12472c04f8117018e070c23c91b1165a061458149ff945e295c88a89fe9f4b3e948304673891e175c28e8672a0c307142e790991ef119ce7ea86730e920e3c6f19060945b173c7bc849d14593bd60b98ef49ef337bc7bc4185830a36ca849d0930bdd3f2e2f585a124c611a27bccfcb0b9e02047bc90d0a22b124c2d99115269943460e28b9a9ef34ac42e790d109463de40968493087612e4390868920f610ec2e784a31ef204b40e293170e7e28ba98bc1c514ad4ac62e7849d21a23de40968493038a423450e50d1838a2e847d2cfa5237607145784fa58b9e0be47d24fd58a3a3e2a7e5c1c517413ede0b7814703313e960e28b7e99b716845b045cf9f9637bc2e74c3b813e06fa2e7c5cf0c95306e0b18fa4983304dc83d45cf838a4ac49918c190b9e0c1a60cc163183239a45978c1b0bae3ee260ccc55165a46ec60c45cf838a4ac42e7860126464dec19390d1187611447588fb7035e4cfc98b81371cd22cbc28e8cdb02ae01f47ea53178b9e18048688fb7038a4c8c99f8fcd165943460e292b126464dec0b18b9f21a24c5a991cc3b0b9e3b3c2e18306a20700440108154987737bc61d4fb9892e14747dc8f649f9707144cb4c3b838a30ec4cb4e6f8122030a62ec12d1ecd30ee61d864a98a316848544c3b98764ac40ce81c50b9e31749bd83271cde058c0508e930e4a1cec39186f70c0243447718c51165a2f8c096843b0a3a46ec9209357183216845a482a322063f2c18d4c5d82c6067499d8b2f0a3a0c1c4478497033a3d9c0a9812d1f02372c33183270ea63e2c2f78c1b0ba24c8c62e533b9d261c8c37b933b01424df299dce930e421a247be4c3b838a4ac461d85cf033a4cec9bf8e6f965e315428e8137191239ba9bfc16321a22e7a61dc49702c604d40508f81187619fc3448f40a677125c0ce937f17ca4cec7b3537f82c63a4c39186f726fa04b4771537d89363d9c234932716054dee0b1819d16ce3e3434b8c551dbe3d929bbc38908d94dce09c85b3252141762e8905ca6d713dc70a535784ee4bca99dc12d262e372a996c2431a214ac60e28a1ca0e74d5c1ae4fb78bc241ca7ced0fd0dbd3e162f08f8488fb11f421246af896a192a2a3c5d31f6d014605c855300a10d5e02181f685230a9c2a38624838b37bc0e2864a83e30d5c69540cf828e033a0e2d2b1038a07c47ce82910d5e2edc2d38b76a4ff045408e844b01d11abe2e7927f05fd)))) (q (q (q (ReplayFast.packedGroup 6 0x132417e819902b600741ee87e924360e346b78ddb002e048c265863f0b9612cc280860d01d20e7c3824f09950614fc53d4ddb898e0bec17e84a30332056c00b820f024604b429d854f26d64b2488983c1096610b42f98a2d074b2a0c8268a7e871b048c1439163039e0e948998107071935be24184c705f60bf404084a3033214c40ad8017041e00740e58287025a124c54e8b3713fd2a7654e86e71c1a0f04216851d14d12a7695c8a7f221a29ca1d2c123003a0a1c8b181cf226608dc08392a504cd072e17e82fb0102128c0cc84830996132414388a10a624d74096921b0fd2145c0ad8017003a048c1ee8ddb074a046c08e80c7013e3c24074863f06ca459c0e58a69a30e1fb48c3873f220929865058a69222a28ea0e5ca9d1ade298494181cb0d3a1dcc7d8843514c535be4ff84731add03a608d83dd0966184c8ca80e89e1348a40744ddb8946066409182fb09121c148cf44838102128c0cc8531050e228488e8483072a445c1e145b58b6a3e5259bc09f24fd181617e82fb1e11120e17e808109460664298815b024600740fe828711424d7490d87e90c0a099c2418fc91bb61522241c2fd03fa0a1c30282670102128c0cc85311142447425a808109460d9471283c309061b04322460585fa020414388a109460664298815b003a048c59b82fb002e083c0fe935d04ba027c04082871142128c0cc8531223a04b417d82fd24361fa428f86e7078210b408381cf0c0a3c2678485eda58617b2784d2ed13f5181617e8fc91bb617343024ddb89b244fa59bc1fd01020a1c45084a30a624d7490d87e904de4cfc29683dd09c6155430184b2960f020428f916894fb175c7e545318a621fa60f081e309ae133c04082870a3e1b9c3f44531a43614c2346c5d316c114c60409001050e22842518b37013e02d405892571c5e48f40b9812d02a20bec9d3868d1c023c2429892870c0a4ba49299113018e29c457689f702da35ba302c2670c4a373430282368d1b02048008b3724ae0bec91e8151025a027c3838a7d160e376c5128081166e027c8009257247a04b453e819d037a1a3437d80810e0e2cdc04f900124ae48f4096815105f62c1c53e8ddb177a0a1c04088a120022cdc04f9257247a04b40a882fb15b629f45838ddb0e0e2eac5d983cb2189376e249926d033a376a936d2ed1431461e2499186a39716b42eb8660960f29f4040828720022cdc92b8adb094648f40a880b5016238bc096809f0e0e2284216811b077e017c2988b07092627fc72bca21085e287a530ca41085e28fa52eca5d085e29826b7c19d1cae472a583cbbd15f22ddc2d68d6f1932085c6c34a7d81020a1c8008b3724ae2b6c251923d02a202d40588e2f05f6027c38388a1250e29f45508a9d953a10bc54d4a7d810229f456dc44b255129f62f68adb15662b8c93c8a808bdb29f45568a7b157a17b456e4a7da4da2c1c1e58abf155e29f42f6c5d70b5a14742f6526d89262b149368a82a587472c344872109794a1e06a92e91b212cde0409001050e22842518115166e0bf4943933f012a38bc9d3826f0a5a15541c192c31c4a0f0a9d3ce0d03fa13cc1e152798b5a49e2976c49325da2824936d26d09714bb624985d70cc212e42d6872313f21bdc7ea52878102128c1c2807b029e11ac9629168a0e306742499070a10316b43304a2d892628b26fbc493201d2cde0408287023a112c22a842d022a22842518e0126d23dd4063900105f607f413782651bee0254914863f004a05cc02f911315da4ae49438a8116822cc459b833b21014a1e53891a7892605b48be900f1415444e97686e69e13020425183bf0786041c28f850d1b212c1e29f91130979212e9c587578eae03fa424c48f09262fea3f6c5d30bae2f3a3e1d2870c4e4e9c3e185d1109246c43f648498bf21f0c2e8863f1e1216ac424921f1099212650b87c3069205c40e8819b1ca2459c24984bb0e421a240dc812d20ee48f403f80248f870bec1a4817103a21904257863f0f8630045e6849310921c8c37b8fd51615212625c8441086a24847688bf68f87189c9d387c305f618fc73685ab21b246ec58347c382e20d240e884b10c7639448b3863f0c82127478684890842143c71784cf09ba138442787c3109617248d38493086a3b3c3c28dd910914e9e5bb864116f50e1e0f0838703f94e9601c92f589e607f2943c63f16f13c3624e814f250d104678684108397069c0b68335039537660548dd921c50b5616a92f4a747012c01380ed00d944ce8998043259207f413584c92743025411b539f81f231f299dc00d01c535d66ba933aa73b0d3c0d6935b8c1a4d6a9cdc1ad0c1a3b4c6ff83209df3127477c43e189360f825a6cb49051249cc9238b4ca7034e6c9c08b52a737157c31386431692115422488fb051a0a145a653818abe3d1c2249380969f2d445a28b4f150d14d629a82349d3b472474e85daa7331bfc74d840e84af1a247428256a72f1a1c3ac82579d863acc0968256a5374a6c6d9539585a24a8a9c9c085015d35d69c98d75048e32f29c9c24d049232d299dcd61267635d267dcd0119a2116c67d53918bb20b829c7c53504614e3609a8e5898ab1bfc6fe8c548e7b110c39e538b887a12f29c4c12302a93eb60b88fad270d49161ac81c4a063178431d440f8822103c23a90308c630364922462b82c6) (ReplayFast.packedGroup 6 0x380c29680c504692f2628e8fe8978f03b40c34073887201ca5a8c12d266d023604680be94d32b945344b4d83ce07941924b4b8062237259bc5f90bae3cac874875908e63842589d273169209dc13e88f094d329a455a4b07812e038a572c5ad0b662b8254ecca301da31ea53fd06b152a0ca454b4a698b562ac2530c4c71f9d105620a890e94bb4ce49ba8bb882df05bc77a44158b5644220e6c1cd0829293e49b8b5094870a141b04a3f8a3a391249bcf47147e24dc4c38def16962d243208b5527024dfa520c0c71f590d6e194835a926f3d1c49b90e5147f2d4c31e8643169915ee51f857b1b3215d46cd4a3f9b3a36842c08da28d731ae489591291ae11ae66ab8d61047e3552351c0d91b0908a62d58eb31fc24b320f9c1ab039d001e0128e1f254d001621c90608007001435882290006001c0f940058d461ae400246cd8d9a4ba251ac171245910462b1841120811d5637f8e9b0eaa11d43144a2b9cea450a502cdd509711f4e2ff8337052a1f4c7d84a038bf2370a4f3c5f51d1d109e22284269093107c31d4419894205f42f08351270e3944261848908323d7a3f6c06504151b562fc86d48fd317e414a86d48e0b124c7da462d866618b476b46f1a06217848e282f48a731434709409d87b614e4258809c841f1204178820e861734ac1858d108d9b0bc471d46cb84720a22339c4f30a1a147a107c20d041e018c244460584b647ca298ccf71a2e084468242bd857a33846b182bf1ab50af62988ce7057a33b2298c2c10576363a209c015001a020a0a1c11f02850efe2c9829e80f3128c717802500f20efa1d2c6ff1bfa0674790438d8102128c1be917108a24da41df81491c5e02cc80c42cd8bb24bc20e5c2cd1b51070e00b801d01c5049600681c281d30494074921b05fa1fa4298828706ca37bc18d822b045a09a40e580b51c3e4b8c18f860d0c8909a6005801702b648f2092d21b05f60bf43f4853101020a1c45084a304d2049491e819902de0acc26584d309b22c1c7068e1504ca00340e5412581020a1c29887e905fa486c134811d08960454074922905f6228425181251b52132c269851f223a0f0c1cb920702b509a605a8e2b0c0903a690d80e90fd214c40408287114209a404f80b5074a1814096838d24360bec17e83651fb219cc2098bcb15662fec5ec88490bae3d44600863f2606300a209c08109464d7432184550c82046c7ae80c7071e104c5e68bc90e122f3a209c7ed08262ac45eb8bff17ea0cd4315c43124a1104e2478f5117b62ad43158c05066a104a339c08109462fbc5568bc717da11540b68672871b1fa490d82690c0a04b429880e9013e02d41c683a48c0b0204251923d033205bc92b438d85fa0bec90d83651fb237bc365863f0c0a44b41c646058c0a2b7a1c6c51d07191b2e37890ff221a30a462286cd18cd18166148c651d1631121d2c2fd1bde2ce45038b09164604fc7b681a11bc109a617d82fd01d20a1c0408115023a031c22a8705074a0bf4134870501020a1c08e844b08aa045417d80e90c0a44cc36546f195862b7c57285d922191b2e17d923d040e0204251819902de1b1491e828705fa04543f4921b0e0a047437883ad0d96099402490c88d971b2c96446f18786383437346058c7e0d942b886f115862b3457283370c091c161438081022a44cc7de46f1a5b218166c98d7d0af23652134c081050e047422a8115018e486c17d82fd01d21fa445084a30c0a3ef491e86c5033205bc1d28269274e1b2e006927e84d309a410386e684d30eb49658049219209a21d2c3a5150118160408287022a0bf489945ed84ca1406960826e89074b2c1374123824606ca1d2cb1716121b2c591438d891e11847ed870b0bae1d7c6178eb3181d03a62498081050e228429887e9243603a40b9816f24ae0474225842d022a031c0ba817102be0e3425c871f0e461bfc37b83a520e2031c5388fd5157e2af48a985630c7e2b1a1d2c493074a277c7ea89e6874b031c50c84931faa18fc8d3438d89260a1c08e842d09721c8c37b838d074a10265628fd515050e9608e842d092612e439186f70e3e1bfc1d28fd50a3a2afc560840915790e9624984b90e423a1453f8f090b56187a1c6c493050e04540638df70e461bdc1c6871f0dfe0a1c1d289fb148228fc521851d08130f2c2d5901508190e9639186f70bae3f547388a04871b28247ea8a4681d3020414384a3033203a405a804304de0204251819901d2002c0218287016a0034132852d0397020493f9229046d070e04a933e81d303a40e584830992131c04082871142128c298935d033204b417d82fd02b6005c00e8123071a083c1ee82871142070c3138e57153a0e9451589fb222a290a1d2c33b02da174c2498627097229a438f851d1d361c4450191a7081218ba0e1c1c314c212cc2f9860d1cfa28d44f78a431d16293a0e1ca610c7e29749768a4681d3020429884a303320bf424184c90396056c1c6828711424d7400e84c705f6005c107812d1ade03a43738e0d0c7e0f042168b370bd903a60408287114214c424181cb09464d7426482fd0332056c00e83dd071a35bc091812d05f603a4706863f078210b425986050be6027c08a80c703863c241d241c3833a12f438f87211bfa070c23c816d0de2307c1e58b1281d3020414388a10a62120c0e584a326ba)) (q (ReplayFast.packedGroup 6 0x3c0c3908689037204b41b88fa486b70504911882e82832094414837106e60d6c2e48141034217f43ca849f0bb6201c3ba8b63026e3efc34590fd00d240e22edc79b080217fc2ed93010f25201e90a863d0f1238dc3cb45fd82820684247837106ea201c14285fd1cba1ebc45584a3242a21942eb832926961a4c2d5809f0152029c453889722ba2022403c49f0282068414291330bfa201c64d885f0152448c349832910d5217e247889910be16ac2eb83292695326e1428e5d2252448c34c92150f55201e009801f050a44cc05f8e5d0c7a1a640548ca48bfb17f45b144ab86521a4a0a0c7d90eee123c0098023003e006c89987d107963b5c3ed81410b563acc25587df0ebe066c64d86f71fa6415439b45c986b6209441488070faa1f643bb8371244a486426f84cd0b923b5e142863d0fbe0cb476b480786b620944148807121e22741428e5d114a44cc44a91230c7a228a899c49f06e20dcc227912ba4560ef2891c1a11d1d201e403864d06e2137c2669219244a172616985c8900f20941ad801309360dc4233802308ca170c0aa85a1025a007c793880711561e6c34c8401015202fc652480786e618f4907880710ca1afc6dbc6dd1dfd201e1b9863d241e21446db88648d3322ac2008bae86b72094414837106b61a6478187210d123b0c09688071f4b126c23348079e061cac3729343121d1a6624987d50eee126c21a92b11d3a1c8439187df1d0a1bdc34c87db22863acc2d08ecf0fa11a6624983710026008c1b9801f0036119c23285a10b863f4c0aa920f0e6d0d6e41288290026008c00f801b0d321ddc21a82850e0a12f43ef87210e563a1437285bd0fb61804403835b0e6d201e2f088291f4a1edc402d189208d1a661b981a11e061c1477987210e561a243728b6303763bfc34c87750f36448c3c44699813e3c0c39586e51dfe0dcc21b86990152201c894880522562ebc89187aaa2570dc41ba915ca2530dcc45687b12247128c907480786e20dd4435885f22ba201a860d0c116c5447676186910eca3aca884d10908c9444e9408eb2a21b0dc4009802324324894884c5c302a93a3e2fc83cb1d1d05062ed876b1d0a0dc40098023003e006c9258e5b02821d2a879c373093a483a874c1370451439690c912324493aa630d8e851d5110061b8801306ea007c227864708020ffc2a980bca18b029c8da50b7826e20aa64dc1a703421eda334c0cd193502be2fc90e31d8618740168087015e19a48f450b18bfe17e44564f6f892e3bfc7b7910ea10f181c83f4d9f9ce216ac6cf507f835a42da838d18926c5376e2498ddaa0d7068486f81b88daf02dc03e811c8ca7194c36b5043a08606fa4a4c0ad014e2522830d1b108f23b8a826ce93026a41fa825cb8b23762bf2824d1bb15dd40667ea8afca02b14fc50f50019e762ea27f9c2cf1b4e0992635c0ef18d53fa60ad800b2675197e25a864483b7076c282865e9fc71b249c84fe18b360aca7edc51d086a461a7e7ce93130d3f160e78fb5895e3b4273ace750dbd3e5614283311daf3c1c76b4e5782ce175c1988e5d1cae0d827c1c13526bd0a9e2dd82a68be317fc2f84f779c9e4e727b5c53b209122f645e938a9ebb0d0c7c14f2182da42c49c841c78872071a783ce9b0dfe158c21c917e9deb067473041c78666071a75fc5f507964bfc8204e8fa26e450a741cf4708aa0da47bb41c78ac6103c06681c69cfb158c9cc86da9baf123c2d593609b6306741d2c3a51e7d326e0548c9a97db462c8904b6581d63c1a161c5b3058522f66eb8f3a8cf33dec33c8694863b0c7419241cb8b32072a3a0c5b322b50b0e7b6813f05851bb675f8f648dd3006c011818124b519e63448f3a8b6f125486b459382ce2d921e3c20923c6081c26a800b078d06ce00f8023036642da28dc1391ed5139e24d846508d20e146d841dda37a38ec0fb4033a65a33dc01982391c0a34b20a2c49d08c900ce29d932d19ee22f401f8d11047e345c273836b0a42077411c81f723fe47f415c8d311a6e39f466b845b00660b1c692811f0b26345437486ed0d6a1c5433c87411a1e0efc28d81450b6e0da45f68af09cfb08e401f8e2d859e07da68ac0331c59343e08f91f8917b343c65242419a22090467b40ab917a02ac05688ae917b22f4053895c9a1f34cc1228d10994f345c652823d1a21196e22d8033023e164c15f865a9947328c12582451a1d328e68a823d1a3d32866518ca7047e328272bce57265539d62eb82a11caf059c98e4e45826e3a0a381c16721e51a660d080a7236a12f2207c69d0ee61a6438180cd0ac6103a61dc12d187538ee023918c9c57166c15a4e11a0aa12c482346038b56174c7f942a78c060a9a22fc13708bd380e9508e929bc3012c0b281869bb716ac73c48499df60d3c30684871092074a6eacfe30c39370e49684a9226936a609a92ac9b4706b42594da182a60f826cdc12d07c1366600a80be9b2b0ddc82c4d8f826e06da6b8c4b1039d35be79881bc8eaf1d5c25e44ab8bf216ac25587631d6510ce0ce80a90866421a1d2c3a50d0d358e75d802483af057c0eb4d619dbe49c26adc4af08a20e0405b84009aab154c82542d589fa0b52673c1ad0c1a0d3c1904c1f8ba618ba5fac20923ce4c925f7c5d322192fb62fc81a106523bfc36d86dd0d9e1a24187824503752f5e7e284ba846b) (ReplayFast.packedGroup 6 0x487c08581c11052136c00f84d500360384320856b065e1e0c06684390e990cbe227832e874b0334208840f08ee427a197c42d0f82042c0ce802310520e940b18637213e36c434e8899065e226c3b9902a8c6f1e5c3c98ebf0f350e960ce8775074a1eaa314c0230216070441484db003e135400d922301c218a43cb80cd0c8222b42b5937c8c531904414810b00461f0431485ab09b61354266856b1e8e353419785550a7e352a314d22306e248940ce88a3121e10e431488610c820bec45287ad081e4ad2314c19d1dde190445246138b5617a2200c0230c890cbe2b1889a80471cdc011863f0802042c41481c5065e223c3e7879109260724066900f0ac205b49b1885c865f1cdc011863f0802042c26d81c5105213543c1856f26c620bc7fe832f1031008e414810b0802136c26a856b0f8220f441785630026008c0e48783243617f4309440189b6135431e856b0802042c0e08829003e006c32188930ac607140708791019a3322200c10b105210041ac87df038a071c3bb440182160d6425a81c11052004c00f801b038a038420080bf0c521e6c33486988c53071c3c142d3a0e21cda13fc0a701fd050628e82770b1d042e085814104fe1e9c3e587a110f218a48868875026e004c011815710520b4c44184db09aa15ac415462984fe050408587a110f20b4c44187cb0f4e2204314914110e918a60a0827f02161e8443c82d311061e9c24b8371244a168479942d38f9618f43d383711102391443a84992432489416987d484ff18dc3f18e950fc606b400f801b244618a413f87e3021606b43aa87a9112221743e785d71ea6222c7bb86468c53038c8b2427f8fc606b43aa827f1669180e90c82d3244909fe3f18603090e136c26a834f04fd180e3f18efb0fc606b43aa930d091612643148eeb1b7622444458893064e180a314d30d0932042c1ac87e3035a1d543d8410b8fc605c408586290c6e128474a930c8c6f1e8441746298fc63f5c085c7e302e21e840a088790942496c2e8882110de18a431e8881243e21d47a88e71025a1d4c83b86e5094205c492d84c30c6e4e1c9a1810b0f1918a641481411106158c26d84d50ad605c4250925b09be17941b888710c521f2c90c82f910ea210c44ac13f17dd21c60b884a124b60bbc0e846299bde3d1c3c68feb0c5232a2410c1710942496c26f84d50c820bec2f247a18fc61e840a0887110411c462eb81670e2121c61a090871dda12d442fc4db09aa09fc32243bd86e20dcc1de810b078520262d5905710d51f6e1b884648fab0dc4009802302aa4c4423547d1826a4a423dbce6510c11ece09b8e788f431f8c39b84b50f42421c32447b18f62229445687df1c8a1eca3d8c4db09be13542668833104a279c40c47a18c1a41fa3caced3090e3bea3aac375242518a63e580a910e1102e1e5840b0eaa18a438f847109711d366468cce8c27055c309474b8ac61764314473782822082309c56319ba42dc3d145db8e9a1c821adc1ad22c906ce764919282831f040d981411052124c21a84b90e3e3a6c345835b0c7e20f21adc1b309aa13341ad851f1f9a1f421adc82903660d6c249843509721c8474285db0c26450c3ca4613892610d425c87230dee1c8434481a106e21ec40dc812d09362004993846a8bb7124c21a84b90e421a240d085db0f621edc0dc45db892612e43908e85034217e486886130e6e18743d087750a7602e4982435b905206cc249843509721c7c74d868b0e423a143a585db115a3acc90f835a8bb71d2c0d98829092610d425c87230dee0dcc90f84a3241e176c7ea87d08bb7176c43547d190023bcc3fa479d89460dc41b9912a8e97050431f81b31052124c21a84b90e3e3a6c41e868b8bfe40ea309ce930d161c820d9c82f028220a40098023003e006c0d9879d0c261d2c88686410fb612643ef84c31fbe113c3e84613828206cc3ea86130c86228a309c8090faa20a40a081b30f3a184c24b8371244a44342d088ad2162158c64547d5905206cc3ea88098c8205023eac5f903420dc43ea9219244a201e09685a122391f5645290411d7e1dac34588948f3b190c90f87d51146068432088a51d7e3d1c44a461386e21eb43ce9219244a44340d0812d0b421ec47538eb28367050441481b3100e17e42d586131d661d6474d903b0c821eca309c45909be133440386150b8e16ac0a0882909b6135487486410c25201e0098459004606cc0ab8141100e20243d881370c8220a426d84d50ad622b4415c56319b920263218140900f190c3ed41b383660502309c56b0fbe158c6a641b389be190c250830909b60bec3208613261a05c40d948058b562272345c37106ea1a24742868b03751ede096813722e2228a3cac7210d120dc444c8e6d1de63b0c2d08895025a126c2354737892612e43908e850d120dc41ba85f91bb2438c3d5868b9ed618722fec49b06e2004c011910908cd176e77988608b930d2480244bf8f5a16ac3d8435b914a16ac4564141904a20a4009802306e6007c00d814106b6172421a85db0e6e12fc3ce84a3241e3a743ef44bf8026008c414882502820d6c2e4801f003610d42ed873709260dcc25f8e9d0e3e1c843ef8dfd1d0a178475e87b702fa389c3a585bd0fb6180440245db892612fc39186f71faa1ef22e4cf030e421a242e48b6324361e8a2e4c82b0342))) (q (q (ReplayFast.packedGroup 6 0x1eac564860d0962415431a8c07200a36d44dd47ab97a235040ce87af13751d3e3068b6d0b6e1c3c30486010c1a12c42f9874f0f5617243208acd0b5a067430d87630d1e1c347b68c450f5f3df43d947ab8e9e18342f985ad0c361d8c3af86830dee1eac09a84848f5719044df474f8be63d0a387c70f0e9d1e8624985ad1ed23f4a387ca170b6e1c3c89d8a248e9f183450d470f8c820d4c50e45bd834e40f22dbc601144e12c42db85bd0b921e822dec6010e1e0d4c2de85b70e9e2e8a3d4c6cd05e91d3e300860d0be6190417d87aa8e1f18043878aa289e313c427784648e1f16dc2de870f05f6437c30486010c1a17cc0ce907b1f2604b43d98c471d1230aa387c60106a616f42db86091cd6315c3a787b28b6f1c3c2db87af0b7a180430681351d263b8c39081630d123d04567470f8c021e843208bbc8b6f0d4c38785bd0f5e16dc32087a88b6f180430684b122b21a247a08e930e463b7c2db905518211ebe30089a08f5731245718e89185d1ea63008bbc8f430d4c387c601174516f63008b7886a718043d08b7909621c3c1a9863520090efe1948ea286a718343d083bf0b7a0d641a98d2a8e1f0efc3d545bd954e4db455443bf896241541df444796ee2db47798b74877f0efc3d08a16877f1ea438782d90f4217cc3d786890da23a1450185bd0c361f2c0c18ec321c6047c0168447077d1f2e74285bd006225ac5588ec704ae2aca3d7c70f0f421b741ac8a93038a1e941af47a98c1a1e845b6470f8c1a1e843878a928f4b0a1448147a18f4a1e8425887a920aa1f8c30687af0f961f3c09685f30fd51f8e3d080310f4218343e7812d09621ea482a87af0be61f8c3f5c5ad1e561d8c3af86830dee12123f1c96f0fb716b488e47cf89621ea482a87af19ae1f3c09a860d065725a419589948f9f12c43d490550f4200c44f147cb92b60cac4a747c18c0219323dbc4991c811ebe3d080310f521ebc3d085ad0962415430685f31e561d7c37b934d14ed1ebe25887a920aa1804306860906561ebc97787b30b962b9469b47b3893a39023d7c32b09621ea482a81750bc20c9c30083590f5e0bd23d8c1a11ade3aca3d7c7af1a6e172c24e86cc8f5f168457290f90f5b127470684648f531ea419384b103a205c43d5c35906011ea63068a7e86f30de49a147a78be61a2474281b91202186a3d0c60d0c022e5c3d0832b0f4b18d469547a18f42180455147a384ca449c5a947a1896241541ac863503a205c4180479f8d9e1b6a3cdc53f2462450a3cbcafd067629c23c1c2e523cd00ee01d936a8b1b0bac8ee44cd8a4e15ba146c2390519107626384c90ad9006e00d801f01bd0c5620e84b286270c5418944878bba38c2215c285122103fe0d690a2802703fc0098f47104d004e21580ff0c7a20d429f83df01fe008c22480128857008c07f837306ea136c26a856d0892108a07fc0ff00460dd42158ed10fc510ae41780ff00460dd422592491ad6031c3d1849502c6403c3e0427f84fa09fa07fc783090e133441787830882008c1b891c90e561c94338873b0f821e5c31f88350856031c07f809f0152209c2218f790b1a101a3cbc02309b613542b687751ef2031c6df88268857008c1ba8373085637442b08f5b104d1336417878324f62092009c02306e60dd421184cd1e2e488c41387c10026007c3c180bf087e02a4660448785061faa107c487041d04961a7939a8117022c09246d7891a1eca32dc497221d13ae22886d6892313ac32d445f8922117a3c9c07715b51e3612d8e1a8eef0afc68746d989d63452307c60f0db100c630a80308eeb324401147739aa6008a3aac0392729097e12f91fe8e9b098c8df409b81364d1239bcf8900450e4670984d11c710dae1b7839080130dac00443f1887e0fc2398c49721690b360b682cc8df706c46fc46e9891e498a36cc5dd26791a7636c90668d3310f442545658aca129c25291611e75159605483ed0aca1bec25487610c3919a60ce8df08c6f05c403d8fd88c5326b409b8a3a8b8f183c804456b808638b226fc4a10c9912fe1b2835488ff466445f843f1399100691a8400881f351420785790afa350a207cd1f0aea347203fc4a300fe0662200c1d3035608ba1c0c38108090f0e2658fee865f0d0406c916a85a7459c1588d2684e70cd49c6413d814a04f40db410b84e63d8a011c02305a62092011c10b004600c2169c7c100460cbc1e182d30802136c26f84d5099a20cc23f931110223c0c390868906e206147a185f51ee6103c452447f914e214473f921f1139100617e83c285a70f0c17e83c30f82100478187230dee1c84344849302160674011882906e24c44169847f1fa6215424e8f7d08d511fe9888371107e061421a8861145a103e24e873088030cbc41743c3865e042c3e080230786103c17b8401097e11fc40288a688ff3c0c3918edf101221848dd87f48803137c20782f7099a171c20084cd09aa147c3cf84118a3a351a200cf2f0801103e4ea8855081e104444e88a3209a2132208c7b318362142207c7af0f5a06143d244018f6e22721e1c4012456126c1b8801306e6006c04183c288031004197810b0382126c910845105ee1ba42e887db105e336c41344018e6e10041a1832f00461f5423f885e88031004197c02309be133431485c70e0e137c01184cd0c520dc42e39219025a) (ReplayFast.packedGroup 6 0x6260c482fb0fc928be31f8bba8fcf2b8456087a115611f965c291bb15ed194e31f8bb90f422dd21a5d229153d0a460ce91071b8e17d45dc418994462e4c544899d145e12d40c4829102fa3a7c1a58aa70c920cf6151860d0de10a465cf8a9f033f00c45dc4189945e3a543038a89133a28bc25a8ba903123a4c38f8dfd0c964d8c1a690a5253e3ad40cd8533153e058c00981c50522243c2b4909f17610626544899d145e0b640ac86af0c4e0d345ba8e930e463b7c3908689092a04d466c81bf03122f5c7c081b9067a009c0b081650fce1f940cf865295bf490c23c91b095b710d49cc4aa797722dd499c904c951326745178a791d2a2e4a53cc2f7153e457c5ba4a2f970a28bc4ce4a679be212a484c4a2f9d261c8c37b84951faa2bda1fcc3f904dd1aa619884951db117ee2fd82170d52473a515d1bb167920a65158829158128b68d88b1494574bcc54f4829a20e3e3233ac0811051047e08f8674941f19646954a0584de099493392c693cf48046ba49c7868a3f624e2c5f51d2e3b6c3b5496b8ae2103a479c09b09651676250817103310c5603084b3062a2c1a158c2b3056216746d142bd85660af2456d12704ca2ba2455c03f25e9229e0f381e10579229624a8bd69147175c8c3489d9b0e08ec6bb489ba18639ba44cd1e323ba045244bc00b002a030a449ccf71123344411d8d16911f0dcc1ba84230045222e1548e1c9107359c11d8d6891033b5470c48759e5e26a2376c19d02c61bb46c7487190e2086410b8c7090e331b41118cb090df31bc657821b196d056e57c8afd12f2299c538402196b62d7c5078b571d562a22008c0110042056a430c13f1eda377c8d0485f802e002c0ad4855893a2132422c84516190f961f28b7490a308bc91a8099039d21363ae8bed08c9212e7818c0e908f2db419b8b6a817b007400780bc908b3aac53948439ba61a1a27ec4fd215520fe0f58a80907b04d424b9042906b131c810483385a246f2417c3430a3e1ccc2ef908490570d0c69542159902085410d8c768ff7130c32247f786ce34aa3cfce11238a07523cbc05501ca038c0d5900508251dde28a91de8dab0c6c8a583208d93181c93e46ab895e06bc71184048d3b110421d88f28d2b2bb4577833715f919663cb8aec8caf28ac7d8465583b22be417e8657161e175c32a465782e20d240ea88330f85195632a8833160119560b8834903aa3f2c3e141d983b229c2230c13f08c10b7e8a1843b20f10a5e1948efd0f3e0d720ecc29715dd012e2eb8e65247604bc80b804b0caa196432b86ab0eee076416f429795da18540e0882b140e1b547318b2f066a0a5c72c882e852f1fec3fb8e63165e175c19a81a70bf205b434e85a30b5220d43a3867d0d0e1d6430e90670d2a1a5c36886c914060c3c14b852105fa260480b923b0266438c1708087009a140e2818dc8906b37f48fa882f85fa2602415ceaf15d91b5636a882f10551b5636a89f916162bfc5398b01034e20d47778b0c906b2bfc5398e630c822c0a36ac8350daa2c3c53b89fd1cc62c742d68641256e3b1459346d58daa29d479687591d364a4c58d864118c22c4236ace8b13be3a2c2d6829503423ebc36a8a850652190453c482b90562c22417c82f106620d65928a83227a2c62419c4930b5a12ec9ab8723243a2c3a417ca7316023abc57f482b962e2cfc9578a809053128c7fd482783863fa2412c63717252086742926b16d9206609b8ddd1ec91bf678187250e760a048d88b3320ba31e22c4c43b0b11186622d861887d702a434786fd07d63cea1f6c43f015214fc1f68f3a90233f046d9480988de17ba402c5770afe347a118c233216608c40d884b28feb328c65047e384621bec11947db8202283a3d5c5d108ea3c6a07fc34f01fd1d3e04a80e281eb03d4662470f80163852353c0270d4d0bb617684888c37387c3978a2e87db129c2548dd507d916de0d08c1c888f0d2494743538e1e111c1a985b70c3618263d58f4086a70d4c32084470c1216dc3a7861a888f18244c883530e1e16dc30d860d0c82111a305c5a11d9d111e0d0844716ee126c30547cf893245ca185c30b1a491e9e76f865a8e9f44ec4cf46098b6e1c3c30d83530f4e1f3c32084b10b92182430082fb0fb61d3c3d947db8fb604fc11447dba6122b7a3e7c5b70c3644ec3d3c5b70e1e186c3d381a10c1218047818ef30e421a240dc812d0f662dd23d7c43b140a450a3d3c3530c822dda3a7c12d0fb518d68689143015d18ce2468fe68c171e9c8ac45f3801a408a1a9c6010c1a1c3c2db861b03420d4c304860b096218cc31a85f30f5e211c42287e30f6612743d3812d25de1a5439081b90e9e1a44802876515563acc8a190670b422f7c5e2816902ea1f3a3f1c60117ce453a3d7c6090c023cb473f87630d1e3b0c09687b3173d17ce38785b70c3606841a985f30fc61fd43d787ab03711fd63f1870f0b6e186c1a986090c023cb473f87630d1e3d0476189c5025a1eda3f1c6350c661c3c2db861b03420d4c304860b0c0218344d38847108a3adc5f187c109321edc3d3812d25de19fc0dc865b0d222f143b28eb3228616845ef917302d205e43e7c4e30f97145417a47af826a3d0c4e347ab8d221d94796474f9e062f9230dc5b70e1e0d4c30486010c1a17cc3a78bd10b5a186c3b1875f0d1e1c3437b8f6d1872)) (q (ReplayFast.packedGroup 6 0x2ec433787011b822ea2218c655036604cc255819f038e243c2b38183153e3f5c31e8b851726021c5dc41c78942071c22684c2838f159c0e391b917522eec5d88a9f1582290431541c7838e18f48dc8ba917622a7c5dc84311fae2e4c57b82810a3a1e6a2b3c1c5121e0a149c18b84833f04cc25586550366067c6f7890f050a159c57f862c8acf106454f41c78c622a7a0cfc1c5121e067c1428bbb0666071c2b38bb08c5b2e4c72e8bba833f18f40cf4567833a18b41af92330ac21b740638689084e4002255c65515622eda20dc0d500cd050e0d084aa810f4d0c36e86891d0a299c36d86cf03420ca42fc8ec31e5a438c5018087061d029620d8f5e810f1874052808723d219dc0a1440b9f3606fa099c99d0ca6195420581330ace0c2434d863d0bae059c5dd83311cae3e0c15082850eda243c60f86310d311a6e7318a9e8ca726742b386531d2a2e12329c6550816194c099467d98b63e6c49646538c7a2eec7468a9e8acf195420581330c7a194c5dd45038342227a205c1b30c9619543828133176e180421d8c0685c319f433f8e9b0d123dcc81d42998c0215a42b3854926b21892148cefb09023b92099c291133901362eb8167034217e477f83291ede1b1c36d86dd0dbe04cc09782991e3a1b3c3448e850dee3b7c170830f21c63acc30e923b202e013404385a90a42140a148cbb90caa0a440d9869b0d4e243c9a186dd0d120fb420546a78c8e1a9c3068b851cc62a7c77d81ad069e1e548b584811dca107a353c0eb170a2e4c2eb8167092e3bfc19486db0dba1b7c78e86890dee3b7c17090e31faa48ec3538e4c8d3706cc3264291852206cc9bc46539e4e2e4a148c65505222ee474a8031153d0a465c981b30ca62e7c0d0869b0366194c5cf8bb903660a445db863103423a3c5d842918e960a444b8474b9cbe2a7a396c51d248611e4930465583662e7a329cba91e8e2eda205cf4717510d2e8688f5918b50a465cf8e5f133906ce0d98a22836b088c7c541b3836a06cc1a5840b052218fc32a8a88887306740dd4291836606d49148a9f0caa06d4205843905222eea21cc2fd0ca62e12205c7a70caa102c0da81b3245210e232bd18f04cd195617d81b4881719045db41b3972606d45158ba90366243c20586550c862f8c5db46558c7e190c05481a118ce46d4870440b94562ea40d9890f036a102c5158ba9036a0bec32b8c2b1f5e0bf45fe440b8816190463482fd167a49e45ff440b834222f421f8c650a7e450c3b0873b25a62ce20d9c6550e961cb45158ba90f4e10ec2058be50ee2124c0d9440b8bfe189c5d486a30d32102c5d847a78c862eda3a5ca2f0cab06d438981b505f628ac5d4865505be2ee232ac1b505fa1952396cb93153e1e9c321874b0e591e9e5c9872d153e28ac5d48bb90bfe14fc30e8dd30eb11d2e7558bb68e5b2eec31f8b93177619040da82fb0fce2eda389c0e91d0506d60da8a2288732ee45328a9e86f7002c6cc41b5836a0dec21c835b0c820d046dd817b0e5a28ac5d4890f0152491c34c85710e2632a2396cdef06f510e61bd8643133a0dec3208bbb153e2ee47f2843917091a665dd8563176106d61bd8643036a267232bc657170906d61bd86990c821cb40da8c47185631a4876851d167506d65158ba917ce06d448785b7181a4b5c59041b58bea28ac5d486310fca303462185d30a7e1d2c75f90970eda06d43d347e594562ea40d086571d7e3092396cbb90d322e4c5158ead03362ea417b91430ec61a3c7788b748d33267434c87e517261cb454f47e5988e3d54570469997ce0dee1bd8a228acb02a434c437b933a2d6c1bd85650c7e2edc74a9105165d164e76f85928acb2edc1bd863f105229e45db443d8a7e10fc2b2437b933a2ee45ad87e517de2edc3228a2b17523a4c39087231dbe1bdc379871f1e3a18346738c29121e02a421e8a2d02ce39942eb923b0cb62fc42d485a30a3204cc1bd4a2d962a28b423c90a6985306b419788f297df2d6c74a87e58fca2672414c829177512b625684af063d2f5e74286891b851f965db8a790fc92d6e5db8bef17ae2d6a5fdc1a112592fbe5c98bb714562ea44ea87ae88730bdc21c4a65833a2eec7778b84887335045ba43a588720e9232acc2914ca2fec7d78c6718ca0c2489691130a3a19525f3c64117752a9e84c8f311be128ae7a383df0e0b2edc0c48a22844f36bc9584189831212d45d48aa71456089c5f3864d173e1c145f78ae502012fbe3008bef121e1104603c6fd15ed2fbe2a9835102e217847d080b9260a41546ad8fd88d27029c13c869297cf06245c283bf14562e7a113c18914562e7c1138a9e960f297469b470597761c145cf4a2b954e06245158b0705f605c41a481d50c7e2f9c89d82fd0f852f9e61591bb16752f5e31f8bb8960f062455382fb1e061c7c6fe8b0717091f9e17e87e71e061c7c5eb8dfd20ce43625ebc71f0e4237f47428eb317ad28ae0c48aa717c60bec5158c2c97c70bec5f14be59f622e125f1c71d17092f5e615906715c12f160d08df0954f2f144ce8e930e561b945538b9e978b1f940c4899d235e0bdc5ba4b5b9776174c597d1b115ed2c1e8338a9e8eaf09f43ab4b0381764a5257fce95153d2b061988b84831306245604ae59e061cac3728c5a95832e7c558cf030e561b94553cf7f15ed2a265c2917d1775) (ReplayFast.packedGroup 6 0x17942448061074e49ba026c0a5009a3c9c18e81d7152e075c24c801902762a3c09680a5009a0fcc79385c3221a38047678def16fa05f47ff8503126e23fc2054503854e20741f7cfc91511075e052804d063a04ec00c8a8f02a604b42e1910d093237340eb850307de3eac238852d064e3ad2281c0190276075c24c8a8f025a029402683f3063a2a521f9c5d3092e395c1988703221e1db4331862f0ea615f493043ef85460a9c3f0817e83af006409d85c31b9a14ec30380a5009a174c24c846506ee2a3c09683f3035a42bc2598def0792075c48589051156395c381876d0df218bc2bf83e883af0a1472b8b81087e416436e867f0cda290c8c08dc1064e075a026cdef003204ec31e8779175e0fbc05284990b8611941bb8a8f025a140c49e8ec30d121b740264503815210fc28190370e9219fc3968b2687df04ec00c85c31b9a18f43bc8baf07de24dc7d5867d033614a21f7c3ef0276006454781530b86373424c863d221a2e2c15382a3107205fa1f7c01907de18f4052869715491de600c813b0bf7170c76743ef803204ec2e18dcd0a7618f430380a5093211941bb83f3035a42bc5d784b31bde0f245c587030df20fbc48a40a58bf61de4052477ba4ea39744ca47799e4e26522fdc0a5165e25a400c813b0b86029424c846506ee2a3c09690af07e637bc93a832306c2266445a85fb0db90fce0d683f2814b006431e89a2809b29e41b140199bde0d6432380a5009a1de400c8b3b08322c12052cdef009a0d6459d80190abe1de432385e10932230449d8e5f11ca05f405247799bde21246f7804d02fa157c24c835916791c4619d8f208c5b12bc9a344199bde10622cec3690c99114e24e8a2e8543059c15043c787be2d9212bc4970e21078e0f183c6809b1c1c12b801916762d2c73188e511be1de43bd8329009a2d44229929711ad095e3838b3b1226095c2ce801916763d1c923862d124a24a4891892a8c5b241c1948b371205095e383801916762bfc00c8b3b04ae1264482862d0e063f0a12bc8bb04ae22e25a8c8c1006222c200cc7071676006448948499676212200ccb3b0032212601888d888a716842d68ef911b500661ac80191fae191a00cc3590032212432340198abe126438084530c8e00645a84a9d98e62a740798c6a96a318340d68e951df60d3c0e9917702f61d3c1924b4d893209bc133808f0e6916760a892190abe0ebc2ce4b3d8c8e1784052ce1120aa0d4424481ab014a075259dc0eb06b20a1459cc28f1a2d0fbe05483ee8f97024439a469789321c0c34b8dbc863b125c0ce8f39066616845a88dca82d312648ba87cf0b8e05a40d78179063a178c3e54aff918224c457f893a965f0ccc9af835d1dea04b436f8473266e1bdc628425784ae36da58ad38317112c1649d8b0511c92bfe24c8afe960b4dc49aa86dd0b421a24917933695ff1c0c36f8efe94ff29fc1ae4af78eba439200cc34f035a183400c8f3d03852b862f485830c3d10a628e8f9d1efd067e2d6819f026a12a47cf84290e92098204dc4b301360c822e2c3f724490fce30385c3251a0fcc9124019835a183425983d307aa0d3c5a6907f09322b0480680251e8a01846f680190b8a05a2424c1ad10912b060a9908a8dc7113c3714ab186fa4da42278f97012201e2371d17118763e5a1f5c0a9087e4d0c36e86e30d120fac7e881be8817102c62d47e58a2a0bd20bfc60702fe1f922a6cf611d25108624e920f242a17840ba870506a2143c7d082f9156204a42b78421073615346f38e07029e11a2558c1750f512a7e2df8dcc951315249464a79850a245218ecde9063a138a532c6c916e129061c68b04945f053c8454a2b86364534190452f9c3e14ba354d321033a058c73045fb887e41620e1c1c30a99176621e8bf2852f0ca48398296825304a4297442f885e28ac8aa42dd870a11aa0c5ce930e463b7c38f8e9b1e3a12542ec833102ce1aa440193911d32380c16e818b025e17ea516c19b26a511c68398e9106ba11e42388f708a57499c2954a2ba0de12f2501c42500450e0e1c1846a900f45c44038ece933b2f747598c0492e312040e7435f926e09e41af4075819e28d40d680d5240601d2318c0d500eb05c47528631004601d23d3c5530f4d01d603a8025029a16724a2cfe5132524b61988b8691570cc4482489f815a2512414c01300491fb648f892f1f5e24e23f5c3590662478454a43e79f3223a21f1c3e307cd1f9e2ec8dc48fcb3ffc2a446938d2624da28ac4890a2a1fb21afc331126e0d7c34986db09523ba2314c3311ac2415a2a8c13f0c510c8e198899282ff05fc3978e1f0645039e2ec8f7b02da039a1c9c3931ab1152e2a8854a8b77116c1f742ab8b760aaa3e0c17d06a2178416482f4867b0d4419e47158e2a19923d3c4451fe90cf60be833d1d3d1e6e76880228e97335c696845b1a6d1b666968cd70db234da382c5e106a21a9a363c50723061cca353c7c10c75086e6818d1d043631ea10ac2151a091a6e13388ab04d51a66133931304d519de7258d7488631164218424589a60912329c28114e118b619489068c573cc430f4567827e44e2255c3291329091626c856e815f09140574431827e0f920e3d09b01ba00920cfc1350fd504ce09981b30caa12ac250819f0ace071c4878431153e3eb40638bbb170a2b045218f950dc2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b6200cc0791346002400c85e100a605f400083590e0a15840e683511f4218044c882a700260a644cd843502a5073678187211bc61a2438f86ff1eda04cc4ca8ec3025a45c494e8e271332266c1c790688033006403cc9a30c1a000403c9245133e22d422081538dfa25e203cc9691d2a014c03ac993237625e200cc01900a700044cf40199e061cac37280188063054c9bb401986ba12ac4c940098b6200061ac8009038a00240ed876706660064099937b000200c417c89788063076c0048019026600c43b38aec8003076c004876700022baa018c333033a1f9c1668edd2706148c2ca8052801337bc148800911b20a4400482a11bde0a4400c8133091e00242e98031126e316c36f86f70bde14745384031839a01e406780310522181c00c81330012236414280130fc201d454d81ef05f22a5203ac44f00e907361488009039a3c9c54b41cd863a00c449b80790406006409982910012000462d86db0dba3a6c3448de312d204dc0e6847108be06e47b981bf064e0ddc0cd903b013e02b47588abf1d9a2a6a18ec2910012080c03c86270ee625a4018801902660a440b285a11b9a127c00485d300021f840e68a95054e15245388fb902be3ffa150c2851cba2a5a101c291001223641488009003204cc4b48137063a29c203cc2910012080a03ac48f24fa154c2d090a90e92378c22e837707fe101c1ea80bb00f100266f78075003204cc004848f120e17fc19685470a3a23a2004c2851cba01d400484a1098610b49238f4717222e3c2628aee80eb00c400483591d2a0a8403a82fe85430a840048a35018e394c19384a1098610b492383e71cfa2432150c009146a031c7298327003204cc24782a100620a142e98019148637d49a586db0dc2145c2d08f070cde37343648dc10a9e42e45d340099bde002218ec5d302ba1474331875324c10026191801902660c74793881b120e0a14004432380620064099831d00020c8c85787a51206202c004432380020c8c0e6890486470a14314881300110c766f7877b24ea00c430380190266123c0008991116a42bc4c9832306be3e541e68df51336168428b86c926610a8649b86931d0212a496d86da80eb181c03a42919bde076e018863d03b5080e0008a9283b729e41ac8b3881cf0f0c8cf40538fce1c442828f130dee174c24785eb0bde039c2d7821906da014c0ed86ad040507be0548331091e174c9a58df506c21b6c36e8e9b0d121bcc74c8c1f095212942ba85bb1e7d0736793848f0ba60cc431490570542198c3b687531e1e307a018ce291bde0de44898031039a0de400081ef05220c741ee84a1083205d41f9840b045204b47dd440b85f22aa21f9c1cd06f207bc148831d07ba106446c43dd839a0de46f78e4511690c761ee831d2372102c1f985d71b3e2a5a205c40b16fa1344114440ba372175c6eb8d9f0a7e2e3a18ec9050bae367c483429183de073472285ab06f2000414882971fae0be446d91b9155a29cc934875b26990a5e74a8968852339141488fd7052e46e418e83f38b562af4934875f0dee4d3453a431d9bae14fc54d42979c8a0a447eb88d8852322d44b485ab091e0a444c98fd30e923a14934899883df0de40e68001052e0c740f783f308160734000846f0ec61c3496684d1825a3ef2237c5ab05f226721f9c2f912450c760008359063a0d541f985d71b3e2e621f9c933158e2f3c4368fad22ce18c214bc1cd0b560de42478001052e0fcc0f7c1ef03990fce1f98fd30ea61b941ae8aa5064e394a14bc001052e3a54205c2f9156d0a5e0e68e95052d0fce4998ac7179e21b451a80cf0c610f366f98fd286f30a141e68379039a000458a883116f2002417c89a0879f15043158668879b00c41bcc1cd166a0de41e68aa3050a0f3c20c848f07e62e240a180a917590fce60885d710120fae28e8b24879f26844188008879b2a8c07592851fae00041e6833d10a600244d54165826e05921e6cfd7079a0d8c36f8edf20ae26821e6c9b710ce00221bccb35039a0a141e785ab06f20f3453843798b5600648a782f9050a3f5c2d5848f06520de45be43cf9c8a25a41e783798b5617e41bc43cf9c8a0f3c4ca43dd9c8a264c71b8994879f06b482a8285091e16ac1948e4513250ca62eb816082cb39cc23c8f4e82c311bc2f54009826e123c7d3836308f205840b286dd1e9e1a246f185af037e002422f431d9c8a44046cf89c2852f25dc7228ae683df39144d1404d8b4e04ca000c019052e01340998a570a3a000431e8def11f1000600c81331eda1c2c3af8a570a3a04fc36184e5052e0c7415c85cb1bde060c2d98ced0326326401580010cce1a840f7932311ed0c7615c80190b9604cc2d9813f02b233b2026c01900990a5e00c813326860f3c7b641cd803204ca026c5d3206604ca00cc1cd1e4e37bc00c804d120d00660e6804d00321264793934307d61b7434486e3171d073600c81cd1bde18f448a41d786520a5c6dc812d205a0982026c1d7165e37bc18e804d11b10e9e3b38aea863b075c0268499165e0fac54d828506c61b7434486e30031075e0e680190c7a0d6402681d7038a24520ebc63d1549073614280190c7a12641b183eb0dba2ebc34486e2809b0064303804d0932421c0b881ad1d2a394c51a8fd71e1a12cc2af80a5839a025c0528f4707b9029626884dd09b2) (ReplayFast.packedGroup 6 0x4962fa900b1e3e1dac2d68e85228a2ab2080c001174903e607c86470e0e172c0d98d370b6629a42d59229135503e632380f915262a8c46c8e7f036610f42af844f153503e61a081ad24520d6c7759167090205ec36a874f0e0201e64d08999087a22d200cc001153100264cb800180320d640808163033a01e40008f030e421c8c39581c50d123b7c37281bb1c9a0d8c07c8c5b11f5000600080190202058c0ce8e61262a054c004812500f23e120a9c10106b2000400c81c502c6125c2158fa916ed0026004800100320d640808163033a01e424b81c51cc20ccc5b4894b014e09e4376883d1f4e04cc62e8c02824b000400c86a902030494781872b0dca040403c8164824b0c8c080c12502023c0c39586e518b6054c78187210d1201e400c8b4716c63b0c099812d1ece00220a9cf030e561b9462d8f030e463b7c37b80790032054c19e8b452476405c2a6822315d1054e18482b900f20064000835916aa062c0a98b448203049403c8019000204040b08b95034209ec99483630cfa1b745d5868916c617ec099427b800204040b08b9506962ef2080c10100f206b430681ef99ce05fe85984b282030404000827a820300041ac8153061200640008b87177e24b4080416180f2293a092c079024a0584781872b0dca05920b0c17f1e061cac3728c5b02c105fe00c80a11d460a440af8327033607420b2cc5b150d058603c8b42824b01e400c8497000204945278b77172a06849948f350cfa3ea40998bab08f2182c0b0412583de00040b28aa10bc201e40928e9e82cb01e400c849700024ca41b186df1dbe059486b8b7682cb00640008bcb026a10a458b413b9c02126c7ff83ee80f301e478187231dbe0c740048019027639a419685c0827701e4781872b0dca0d8c09d865280f300641958163033a002418e800106b201e40e28331064e1adc98a929f0c02004c488817f0266059440c85a10d922eaa0bfc2a3054e4a346d0849b02fd0cc61958359000200640e28163033a10ac792432b82760c8a18ec35902760cac18e81c515250c76195831d1e061c8c76f871f1bfa01e40f785e10032125c198819d0da6058c7348f8d0b822db40998327025a004c481880d213e1bec1f08b730e5e4a72198c32b02762a4a195c31d1e061cac37287210d121c7c37f807903de17840048601003204ec050915f1d4604d48d7829125220d8c23b8327114a06fc0cd84a70b4209c431d806901f2027c46c840d2632045456586c9083d0c760008b7700020d6409d831d038a2a8218ec13b0032125c000832302c610ac7d4413b80f2002400c813b215e0c7478187210d120cac1408aef16c63b0c196cc5d02650cae7b1831d8002382403c800106b207bc38285610012180409d90af00320c7409981650b4249f400c813700020d8c36e86e10d12378c39d8b63037e117c1f18c3e863b01e4000835903de1c14004813b0c024a3429d856106c61b8439d93410b150b360c1830685233c0c39086891de2006209dc019030604ea142cb99235e2dea13dcb951e4e2efa085c5a10b861b5c099410182ce39d41ae40798032060c1ac8304803301e400c82f9020101e61668f030e3e37f403c8dbd0521040608582cd00f2040424986d316d9042e004810100f20a141668f030e4a1cec39186f706b20e9c5bd93630ac22bac599810b269a10ec3ed85a114c9040603c819d00320b34781872b0dca1c8434483590b4e0d8c86d81bb04e204b404f80090266127478884671c1a188c13d826f020101e61668f030e561b941b180790ca50a1614282cd1e061cac372807914fd0a16166828521b604b41668f030e3e37f46de872b0dca1c8c37b849300322dac40a85a706c62e1420b849d1e22119c2d083770bd617a41c684750a2e15f42c38583170219d437a8b82850b0b34781872b0dca01e41ae87eb063a0b3478180790e42378c5528a931eda04cc54a8019093a01e41668f030e561b941b182850c0e0d7419387230dee1c8434484930bae3f4c2f785a111b2145c516827b09662a1c36486750c590c7603c82cd15262a8c3d08a94859b0b3418e924500022442194c52f0add0c8e0008aa0863b000403c8aa0859b0004075835926ca2ce2043c02301b21dd203cc079010d08f628e8a56810f021c572823d010d0a6679a8132847b000411c835926520a2468b4203847208ec11e8cf7215a32920ebc0a7113d021e00c808703ae07bc93d820305f205c41a88353053207548b380d9054338ac37842999e061c846f1800106b2240c7b68421121d080e00c8203077e0a463938aec840749ec101890705f22db440e80131e061c846f18ea31eda0c9c4124203a0922df20ebc0191fae07ba043c01900020d640438e950406108409982f920aa066c79a8b76828713c428f408780022e1c00c8087052200045ca8eff0dba1a242688ec2810f0a441018001170e0004215801903ae021c3008f750266123c5278911172a050c19480a90b4249f45d540878bae00044888bbd172a367c04341d7800210ac00c83630db61b7c78e86f716ee2e5437481330946075a148c01900023f5c5df420380022efa0f7c00123a5076e8198b76839b126c8ba4153a15e192200cc0190002267c08589788033261c00c80798002189c8e940538ac62b6a00cc07900a600640a9924512d1054e93a84930656)) (q (ReplayFast.packedGroup 6 0x1ecc99b824f099613642cb8bed044a155c8d58cb2814b0bec321827a80f304043838499003208e44e188c30c86029c4ee85ad1e5a1ec43b0812d0d66150413e93371c82094495e85990576404c6c640198202268c9148aa4800b293c03c8019000a03940528b7702ca190c5bc416582ca05a472a8b6c82d3058c0ce812d026e06cc3838333266e245c2d08e5b0eb21d8c6fe8e9b0d1e404484f902b1e76031c5ea8561084e2f4a0b2c19d1dde17d40c181650372396434883270eca396c30e861516d629740b4853f16e105960ce8eef0c2a060c096813703661c1c99b85a11cb61d643b18dfd0d1e451c0dd832716d6240c0b480a916e103965bd80a5803235040024079803200140808079024a00045b780a5183604ca052c13502c6060c00080a51cb20c9c2e991811e6e0b842d08b9d01ca0ce45c640e58f9e003c00e8499221a181c94f92eb0c4901e60028183060101363f6894a800b013400c800500f20bec5df92dd058901e6002899e809b0494002c01900f2190c49b81650202000400480e5000a01340e28918809b067400081c5126a4a4c2ff83390ed61b4418692930eda1bdc3b58689033a401c7c88260800b06740008005009a2f442e98dd320a21a1c0dd8be11e76027c3d38bde800b00142e9817503d207c41cc819d00023804224929d0f3a17740d28f3b0d0e374c5c641a5910a30d4271871b07ae0692002c4a1000a1c040008c371ba60a62002c563000a0a6634386e283e306740008c3706aa313a0f4c0010866414461a40e5837a24dc0ce81e9053203940ba8f0d0942000430381c50f1e1e443e5860f02ea38047ff84e303fa1524116826c81cb181c00091b90aa61cdc3c780e483d3067414c84a11e8e491c0ba80011ffe050c698851d165210cc5954165820200040b281e9067607040f8416580023d1c0b28c1508660c3a1aac8431e7505960ce80010cf22e6a072cab1029245c203cc0190c8e039403c81650b962c1a0b2c01902ca0bec5c4833186760b161b28d2a82cb006417d8707058a241419d816512050b162af819d1fca0e9460e8b81088a2e0a03cc9910c8e01e416281b30b96056409f89d719d90b1638388b480f326840ce8f3503660ccc4ca819d1e6a06cc198833f033a05a4075807882d3126481f87d502d2168472d87630d1e0b12198c19d128a26dc33c902f139e1a1c162d197037103965bd86471346039416282fb03660cc41aa91b9036604fc966848f1bc61c2c3a4875f219e49ac6114355a22240ca162c7071229039600c819d058a00642af844901d607040729217198d0cce6e9939683d30714493401983d20d543218b7703d20d543218aa1003207a41aa8643066604d474a834506d2459c1ad89110d462efc5ca8af91766125c2e9851d22361a2a1adc18319ae345c0aa803d006e4e7c65241278c0e0d040d6831f1dd6458c240812722e50d5616680188697158c5ce431d80022e320f4c019063a07a45bb8019063a07a40cf8bbc83d307a41aa8ab5156e0d2c2e985f5092e126438388db087a2ab4767837d22e216840968f9f1d521dac28b90410e7a2aba1aac1e9033e2a8a0f4c1e906aa2de21acce4503650d561998ead03360d5475b81b286ab3ab40cd834522ce3a540be81e903061f3c2d08e0709322dec72d87630d1e06e409687b70bba1f921a5d141036507a60cf81e8866325348989033066107a61998ead033607a4162cf35036507a65e08333068a459c0be81d51d2a060c3e792bd2742168409a849721521d2434486bf037e0b1404f81e906d21e8a199c18306050cc638381b2865b175c07c432b80022e8a191c5711a690c7600c81bd052f02940008be9033e3162052c0011f0e2e8a00cc019014a0a5c18e8aa105f62ddc5df832324522e52191cfaf170d0c7600c80a502490a5e00c899f014b029414b430fa48e305a052c64300022a6418780a50266190c18e40a5814a0c3c25084c3085a190c0008b8d0646491c5ce43238ac61a2c3b7873b0e0e24245e48af0814b190c18780a502660c762e9800120662dba052ce530942130c51a8e95035a181c83f81711e1a0294259430f8c86040214bc6430011006600c8a4e852321dc43188a91f5e213a0c5c6a514ad03e681981b2803303e4322818b003106f60008b6e83170bec3234019932200640c589a10b5a396c3ac8e9b132a1a2c923899a831727744e185ad1e5a1d7c37b8153a69a261200cc29705f63a5400c40f981f2054c5c38bbf16ee3ebc5ca415382a603e44cf92291541054e07c812580022e8207cc0f902a6062c0de8aa5223e04945628291156904967a3812485233ebc0b28ace837b09ec0b884a1261a06f45b58b890b5a396c3af86f7269a2bb20dec291108e2de42fa8f1f1a1216842d5876b03661a243688e85266e489430e812d0a762db40d0830f037a089404f8e0d04d90a462e981711f5e40cc0d9855f1e1a10b45cb8faf02e216b478f8e5b064e1d649c39167103a417c0e38b9084f72e2c13ccb7b02e212842eb9033261a06cc5e081711e1a16b47a38b99034217e479687e90eb20c9c377938722ce2ebc41c83cb038e2ed20c5c0f9134605860b0899282cb16b478f416193223ebc4ca41538002054c0b08abb15922b647d78aaa82c30d54000900503362e945bf8b8d0fa62dba0a9c0011376269c4d88faf1391) (ReplayFast.packedGroup 6 0x15e02b805a845300e4951422583f207dc26490fa83ff2e840008a2483e3082410384c7001607ea0f4cba7121610dc5d540d38a6637ac069823683af13cc39941bfa74e128c18140fd81fa325407b8c74834b06946634047807e011c2024027804e01b20d2c0f318f9049e0928c870446357a092c21f043a325a080ccf7049234ca07ec0fd01e63332055c53304aa42f2052c2f3091101e601a92ba8033132c26c8556800b01340028b770c8606f2002c0050032013409280a5024e060c0ac8239015618843118079110200f41fa9389096501e60528005047200640268125024e02ac0ff81830be601e2072c15527124b3a055c04d0032060c2f980050472039476a803d271202ac98b860724ba02f60198d32815708e435c9083017a12ca052c0050032013409281350156069467281350266029408041a58032013409281268157049c67280ab047209241258ce1193e1d7427e846c824f0da432541258c860b32080c23919d60924125823f19c24e14671803f09fa023c6e6925c81f3091c67b40e584721fd46ba9317017b181c29a40ab99d6188c70c40a58c4616cc676404d800a0064026864480f30634893404d8306013403c8707014901e6026818300f202960ac81b3026e335a03cc239030601e42f9903515ee126411c8cf7194a09341208d330a5a499c2ab407984722bdc24c93371c824af42cb9013235608c4659404d80022dbc0c18135009a056466b404d84722bdc14b8707009a156c0608078809b060c09a82970e0e08e457b855f009a17cc81a80ab04722bdc05292248157060c11c85f3206a4af48098463216632ca052c3f700f30da46ba404d893248641fb8ce119d6422c124824d0486339464f83b119c500660528b770156049417d812500f2013405580a50032001411c82910ba640cc05e81b303d61274426836501ca357496c81a481cb12740b8930d0c6d02f65918faf162d01e602680ab014a006400281f100f20bec0924079847202f403c885503d101e60f4849d0c0e08e40728369113608e403c40e586ca4a7c1c640bd936a467481981b3024e0cc44b9404d824a02ac17d80f9033a029400c8005009a247c05e8bca809b03e40f881250156029400c800503ae040402692d90ba603946078dd3200e17c43a3868708e606fc15f85ea8203181c0eb81010472169c13e81b3093a089496e87f6844b46ac65a41d7814e0406198892e81f3049405582fb014a001408081d70472030409280ab003203e455985d3206606cc42a883f195903e6052800503ae08e406081250156006491480f917962f6419b8365197103e600c80a50156174c00281d70472030407c80a5015604949148019000a08e442a8b871f5e089459141018156049417d81250156029400c810111c648a43f64101814a2ddc0028019014a02ac09281f1014e08e40808ac30ba63ebc8198acd0366181c24e8855150207ac8d58cac8203049405580a50032001411c81712452174c5c38faf206606cc24e845310aa2c8c080822583d632b20f8c0a50c8906965668faf158505960f5827519e90496052899e820346ac8448d7081570494052c019000a02943218101015607c47a381650e2608e40608b5d0ab6069411c80c10b96246c20a80ad1985059611c87070182156c0b28921123615040568cbc83e307c42d381b283e33d1c11c87070182156c0b281f1128e02b49a741f18bea150484c89c50eb23a6c92382fb207624aa0b2c0a7194902ae4c88f47015606cc0ac85cb02c902ae7a382390e0e0304055855b02c232f20b4d1ab1ae90406321810102d23d1c0f882390ab62d740d985cb044a29a455680ad19861c4c06042258472156c5ae922905f6369487585ab17b60cdc1b28d9283e305a40f4c895036505a611c8af70e0e3d1c060855b02d2157c0f488e515ba150c0d241e98bea150484c87591d36069481d844911c106960538cbc82d308e49148d7519660d9c2004101820206cc0ac85cb1e8e05944d585f50ba616ac2478ea90a3a25ea0b2c2390ab604fc4eb8cef02c315042a189ce82031c1c7a382390ab603044b4823915ee040465983451d2a05f491a81d4820345dc0b083410c2103960ce80bda05e1a1c6f840a5800a00640048f470942130c00080a5089a0d2c19140a5847203040528001248e0d2c05e40a58002029205ec571197d029605380ad127d01e66ba912724ce382a00cc00500322efc08080790c86029405e8c050e264c2c1e78922817b190c05285cb0366067409f85b3017a2184072894d2372317a05ec23901d6029c66f8cab017a468a052c64309420674383855f085a029460289230cd2176455386870e02129462a8bf8814b1c1c32180a502ca25342d68c210ebe1bdc9a688f882cb157c216823902ca05a4631844518be156c2a183c682d30674066827f0cda1a246f841658e0e08e40b280c10ab60a6a0b2c55f0a820f3c69985a10b8902963838f47129101e60808643135a04044ee85ad00f203940d940798e0e0f3c46140198032300c4d68ab700022fa491482fb179e190c13c4019800a2efc00c810100f206cc052864301ca313417d87411865039693b9322814b04fc4e182290c86277203cc019020201e432180a515ce0bec13c8c32814b08e432187070932029456888e70b5a3cb4053854104fa1ec43b0812d0d66))) (q (q (ReplayFast.packedGroup 6 0x26420f7c2a5050a3a4c3918edf092a07bc024800116de0a9e86b8b7e854b3a5402481ef050a00045b78289a35e2e32142c001132e07be024830300923a546c286a3018e07bc1428e930e3e014c5c891af16e507be6c280c70d46268c0dcc99b086a014c93241419d261c8c76f849521ae46bc6d48c108093012415e81ef028206e408586c9054a04cc1538288854b0aac1a781ad0c0e480c84382a4854f3a4c3918edf20ad0a2615e8141009206e40d68607240607bc1a7810b0d9242bc1558029000221741448133054b12cc544862d0bbe15a47694289826e0a22024c02900920c12037c74500dd04ee04f8f191c310126014831d03de0d440be85e11f420af4300863b03420a9c0a08029096a06e4749810b0e4249f43448de3027604cc024813708be0ddc0ea8e510c4a115c2a782a50a92427428380e300aa0f02152c001110e3cfc3c8413b857a05041a885e102fa3e842fe813a809306e474987211bc61a2415e81ef02160d440be85e11f42180431d81a1054e050409981371b1e117c04f837706b601242a48fc703a101261a8817d0bc23e84288850f0f820bd416382a5114a01a4024841b06a90d6e1ba879a867b02e41df41ef80521aba0a0c141057a00a430381ad03de1aba144c00120c22c420dcc029001105060a0802906090506014828900120af40008b49096a3a4c39187251dbe1cec32587050ac246cc0dc8b1d15be05041b6893483733a4c390868903422fec0c481bb0372170c04f812d224e381423642bd80524de215bc8fd0553126c38141b5a02e01a491d8517036a086a14cc2bd0e4106d60da901683a70f2c4db402983a600a41bc863f21c21c8c76f829915be2bea14cc63f1341074e014838f088212f439186f70e423a146f18689009e3d2409983ed23222b842d08ecf15e5013e141919080530de41c7802903a63a4c3918edf069218fc15b833d05324a7c67380ff045a08ac154835b2376415c32d8e650f0204cc09685a1061e013c24d8f151ac50d6e74987230dee1c846f188ed0f1224c48d8906124823d242e8812d0b4204cc24d804f1d7640341ad433d867a241a15bc379071e00a40e9863f05ee0adc8dd88e8856f125449890c10f5e04cc403892883a73a4c3918edf069218fc14382f722ce074c1e691bb20ae196c7328133025a168415b87ef0fe20fa21e6ce9306920a1c17b81d322ce1c846f1863f079a3d2409982b707de2c3a15bd29f19ce03fc19787951df645ac776822b058e008c6f5848100ba40342638ac124ae1b0413741d386923a4c3918edf0c7e074c1e691bb20ae196c73287ff10020ada1e6ce930e461bdc31f8b190d4a21a443590612482322415bd195025a1684027813283a73a4c3908e850d1243042fc8eb30266187468b85a103a6160c2bc80d91a621b1c69a4299879a2492014c38f1d261c8c76f86f70e423a1438f83790c7e0a6417b82b711da23dc574877d0efe399484c85a90b4600a215bd1bb12090a66749872106f20d2431f82f705320adc1f78ae9164a2c3c3b48bd702ce175c0999065163d0fbe74987230dee41848dd9241025a04dc42b88590b4204cc1f4c04f23290ade1bc8349053210048b382f706160adc2cd83e79f6a111a018c03123290f964d791bb12fd0a663ca829919cd0f8e58790570cb631745904379896a0de207dc45901f5091e22c89d682ef091c0bb43cf800230f21b7c351079d0afe2df836e820b06cc15f4079820a01e2025c04b0cb50f76438886e87af220c6a843cf82fa1e7a1e6d1bb11dd0f2e8dd8982878f2ba48dd8988877f152c13743798c8a0de41c7413b854e04ea1d8d057026e418458d43a7982646ec593439986d234721bcce930e463b7c1cc8379122a2b7c57e437985ee3a4c3918edf06f20e9632d9057025a3d9c0d9439985ee412c749871f06f248348248365065e45ac063805326a22bd21c7c2f700e90e0e141897886f34d445764373a3c6081c0bd8f4486df0e2c236436b86d60fa21b6c435087630dc77b8c3486cf27cc09b897486c74aac2758a5e86c32b5c00089f085df3d544f941df8d462882038c6cf092a0bbc0d0835f0c6a0c4409781df00e10d7e7e084ba86bb1474876435b83ca43246f340ad8a8202b421d854486ab3944012418996c606221a5c6770d710cee97084ba85df0dbc1774323a17e3aca0e9c1d303aa120451640298bee00a216ec49309761c7c12bcdfd064501b68628f02806316842d580310365013e24d82dc805346ec91d90170cb6095c28c8029009e1c5403643339de606ca198d1511e050c8e8338b88861f126c1c1430da1c21c843448e8514cd0c062eb903285e7131c89242ef8bf2068437742ed8b5616cc51c42e18ba6442a166c00114350afe56a800113dd0af674290cc85370cdc80e42999bfe45aa14bd08f1fa90a461bb86f31d0a424213fc5ad26c109ee0008a1e84f30bbc1764275800227da128c43b127d093e0b18495201d0936007803d0579029617880a4827309343eb40fb87ca10c409c895481ef4acc2ab40f181ee03ec078424d80022232123c37306ea280a07bc0f7193903c666580f11b01090e29682430e2d03de65a80f7197503ee07d80ef1999090e3038230848301640c882fb032e4c3a093c12701fb355c64782211b0503d607e8c8f01ea36020d2c1a51a2d016e48480011191) (ReplayFast.packedGroup 6 0x1e744a0802501b637420c5c44104a1051e004804300023ef40a6814705f205c4024802301023a9425192e90283208c0a0417f80861aba0a1c65704dd05060128e2f0835012606c8fc480870504021863f00920024914818b02fe06540d981430f16215c43e84412395050e0b885c91e1a18fc90f849d069207540d581a92452071c012879700c212242e885df0286065c84083eb230d065e21683c4832b04fc180873f088224920bfc14100120124914817f178646ec580418b828200240b880430692075431f922901b2008c0c585d705fa065418081b30c6e21f4439843521010656914884102e2075406c802324520bf431b8bdb17aa06cc21a84d11c85062e004817100860d240ea80d900460504024922910ae302c17e8637086a2f0c0d9813f0e7d0506004817100860d240ea82fd0f86172425781a900920ac40cb8195001205c4021834903aa0bf43e180c70b9206a4258863f009248a4249818b0366487c786814121c2110489d871f10d21a9437f81c7230e1eac6134141828224c40e1c51d0b5a444a0cdc6370365065600480430b9201240b8834903aa0bf43e184af03520ac40ca8197852a34920cac00902e2010c1a481d501b2008c17e87c3009218fc249818b0366205431b418b8b6a062a021c36506d200240cb82fd0086459c0b88e5103aa01540ca8193009248a434a82d319b233e415d8aea832f002417e804322ce05c472881d500aa0654120853080870d941b48009009248a4021813b8d2a0b12021c13b0012012407582fd0085065601c838682770024914804902fe062409d8171032a066c0cb930d06ca05c48b381d51ca20154012824100720da4298419b86d20d94004804902fe06249148195008705c425180430331065647588ef11da3ebc47c4189831203a40044189801202041b4800902fe197c024819506ca40148b381e30312066c3738afc833705c47de84a3038506561b28009245205c4428817f0cbe0124802916703aa078c06c85710312066c0ca81c30dce1a5457491db1b1635e411d8d6483870f0c88b81430bca468c88c811c83373ef40044189896246f48d2862482ff0bf40044043a2ce010c0ea81e30dce0f0c88b81430bca3fb4413404385aa383402191a8828323ac47788ed14fa23da09dc7850f321e2c7d7878680930bec004c001009204ec0048e9302821254153414180923a5409d800900020a22004c049001104ee15580498372091c0bf863f092a3a4c3918edf21ae01245c482471b5206e2024ce95009205fc31f81b903123a4c3908689027604d40a091af038607346d48c411e7e066c75641cda6e606cc74987231dbe04d437b860b0909070e6d481cc82770124181817f00920d4c0dc863f03120aa482381d1055e0da415e813b1d5a070c0d593891c7a3fac2b98e3b04c9070e75681a91c0e386209dc049031206e40bf863f05523a4c3918edf092a04ec096835f063904ee0248189037205fc31f82a908820744157804902fe0d4c82382bd02520da41a481b90312070c2b78f3d033606a40d58e070ae604ea0e1c4d30ad2070c15a42bd8bc205f41a4836f05e904ee2368389092a04ec99f42af9d261c847428689055e2d4c5ab8eb3228616847678b58855f0c345e28bda85530af449041d18366431c5bc417f837205fc1b68341035a02840af81d082ff06e474987231dbe05fc82b82a9036505fe0bf804916d505fe1b68345035a197c3038321048e06e40bf822d063e0abc74f929f02fa06249b981b3069e0c542f18e2682ff0d140d686070642181c0bf436d831206e412391af06da3a4c3918edf026a057437b8721235e12d4593844107b2121487e81b3114a168428b80691d9e126c8318d95163d0db649e85d3236223ba1a7d0870a922a7c2714247848e06e40248e930e463b7c56f8aea863b2b7c58042bd9d261c8474289172286430448d880703650a1611586d4848f06240248902839b24ec8d789208373091c0d681cd009206e41a983410c7e062415e90e10e423a1414280ff063a3cf44d0926b0f4226ca18ec1c31fc10af60e68049037218fc0c488c1116e1e8445c41cd9d2a091a0dcc31d0372091c1a082bd035a181c18f804921c21c843918de30dee26447b681b30926264c7e985a1039906e64d1831d057a091c0d68e9f018e181c0dc8f3d13320e0c2b242bd850a062415e88c313ba159c7818f430b5a06cc39084a91f3e22f4096917113a10af64d08f4b0509091e0c48285057a18fc123834f117627048cd843d1e0626f41aac721232e3e7a1a7c2bd0c7e0d3a123c1b3027e091c73d42bd932a0af40d0831d117a0d544e88f0306b71c8434491971d850d5618e82bd0936438439087230d121bdc761812d08d2168424990a8869f0a1489d89a0863b062445a42bd850a0a960c281b283df04fc408418983120124183418980920c0c02481ef054a0d2431f817d0bc241547088e951b0a1a8c7d0819b0ac20af406380231d26271c39086891de23a4c3908689092a0c742178bd30312366c761431d97ee2f543d78bea854b0a940248302854b0a1402481ef069218fc0be85e120aa384435182bd063a0a9424d84e71ffe3d5a152c1b3054a37948e3431d887610d44e542bd8d46008c0be8fa11ab6271a153c7231dbe0a9a155c04903790a9625a81b313aa091c23042858092)) (q (ReplayFast.packedGroup 6 0x1c7c05780cb235e095c17b8b7881972684057c0c9092612ec38f8dfd20ce1c8474286890d9e06841ef802708b217e4871913b1cda0d7c198802d0b46032c808812f015e0c4414f86bd0cd60cec9c940cb805a17e43908e850d121c7c36781a1015e047c18840c9801202a44ba8009004e45c40969061150502a64038026814f4d5c480835e80df176c7494027810a18fc01381b3091a12ec390806f014e378c7b6819702d60bec4c840a7891a12ec3908de31eda062a037c1b3091a12ec09080850c7e0bdc39186f700de029c85d9018814f009c0ce88bd170101be0d9848d004e021431f84bb02421c7c0ce8dfd00de42ec0b6900f213e031c6e88bb480df02140d9848d004e02a425d87211bc60bdc090871f00de11040ce8689168a1b242a985a1249a0ddc21c809f080e101422183c918aa2e0a037c0270366048405480850c7e0bdc24680a713fe04c40a080c90196033406384bb0e5619c4220827d020606743908689027a05ac392873b0e46042c03790bb02da175c41b883b175e11ec32881ab07e101be5c0881710262cb4037410b888212ec392873b0e461bdc3038147217605b42eb8837107611ec08586510355051e6e88b828217179c944859081530bf401380850366123425d87210e461a246f18edf015204dc085816b08be0ddc0a38009030e06840db90d3013e355456f8a7a828f06cc2468027097602a40b58146830f2b7c53b41478366123401384bb0e421a240048a87178a2a5a054c0850c7e02a206dc98b131d02a6004819512d102160d980851cd606cc0428567028d02160428b79038e036c0e681b3004e06740548441010a061c24684bb0e4a1cec5b881d116d605b482d900e83a34d8c2b08bc915d507360d9848d010a12ec39087230dee3a1438f8e9b0b563c8c5bd40db8366123401380850976071c38f8b7320da036a0e3c085031506ae28c865c8153110424684bb0e421bcc054853f20fa123425d87211d0a02a429f92110c32434a0c3c08516f20ccc5b6808585fa06cc2468027010a36cc0b58991036636cc246802702d626840d9848d004e36cc17b87231dbe1bdc0b581ab0c4e061c0d941aba20239c20cac9a31d5626520b5c7231dbe1c84344871f1bfa067409b816320222f1c6c7408580122a4c0d982f7010a06cc246800909761c846f18f4912d1009e0ca81b31cd6009c0b581b31b661c8c37b848d16d63f54575416b85f606cc0ca8e6b036606546d987211e52009c0b581b2835302d4058861b24ad065e5bd90bb16d5065601382a50315009e17e8026830f061c2eb91bb1ce2261431f81d2830f061c31f897d136e1474309402f84ee4642013c027036636cc3918edf005e46ec82b8978805f0bdc01781b31cd2264a0c3c3b1137100be17e82f7036600240178187010a18fc8dd8a84830f00242d586d7030d00be004896d14ea04dc8304027804e048417e82f703660ae4184848d2176204c40b802f1325048617e8120830f46ec4b241218366123417b84bb0e463b7c004896920ae0482042c009010905fe25a91d08243002454a4027804e18fc0d9812102fe009c0c38195033a065c3198b6c832b0024554830105f62ae20c3c63f030e06740ca8197830a2f6a0cac633218e26920c3c0091552159c567417f85fa009c31f817f024206cc15c818710f621fc01789c0830f06cc6d987211bc63d244ca417f83660484004802712de04dc6ed863f159d0486013863f036605fc090818705f636cc38f8dfd20ce07bc875929b1799061e090817f004e18fc0c3418b80122a4a0c3c1b3001229a40c38ab5027e44545414187891a00242da8eb311b61d8c764870d09724934216843506ee0e4c557417f85fa04820a3c00915450486013863f036643040d98ef3134102161b3897510062b12013c1b302fe009c0c28b6c804f05fc0138b98805f36cc3918edf0e42378c344871f1bfa067424681370dae058c8088d8f08be196c830802e804f0bf40d9817f028e0ae4013402f8b4a061c6f08085005e4e8a013cdb30e3e123485d87231dbe1c846f186891bfa06744ca881b103e04dc36b816320224d446c7845f0b4a061c6f08085004e00be01786650d6a193c14e8120828f051c0bfc1b3031605fc75581ef16f505fe0bf8009032a2adc18082fb158d06560bf800905f6447c80f876b1bc63db4549417f82fe36cc75587210aa23ca20c5c2fd031606cc7348eab1345062e0d98db30e421a240048b6312d105fe00481ef1525051e0048a96828311043ab4009801205fc7eb804881bb135426d856d111d036e14c84ba809300040218049171901ee728909503a9012624980010012010c024807b0266036c25c87230dee1c8434481a101ba3df402180090002051c45e81411651051e47881419f1e4d3206ec49300020024021804900f604cc06d835b0971036e220818b22e2114c0a480da80f7051c021800103de2dba024c147001205c4024802301023ef475284a30926010c000819509721c846f180dd026601ec0a486cd0281037600080dc832b00247de812d02e201240218001087610d45f08889189e2cac1c69115026503767b68b6e81b71e3c21a818b01b6250406e8dd0828f051c0218001032a06a40cb90e10e461bdc24980430002424a0d4c8f12376249a0cbc51d15e1065617c800881b710b422084350316) (ReplayFast.packedGroup 6 0x4652097c075035a3bac3ca860d068645ac20f817b19ce3cf43a7412599f603f609280fc81831474905407580ea04bc06082fd05ee071c1a1860d17ea06cc0d08517028206d40a88c2f1c8a26d20a8c48f0bae3e2c3a8868320ae05440d541b5948a257c96b88d2828306cc24780271b661c8c37b8f8b0bd216ac52340ff9cce285a060c0750366050417d80ff036a009c06089fa836b2c2458b8301140d03fe1a1860d00ea050417d8bf506d2172c07f8517105e13cc0da912d1a4634041088d0c828306cc0a085cb01fe145c0ac81b3036a44b407d8cde836b06cc0138db30e461bdc17685e8825f01d409782fd05ee071c0db81b4838f06cc57c802712a227ec3b48a08836f0d0c306888b050e4a7c7f883c3245620bc27984c709da0cf4133826f24aa495c16b8793062e4d6a0dac3430c1a0bdc5fa81b3034320ac17b851d0732342c1088cff05a20b1c6a38d290b560b6c5c4412f825e05ae0748302825f01d40d982fb02b204bc07f81418282009c4a8937313f104be9b1828706864a7c915882f09e61b1c91c879302d503fe28e85cb14ba351a03ac075245203fc74a830305960b24775848108d101d603a82f705f604bc0d089df150629cc4b28da9150106864b48aa11526278c0cbc13520c104c60358120825f01d417b82fb26c60da40978fcd026104be3068343025e20bc279923921ea0392098c2fb05ee050409889f682832c244c08a07033e2cfa098caeb092612ec39186f70e423a148af89830b5a2b848c8407580ea127409e81310282065c576414181d201d2098c07505fa03a406091bb0193013c48840c195d62be43d08afa80eb04c40a080750182237453a82830a3a0e62060c5d70356032454092d711c501d618180750182065e28e839902c30a0c48240758606175c03a816115f228fc48841618bae06844fb8a3f1191030658b89fb01822c620a8c197133e05448dd895082630c0c1a1860d17ea04c454a85d703560584064c8031cca3c0c8dd85a10e422a0c767849b1e1229ec21d80c8835725cc8d88964826306ac5c38a19060606d40b1834301823b8c6fb8121163204b40638069025e04c20dac9b512b203044db41ab86060d0c3068bf500ea175c0b081a1236227da0b0c28706862be428e902502c2050410d82171a15068606091b115f501d603a899e832f0f2c4ec4195a1fe4afa0c5d1751c3a45ca085c735140902fe70682d508cd0236046838b0082042a046c0bf028613dc0854045893a05142348e0d008a413c132808d04cd006e00d8774830f470c8ea416b835209ba0a8c2fd018104be41784c7025d040e8dd8b8a81830bdc08180751d26093c09081510e46031c03480c082a304840348495096a040c17b819d0152009c7738e93049e04841938723018e1bdc76f81510c1a222c0b583690936493c0a0906306e20e14003837b153a23a20b5c06b06d218345fa81b51209054609080090cb201ac08fd1112361030625a80a9004e126c92780c10ab60da43228a9d0282418c7028d75056d02361fe808c82070bdc0ce80a902060bdc054802702a201a4090816b078e493c08f416b80d20484057802702c31834445849b00ee01f40a0800706ea008c1de9248800f4a7c003415181520bdc0a880af0c1a2fd48c88d0518fa085c4bc41519d26093c39080c70d12051e0ce81bb06d23b2a0a0c49b027b13c44174131850e191408a860d17ea02e437382c71a9e0c6a097c82f1c420c3a090c49502c61a14749411f8ab605846994103864e0d0c081410b84ca09bc116855482073b9c057c945134502a603880a90012040c0578add0926464c39186f7081102be08180af00e20b72081c00900e22a8c17d82f700e226840b180a116f102be5cb8071820602bc038800922762a4a081c0af00e202a417b82df00123c0c39186f709262af47ea8a7a815f002454b8071815e01c4054913b16e20b7c057c071015202bc78187230dee040c0858f031d821c82085c49317863f54580410397a61e8460440af85f602a4038819d015e3c0c410872080e30bf4054810305ee01c416f8eaf136501c625a85f90572002424a81630b7a3a4c9ab871f0e421c8c3448e851dbe18742d485a303b214f492191b10baa01c2081c9951e0602a417b8b8f0e42002439186f7096a076429f843b004e490483085a109360322076c43b0b12321425e40cd8c3e1684064c12d052211aa057cbd300de26f2054c0af172e02bc054802716da3c0c2d68354815f009c0579171025a3b0c344872121c102a6013810b015202bc01380c922e204b417b867b1bee124c78180c7019a27fc3918dd101da3b7c613901713a50326004802712ea393c17b8ac4815302a40858026815302bc00484b50152032417b83e51d26058c3918edf24860762064c009015e25bc74987231dbe061a057c103172e124c25d87230dee040c05780270192042c48b90cf05f62492085c15122e1040e01380af093a124c08184bb014e1c7c6fe906701920bec49840c9804e0bf4064410380122a8c01380af093a032e24980a681933b3c98d838c815f02bc5cb80c90cbe009c065810b02060d4c781871f1bfa40440638f8d064e40c47678dd12089042e06582f70207009c00484b522e204b483081d8819702bc4ca40c9801202bc4b78009004e45c4096906114ed02be24980c90976)))) (q (q (q (ReplayFast.packedGroup 6 0x9c05f80e790ea2aca060c1591d2a168406080bf817e037e25690f11c1a4c4c20240c193ca232c8508956817f16642e6841d09de103a057ca0b13f20f64503408b85062322033c041004a190c303833f05f6019c4fb807500ff009c57c4067804a190c02082fb1d2a0cfc303863f00ce01d624d818a80cf06cc02e802716ee2efc170899e80c3096c298405d836601744af8fa3146d01768d885d3026227d2020c369008101169ca814280830104012863f060648a432191d88083010491483028083011404591e3004a06fc983806100ba18fc32183030082127405f8489009b039c373404586ca0094303863f0606190c026831b145616640228040809b00943038075063e0c0c026849d25d206bc116863f0eea019c30386231e22063c0c9814f24a6001a033c0250c7e0c0c3218607063e1274974807f017e06bc94f87751f8e09bc2d085bf0b72430c271800702de0e740338193010e43c45bb408789263da4854407f82062efa03ac01706060094303801f009a02fc03a86231e224b440c983c30dcd01d624e826f0c4a1cd40e59170809b0094321863f008306cc0208a4901fe2892020c02721fe076a012c02500ea3bac0bd916306824a7c32092291d2a01341b4830300821c1c04392571fb206cc0fa89f704de14ec03f8afb25723d4a03fc983039a2612020c025009a48a44bc89f715f60da402081b31dd6057c7854041a45201d474a83031dd612040d6855f0c060544020807e809b0da4012807506824a7c74a83730c8248a418180af009a009491480751d2a0c0c775815f090219040d68f4700fe06cc06089a10ba63ee451340c194de27748988fb8809b009491480751d2a0d04181929f06e6190402680af810e07ba026c04d004a48a403a8e9506063bac24081ad1e8e02bc03f81b3228240540e640af809a01d401292291d2a3bac24083031e8e057c32081ad00fe385c0d9404d804a48a403a8e9506820c0c775817b22c64a7c320804d015e1c1c04392571fb206cc0fa826f0a760732057c075004a48a474a8eeb09020c0c7a3804d035a01fc0d981cd0a7e266203fc1510a562d32026c075004a190491489a2804b013403a80250c821c1c0d9807f05ee02bc1ac80c1026e174c52e8f4e8183301460d8ae6815f28a42e9910b142d01fe03a80250e0e06cc026864100fe02bc5e08aa323ca4dea057d141015e439c56340af82c63c2a03fca271452278c38381b30bea16ac8138a18809b01d4012864100fe12d405782f7009902be01280af01d225a2057c075004a190403f8707036602bc06082fd13410306898903316f102be03a80250c8201fc0b582fd015d01fe0748954804b01d401282f705f6190403f897913ee03045398a851f0e2a0a060cd4115d501fe012807f00ea190404fc2f7011b12d4002407f80fe009403a864105ee23244f18a2702c628a41088a1680ff01d401282f705f619044aa8073896a0132020c3f707f100961b280248077037c6d38a9c805729c49bd8978804b0da401282fd057201d411c864100760b24167831b045601cc03f808d0dce196463f8d1919f2341c01581ed0d3e383c020408d8412081c10685132382018c6f6407f9e8e369c2414073859e0bf403a80371e8e127c041810b238100ee03a86410076283a020cc7f266634e420e85710e663a1a01dc03b00ea009417e80410412479c8fd8207041a144c0318ded036601cc163831b04b6103a039c209040e018c10685131bda20d48f191fb05ae0a4c039807f116a04dc07e8cd080e7478c103820100e601fe54e8f4706f501ce45780c11199010603a80251e8e010424c933724320544165808d04560c6a020c075004a00ec7a3864105fa06cc02082d109fe1d2a020cc830dce4b2c0a1826f0082027c99a807300fe05cc0d285d3091e17bc3a8868312d204dc0ae41a592ee2b9c7ee8ac682e71bb405789a080ff22d409b86ed11ce1c244724073990628a4464848f050601cc510403b804a0bf403a8641141e104c24f930700760b1c256831b1b9e130c12d83b912d500ee8ee8530804b0da403f80750606190425a823b036200ec012885f037e369c54e804d1191009601d80750606190425084b5004a06641238173037e069201dc075060608ec0d886410326009401d41b180fe128405f810a8077196403f91570366172c01d8e0d19d100ee2e5865904de00ec674407f8362093a012c0750606128401292e900fe02fc2af9219075a1b9a03fc30300ea1284012819902e606fc11d864100fe2a7412041bf8116037a03fc30309424ba4362807f007e06fa03fc5cb0dce4b2c1e18143049a285c5bd8a9316d63f945bc402580ea00942af83af243100961818191047601d4320801b253e09a403f8e1f049e455c012933f1b2e0c6412842418b960902128d24711e5093e00e8284848f01344624241882a34da11dcf4700e908469218e4703a1005e104820709a6005c15941ef9fb2074e0fa853083a3174c39841cd8ba617d42d5925f1ce101d603a8644838f282c4a889df25e627ea0dbc977158e3fe4473415b8cb2056a0d0cf4b152504c64b1813111a9054616782d108d1050601b80e4825f01f403b872f004a0ab417a401f803e04ba05fc49d017e1eb2097c015001a0074003407580ea1e540d6860d068645ac20f8369253e04bc197802309d6) (ReplayFast.packedGroup 6 0xa6a04dca6d11aa022e524804c810f0d74466407f800e2e5202eca51119e256c7fc8a3c803f0da400f404fa6a201fa014c5d30099007e00d86430052007c02e804f0052007c003808701164d44002408b800a022c1418d168117248c8d788c2810f01fc2e99351137e2b3451f893880ff2f7462581971385013e014801f0036001c32182fb009e01760048004809f017402785d300fe0134002407f8bfe147400284931d56151c19b88dc809f013c033407b8bae0132033c11f12950176020805d0ba6019c0268acc80cf147403385d30bde124c00240678e8e1d448178ec9109501761d38c4a808324e449e892522fa237a014c01b0c86010400f8a250052174c464804d892614747d992b0805323544b1805d0051010600f800705f60d940458040803f18fc00dc369003e006c03d809f000e01ec026807f05fa021c5cb83650136019c24b8b89006f00dc7d8406780ce26da04dcc3325ae2772043c94d126223041ae893a80ff006c00f807b00e5018e19b8fb102ce43b40318d7c80f323741ae88b0809b007c03d801b009a0bdc039404d80f6007c00d800700e60bf41b2804d009e0bf445a807900fe241203ccd7d00f206cc8a0891480ff0cdc48a404d920e01344d78c1302c2450428e806b073231ec0d983b90abd0136026890680f7190400d40798932157c30192e91ada085c1d78c92809b4b5c4ca401f86d2013400d8007003d019e19b82831a31018e3b682191fc5007e320836505ee022c514801f144e39dc28e81b31b12157c1d68602809b006c003804c80c3174c51f405d85062352026c08b009a0bec1b28641144e022c50d8d7d1192017419c895513c601ac0be8c8f248e01ea02eca3b0b5a14746c392c51b0501361b28641008335f400fc01f143100de2c9876c80574bec4df40298a3a110403583991a360ee463d40258b7a278a00fca1b066e28a200dc0c9000e02a40459190800f00ac17b80250c86006c014863f000e1684575801f15f2124c78187230dee42a413080a0803f281c0438a0a8037001c012863f00361684014802b1d2a0bdc02085bf067e0a1c3038623003e4c4c02e9394803f1a64116929f04de02d4072801f024e043c06e8036803f007c94f922b1c42142c243872f1c4d01060d98041144a03ec73d4041804e0184026402b808200a400380250c0e18fc18185c3059606cc8b68659005627da030cf2f154101060148303000e0b4400d82870a6247748fd8126805303a400d400786ca0094303863f0c8600a474a82f705f6001c03a8044800f00a42e3801b1d2a0094143860700820b9418d831f1b9a08b412e81af0a9e475c26a8205000e017603e8115023a112c904404180520bec17b80250c0e01d401482fb05ee006c01282870c8618fc0d981590082009c026813719a6335410c8a5716ed013611e89a880830564303927d144a0134020805d023a10b48e387211bc6146c50b405d80ba008c22580dc80bb01dc03e801f253e1cbc09780071c3e0ba409540418c0e28944ea8159003e4a7c020805d0c0e49f4026929f018e041c06e81a901ae181c0318fc706420964030406384c6018664180610ba628a2030c5ef22161d1c51d80531465017605a877503521cbc929404d92ae258c4ae85b30d1901060ac80790eea00de03b81a88053006c012860724fa00a40d6832f013500a6012860700520bf400d82870c8618fc01b928d009a2264020815a809b386412e82c90635010601280290c0e00dc946801b050e02bc030831a806f0094303802911160bf400d82870c8649f431f8041009a0c6c6e6825d04b6226416b8157238200dc0c0811d0dce0f0c973404d85fa01040d982c7059214c410491dd23f6081c263806680832be403f81c6805305ac00dc369004a190c1b280250036010417e863f009a27dc0148af8809b0bdc507403b859e386200dc3650082006c16580250b86168417b82fd0c0e18fc18f81ad03660174013899f026e0654550401b86ca01040128607003606b418f82c705ee0dcc298401b804a181c00f929f24fa010417b863f00764a3400d80af095a0c6c12d825d05ae052c026820900c6144c96f404d89360e5c23280bf260e013475c40bf817e2a741d783b319fa109421f81e8817f2414488891522fa2362057c2c91ecd00ee0128dcd004a0104303801f24fa0bdc2a7803b06363fcc16380ae807700942a7804105fa181c445801f24fa0bdc12d80af02ae470401b803b1192009c48840af836614c48ee91fb040e019e387812480bb23244aa81b522923fda020c369008101160d980af004e2a045848c1b1301010603385a100820bec19f80250c0e18fc32186230d320114575805d13ee2be434e866108f2174c050c0a11309017674a8aeb05b2030418f83091c7e25e457c8a7122be27da022c067004a188c31f80411d2a190c17d85a10c0e0cfc00f80bf008a037c02e40e78afa346a06fc0fd04de126c39a405d8366017401380e71f46267a05fc067004a188c34c822d0c7e010474a801b0c860cfc94f82fb0c0e02fc2df85b909c6037c1728205095a0c7c70f80bb0701037e2dc8699045a4a7c2df84e30bc6181c00f80ff063e0bd40d784810e5e462c06f40ff855a037c9ca80fd85aa0f8206fc26f017605548b840c1862e037c072803d0d5502fe17d8e950b420cfc0d981590182)) (q (ReplayFast.packedGroup 6 0x124033807905ee01345428fb114e9013639492e480933c0c3918edf12fe01ac17b83e280830bec17e8183092601040248a73150a3ebc53a40498e52017489e8b0c8083013459390bb14ed00de00d80230062009407480270312001c01b82f7009e124c25d87230dee4d342d0906b025a386201bc303006e46ec0209351158d010675589b918ba418201bd351074d00c64fb8a250036009401880371452361406384930ba614742f7874700a6077a01bc023004a00c417d82f70082001c00d80370092125c2e9851d0bde4bf43a387511d363b24345919313da01444f54049929e124c9814041947627d44b193730366126c0208751269a16848ba934908c901062498ec90d06464c2e0919714bd00de52a895b092e174c28e85ef0ea23b248c98a4b00a23f6c5264031804a001c01882fd006e281c5288a4514da0d744af40379432006c011802500620bf4003803713fa282c4a88fb1092e43bc3b885a11d92464c5008553017211443a1927c806f008c012803105fa001c0208a1b006e125c1ae801b050e1f743ef8fd50ea23b248c98a5f0aa62c0c1b28fd88083010401b849706ba27d40d38335052e2d9a020c01b000e27a452a92f301d2256a018c16b0035009631f8023800e00940548af90046001c01280a900360a1c01882fd05ee2e544cf8bbf170e12fc0314031800e009401180a90009008e00380250152006c14380230ff22cfc3fe8031232a003405a804103ea01a2020c34922ce2c8c1a980411b0a1a8c0be82a080832c243fe87f9162e0c0c3a0819a8063076416c82f700e2067c5844023800e00940548bbd0092006c143802300820d2417b82fd000e009405481e30062218c43281d3232900c64cf849706463f543a48e852286004c41680311755012600d802300820bdc003802501520a1c43b8879232a07d405a82650e3214c2020c007004a02a401182f7172a0b140248b868047001c01280a900360d4c0208c0100460bec1a389d9026a125c30b807b15c5008e00380250152010400d8c2f010e2b8c0118302810f001c0548c49180230bc13980e913b101ee6c286a302fa459c15040238036001c1a4817103aa0364011807b0f860a5441682c3033501ee0b881d501b2008c43b8bd90c6e0cb2020c007004a02a40208b9480930cd4550404183862dda012c0250c8900de0508962804b0094024801b000e00dc14387d90fae010201bc01b050e01240128007006e1ef43dd9195001a07d405a80698a0222b201bc01b050e012401282f7000e00dc3e387c5008100de00d85d707ce3f6c5104025809200dc51282f705fa25540128a18809300dc00d8287000e012418180691b0a0d14351817d1d5a459c25882a1144a289c50b8493004605f47968fcb0ec617442e98ec91f42298c1b18fd880d3012401b806900f629ac51b8a6d12be27c40e88dd30e8d01ee03d896105de29ba03dd13b14761ca44f2406980360a1c0348a0714d628dc2d69279269a296c3a480b91d0a187c29d826f1c1a1144203406980920c0c1a3835320621584034804914120c0c1a383532062006c14380071f9a141c71280d30d3501a601b801b050e01a489d89f880d344ec4ab89e50a3a04840768069114228c2024c0e9003501061a48fd9001a07d405a85ec806f001c50d402b9ed24d3200dc01b000e010401582f7027500ae0158037011a0106320802a806f006c4fb401f803e27ea014c0a900520bf44a8402b806e00ac00d8007008227dc03c82f7162e125c7818049004e1c8c53a8edf18ba3e0203cc0070c7e0014024806b235e2112035cb0122be29da020c037030600ac00d800705b20104181806b164618fc5a08fb10eda3b7c1d2406b804e31744014041806e00ac00d8007118a27f45038dad0e3e3a6c31f8fb1141500de015801b000e00dc02082fd05ee22cc4c0897f12fa06e4249822712c90106003801b005600dc020806b00e3260417d8b1680d70134024805d0c7e0bec033c9851d56259202eca751d5618fc58d404d961e0bec4bf4041800e006c01580370056006c0038041009a18fc002404d95de0124249804d044e29ca026c71d227a18fc542404191de23d44758049227a235a01bc8c5003e27f450389fb0882124c2eb863f14160cdc2ff90d48057006c003802b006e02a402088f516462cfc87485b70366493c5984041805602a45848b230c122cfa01bc007003600ac01b82f7118a1ee45048a0713f6125c781844102ce175c3b4871f0e4219848c38ee103661bcc2d485a30a2e1464034924f0936418c50083770a7e0daa01bc007003627e44fe8a092276281a015c02b05fa260c4a88071130100ae01480a915f100a600f89fd141227e45038a7d13f5007e17d89508037006c321805d003e0bdc17e801b000e18fc033806b005601040148497006e2e1a020c04106ba24ba020c0491d5601e2015c5d300820134015404180820de449c406b85ee0bf48ce806b00f617fc04389b5066e3ec428e85470ed6122c4ea85c308ca11a49278377025a11fc82c89cc810f012475581aa80f70f944df406b917622e445f85ff013d019e003801b003e017431f82f705fa01ec033806b010e012409081b6810f4b54618407b93b6230c03d89b880bb007c00d800705ee0bf431f805d013602840438497006e022c52240a18bfe257c4ac809f8926) (ReplayFast.packedGroup 6 0xaa046c23903f5022e11c81f6810f08e411740858472030a03fc26f005501ee132802a80f302c40154075816a00aa039c553005501c605c802a80df07cc414406b8c0e001490240699a6633dc1248d1680cb14cc013401380264032031c0130e5d01160098e1e8087004c84e402980263c52013c01309c5007e02189f70086007c02280270c7e0bec95c849300123c0c8c8871f0e421c8c74d86890dee17ac2f785a10afa3c44096907b1ee640a4542401f808a124c0c1804305fa007c25a802924520bec0318b19150605b46fb84bb018e1c843448081028d018e022818300860bf400f8027096a00a49148011000a00ac0318a73033a02b452040638b5a30847a68762803f00140158a09003e27e42a08062808b1c4c0224063892609fa022caf900870da400280450102010c03291ef08a20472021c00500860bf40228681005635d404792f90465011602182fd000a0894040812680870014015804505f6010a022c00500560bf4022912700ba018c032ce2523de0e541fe83fb1ab1018e17e8005008a00ac1eb8a111ae5010e8ee804280c32b4c00089ea8023004400087be80230044411405f80021f1202ec2670d7200aa008c36903ca0784002802b224e1ae426784dd00ba15741fe880d09c245ec008405d86d2001401581e503c21ae42ac81e5000a00ac0f091270d720ff440686230023229c8818145002101462639182809f004c0f290c8809b06f450b4045a34a07dc01f80408087081c44c81f100be225c35c83fb023501063fa826b005500ce0198d331a22080c68b403184da32cc015ca0d00562834018893700022d3c5a44031941a00045a48019149d00ae0048a4e803717840ba863f00363e841a68351005600c43e687c9265e1ed2018c0011045006e24e920f0bc205d4020834d06a218e400d803102463c44233862307420e7c2bd40318036010431c85e102ea4a7487980250c7a18fc92c8093013200c47678045093a483c8798025003602640208639012649640188145073e17840ba83a10c7e010c69f8d3b051e039a021c49d241e43cc012801b0132010431c809324b200c40a2839f0746045a00dc0410c720d342f08e01093a43cc01286010036483c2598537008638bc92c809707b600c427182e30b3d0126629800114b501160ff843508762e9a021c17502920b8c09540418bc24d9c0ba929d21e60094300801b20620ca42f08175253a180481880251eea15bc094863f1eea00de2f08175093a1ea2018c5bf0b72188c04e84e2805f0194052402b8fe600043dd4025893a05d47ff40238012285a010c27515e1006e0ba8f0c8033009400c802305f60bdc00c8005096a18fc015802f0012008400d915f235e2a2a017c0310057006417b82fb005600bc4fb402b804e00140ee8037232233dc311802b1d9e2204897402b8c4208d200dc0db12cd00660128005096a0cfc027802b0c7e3d749b1860d16a60bec1b48051008600dc020801922f606cc00d815900c5010e91b81f7234a1a0401f805c80830da4002803714c238940938141009100ae17b802b0cbe00148de91a51b9900ae17b8005008a2ba4020804506d20bec74a80050056009c02181b280572ba4026802b142a27844a985d314b22d8409691711425013657485a121f20b9429840458cbe3a5403081b305f605640138369096a00dc3118045009a018e87882e705d20b940f58069074233ea030c65f067e0bec1b4806300c101a60f58cf519fe086467840638c0e001401b86230a5a4a2a015cfcf0e461bdc01540618636449c35c82ad0c4638cc70c405d8fea04541c8821b07ba092c699404f809e0bec012863f000a2d4c7ae802f00a1014e13b8d1680a3014c504404f85ee0bec02880051d2a013c4638a1513c2254c0308ae8809f0014145805105f63a5402e8063067e001425a804f0eba46f40fb81f906ae0afc033c74b0365018e51d88cb13f227940308956809f00140318165009e0112031d1ad118901760288025144d014e0048b0b1506457c4c14051867e009400282fb00a22d4c0028fcf0e461bdc013860715d2010401585a100e900ae24990a90055014617d833f000a197c1458005004e013e24d8607109a062c311816880874dcc4a940258c2a00940428005141a00940d985ab1b661c847428c20806f04048c8402585ee00940218005141a00940be83450c2a0014027817f0bc20da41b7916705ea0ad4265801903f200da027ce95004b0bdc012403793ce1ae2012c005006e283401b804f004a00bc4fc404f89360cfc17d817f253e4d8c1b48615000a0142026d3511475012629380f6806f126c30a80a9067e0bec002804d006e4a7c1b48ae9009e014c48e804880a700144268353067e04f4093814122e10146426834b009f1f5400c8a6122f6499c8ba917309c637a40d7852d0649013617d861501520cfc00284b5232219141a9849b109a33dc1248d33003245ec0c54049951a2d646a0898c806f001401b81a1152101069a88b5e806f06745a1806f130d00c60028a0c80571f440a94025a27616b401589fc804702a4513401b947202146004005803637bc00240078c82190c0394005800e2be40038025003600c40748023000a0bdc01b899f06ba2e1a01bc007004a2efa011c07f000f006c01280310046062401b800700823c0c38f8dfd1d36))) (q (q (ReplayFast.packedGroup 6 0x478c66391e70116345c0718c7d022203cc111821d00ea03040448d1301ba33ca044c0891a6234d467b8525075a13cc97b93950d621bac36c40e3a3d634c48f3917881c30c2c18d80c281bb143427992f7041e035407c40198bc2006206cc3d12035035e0018071010d01a6034855e810b000c0388084811f023c03740d5894602040cc408381d6020a069c0eb01c1034607580e280d703ac035405b823a016a064c11700b5031608c805a8183046c02d40bd88a2016a05dc44b00b501f603e805a80ef01dc02d40818102016a038c07100b502de226805a816b044c02d40b3821a016a057c0d500b5028606b805a8123036402d408f81a2016a03cc07900b501d603a805a80c3042402d404980c20122014c1e5005100de17c803681170314653402b801200aa043c0030205021602f840280e713cc97b405f800601ca021c05f024d00ae01580010162124c78185d70e461bdc2f7851d004100ae25a804b010a00ac25a80a88057000c303802b0c1e00041a6936300364a7c2b0804301ba04d40e4805a810b000407d406d9bde016a034c45500b501362d085ab017e009e00180730191000e01f804d016a01a40478003004e03da034c003004e01b4300806880db013401f805d0006009c30a80a90eaa039416380a100da030494c93371afe022c22d8133092235ea034c09101ed013607680fe804f021405e8085009a009c01f8d4f00d1009e057803f010a0134013806901660b4404340af810a02f2013c04d007e02dc04280b3004e02bc0434027809a021401f805d004e02ec31280d322dd02be0578068810b013404280b301ce03fe042804d0e9a0012042c04d000600d40a18084809b00fc05a803f01da329a024c05b01fe10fc000804d0091034e0878002817f04ec51340b9826202a2055c0ab1a7901860698060805b345c63e82231a61008e510800101b9000e01f8023000601b468b4023816a329c01680bf1bde04f405c852d004502fe02d80b5153a02fc6534087810e1892064c6010c4900ee168803a8047008c064411580fe13d409240f1823203c402d4111822a2a7402d40ab9b0215e46ce40038042000c68b80ab0e9a05048f685308157000c68b8d33015631f408785851a5d02ae0018d1700420874111821719ee34c43398d048007043463e8021028a34cc0888d2f0b0215dc6988d3504be02ac91f8cf7017a344410984e90a4234148fd91f70f060b64692830b21f2000a0a2c74d19ee08841098d3123da34120a1c6210121050667b821f1a6101be8c2806e827b03b403d412580fe4b1c03d41239d4212da07fc0ff024a1104091402584f6047a00fc01f0049018600f80608277007c1954037803e00da09cc01f06c103fe00f80fe826f007c09c4049803e012209ac01f0b9d04c600f86a6825f007c26f4129803e0bfa093c01f10b5049600f8c528247007c49f4121803e0c1a08fc01f1735042e00f8ba08203007c4cb40fb803e2a6207cc01f0609037e00f8ba4801f007c97b800f03fa0b1c7808d970609037600f8b9c81b7007c32340d3803e0712061c01f059a2e3201ec01f0079008600f80208147007c05140b9803e1922058c01f16fd02b600f81fe8153007c325409f803e2872045cd3319c608fc6724005803e0014365809e806700cc00f808b23720c1a045c007003e001405486230c42022c05680c31aae02c444e40ad81be01ea054c05d0117007c0454033803e192c31f8032813f224c0024033813e00cc002409f8d960012045c28d000900967ba802505fd0016039803100e20174002828e805308dc0148ed280b7007c02d406d803e030a035c369051d019e054809c8097007c326403f86d21b2a01ec06d13ed007e05c80d321ee02e40698369000a01a40258005011e036c00f8def007e0b3c9c4809f015a38d401e806b0c89012e05c80d306d200140348d4f007e012c050808b01f6068c03340d381720da400280c5817a22443a68cf681730da40028ca7000a0da405a80f90f1a03b400240b59a66345c1258ca481630b0467240a39742002450e406186c210ec030408d8266288a01ec03d27120d4c080402781ba0102012c5bf0b72009401340878c0e02e2025c03f009501b61408a1c809b10ec22088d080970234002402d8a5a1e3431080d2804702c418980b1016a0314043401980c61222003c04d00322ddc0038a16803300640118a92803300640858b7a80330014407880b0032285c5b5819d1e0605b438f87210e4637dc6fe8f1d0d123a1437b8edf20ce18fc5bc909900da3dcc0dd8903014600b400f804b1321042e8be801916d501960f2806480f7449c03d410783ce1664013407f9aea01fa027c055009d03e668b80f91949040e0398406820302c425940658a0e019200bc2e5002d03fe21d843f12850336742843b0a7e0332009c013039d03f616782c71bf503ee11c883280574c7c0154005800a00aa07bc2390d7503b611c824281d308e48f840e784720632072c239246d037e11c91b681bb08e427e40db8472432a069c2390461032611c87e2818f08e41c840c384722c4a060c2390ad502fe11c9226817708e43ae40b9847214d205ac239271d02c611c90b2815f08e489040ad84724972054c23923fd028611c8e04813f08e46d5409d84b200aa04dc0bb0055026612d802a812f094c015409384aa) (ReplayFast.packedGroup 5 0xc201ec5e101b500ee1e78004807300e41d783ad004e08540104039873e0eac019c0a525d1009e7068027007613fa00ac015011d009e7a382d1004e012a016c0850095007e1a680c28003000401e401180022862005c00112a9001600089e28007000400280d700be021482984fb07a6000c0388011003e09c4706809f0066002c1be82f2803f08a403f4011800a000c038805b0002004400280d700be021482984fb07a609c4706809f0066002c179801f0241002e01085a1269a1d4c3728537020e4dbc2564005800a000c0168041013a017c951804707a200340058229012e00e405e404180be02f4020806b00fd010600280030126005a01cc0d1022100d6000809e800b113c01380bd00be000c002809b00d60102002d2a3000900b62278027804e02a2000c001005700bc0104009893e130a000c06d0012000408580a301f604040168655005612740618eab01be00d405f8f750036001c89e80b0806b00ac06580c2805b0004051810b1b661c846f1871f005a047c004810101f600d406f902f01620be47b68006806b36cc39186f7091a00040c2804d000e0be47e980b0804710d4011402d8002042c21d802d004100be035800e805b000408580a3097a1c84344871f1bfa002408080fb20f600b432a802b093a030c0668dd320ce02fc06f801b016100b6000810b014603ec25e87210d1241ec09f80070002042c004810105f246ec0584009815a000400480fb22be001c74987210d12125460c86550936000400480fb211a04b40168f05017d00b601580a70185007602f804a802f0084007cd17001e007410b8d04801f003c016805d18fa005c0eb83b90156201469085851a9100b60178c7d006a005c276800f01160eec28f8509222e00b402b8191010500b604080770776135c88b802d01f100be68b8283002e31f4007807b274a0b1c07083bb0752020413c80f880334d8c061400f801e31f400e8d05042e345a007c00f003a14c2007c017274a00e403384f300320ea41dc80f100aa013c04a80fd01f2003c04080cf095e034c8e684228033005c1dc8017274a0b1c0398039272a181403381e501e2013c04a817902560eec1d48fc700321fea016c03502ea018c0418078803b005c286853923f6477c105801d076a00ba00ec0f50181005e68b8141002e037400e874d09f200b404580c701d20442016c09901c20bac044401d80a6037400b802d003a02742c680e0803b00b406e8d17008247748ef84c700b200e40f082f1018a00740718045001d038e7248236818b329401c804f198e03bc3bb83b70189037606e8d16802f0b1c68b801701bb341410c8d308113)) (q (ReplayFast.packedGroup 4 0xe05f80030b5a16ac025800700460232001c021004e10442d08003008a3fc4034804a8007005c010800300320852011c6030072157a00cc2d105aa38342e592190095005e011801705d60062011c01701b6008c17c82e5006e172a011c017003308340978032802f168405f80210a3a17a43a48e850006048407c82d1009600f410a82eb1d66036c00c8017004613040c39002807b000c010812105a2085407c803d05e21452001c5a1008e0084001804580420a0c0224047893e012a001c755008e000c05a84c30095011e059800e808b02fc01080250a3a17a429f843f0e71010648e802480770c9c018d1c90e4a1cec39186f70926163c2f785610ba202e2001c003022900be0018048804f000c96540238046009a014c1770052073c016c4af008900a60bb806e804b0094001c021005e000a013c4ad0185008e15180c2800702f400140179d6a030a001c017000601847a380d91a5e007601180ac80073d1c054802d009a011c1bf801d0b3a00d40268027006241d40108271010a000c829804107aa0f4c85285a1005200ec5294047810e012a016cf470042013401680470782009c06491c50429011e02882450a0e01942668047080d00b61e8802c809b01c401fc03f002d011e0138030808b0e6c05084248083021402f80270a6e) (q (ReplayFast.packedGroup 3 0x2b400984bd0e461bdc00881050b664d340104011802600ac04084a302e20664096873f011900060118027015a007400b80a900220084000851d002a007c01840278056009605d8008804700ac0364019824600d200bd0dd006900569978034802710ec01240098056004c0488009004d004e0128009002e004a004c009002a0012009c0130192002409c813700fa00a2009c0090032004c0368138802700fc03a8079002a461409b8829005a004a004c0090045009e0178d2e804734bc0e0802e8033009400bc43b1a5d00560488015095e02dc23e84c2802b02dc04889710985003600681710029000e0018041017d) (ReplayFast.packedGroup 2 0xac0368021001e008413880010a3a000c056803b0031000e21680090039000600580010046000c002802b004a007404084a302e20be47db80d50042053428e92e9000e003409b88a3008500360068828800f02041cb80af1b21000e00180070152004400d81288023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28740 : (runProg 6 (evenMask 217) (s28740,get4 s28740 0) p28740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h46 h56 h60 h64 h78 h80 h84 h87 h94 h100 h110 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u36 := (R u100 Z1837 100)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6257 u16 16) u30 30) u80 80) u94 94)
  have u105 := (R (R (R (R Z6258 u16 16) u30 30) u80 80) u94 94)
  have u47 := (R (R (R (R Z6259 u16 16) u30 30) u80 80) u94 94)
  have u111 := (R (R (R (R Z6260 u16 16) u30 30) u80 80) u94 94)
  have u92 := (R (R (R (R (R Z7353 u16 16) u28 28) u30 30) u80 80) u94 94)
  have good : Claims4 f s28740 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4308 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,(R (R Z5080 u78 78) u84 84),Z936,Z936⟩,⟨(R Z1991 u110 110),Z5645,(R Z1991 u110 110),(R Z1991 u110 110)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u100 Z185 100),Z4548,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u56 Z1219 56),(R Z5203 u84 84),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u107 Z2230 107),(R (R Z6774 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3434⟩,⟨⟨(R Z378 u16 16),Z4812,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R u92 Z1462 92) u124 124),(R Z5341 u84 84),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨Z2574,(R (R Z7305 u16 16) u80 80),Z2574,Z2574⟩,Z3682⟩,⟨⟨Z559,(R Z4947 u84 84),Z559,Z559⟩,⟨(R u100 Z1770 100),(R (R Z5524 u23 23) u87 87),(R u100 Z1770 100),(R u100 Z1770 100)⟩,⟨(R u56 Z2852 56),(R (R Z7654 u30 30) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩,(R Z3988 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4380 u23 23) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1005,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1005,Z1005⟩,⟨Z2041,Z5685,Z2041,Z2041⟩,(R u128 Z3186 128)⟩,⟨⟨Z249,Z4687,Z249,Z249⟩,⟨Z1279,(R (R Z5230 u23 23) u87 87),Z1279,Z1279⟩,⟨(R u107 Z2275 107),(R (R Z6919 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3489⟩,⟨⟨(R Z429 u41 41),Z4836,(R Z429 u41 41),(R Z429 u41 41)⟩,⟨(R Z1516 u94 94),(R Z5367 u84 84),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2688 49),(R (R Z7340 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3759⟩,⟨⟨(R u45 Z628 45),(R (R Z4977 u23 23) u87 87),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u100 Z1866 100),(R (R Z5546 u23 23) u87 87),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2946,(R (R Z7788 u30 30) u94 94),Z2946,Z2946⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4426,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1101,(R Z5131 u78 78),Z1101,Z1101⟩,⟨(R u56 Z2069 56),Z5730,(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u128 Z3300 128)⟩,⟨⟨(R Z297 u78 78),Z4749,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1327,Z5252,Z1327,Z1327⟩,⟨(R u128 Z2478 128),Z7023,(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3569⟩,⟨⟨Z480,Z4861,Z480,Z480⟩,⟨Z1601,(R Z5411 u84 84),Z1601,Z1601⟩,⟨(R u56 Z2749 56),(R (R Z7386 u16 16) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3847⟩,⟨⟨Z724,Z5010,Z724,Z724⟩,⟨(R u100 Z1886 100),(R (R Z5586 u23 23) u87 87),(R u100 Z1886 100),(R u100 Z1886 100)⟩,Z2990,(R (R (R Z4136 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4492,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1137,(R Z5176 u78 78),Z1137,Z1137⟩,⟨(R (R Z2178 u41 41) u46 46),Z5841,(R (R Z2178 u41 41) u46 46),(R (R Z2178 u41 41) u46 46)⟩,Z3337⟩,⟨⟨Z348,Z4777,Z348,Z348⟩,⟨(R Z1385 u28 28),Z5301,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u113 Z2519 113),(R (R Z7193 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3617⟩,⟨⟨(R u43 Z516 43),(R Z4919 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5456,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨Z2787,(R (R Z7457 u30 30) u94 94),Z2787,Z2787⟩,Z3877⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5058 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1953,Z5610,Z1953,Z1953⟩,(R u107 Z3044 107),(R (R Z4198 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4352,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R Z5086 u78 78) u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z2015,Z5655,Z2015,Z2015⟩,(R u109 Z3143 109)⟩,⟨⟨(R u1 Z206 1),Z4562,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),Z5209,(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),Z6788,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,Z3452⟩,⟨⟨Z385,(R (R Z4816 u23 23) u87 87),Z385,Z385⟩,⟨Z1466,(R Z5347 u84 84),Z1466,Z1466⟩,⟨(R u113 Z2603 113),(R (R Z7314 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3708⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4954,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1775,(R (R Z5530 u23 23) u87 87),Z1775,Z1775⟩,⟨(R (R u56 Z2861 56) u64 64),Z7662,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,Z4004⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4396 u23 23) u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1067,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1067,Z1067⟩,⟨(R Z2047 u111 111),Z5693,(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z262,Z4706,Z262,Z262⟩,⟨Z1286,Z5236,Z1286,Z1286⟩,⟨(R u45 Z2311 45),(R (R Z6929 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3500⟩,⟨⟨(R u65 Z449 65),Z4841,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1573,(R Z5374 u84 84),Z1573,Z1573⟩,⟨(R u113 Z2712 113),(R (R Z7348 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3763⟩,⟨⟨(R u109 Z657 109),Z4986,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u100 Z1873 100),(R (R Z5560 u23 23) u87 87),(R u100 Z1873 100),(R u100 Z1873 100)⟩,(R u60 Z2957 60),Z4084⟩⟩,⟨⟨⟨Z87,Z4438,Z87,Z87⟩,⟨Z1108,(R Z5137 u78 78),Z1108,Z1108⟩,⟨(R u100 Z2080 100),Z5745,(R u100 Z2080 100),(R u100 Z2080 100)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z302,(R (R (R Z4754 u23 23) u78 78) u87 87),Z302,Z302⟩,⟨(R u92 Z1336 92),Z5258,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u113 Z2507 113),(R (R Z7065 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3575⟩,⟨⟨Z489,Z4882,Z489,Z489⟩,⟨Z1608,(R (R Z5421 u23 23) u87 87),Z1608,Z1608⟩,⟨Z2769,(R (R Z7392 u16 16) u80 80),Z2769,Z2769⟩,Z3859⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z5020,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1890,Z5592,Z1890,Z1890⟩,(R Z2994 u124 124),(R Z4146 u78 78)⟩⟩,⟨⟨⟨Z141,Z4506,Z141,Z141⟩,⟨Z1144,(R Z5182 u78 78),Z1144,Z1144⟩,⟨(R (R Z2204 u105 105) u110 110),Z5862,(R (R Z2204 u105 105) u110 110),(R (R Z2204 u105 105) u110 110)⟩,Z3372⟩,⟨⟨(R Z352 u87 87),(R (R (R Z4785 u23 23) u84 84) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u92 Z1390 92),(R (R (R Z5313 u23 23) u84 84) u87 87),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u49 Z2529 49),(R (R Z7257 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3632⟩,⟨⟨(R u43 Z525 43),(R (R Z4923 u23 23) u87 87),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u128 (R u92 Z1669 92) 128),Z5502,(R u128 (R u92 Z1669 92) 128),(R u128 (R u92 Z1669 92) 128)⟩,⟨Z2830,(R (R Z7503 u30 30) u94 94),Z2830,Z2830⟩,Z3881⟩,⟨⟨Z883,(R Z5062 u78 78),Z883,Z883⟩,⟨(R Z1964 u46 46),Z5616,(R Z1964 u46 46),(R Z1964 u46 46)⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R (R Z4258 u23 23) u84 84) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4372 u23 23) u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z990,(R Z5091 u78 78),Z990,Z990⟩,⟨(R Z2021 u47 47),Z5661,(R Z2021 u47 47),(R Z2021 u47 47)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u65 Z227 65),Z4584,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1253 u84 84) u120 120),Z5221,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u43 Z2246 43),Z6824,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3458⟩,⟨⟨Z395,(R (R Z4821 u23 23) u87 87),Z395,Z395⟩,⟨(R Z1491 u30 30),(R Z5353 u84 84),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u113 Z2614 113),(R (R (R (R Z7323 u16 16) u30 30) u80 80) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3716⟩,⟨⟨(R u92 Z599 92),(R (R Z4966 u23 23) u87 87),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1807 u36 36),(R (R Z5535 u23 23) u87 87),(R Z1807 u36 36),(R Z1807 u36 36)⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7769 u30 30) u94 94),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩,Z4012⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4413 u23 23) u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1090 u87 87),(R Z5119 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u56 Z2052 56),Z5701,(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R Z3237 u47 47)⟩,⟨⟨Z276,Z4734,Z276,Z276⟩,⟨Z1301,Z5241,Z1301,Z1301⟩,⟨(R u109 Z2327 109),Z6954,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3521⟩,⟨⟨Z466,Z4847,Z466,Z466⟩,⟨Z1579,(R Z5392 u84 84),Z1579,Z1579⟩,⟨(R u113 Z2719 113),(R (R (R (R Z7365 u16 16) u30 30) u80 80) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3773⟩,⟨⟨(R u109 Z664 109),Z4992,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u100 Z1877 100),(R (R Z5566 u23 23) u87 87),(R u100 Z1877 100),(R u100 Z1877 100)⟩,(R u60 Z2961 60),Z4116⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4452,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1121 u30 30),(R Z5143 u78 78),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u100 Z2088 100),Z5762,(R u100 Z2088 100),(R u100 Z2088 100)⟩,Z3319⟩,⟨⟨Z328,(R Z4760 u78 78),Z328,Z328⟩,⟨(R u92 Z1348 92),Z5267,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u113 Z2511 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3591⟩,⟨⟨Z501,(R (R Z4905 u78 78) u84 84),Z501,Z501⟩,⟨Z1617,(R (R Z5426 u23 23) u87 87),Z1617,Z1617⟩,⟨Z2779,(R (R Z7402 u30 30) u94 94),Z2779,Z2779⟩,Z3863⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5035,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u109 Z1918 109),Z5598,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2999,(R Z4160 u78 78)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4524,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1201,(R (R (R Z5194 u23 23) u84 84) u87 87),Z1201,Z1201⟩,⟨(R u43 Z2213 43),Z6726,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3399⟩,⟨⟨Z357,(R Z4789 u84 84),Z357,Z357⟩,⟨(R u92 Z1394 92),(R (R (R Z5330 u23 23) u84 84) u87 87),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u113 Z2551 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3644⟩,⟨⟨(R u107 Z545 107),Z4931,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5513 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2837 u87 87) u120 120),(R (R Z7569 u30 30) u94 94),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩,Z3885⟩,⟨⟨Z907,(R Z5068 u78 78),Z907,Z907⟩,⟨(R Z1969 u46 46),Z5630,(R Z1969 u46 46),(R Z1969 u46 46)⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z4272 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4376 u23 23) u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z996,(R (R (R Z5103 u23 23) u78 78) u87 87),Z996,Z996⟩,⟨Z2029,Z5666,Z2029,Z2029⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u65 Z237 65),Z4644,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1267,(R (R Z5225 u23 23) u87 87),Z1267,Z1267⟩,⟨(R u107 Z2269 107),(R (R Z6854 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3464⟩,⟨⟨(R Z403 u80 80),Z4828,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1510,(R Z5361 u84 84),Z1510,Z1510⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7335 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩,Z3735⟩,⟨⟨(R Z613 u80 80),(R (R Z4971 u23 23) u87 87),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u107 Z1827 107),(R (R Z5541 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2928 113),(R (R Z7782 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4418 u23 23) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,(R Z5125 u78 78),Z1095,Z1095⟩,⟨(R u56 Z2059 56),Z5711,(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u128 Z3246 128)⟩,⟨⟨Z289,Z4739,Z289,Z289⟩,⟨Z1307,Z5247,Z1307,Z1307⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R Z7001 u30 30) u94 94),(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,Z3557⟩,⟨⟨Z475,Z4854,Z475,Z475⟩,⟨Z1588,(R Z5403 u84 84),Z1588,Z1588⟩,⟨Z2731,(R (R Z7374 u16 16) u80 80),Z2731,Z2731⟩,Z3828⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z5001,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨(R u100 Z1882 100),(R (R Z5575 u23 23) u87 87),(R u100 Z1882 100),(R u100 Z1882 100)⟩,Z2978,(R (R Z4125 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4472,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1127,(R Z5152 u78 78),Z1127,Z1127⟩,⟨Z2155,Z5788,Z2155,Z2155⟩,Z3325⟩,⟨⟨Z335,(R (R Z4770 u23 23) u87 87),Z335,Z335⟩,⟨Z1360,Z5276,Z1360,Z1360⟩,⟨(R u113 Z2515 113),(R (R Z7180 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3613⟩,⟨⟨(R Z508 u78 78),(R Z4909 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1625,Z5435,Z1625,Z1625⟩,⟨(R Z2783 u120 120),Z7429,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3873⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5049,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1931 109),Z5603,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u43 Z3018 43),(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4536,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1215,(R Z5198 u84 84),Z1215,Z1215⟩,⟨(R u43 Z2224 43),(R (R Z6765 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3417⟩,⟨⟨Z365,(R Z4798 u84 84),Z365,Z365⟩,⟨(R u92 Z1442 92),(R (R (R Z5335 u23 23) u84 84) u87 87),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u113 Z2555 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3674⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4938 u23 23) u84 84) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1754 u36 36),(R (R Z5519 u23 23) u87 87),(R Z1754 u36 36),(R Z1754 u36 36)⟩,⟨(R u56 Z2844 56),Z7609,(R u56 Z2844 56),(R u56 Z2844 56)⟩,Z3981⟩,⟨⟨(R Z931 u84 84),(R (R Z5075 u78 78) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1982,Z5637,Z1982,Z1982⟩,(R u45 Z3115 45),(R Z4294 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4314 u23 23) u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z959 u23 23),(R (R Z5081 u78 78) u84 84),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1993 u110 110),Z5646,(R Z1993 u110 110),(R Z1993 u110 110)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z188 u84 84),Z4552,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u56 Z1220 56),(R Z5206 u84 84),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u107 Z2238 107),Z6779,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3437⟩,⟨⟨(R Z379 u16 16),(R (R Z4813 u23 23) u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),(R Z5342 u84 84),(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,⟨(R u49 Z2579 49),(R (R Z7308 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3684⟩,⟨⟨Z565,(R Z4950 u84 84),Z565,Z565⟩,⟨(R u100 Z1771 100),(R (R Z5525 u23 23) u87 87),(R u100 Z1771 100),(R u100 Z1771 100)⟩,⟨(R u56 Z2853 56),(R (R Z7655 u30 30) u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩,(R (R Z3996 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4382 u23 23) u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1008,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1008,Z1008⟩,⟨(R Z2043 u111 111),Z5686,(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u128 Z3195 128)⟩,⟨⟨Z255,Z4688,Z255,Z255⟩,⟨Z1281,(R (R Z5233 u23 23) u87 87),Z1281,Z1281⟩,⟨(R u107 (R u100 Z2277 100) 107),(R (R Z6920 u16 16) u80 80),(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,Z3491⟩,⟨⟨(R u65 Z437 65),Z4837,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1517 u94 94),(R Z5368 u84 84),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2692 49),(R (R Z7341 u16 16) u80 80),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3760⟩,⟨⟨(R u45 Z631 45),(R (R Z4978 u23 23) u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u100 Z1867 100),(R (R Z5549 u23 23) u87 87),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u60 Z2947 60),(R (R Z7791 u30 30) u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩,(R (R Z4068 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4428,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1102,(R Z5132 u78 78),Z1102,Z1102⟩,⟨(R u100 Z2076 100),Z5732,(R u100 Z2076 100),(R u100 Z2076 100)⟩,(R u128 Z3306 128)⟩,⟨⟨(R Z298 u78 78),Z4750,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1330 u28 28) u30 30),Z5253,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),Z7032,(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩,Z3570⟩,⟨⟨Z483,Z4863,Z483,Z483⟩,⟨Z1602,(R (R Z5418 u23 23) u87 87),Z1602,Z1602⟩,⟨(R u56 Z2750 56),(R (R Z7388 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3848⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5011,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u100 Z1887 100),Z5587,(R u100 Z1887 100),(R u100 Z1887 100)⟩,Z2991,(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4494,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1140,(R Z5177 u78 78),Z1140,Z1140⟩,⟨Z2201,Z5852,Z2201,Z2201⟩,Z3339⟩,⟨⟨(R Z349 u87 87),Z4779,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u92 Z1387 92),Z5305,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u113 Z2521 113),(R (R Z7218 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3618⟩,⟨⟨(R u43 Z519 43),(R Z4920 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5459,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2795 56),(R (R Z7459 u30 30) u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩,Z3878⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1956,Z5611,Z1956,Z1956⟩,(R u107 Z3045 107),(R (R Z4200 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4369 u23 23) u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R Z5087 u78 78) u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R Z2017 u47 47),Z5656,(R Z2017 u47 47),(R Z2017 u47 47)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u65 Z221 65),Z4568,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),Z5211,(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z2242,Z6794,Z2242,Z2242⟩,Z3454⟩,⟨⟨Z386,(R (R Z4818 u23 23) u87 87),Z386,Z386⟩,⟨Z1477,(R Z5350 u84 84),Z1477,Z1477⟩,⟨(R u113 Z2604 113),(R (R Z7315 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3710⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4955,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1777,(R (R Z5531 u23 23) u87 87),Z1777,Z1777⟩,⟨(R (R u56 Z2862 56) u64 64),Z7664,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4400 u23 23) u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R Z5115 u78 78),Z1076,Z1076⟩,⟨(R Z2048 u111 111),Z5696,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z263,Z4708,Z263,Z263⟩,⟨Z1287,Z5237,Z1287,Z1287⟩,⟨(R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47),(R (R Z6930 u16 16) u80 80),(R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47),(R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47)⟩,Z3505⟩,⟨⟨(R Z455 u105 105),Z4842,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1575,(R Z5375 u84 84),Z1575,Z1575⟩,⟨(R u113 Z2713 113),(R (R (R (R Z7362 u16 16) u30 30) u80 80) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3764⟩,⟨⟨(R u109 Z659 109),Z4989,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u100 Z1874 100),(R (R Z5561 u23 23) u87 87),(R u100 Z1874 100),(R u100 Z1874 100)⟩,(R u60 Z2958 60),Z4092⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4442,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1111,(R Z5140 u78 78),Z1111,Z1111⟩,⟨(R u100 Z2082 100),Z5746,(R u100 Z2082 100),(R u100 Z2082 100)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨Z305,(R Z4755 u78 78),Z305,Z305⟩,⟨(R u92 Z1337 92),Z5261,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u113 Z2508 113),(R (R Z7109 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3578⟩,⟨⟨Z495,Z4897,Z495,Z495⟩,⟨Z1610,(R (R Z5423 u23 23) u87 87),Z1610,Z1610⟩,⟨Z2770,(R (R Z7393 u16 16) u80 80),Z2770,Z2770⟩,Z3860⟩,⟨⟨(R Z750 u47 47),Z5029,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u45 Z1892 45),Z5593,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2995 u124 124),(R Z4148 u78 78)⟩⟩,⟨⟨⟨Z158,Z4508,Z158,Z158⟩,⟨(R Z1145 u94 94),(R Z5185 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R Z2205 u105 105),(R (R Z6715 u16 16) u80 80),(R Z2205 u105 105),(R Z2205 u105 105)⟩,Z3378⟩,⟨⟨Z353,(R Z4786 u84 84),Z353,Z353⟩,⟨(R u92 Z1391 92),(R (R (R Z5327 u23 23) u84 84) u87 87),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u49 Z2530 49),(R (R Z7261 u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3635⟩,⟨⟨(R u43 Z530 43),Z4924,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5509 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2834 u120 120),Z7507,(R Z2834 u120 120),(R Z2834 u120 120)⟩,Z3882⟩,⟨⟨Z894,(R Z5065 u78 78),Z894,Z894⟩,⟨(R Z1965 u46 46),Z5625,(R Z1965 u46 46),(R Z1965 u46 46)⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R (R Z4260 u23 23) u84 84) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4373 u23 23) u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z992,(R Z5094 u78 78),Z992,Z992⟩,⟨(R Z2022 u47 47),Z5662,(R Z2022 u47 47),(R Z2022 u47 47)⟩,Z3153⟩,⟨⟨(R u65 Z231 65),Z4588,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1254,(R (R Z5222 u23 23) u87 87),Z1254,Z1254⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z6848 u30 30) u94 94),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3460⟩,⟨⟨Z398,(R (R Z4824 u23 23) u87 87),Z398,Z398⟩,⟨Z1506,(R Z5356 u84 84),Z1506,Z1506⟩,⟨(R u113 Z2616 113),(R (R Z7327 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3719⟩,⟨⟨(R u92 Z605 92),(R (R Z4967 u23 23) u87 87),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u107 (R u100 Z1815 100) 107),(R (R Z5536 u23 23) u87 87),(R u107 (R u100 Z1815 100) 107),(R u107 (R u100 Z1815 100) 107)⟩,⟨(R u49 Z2902 49),(R (R Z7772 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4020⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4414 u23 23) u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1091 u87 87),(R Z5120 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2053,Z5707,Z2053,Z2053⟩,(R u128 Z3238 128)⟩,⟨⟨Z277,(R Z4735 u84 84),Z277,Z277⟩,⟨Z1304,Z5242,Z1304,Z1304⟩,⟨(R (R (R u109 (R Z2328 u105 105) 109) u110 110) u111 111),(R (R Z6962 u30 30) u94 94),(R (R (R u109 (R Z2328 u105 105) 109) u110 110) u111 111),(R (R (R u109 (R Z2328 u105 105) 109) u110 110) u111 111)⟩,Z3531⟩,⟨⟨Z470,Z4848,Z470,Z470⟩,⟨Z1582,(R Z5395 u84 84),Z1582,Z1582⟩,⟨(R u113 Z2720 113),(R (R (R (R Z7366 u16 16) u30 30) u80 80) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3774⟩,⟨⟨(R Z665 u78 78),Z4994,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u100 Z1879 100),(R (R Z5567 u23 23) u87 87),(R u100 Z1879 100),(R u100 Z1879 100)⟩,(R u60 Z2962 60),Z4120⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4461,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1122,(R Z5146 u78 78),Z1122,Z1122⟩,⟨Z2090,Z5763,Z2090,Z2090⟩,Z3321⟩,⟨⟨Z330,(R Z4763 u78 78),Z330,Z330⟩,⟨(R u92 Z1349 92),Z5269,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u113 Z2512 113),(R (R Z7174 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3595⟩,⟨⟨Z505,(R Z4906 u78 78),Z505,Z505⟩,⟨(R Z1619 u87 87),(R (R Z5429 u23 23) u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2780,Z7406,Z2780,Z2780⟩,Z3864⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5040,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u109 Z1924 109),Z5600,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u60 (R u43 Z3005 43) 60),(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4526,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1212,(R Z5195 u84 84),Z1212,Z1212⟩,⟨(R u43 Z2214 43),(R (R Z6732 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3403⟩,⟨⟨Z359,(R Z4791 u84 84),Z359,Z359⟩,⟨(R u92 Z1395 92),(R (R (R Z5332 u23 23) u84 84) u87 87),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u113 Z2552 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3649⟩,⟨⟨(R u107 Z547 107),Z4932,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5514 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R Z7600 u30 30) u94 94),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩,Z3886⟩,⟨⟨Z908,(R Z5071 u78 78),Z908,Z908⟩,⟨Z1975,Z5631,Z1975,Z1975⟩,Z3105,(R Z4274 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4377 u23 23) u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z999,(R (R (R Z5104 u23 23) u78 78) u87 87),Z999,Z999⟩,⟨Z2032,Z5667,Z2032,Z2032⟩,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨(R u65 Z239 65),Z4648,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1275,(R (R Z5227 u23 23) u87 87),Z1275,Z1275⟩,⟨(R u107 (R u100 Z2270 100) 107),(R (R Z6885 u16 16) u80 80),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,Z3465⟩,⟨⟨(R Z404 u80 80),Z4830,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1513 u94 94),(R Z5362 u84 84),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u60 Z2637 60),(R (R Z7337 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩,Z3739⟩,⟨⟨Z618,(R (R Z4972 u23 23) u87 87),Z618,Z618⟩,⟨(R u107 Z1828 107),(R (R Z5543 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2934 113),(R (R Z7783 u30 30) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4419 u23 23) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1096,(R Z5126 u78 78),Z1096,Z1096⟩,⟨(R u56 Z2063 56),Z5712,(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R Z3263 u111 111)⟩,⟨⟨Z292,Z4740,Z292,Z292⟩,⟨Z1315,Z5248,Z1315,Z1315⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R Z7003 u30 30) u94 94),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,Z3559⟩,⟨⟨Z476,Z4857,Z476,Z476⟩,⟨Z1591,(R Z5406 u84 84),Z1591,Z1591⟩,⟨Z2734,(R (R Z7383 u16 16) u80 80),Z2734,Z2734⟩,Z3829⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z5002,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨(R u100 Z1883 100),(R (R Z5576 u23 23) u87 87),(R u100 Z1883 100),(R u100 Z1883 100)⟩,Z2979,(R (R Z4126 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4474,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1128,(R Z5167 u78 78),Z1128,Z1128⟩,⟨Z2175,Z5821,Z2175,Z2175⟩,Z3326⟩,⟨⟨Z341,Z4771,Z341,Z341⟩,⟨Z1371,Z5287,Z1371,Z1371⟩,⟨(R u113 Z2516 113),(R (R Z7183 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3614⟩,⟨⟨(R Z510 u78 78),(R Z4910 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5438,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R Z2784 u120 120),(R (R Z7435 u30 30) u94 94),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3874⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5050,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1936 109),Z5606,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u107 Z3037 107),(R Z4184 u78 78)⟩⟩,⟨⟨⟨Z178,Z4545,Z178,Z178⟩,⟨(R u56 Z1216 56),(R Z5200 u84 84),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R Z6767 u16 16) u80 80),(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,Z3418⟩,⟨⟨Z369,(R (R Z4799 u23 23) u87 87),Z369,Z369⟩,⟨(R u92 Z1445 92),(R (R (R Z5338 u23 23) u84 84) u87 87),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u113 Z2556 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3675⟩,⟨⟨(R u107 Z556 107),(R Z4939 u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1755 u36 36),(R (R Z5520 u23 23) u87 87),(R Z1755 u36 36),(R Z1755 u36 36)⟩,⟨(R u56 Z2846 56),(R (R Z7634 u30 30) u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩,Z3983⟩,⟨⟨(R Z932 u84 84),(R (R Z5076 u78 78) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1985,Z5638,Z1985,Z1985⟩,(R u45 Z3117 45),(R Z4295 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4316 u23 23) u87 87),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z982,(R (R Z5082 u78 78) u84 84),Z982,Z982⟩,⟨(R Z1994 u110 110),Z5652,(R Z1994 u110 110),(R Z1994 u110 110)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u1 Z195 1),Z4558,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 Z1221 56),(R Z5207 u84 84),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u107 Z2239 107),Z6781,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3439⟩,⟨⟨Z380,(R (R Z4814 u23 23) u87 87),Z380,Z380⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u124 124),(R Z5344 u84 84),(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R u92 (R Z1464 u84 84) 92) u124 124)⟩,⟨(R u49 Z2588 49),(R (R (R (R Z7311 u16 16) u30 30) u80 80) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3686⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4951 u84 84),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u100 Z1772 100),(R (R Z5526 u23 23) u87 87),(R u100 Z1772 100),(R u100 Z1772 100)⟩,⟨(R u56 Z2856 56),(R (R Z7656 u30 30) u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4384 u23 23) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1042,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1042,Z1042⟩,⟨(R Z2044 u111 111),Z5687,(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R (R Z3209 u94 94) u110 110)⟩,⟨⟨Z258,Z4692,Z258,Z258⟩,⟨Z1283,(R (R Z5234 u23 23) u87 87),Z1283,Z1283⟩,⟨(R u45 Z2309 45),(R (R (R (R Z6923 u16 16) u30 30) u80 80) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3493⟩,⟨⟨(R u65 Z440 65),Z4838,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1518,(R Z5371 u84 84),Z1518,Z1518⟩,⟨(R u49 Z2694 49),(R (R (R (R Z7344 u16 16) u30 30) u80 80) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3761⟩,⟨⟨(R u45 Z633 45),Z4980,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u100 Z1869 100),(R (R Z5550 u23 23) u87 87),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u60 Z2949 60),(R (R Z7792 u30 30) u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩,Z4072⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4430,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R Z5133 u78 78),Z1105,Z1105⟩,⟨Z2077,Z5738,Z2077,Z2077⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨(R Z299 u78 78),(R (R Z4752 u78 78) u84 84),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1333 u28 28) u30 30),Z5256,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u49 Z2505 49),(R (R Z7056 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3572⟩,⟨⟨Z484,Z4878,Z484,Z484⟩,⟨Z1604,(R (R Z5419 u23 23) u87 87),Z1604,Z1604⟩,⟨Z2754,(R (R Z7389 u16 16) u80 80),Z2754,Z2754⟩,Z3854⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z5015,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u100 Z1888 100),Z5588,(R u100 Z1888 100),(R u100 Z1888 100)⟩,Z2992,(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4496,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1142 u94 94),(R Z5178 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R (R Z2202 u105 105) u110 110),Z5855,(R (R Z2202 u105 105) u110 110),(R (R Z2202 u105 105) u110 110)⟩,Z3351⟩,⟨⟨(R Z350 u87 87),Z4782,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u92 Z1388 92),Z5306,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u49 Z2526 49),(R (R Z7229 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3619⟩,⟨⟨(R u43 Z521 43),(R Z4921 u84 84),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u128 (R u92 Z1658 92) 128),Z5487,(R u128 (R u92 Z1658 92) 128),(R u128 (R u92 Z1658 92) 128)⟩,⟨Z2804,Z7465,Z2804,Z2804⟩,Z3879⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5060 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1959,Z5612,Z1959,Z1959⟩,(R Z3047 u124 124),Z4229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4370 u23 23) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z986 u84 84),(R (R (R Z5088 u23 23) u78 78) u87 87),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z2018 u47 47),Z5657,(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u65 Z225 65),Z4570,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1251 u87 87) u120 120),Z5214,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u43 Z2243 43),Z6801,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3455⟩,⟨⟨Z391,(R (R Z4819 u23 23) u87 87),Z391,Z391⟩,⟨(R Z1489 u30 30),(R Z5351 u84 84),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2605 113),(R (R Z7318 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3713⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4958,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1782,(R (R Z5532 u23 23) u87 87),Z1782,Z1782⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7701 u30 30) u94 94),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩,Z4008⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4402 u23 23) u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,(R Z5116 u78 78),Z1077,Z1077⟩,⟨Z2049,Z5697,Z2049,Z2049⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z267,Z4732,Z267,Z267⟩,⟨Z1292,Z5239,Z1292,Z1292⟩,⟨(R u109 Z2325 109),(R (R Z6937 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3506⟩,⟨⟨Z459,Z4843,Z459,Z459⟩,⟨Z1576,(R Z5376 u84 84),Z1576,Z1576⟩,⟨(R u113 Z2714 113),(R (R (R (R Z7363 u16 16) u30 30) u80 80) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3765⟩,⟨⟨(R u109 Z660 109),Z4990,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u100 Z1875 100),(R (R Z5564 u23 23) u87 87),(R u100 Z1875 100),(R u100 Z1875 100)⟩,(R u60 Z2959 60),Z4100⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4448,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,(R Z5141 u78 78),Z1114,Z1114⟩,⟨Z2084,Z5752,Z2084,Z2084⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨Z309,(R Z4756 u78 78),Z309,Z309⟩,⟨Z1343,Z5263,Z1343,Z1343⟩,⟨(R u113 Z2509 113),(R (R Z7139 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3579⟩,⟨⟨Z499,Z4903,Z499,Z499⟩,⟨Z1611,(R (R Z5424 u23 23) u87 87),Z1611,Z1611⟩,⟨Z2777,(R (R Z7395 u16 16) u80 80),Z2777,Z2777⟩,Z3861⟩,⟨⟨Z764,Z5031,Z764,Z764⟩,⟨(R u45 Z1898 45),Z5596,(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R Z2996 u124 124),(R Z4150 u78 78)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4510,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1146 u94 94),(R Z5186 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R (R Z2206 u105 105) u110 110),Z6717,(R (R Z2206 u105 105) u110 110),(R (R Z2206 u105 105) u110 110)⟩,Z3393⟩,⟨⟨Z354,(R Z4787 u84 84),Z354,Z354⟩,⟨(R u92 Z1392 92),(R (R (R Z5328 u23 23) u84 84) u87 87),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u113 Z2549 113),(R (R Z7263 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3637⟩,⟨⟨(R u43 Z531 43),Z4925,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5510 u23 23) u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R Z7531 u30 30) u94 94),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩,Z3883⟩,⟨⟨Z904,(R Z5066 u78 78),Z904,Z904⟩,⟨(R Z1967 u46 46),Z5626,(R Z1967 u46 46),(R Z1967 u46 46)⟩,(R u60 (R Z3076 u28 28) 60),(R Z4262 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4374 u23 23) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z993,(R Z5101 u78 78),Z993,Z993⟩,⟨Z2026,Z5664,Z2026,Z2026⟩,Z3158⟩,⟨⟨(R u65 Z232 65),Z4628,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1255,(R (R Z5223 u23 23) u87 87),Z1255,Z1255⟩,⟨(R u43 Z2249 43),(R (R Z6850 u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3462⟩,⟨⟨(R Z400 u80 80),(R (R Z4825 u23 23) u87 87),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1507,(R Z5357 u84 84),Z1507,Z1507⟩,⟨(R u113 Z2617 113),(R (R Z7328 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3722⟩,⟨⟨(R u92 Z607 92),(R (R Z4968 u23 23) u87 87),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u107 (R u100 Z1818 100) 107),(R (R Z5537 u23 23) u87 87),(R u107 (R u100 Z1818 100) 107),(R u107 (R u100 Z1818 100) 107)⟩,⟨(R u49 Z2911 49),(R (R Z7773 u30 30) u94 94),(R u49 Z2911 49),(R u49 Z2911 49)⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4416 u23 23) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1093,(R Z5121 u78 78),Z1093,Z1093⟩,⟨(R u56 Z2057 56),Z5709,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u128 Z3241 128)⟩,⟨⟨Z285,(R (R Z4737 u23 23) u87 87),Z285,Z285⟩,⟨Z1305,Z5245,Z1305,Z1305⟩,⟨Z2435,(R (R Z6973 u30 30) u94 94),Z2435,Z2435⟩,Z3553⟩,⟨⟨Z471,Z4849,Z471,Z471⟩,⟨Z1584,(R Z5397 u84 84),Z1584,Z1584⟩,⟨(R u113 Z2725 113),(R (R (R (R Z7367 u16 16) u30 30) u80 80) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3823⟩,⟨⟨Z676,Z4997,Z676,Z676⟩,⟨(R u100 Z1880 100),(R (R Z5571 u23 23) u87 87),(R u100 Z1880 100),(R u100 Z1880 100)⟩,Z2965,(R Z4122 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4464,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1124,(R Z5147 u78 78),Z1124,Z1124⟩,⟨(R u100 Z2093 100),Z5774,(R u100 Z2093 100),(R u100 Z2093 100)⟩,Z3323⟩,⟨⟨Z331,(R Z4767 u78 78),Z331,Z331⟩,⟨Z1353,Z5271,Z1353,Z1353⟩,⟨(R u113 Z2513 113),(R (R Z7176 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3596⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4907 u23 23) u78 78) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1620 u87 87),(R (R Z5430 u23 23) u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R Z2781 u120 120),(R (R Z7414 u30 30) u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3866⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z5042,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u109 Z1925 109),Z5601,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u60 (R u43 Z3007 43) 60),(R Z4168 u78 78)⟩⟩,⟨⟨⟨Z172,Z4532,Z172,Z172⟩,⟨Z1213,(R Z5196 u84 84),Z1213,Z1213⟩,⟨(R u43 Z2222 43),(R (R Z6739 u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3412⟩,⟨⟨Z360,(R Z4794 u84 84),Z360,Z360⟩,⟨Z1412,(R (R (R Z5333 u23 23) u84 84) u87 87),Z1412,Z1412⟩,⟨(R u113 Z2553 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3671⟩,⟨⟨(R u107 Z548 107),Z4935,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5515 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u56 Z2841 56),(R (R Z7601 u30 30) u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩,Z3976⟩,⟨⟨Z926,(R Z5072 u78 78),Z926,Z926⟩,⟨Z1979,Z5632,Z1979,Z1979⟩,(R u45 Z3108 45),(R Z4292 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4378 u23 23) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1001,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1001,Z1001⟩,⟨Z2035,Z5680,Z2035,Z2035⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨Z244,Z4676,Z244,Z244⟩,⟨Z1276,(R (R Z5228 u23 23) u87 87),Z1276,Z1276⟩,⟨(R u107 Z2272 107),(R (R Z6892 u30 30) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3467⟩,⟨⟨(R Z405 u80 80),Z4831,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1514 u94 94),(R Z5363 u84 84),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7338 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩,Z3756⟩,⟨⟨(R u45 Z622 45),(R (R Z4973 u23 23) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u107 Z1830 107),(R (R Z5544 u23 23) u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2937 113),(R (R Z7784 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4420 u23 23) u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1098,(R Z5127 u78 78),Z1098,Z1098⟩,⟨Z2064,Z5725,Z2064,Z2064⟩,(R u128 Z3293 128)⟩,⟨⟨(R Z294 u78 78),Z4743,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1316,Z5250,Z1316,Z1316⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R Z7005 u30 30) u94 94),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,Z3560⟩,⟨⟨Z477,Z4858,Z477,Z477⟩,⟨(R Z1598 u23 23),(R Z5407 u84 84),(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u56 Z2736 56),(R (R Z7384 u16 16) u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3830⟩,⟨⟨(R (R Z696 u30 30) u46 46),Z5004,(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R u100 Z1884 100),(R (R Z5579 u23 23) u87 87),(R u100 Z1884 100),(R u100 Z1884 100)⟩,Z2982,(R (R Z4128 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4476,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1131,(R Z5170 u78 78),Z1131,Z1131⟩,⟨(R (R Z2176 u41 41) u46 46),Z5826,(R (R Z2176 u41 41) u46 46),(R (R Z2176 u41 41) u46 46)⟩,Z3327⟩,⟨⟨Z344,Z4772,Z344,Z344⟩,⟨(R Z1383 u28 28),Z5290,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u113 Z2517 113),(R (R Z7185 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3615⟩,⟨⟨(R Z511 u78 78),(R Z4913 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5441,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2785,(R (R Z7453 u30 30) u94 94),Z2785,Z2785⟩,Z3875⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5056,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1939,Z5607,Z1939,Z1939⟩,(R u107 Z3041 107),(R Z4186 u78 78)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4546,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u56 Z1217 56),(R Z5201 u84 84),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u107 Z2228 107),(R (R (R (R Z6770 u16 16) u30 30) u80 80) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3432⟩,⟨⟨Z372,Z4801,Z372,Z372⟩,⟨(R u92 Z1451 92),(R (R (R Z5339 u23 23) u84 84) u87 87),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u113 Z2557 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3677⟩,⟨⟨(R u107 Z557 107),(R Z4940 u84 84),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u100 Z1768 100),(R (R Z5521 u23 23) u87 87),(R u100 Z1768 100),(R u100 Z1768 100)⟩,⟨(R u56 Z2847 56),(R (R Z7652 u30 30) u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩,(R Z3985 u84 84)⟩,⟨⟨(R Z933 u84 84),(R (R Z5077 u78 78) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1988,Z5641,Z1988,Z1988⟩,(R u45 Z3119 45),(R Z4296 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4324,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R Z5083 u78 78) u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R Z1995 u110 110),Z5653,(R Z1995 u110 110),(R Z1995 u110 110)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u1 Z200 1),Z4560,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1241,(R (R Z5208 u23 23) u87 87),Z1241,Z1241⟩,⟨(R u107 Z2240 107),(R (R Z6784 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3451⟩,⟨⟨Z383,(R (R Z4815 u23 23) u87 87),Z383,Z383⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u124 124),(R Z5346 u84 84),(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124)⟩,⟨(R u113 Z2602 113),(R (R Z7312 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3688⟩,⟨⟨(R Z587 u16 16),(R (R Z4952 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1774,(R (R Z5527 u23 23) u87 87),Z1774,Z1774⟩,⟨(R u56 Z2859 56),(R (R Z7658 u30 30) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4392 u23 23) u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1065 u23 23),(R (R (R Z5113 u23 23) u78 78) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z2046 u111 111),Z5691,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z3211⟩,⟨⟨Z261,Z4704,Z261,Z261⟩,⟨Z1284,Z5235,Z1284,Z1284⟩,⟨(R u45 Z2310 45),(R (R Z6928 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3498⟩,⟨⟨(R u65 Z446 65),Z4839,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1572,(R Z5372 u84 84),Z1572,Z1572⟩,⟨(R u113 Z2708 113),(R (R Z7345 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3762⟩,⟨⟨(R u45 Z634 45),Z4981,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u100 Z1870 100),(R (R Z5559 u23 23) u87 87),(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R u60 Z2950 60),Z4080⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4432,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,(R Z5136 u78 78),Z1107,Z1107⟩,⟨Z2079,Z5741,Z2079,Z2079⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨Z300,(R Z4753 u78 78),Z300,Z300⟩,⟨(R u92 Z1335 92),Z5257,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u113 Z2506 113),(R (R (R (R Z7059 u16 16) u30 30) u80 80) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3574⟩,⟨⟨Z488,Z4881,Z488,Z488⟩,⟨Z1605,(R (R Z5420 u23 23) u87 87),Z1605,Z1605⟩,⟨Z2768,(R (R Z7390 u16 16) u80 80),Z2768,Z2768⟩,Z3858⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5016,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u100 Z1889 100),Z5590,(R u100 Z1889 100),(R u100 Z1889 100)⟩,(R Z2993 u124 124),(R Z4144 u78 78)⟩⟩,⟨⟨⟨Z139,Z4505,Z139,Z139⟩,⟨(R Z1143 u94 94),(R Z5181 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R (R Z2203 u105 105) u110 110),Z5856,(R (R Z2203 u105 105) u110 110),(R (R Z2203 u105 105) u110 110)⟩,Z3352⟩,⟨⟨(R Z351 u87 87),Z4783,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u92 Z1389 92),Z5312,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u49 Z2528 49),(R (R Z7239 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3620⟩,⟨⟨(R u43 Z522 43),Z4922,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u128 Z1660 128),Z5498,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨Z2827,(R (R Z7492 u30 30) u94 94),Z2827,Z2827⟩,Z3880⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5061 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1962,Z5615,Z1962,Z1962⟩,(R (R u60 Z3073 60) u64 64),Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4371 u23 23) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z988 u87 87),(R Z5089 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z2020 u47 47),Z5658,(R Z2020 u47 47),(R Z2020 u47 47)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u65 Z226 65),Z4572,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),Z5217,(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z6820 u30 30) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3456⟩,⟨⟨Z392,(R (R Z4820 u23 23) u87 87),Z392,Z392⟩,⟨(R Z1490 u30 30),(R Z5352 u84 84),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2613 113),(R (R Z7320 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3715⟩,⟨⟨(R u92 Z594 92),Z4965,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1784,(R (R Z5534 u23 23) u87 87),Z1784,Z1784⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7703 u30 30) u94 94),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩,Z4010⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4404 u23 23) u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1089 u87 87),(R Z5117 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2051,Z5700,Z2051,Z2051⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z270,(R Z4733 u78 78),Z270,Z270⟩,⟨Z1293,Z5240,Z1293,Z1293⟩,⟨(R u109 Z2326 109),Z6947,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3517⟩,⟨⟨Z460,Z4844,Z460,Z460⟩,⟨Z1578,(R Z5377 u84 84),Z1578,Z1578⟩,⟨(R u113 Z2718 113),(R (R (R (R Z7364 u16 16) u30 30) u80 80) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3771⟩,⟨⟨(R u109 Z663 109),Z4991,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u100 Z1876 100),(R (R Z5565 u23 23) u87 87),(R u100 Z1876 100),(R u100 Z1876 100)⟩,(R u60 Z2960 60),Z4104⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4450,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1119 u30 30),(R Z5142 u78 78),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u100 Z2086 100),Z5761,(R u100 Z2086 100),(R u100 Z2086 100)⟩,Z3317⟩,⟨⟨Z315,(R Z4757 u78 78),Z315,Z315⟩,⟨(R u92 Z1347 92),Z5266,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u113 Z2510 113),Z7160,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3589⟩,⟨⟨Z500,(R Z4904 u78 78),Z500,Z500⟩,⟨Z1614,(R (R Z5425 u23 23) u87 87),Z1614,Z1614⟩,⟨Z2778,Z7399,Z2778,Z2778⟩,Z3862⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5034,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u45 Z1899 45),Z5597,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R Z2998 u124 124),(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4516,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1147 u94 94),(R Z5192 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u43 Z2212 43),Z6719,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3395⟩,⟨⟨Z356,(R Z4788 u84 84),Z356,Z356⟩,⟨(R u92 Z1393 92),(R (R (R Z5329 u23 23) u84 84) u87 87),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u113 Z2550 113),Z7288,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3641⟩,⟨⟨(R u107 Z542 107),Z4926,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5511 u23 23) u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z7537 u30 30) u94 94),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩,Z3884⟩,⟨⟨Z906,(R Z5067 u78 78),Z906,Z906⟩,⟨(R Z1968 u46 46),Z5627,(R Z1968 u46 46),(R Z1968 u46 46)⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R Z4270 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4375 u23 23) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z995,(R (R (R Z5102 u23 23) u78 78) u87 87),Z995,Z995⟩,⟨Z2028,Z5665,Z2028,Z2028⟩,Z3163⟩,⟨⟨(R u65 Z233 65),Z4632,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1266,(R (R Z5224 u23 23) u87 87),Z1266,Z1266⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z6851 u30 30) u94 94),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3463⟩,⟨⟨(R Z401 u80 80),Z4827,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1509,(R Z5358 u84 84),Z1509,Z1509⟩,⟨Z2628,(R (R (R (R Z7334 u16 16) u30 30) u80 80) u94 94),Z2628,Z2628⟩,Z3733⟩,⟨⟨(R u92 Z611 92),(R (R Z4969 u23 23) u87 87),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u107 (R u100 Z1819 100) 107),(R (R Z5540 u23 23) u87 87),(R u107 (R u100 Z1819 100) 107),(R u107 (R u100 Z1819 100) 107)⟩,⟨(R u113 Z2924 113),(R (R Z7774 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4417 u23 23) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1094 u87 87),(R Z5122 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2058,Z5710,Z2058,Z2058⟩,(R u128 Z3244 128)⟩,⟨⟨Z286,Z4738,Z286,Z286⟩,⟨Z1306,Z5246,Z1306,Z1306⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),Z6977,(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,Z3555⟩,⟨⟨Z472,Z4851,Z472,Z472⟩,⟨Z1585,(R Z5398 u84 84),Z1585,Z1585⟩,⟨(R u113 Z2726 113),(R (R (R (R Z7368 u16 16) u30 30) u80 80) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3826⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z5000,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u100 Z1881 100),(R (R Z5572 u23 23) u87 87),(R u100 Z1881 100),(R u100 Z1881 100)⟩,Z2971,(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4470,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1125,(R Z5151 u78 78),Z1125,Z1125⟩,⟨(R Z2099 u120 120),Z5777,(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3324⟩,⟨⟨Z333,(R Z4768 u84 84),Z333,Z333⟩,⟨(R Z1358 u94 94),Z5272,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u113 Z2514 113),(R (R (R (R Z7179 u16 16) u30 30) u80 80) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3609⟩,⟨⟨(R Z507 u78 78),(R Z4908 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1623 u87 87),Z5432,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R Z2782 u120 120),(R (R Z7425 u30 30) u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3868⟩,⟨⟨(R Z776 u111 111),Z5045,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u109 Z1930 109),Z5602,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u60 (R u43 Z3009 43) 60),(R Z4170 u78 78)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4534,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u56 Z1214 56),(R Z5197 u84 84),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u43 Z2223 43),(R (R Z6764 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3415⟩,⟨⟨Z363,(R Z4797 u84 84),Z363,Z363⟩,⟨(R u92 Z1440 92),(R (R (R Z5334 u23 23) u84 84) u87 87),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u113 Z2554 113),(R (R (R (R Z7298 u16 16) u30 30) u80 80) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3672⟩,⟨⟨(R u107 Z551 107),Z4936,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1731,(R (R Z5516 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u56 Z2843 56),(R (R Z7603 u30 30) u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩,(R Z3980 u78 78)⟩,⟨⟨(R Z930 u84 84),(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1981,Z5636,Z1981,Z1981⟩,(R u45 Z3113 45),(R Z4293 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4379 u23 23) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1002,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1002,Z1002⟩,⟨Z2038,Z5681,Z2038,Z2038⟩,(R (R (R Z3184 u30 30) u46 46) u64 64)⟩,⟨⟨Z247,Z4685,Z247,Z247⟩,⟨Z1278,(R (R Z5229 u23 23) u87 87),Z1278,Z1278⟩,⟨(R u107 (R u100 Z2273 100) 107),(R (R Z6908 u30 30) u94 94),(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,Z3488⟩,⟨⟨(R u1 Z414 1),Z4833,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1515 u94 94),(R Z5365 u84 84),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7339 u16 16) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,Z3758⟩,⟨⟨(R u45 Z627 45),(R (R Z4974 u23 23) u87 87),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u100 Z1864 100),(R (R Z5545 u23 23) u87 87),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2942 u105 105),(R (R Z7787 u30 30) u94 94),(R Z2942 u105 105),(R Z2942 u105 105)⟩,(R Z4060 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4424,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1099,(R Z5130 u78 78),Z1099,Z1099⟩,⟨(R u56 Z2065 56),Z5727,(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u128 Z3294 128)⟩,⟨⟨(R Z295 u78 78),Z4746,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1317,Z5251,Z1317,Z1317⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z7006 u30 30) u94 94),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3564⟩,⟨⟨Z478,Z4860,Z478,Z478⟩,⟨Z1599,(R Z5410 u84 84),Z1599,Z1599⟩,⟨(R u56 Z2748 56),(R (R Z7385 u16 16) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3831⟩,⟨⟨(R (R (R Z697 u16 16) u30 30) u46 46),Z5007,(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨(R u100 Z1885 100),(R (R Z5580 u23 23) u87 87),(R u100 Z1885 100),(R u100 Z1885 100)⟩,Z2989,(R (R (R Z4134 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4484,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1133,(R Z5171 u78 78),Z1133,Z1133⟩,⟨(R (R Z2177 u41 41) u46 46),Z5837,(R (R Z2177 u41 41) u46 46),(R (R Z2177 u41 41) u46 46)⟩,Z3328⟩,⟨⟨(R Z347 u87 87),Z4773,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1384 u28 28),Z5298,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u113 Z2518 113),(R (R Z7186 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3616⟩,⟨⟨Z512,(R Z4916 u78 78),Z512,Z512⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5442,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2786 u120 120),(R (R Z7456 u30 30) u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3876⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5057 u78 78) u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1943,Z5609,Z1943,Z1943⟩,(R u107 Z3042 107),(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4547,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1218,(R Z5202 u84 84),Z1218,Z1218⟩,⟨(R u107 Z2229 107),(R (R Z6771 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3433⟩,⟨⟨(R Z377 u16 16),Z4802,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),(R Z5340 u84 84),(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,⟨(R u113 Z2558 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3680⟩,⟨⟨(R u107 Z558 107),(R Z4941 u84 84),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u100 Z1769 100),(R (R Z5522 u23 23) u87 87),(R u100 Z1769 100),(R u100 Z1769 100)⟩,⟨(R u56 Z2850 56),(R (R Z7653 u30 30) u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩,(R Z3987 u84 84)⟩,⟨⟨Z934,(R (R Z5078 u78 78) u84 84),Z934,Z934⟩,⟨(R Z1990 u110 110),Z5642,(R Z1990 u110 110),(R Z1990 u110 110)⟩,(R u45 Z3121 45),(R Z4306 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28740 ok28740)
