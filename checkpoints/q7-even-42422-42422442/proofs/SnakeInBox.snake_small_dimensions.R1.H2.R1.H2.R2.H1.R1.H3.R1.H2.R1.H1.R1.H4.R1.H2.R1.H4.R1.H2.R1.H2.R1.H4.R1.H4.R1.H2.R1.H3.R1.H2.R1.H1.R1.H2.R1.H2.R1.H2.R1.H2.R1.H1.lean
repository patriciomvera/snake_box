import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s39166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 720657313366704136) (lf 57349)) (node (lf 8191075032088930599054) (lf 100066497658934) (lf 9002866889763781591090) (lf 8191075032088930599054)) (node (lf 34638576148511) (lf 1144027563506122780) (lf 34638576148511) (lf 34638576148511)) (node (lf 7047258181) (lf 1117009263874277460) (lf 7047258181) (lf 7047258181))) (node (node (lf 40133852274697) (lf 3440975) (lf 103363488645132) (lf 40133852274697)) (node (lf 57728185999399) (lf 7822104113566684741648) (lf 57728185999399) (lf 57728185999399)) (node (lf 12101532535098123517960) (lf 774711498777133096) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15906726091) (lf 1062965520066510862) (lf 15906726091) (lf 15906726091))) (node (node (lf 43432789811215) (lf 3473789) (lf 747687708834709540) (lf 43432789811215)) (node (lf 12819161231) (lf 83569326391320) (lf 12819161231) (lf 12819161231)) (node (lf 1990867) (lf 7379562415175108132908) (lf 1990867) (lf 1990867)) (node (lf 136905641205973) (lf 1099000915631702052) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 954862087250813060) (lf 878296495940796446) (lf 1062939679261130788) (lf 954862087250813060)) (node (lf 34638441930803) (lf 954846690329395224) (lf 34638441930803) (lf 34638441930803)) (node (lf 1007643) (lf 9150512902146787754038) (lf 1007643) (lf 1007643)) (node (lf 1040505) (lf 1044951123972915250) (lf 1040505) (lf 1040505)))) (node (node (node (lf 1597575) (lf 3309873) (lf 8560036922513145774088) (lf 1597575)) (node (lf 319523) (lf 136350381572154) (lf 1071984267280367720) (lf 319523)) (node (lf 1581121) (lf 6641602572536254922782) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 950350789967396872) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187435657) (lf 3440987) (lf 9003056020057410568204) (lf 110511187435657)) (node (lf 92919873962120) (lf 7084306408210998558736) (lf 92919873962120) (lf 92919873962120)) (node (lf 15772278987) (lf 7822239234749645635624) (lf 15772278987) (lf 15772278987)) (node (lf 15906676941) (lf 122608164175892) (lf 15906676941) (lf 15906676941))) (node (node (lf 26939175854089) (lf 878307490117713936) (lf 1044928582776586282) (lf 26939175854089)) (node (lf 1369129474381414416) (lf 756688304174596120) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 974937) (lf 954857685445673004) (lf 974937) (lf 974937)) (node (lf 17114800375) (lf 1062965521677123622) (lf 17114800375) (lf 17114800375))) (node (node (lf 6715326495144419672198) (lf 1116999920575774750) (lf 801731996895559718) (lf 6715326495144419672198)) (node (lf 855784546461073558) (lf 810740295393411100) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956932425629850) (lf 1117004865827602490) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326211) (lf 130856849883192) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3227961) (lf 882808890184990728) (lf 4630683653)) (node (lf 99517145063557) (lf 1116999922857476160) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630403) (lf 7822239229252087496734) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 1098994316682887176) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 3211625) (lf 1062952875682791438) (lf 9597722763)) (node (lf 1417261) (lf 819734303461523472) (lf 1417261) (lf 1417261)) (node (lf 15906480269) (lf 9150485872852442087464) (lf 15906480269) (lf 15906480269)) (node (lf 1958119) (lf 14966587440) (lf 1958119) (lf 1958119))) (node (node (lf 720655664502898824) (lf 1116999920173121560) (lf 127554087092280) (lf 720655664502898824)) (node (lf 8929043885775664726162) (lf 9371720692151699734552) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2023647) (lf 900818887963639860) (lf 2023647) (lf 2023647)) (node (lf 113643491687329514818043960) (lf 1044951123436044330) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 119307817394313) (lf 819749701120606252) (lf 846774597889441834) (lf 119307817394313)) (node (lf 35737953542169) (lf 94564442800156) (lf 35737953542169) (lf 35737953542169)) (node (lf 778271) (lf 918839883542921280) (lf 778271) (lf 778271)) (node (lf 3408145) (lf 1044957721847988286) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 882793497290637324) (lf 4764803079)) (node (lf 11342766215) (lf 116559172075604) (lf 11342766215) (lf 11342766215)) (node (lf 1630279) (lf 900806793335734302) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 1044957718492545036) (lf 15638241449) (lf 15638241449))) (node (node (lf 80999653353768227677749252) (lf 3195253) (lf 846770198366470164) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 954842292282884112) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695949) (lf 7527082324569524437036) (lf 1695949) (lf 1695949)) (node (lf 16846348531) (lf 950357388916310052) (lf 16846348531) (lf 16846348531))) (node (node (lf 46731190509573) (lf 105564055535644) (lf 846770199440212004) (lf 46731190509573)) (node (lf 103915996995749) (lf 1143997876692008984) (lf 103915996995749) (lf 103915996995749)) (node (lf 8120901657) (lf 864791188308705334) (lf 8120901657) (lf 8120901657)) (node (lf 1007725) (lf 116011630624816) (lf 1007725) (lf 1007725))) (node (node (lf 51129237020685) (lf 1144021519279570988) (lf 134148203675696) (lf 51129237020685)) (node (lf 11585104751532957909018) (lf 6442926108) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925349) (lf 954873078608461896) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 1099005866588143720) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 155655) (lf 3309863) (lf 8707529810309797806088) (lf 155655)) (node (lf 8191210140077751713934) (lf 1116999922186387510) (lf 129754989428792) (lf 8191210140077751713934)) (node (lf 11732696719620923899934) (lf 136347495694364) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 7315693605) (lf 14966587475) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760605864921497911300) (lf 3391829) (lf 7010564465713276665868) (lf 79791760605864921497911300)) (node (lf 57727649128485) (lf 756683904920027152) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638012101) (lf 9150359772062875484200) (lf 15638012101) (lf 15638012101)) (node (lf 16040943787) (lf 950349691261059092) (lf 16040943787) (lf 16040943787))) (node (node (lf 87420906365067) (lf 3383707) (lf 103365100175396) (lf 87420906365067)) (node (lf 104465014505614) (lf 6346391613663047041048) (lf 104465014505614) (lf 104465014505614)) (node (lf 64327135043605) (lf 864785692898099244) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117027414004498644) (lf 950357389050527782) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 2080563219) (lf 89620801339422) (lf 1044938478649671716) (lf 2080563219)) (node (lf 34638441930791) (lf 1143997876692320280) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810635) (lf 9371900852629469298742) (lf 1810635) (lf 1810635)) (node (lf 8523620417) (lf 1098994319501459506) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 1335443) (lf 3227955) (lf 855758700152225800) (lf 1335443)) (node (lf 1368227) (lf 900827140743299136) (lf 1099009163579523182) (lf 1368227)) (node (lf 4362543153) (lf 7822194193255813709854) (lf 4362543153) (lf 4362543153)) (node (lf 7449944167) (lf 950357387037261832) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379382255801213173892) (lf 3375457) (lf 855771899660582926) (lf 7379382255801213173892)) (node (lf 127554691563656) (lf 9150341744470226436112) (lf 127554691563656) (lf 127554691563656)) (node (lf 59928551710733) (lf 864783491727310888) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 1004410478975811604) (lf 1957999) (lf 1957999))) (node (node (lf 1225005488064806920) (lf 1116999919636250640) (lf 97867272699952) (lf 1225005488064806920)) (node (lf 32439284441139) (lf 7822176175558769311768) (lf 32439284441139) (lf 32439284441139)) (node (lf 581655) (lf 1144008871808598060) (lf 581655) (lf 581655)) (node (lf 16577880247) (lf 1099000915765919782) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759285257) (lf 878296496611885096) (lf 1044926379994841126) (lf 31337759285257)) (node (lf 1107989974220062870) (lf 900812289282998300) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321693) (lf 1144027563506122810) (lf 6510321693) (lf 6510321693)) (node (lf 3211529) (lf 116011228954686) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 1098981672299167752) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 1144021520621748288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042054213) (lf 864777994169171998) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282196222757368004648) (lf 122606285062156) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10403045515) (lf 3178861) (lf 765699907515662356) (lf 10403045515)) (node (lf 24741897609229) (lf 1116971880478621712) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 9150503887250951602216) (lf 1695823) (lf 1695823)) (node (lf 17114718443) (lf 14966587448) (lf 17114718443) (lf 17114718443))) (node (node (lf 10134659219) (lf 107212987154460) (lf 107764757299268) (lf 10134659219)) (node (lf 31339638579237) (lf 810731502253277208) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023575) (lf 918833286473154612) (lf 2023575) (lf 2023575)) (node (lf 136905708437736) (lf 1098994318964588586) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 972861642219094152) (lf 864785697394393132) (lf 882808892466692138) (lf 972861642219094152)) (node (lf 35737953443865) (lf 927840484519739420) (lf 35737953443865) (lf 35737953443865)) (node (lf 1585320401457348696) (lf 9150512907644345892928) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178773) (lf 1099000917376532542) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208302727) (lf 3408201) (lf 1098966279404814348) (lf 11208302727)) (node (lf 15503646887) (lf 1144030866671910996) (lf 15503646887) (lf 15503646887)) (node (lf 6912860231) (lf 9150503881753393463326) (lf 6912860231) (lf 6912860231)) (node (lf 16712016041) (lf 122606285078542) (lf 16712016041) (lf 16712016041))) (node (node (lf 112711552835723) (lf 3342709) (lf 1062930883168043028) (lf 112711552835723)) (node (lf 130304812884109) (lf 1143993478645809168) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679561) (lf 819749694074175532) (lf 1679561) (lf 1679561)) (node (lf 2007157) (lf 116011094540324) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190675) (lf 116559171977244) (lf 90163711967268) (lf 99516071190675)) (node (lf 134702322573477) (lf 9371810764144247308312) (lf 134702322573477) (lf 134702322573477)) (node (lf 16711885001) (lf 7379562420672666271798) (lf 16711885001) (lf 16711885001)) (node (lf 8523833455) (lf 129757338239024) (lf 8523833455) (lf 8523833455))) (node (node (lf 1279072873654468620) (lf 878307492533633076) (lf 129754989428784) (lf 1279072873654468620)) (node (lf 106115557138605) (lf 954868679756480540) (lf 106115557138605) (lf 106115557138605)) (node (lf 1925351) (lf 9372062992111659581512) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 1099008066416705644) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 103364831543304) (lf 1106053)) (node (lf 106113677861009) (lf 107215269134394) (lf 1099005860212703288) (lf 106113677861009)) (node (lf 12953575583) (lf 6641584558137745408030) (lf 12953575583) (lf 12953575583)) (node (lf 15906709733) (lf 130856044576863) (lf 15906709733) (lf 15906709733))) (node (node (lf 84122371432583) (lf 3539285) (lf 1062926485121597452) (lf 84122371432583)) (node (lf 31339370061833) (lf 79171279880208) (lf 31339370061833) (lf 31339370061833)) (node (lf 15638012041) (lf 7600869298665473605672) (lf 15638012041) (lf 15638012041)) (node (lf 1941613) (lf 950352989795991572) (lf 1941613) (lf 1941613))) (node (node (lf 13892722831) (lf 3539327) (lf 91270202916902) (lf 13892722831)) (node (lf 130854635749518) (lf 7084261376612771282968) (lf 130854635749518) (lf 130854635749518)) (node (lf 134704470204565) (lf 9150485875051465343020) (lf 134704470204565) (lf 134704470204565)) (node (lf 1103514964915290292) (lf 116011094556710) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10671562903) (lf 900809546275553310) (lf 8707718976887310499876) (lf 10671562903)) (node (lf 93694038668630720082395158) (lf 819741997224149020) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056415) (lf 954868679756480570) (lf 2056415) (lf 2056415)) (node (lf 8120967233) (lf 122608297689144) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 872488965) (lf 3424565) (lf 1098953083654111240) (lf 872488965)) (node (lf 88253503491431971867082756) (lf 927848738507571264) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953567420) (lf 6715425577628246376478) (lf 12953567420) (lf 12953567420)) (node (lf 16040927463) (lf 122608164077576) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379454317793767399556) (lf 3514795) (lf 7010510423617259749390) (lf 7379454317793767399556)) (node (lf 10994520700901422022666) (lf 774698307187736592) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 12249052438445024641036) (lf 7527136365566029725736) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1648378493627318350) (lf 1071972719723921428) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 9731956877) (lf 810737553325326360) (lf 127554087092272) (lf 9731956877)) (node (lf 92487031319406406334308386) (lf 6641602569237720039448) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1827033) (lf 9371765743541136310324) (lf 1827033) (lf 1827033)) (node (lf 9372063017957968363702) (lf 116009885696042) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 84628054252196339615170568) (lf 819747502097350696) (lf 1062952877293404198) (lf 84628054252196339615170568)) (node (lf 66524279136309) (lf 1116985074618007580) (lf 66524279136309) (lf 66524279136309)) (node (lf 761933) (lf 136347495694394) (lf 761933) (lf 761933)) (node (lf 3195149) (lf 127558315638888) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3326271) (lf 846758103201513484) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 954875282128011340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 86867861520414) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282196222757233557544) (lf 122604942131212) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 7453250302387237781643) (lf 3342701) (lf 738671705970737172) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 864770299735310352) (lf 59926672416805) (lf 59926672416805)) (node (lf 12322848423038629232654) (lf 9371873823335123632168) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1958125) (lf 127557510103144) (lf 1958125) (lf 1958125))) (node (node (lf 1220629) (lf 107213926793244) (lf 134153036365940) (lf 1220629)) (node (lf 64324987412517) (lf 7822239225953552613400) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385289) (lf 9150512901047276126260) (lf 5973385289) (lf 5973385289)) (node (lf 136905574121688) (lf 122607492284464) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 2080612379) (lf 94564442800163) (lf 8707718980185845383210) (lf 2080612379)) (node (lf 94298575369917379513745432) (lf 100059450884124) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 827459) (lf 9371900858127027437632) (lf 827459) (lf 827459)) (node (lf 3375385) (lf 1062972120760156228) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208417415) (lf 3342667) (lf 7010501415318493364236) (lf 11208417415)) (node (lf 26940786663461) (lf 136352529055840) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 954849988864278558) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 950352989393338382) (lf 1925227) (lf 1925227))) (node (node (lf 774698310208405636) (lf 3424633) (lf 103364025581588) (lf 774698310208405636)) (node (lf 1062952877763674252) (lf 774702701744455704) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 113263389507728) (lf 9150404810258172526636) (lf 113263389507728) (lf 113263389507728)) (node (lf 8121131093) (lf 950367284521107492) (lf 8121131093) (lf 8121131093))) (node (node (lf 117108257235077) (lf 13087014940) (lf 1062939679261065252) (lf 117108257235077)) (node (lf 134702859460757) (lf 9371846792941266337816) (lf 134702859460757) (lf 134702859460757)) (node (lf 761931) (lf 9371810780636921724982) (lf 761931) (lf 761931)) (node (lf 140204578889919) (lf 122607492333618) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10551960965571011592206) (lf 1116991674574110772) (lf 1099005860212703280) (lf 10551960965571011592206)) (node (lf 105565801316524) (lf 109957605818396) (lf 105565801316524) (lf 105565801316524)) (node (lf 1925315) (lf 9371900864724097204300) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 630578717843881992) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3178801) (lf 846766899026231304) (lf 1597573)) (node (lf 105563922088080) (lf 116559171977274) (lf 1044942878306795588) (lf 105563922088080)) (node (lf 17114325175) (lf 7822176178857304195102) (lf 17114325175) (lf 17114325175)) (node (lf 16443613413) (lf 116009215262728) (lf 16443613413) (lf 16443613413))) (node (node (lf 92918464454789) (lf 3473751) (lf 1044938477039058956) (lf 92918464454789)) (node (lf 92919941079177) (lf 711647912404434960) (lf 92919941079177) (lf 92919941079177)) (node (lf 7181295691) (lf 9371756729744811786280) (lf 7181295691) (lf 7181295691)) (node (lf 13429720636300764741676) (lf 950357387842568212) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7600770206283894702214) (lf 819744752043212816) (lf 801734202898137130) (lf 7600770206283894702214)) (node (lf 35737416572945) (lf 9371657641756916432920) (lf 35737416572945) (lf 35737416572945)) (node (lf 9002984002601856041108) (lf 9150503889449974857772) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986896951) (lf 1004407181648838694) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282159251) (lf 954870333990141982) (lf 91263223595046) (lf 12282159251)) (node (lf 93696104730988573316399126) (lf 86867861291036) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728667) (lf 109957605818426) (lf 1728667) (lf 1728667)) (node (lf 3252619) (lf 127558314950712) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 3408183) (lf 1044909887320424456) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 105564055797824) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1597507) (lf 9150395795362336374814) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 1044951121154342920) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885787659) (lf 3228003) (lf 855761998687174670) (lf 2885787659)) (node (lf 11611234443) (lf 810727104206766096) (lf 11611234443) (lf 11611234443)) (node (lf 15906480325) (lf 9150449844055423057960) (lf 15906480325) (lf 15906480325)) (node (lf 16040943823) (lf 122606687879206) (lf 16040943823) (lf 16040943823))) (node (node (lf 88520417976457) (lf 878307490654584856) (lf 97867272749106) (lf 88520417976457)) (node (lf 133602945179827) (lf 7527046284777389129752) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728711) (lf 1144013269854797876) (lf 1728711) (lf 1728711)) (node (lf 8121131065) (lf 950363986388828202) (lf 8121131065) (lf 8121131065))) (node (node (lf 84122774184073) (lf 878307491728326696) (lf 103365501911082) (lf 84122774184073)) (node (lf 31339772715033) (lf 94561892663324) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826911) (lf 900825485033406528) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 130856850522222) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 87970325856268) (lf 7231862348606289805445)) (node (lf 10847144912192706764834) (lf 1117004870861127756) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 7822338331541218279556) (lf 864777996316704798) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835915977) (lf 122608164110348) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 24740957921293) (lf 3285391) (lf 8707601874500905631764) (lf 24740957921293)) (node (lf 95119232770189) (lf 9371846788543219826704) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714383) (lf 1116985074618466344) (lf 16040714383) (lf 16040714383)) (node (lf 1990771) (lf 1004393987374891044) (lf 1990771) (lf 1990771))) (node (node (lf 29139004497941) (lf 100066497314844) (lf 846768000416923684) (lf 29139004497941)) (node (lf 64325255864341) (lf 864774695634288664) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120967257) (lf 9371900851529957670964) (lf 8120967257) (lf 8120967257)) (node (lf 8523833403) (lf 14966816816) (lf 8523833403) (lf 8523833403))) (node (node (lf 10671579283) (lf 1116987276527599660) (lf 12616925232) (lf 10671579283)) (node (lf 94300641436780481642561560) (lf 1116992771199516700) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 876611) (lf 918844281589432392) (lf 876611) (lf 876611)) (node (lf 3490073) (lf 1099000917779185732) (lf 3490073) (lf 3490073)))) (node (node (node (lf 22541129293831) (lf 3457357) (lf 765688905688498188) (lf 22541129293831)) (node (lf 31339370061863) (lf 139651063988320) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729259970569) (lf 1144001175227203614) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 122605076414478) (lf 7449960491) (lf 7449960491))) (node (node (lf 918828891447050372) (lf 3375485) (lf 882808890990297108) (lf 918828891447050372)) (node (lf 16040419495) (lf 900803493189877784) (lf 16040419495) (lf 16040419495)) (node (lf 942163) (lf 954857684640153644) (lf 942163) (lf 942163)) (node (lf 7852433461) (lf 1062972118612672548) (lf 7852433461) (lf 7852433461))) (node (node (lf 954846693886673028) (lf 139651063988252) (lf 9002812838871671652388) (lf 954846693886673028)) (node (lf 1098981675319574676) (lf 9371864807339775852568) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 680011) (lf 918834385984782390) (lf 680011) (lf 680011)) (node (lf 1148555360443547838) (lf 950363986925699122) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 86441664369572064459407374) (lf 864791194952532022) (lf 1044932977064607794) (lf 86441664369572064459407374)) (node (lf 69823350956091) (lf 1117004865827602460) (lf 69823350956091) (lf 69823350956091)) (node (lf 8929278100447367282850) (lf 954876377143345230) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 8559919828922833928200) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90117) (lf 3211559) (lf 666607514862911496) (lf 90117)) (node (lf 8191210140627843104918) (lf 107214598307894) (lf 104466221613112) (lf 8191210140627843104918)) (node (lf 69823216705591) (lf 116554675683356) (lf 69823216705591) (lf 69823216705591)) (node (lf 7047258149) (lf 1144030862041153620) (lf 7047258149) (lf 7047258149))) (node (node (lf 40134926016521) (lf 3457359) (lf 855760899175481356) (lf 40134926016521)) (node (lf 57727112241161) (lf 684626314640162832) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638012103) (lf 7084324435803647606824) (lf 15638012103) (lf 15638012103)) (node (lf 15906726059) (lf 1062972117136277518) (lf 15906726059) (lf 15906726059))) (node (node (lf 43432789794827) (lf 3506557) (lf 765702107344224292) (lf 43432789794827)) (node (lf 16040583335) (lf 1116976278524887064) (lf 16040583335) (lf 16040583335)) (node (lf 1728659) (lf 7527136367765052981292) (lf 1728659) (lf 1728659)) (node (lf 136905641205941) (lf 950352991003951142) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1237015) (lf 810737553727979550) (lf 1098968476816965668) (lf 1237015)) (node (lf 31339772796967) (lf 9150539907251877609496) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608356753915930) (lf 9371873831031705026614) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040481) (lf 1062965522482430002) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1204363) (lf 3326257) (lf 846770197561163784) (lf 1204363)) (node (lf 352291) (lf 136352529055802) (lf 1099005865044639848) (lf 352291)) (node (lf 35738356228145) (lf 6715389548831227346974) (lf 35738356228145) (lf 35738356228145)) (node (lf 15369543845) (lf 950352988990685192) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261177481) (lf 3490139) (lf 765699907113009166) (lf 110512261177481)) (node (lf 127554691580068) (lf 7527028265980833103888) (lf 127554691580068) (lf 127554691580068)) (node (lf 13893197963) (lf 819747497601056808) (lf 13893197963) (lf 13893197963)) (node (lf 15906676909) (lf 950363984912433172) (lf 15906676909) (lf 15906676909))) (node (node (lf 26939175837705) (lf 89619862126608) (lf 1062942981286101034) (lf 26939175837705)) (node (lf 1369129474381381648) (lf 7084306412609045069848) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 729111) (lf 9150539918246993887276) (lf 729111) (lf 729111)) (node (lf 16712130791) (lf 1062972118746890278) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 1144003926154002462) (lf 846774597621006374) (lf 1253401)) (node (lf 1107989974220161190) (lf 819747494782369820) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321749) (lf 1144026463994478650) (lf 6510321749) (lf 6510321749)) (node (lf 3350935) (lf 134154579509304) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3277113) (lf 1044938476770623496) (lf 4630814725)) (node (lf 125906229469349) (lf 1144019866924613667) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663171) (lf 819742000042917918) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 1004380791624548364) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 3228009) (lf 1071960074937548814) (lf 10403029131)) (node (lf 26941055131685) (lf 9150404794865009737744) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 9371846801737359360040) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718415) (lf 116010423418930) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812111379) (lf 1144003925751349272) (lf 130852622024760) (lf 1812111379)) (node (lf 1089970077883973778) (lf 7084360455804573614104) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1826967) (lf 9150485879449511854132) (lf 1826967) (lf 1826967)) (node (lf 136905775554793) (lf 1062965521945559082) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 720660063086346376) (lf 878301994438541356) (lf 103365501976618) (lf 720660063086346376)) (node (lf 31339638497305) (lf 1116987273641295900) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827023) (lf 9150503900445091135552) (lf 1827023) (lf 1827023)) (node (lf 3457297) (lf 1062965523287736382) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617368583) (lf 3293509) (lf 1044923083876270092) (lf 2617368583)) (node (lf 15503532199) (lf 116561319559252) (lf 15503532199) (lf 15503532199)) (node (lf 5302198343) (lf 9150485867354883948574) (lf 5302198343) (lf 5302198343)) (node (lf 136904835899593) (lf 1071979316256817164) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81000834017446539126980612) (lf 3228021) (lf 8707628896098669903892) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 9150539902853831098384) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893214353) (lf 7822230229749414133804) (lf 13893214353) (lf 13893214353)) (node (lf 16577880243) (lf 1004400584444756004) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801187861) (lf 107215269134364) (lf 7010528450110397169700) (lf 46732801187861)) (node (lf 103915996995733) (lf 7822284261949826400280) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564368585) (lf 100062001053750) (lf 14564368585) (lf 14564368585)) (node (lf 958573) (lf 122608700391472) (lf 958573) (lf 958573))) (node (node (lf 1279038238836817932) (lf 878301994975412276) (lf 104466221613104) (lf 1279038238836817932)) (node (lf 11585104751532957843482) (lf 136347495383068) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990885) (lf 9371900862525073948744) (lf 1990885) (lf 1990885)) (node (lf 3473693) (lf 1071986467847127148) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 155659) (lf 3326247) (lf 765699906710355976) (lf 155659)) (node (lf 88521357598865) (lf 1144014371850010678) (lf 130854501072952) (lf 88521357598865)) (node (lf 12953575607) (lf 139646433230876) (lf 12953575607) (lf 12953575607)) (node (lf 7852564549) (lf 116009483362340) (lf 7852564549) (lf 7852564549))) (node (node (lf 79791760605869319544422404) (lf 3424597) (lf 103363488710668) (lf 79791760605869319544422404)) (node (lf 31338833158153) (lf 810727101253779472) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490495625) (lf 9371720700947792756776) (lf 13490495625) (lf 13490495625)) (node (lf 16846250155) (lf 1004392886789505044) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956875) (lf 3408255) (lf 1044925284241702948) (lf 9731956875)) (node (lf 130854635782310) (lf 6641539518842936737816) (lf 130854635782310) (lf 130854635782310)) (node (lf 102762974726248130400632900) (lf 9150449846254446313516) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1117027414004498612) (lf 116009617260582) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 2080563207) (lf 107212987383838) (lf 1062952877159186468) (lf 2080563207)) (node (lf 65425170178103) (lf 9372062965723380514840) (lf 65425170178103) (lf 65425170178103)) (node (lf 2056413) (lf 1116992771199860790) (lf 2056413) (lf 2056413)) (node (lf 991329) (lf 14161510456) (lf 991329) (lf 991329)))) (node (node (node (lf 1597587) (lf 3277107) (lf 1044909887320358920) (lf 1597587)) (node (lf 1400995) (lf 918839888039215168) (lf 1400995) (lf 1400995)) (node (lf 1441187619047669808) (lf 774706003769131038) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047274535) (lf 116007603994632) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454313395251101828) (lf 3408225) (lf 1098966279539032078) (lf 7379454313395251101828)) (node (lf 1400875) (lf 9371702673355143708688) (lf 1400875) (lf 1400875)) (node (lf 51132458639373) (lf 92365419659304) (lf 51132458639373) (lf 51132458639373)) (node (lf 69826438324303) (lf 1044951121959649300) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1225005488064790536) (lf 1144021517400522768) (lf 10737877040) (lf 1225005488064790536)) (node (lf 32439284424723) (lf 756688306724732952) (lf 32439284424723) (lf 32439284424723)) (node (lf 974871) (lf 9372062976718496792620) (lf 974871) (lf 974871)) (node (lf 17114783975) (lf 116009885630506) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330428896601853558792) (lf 810740302842593320) (lf 855787294433984550) (lf 10330428896601853558792)) (node (lf 35737953558581) (lf 918826688060915740) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820749) (lf 116554675683386) (lf 6241820749) (lf 6241820749)) (node (lf 3227913) (lf 122608298721342) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221568645) (lf 3440955) (lf 639588116658765836) (lf 13221568645)) (node (lf 8412526040113757855906) (lf 109962102308936) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681079912863791333380) (lf 900806791725006878) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282128667113555558440) (lf 1004392886252634124) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476787339) (lf 3195245) (lf 87970862727188) (lf 11476787339)) (node (lf 59926403964965) (lf 1143993478645497872) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028197556295) (lf 9371864816135868874792) (lf 61028197556295) (lf 61028197556295)) (node (lf 17114718439) (lf 14966816928) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403094675) (lf 92369915805724) (lf 127555966599272) (lf 10403094675)) (node (lf 31339638579221) (lf 9150395792063801491480) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002143725928598) (lf 9150503893848021368884) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905708437720) (lf 1099000916034355242) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 972865490711134344) (lf 878307491996762156) (lf 1044938479052324906) (lf 972865490711134344)) (node (lf 66524816023593) (lf 98962489376796) (lf 66524816023593) (lf 66524816023593)) (node (lf 843877) (lf 9371873836529263165504) (lf 843877) (lf 843877)) (node (lf 3227925) (lf 1044951125180874820) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13355786375) (lf 3424585) (lf 6272631652368769122316) (lf 13355786375)) (node (lf 15503515783) (lf 136347495694371) (lf 15503515783) (lf 15503515783)) (node (lf 15503794375) (lf 9371864810638310735902) (lf 15503794375) (lf 15503794375)) (node (lf 15638012073) (lf 950349690858405902) (lf 15638012073) (lf 15638012073))) (node (node (lf 95117487743109) (lf 3252619) (lf 801722101290909716) (lf 95117487743109)) (node (lf 846771849111306380) (lf 9372062961325334003728) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13758963857) (lf 7084369473998944649260) (lf 13758963857) (lf 13758963857)) (node (lf 8121131123) (lf 122608164306980) (lf 8121131123) (lf 8121131123))) (node (node (lf 117108257235091) (lf 116561319460892) (lf 103365099257892) (lf 117108257235091)) (node (lf 134702322573461) (lf 7822320290746845429784) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564270233) (lf 7822284278442500816950) (lf 14564270233) (lf 14564270233)) (node (lf 8523800687) (lf 130856849883184) (lf 8523800687) (lf 8523800687))) (node (node (lf 10478164980977407000588) (lf 954862087988478004) (lf 130854501072944) (lf 10478164980977407000588)) (node (lf 12886450356) (lf 105559559241756) (lf 12886450356) (lf 12886450356)) (node (lf 1990887) (lf 927853679867445324) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 1099009165123027054) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3260715) (lf 1062937482117349384) (lf 1138821)) (node (lf 864779649745617040) (lf 109964249595962) (lf 1062953978281427006) (lf 864779649745617040)) (node (lf 17114341567) (lf 6715371534432717832222) (lf 17114341567) (lf 17114341567)) (node (lf 16443580645) (lf 1004379691844468744) (lf 16443580645) (lf 16443580645))) (node (node (lf 92918464454791) (lf 3359063) (lf 1071933684510556172) (lf 92918464454791)) (node (lf 57728186064937) (lf 1116971880478375952) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560262138234951729288) (lf 7822230227550390878248) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742765) (lf 1004396185324437524) (lf 7315742765) (lf 7315742765))) (node (node (lf 10671480971) (lf 734173610343907344) (lf 91270202982438) (lf 10671480971)) (node (lf 35737416605737) (lf 7822131139562495524888) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834406084) (lf 9371846803936382615596) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1117027413064843444) (lf 103365233860646) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 10268893319) (lf 900827138461597726) (lf 9003056033251550101540) (lf 10268893319)) (node (lf 93696104730989123407855654) (lf 86865311154204) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1826971) (lf 105559559241786) (lf 1826971) (lf 1826971)) (node (lf 3162371) (lf 116011630624824) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3506485) (lf 846774595607740424) (lf 1409359877)) (node (lf 88255274414894044227608610) (lf 954868685058244672) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115624304800) (lf 810734798238023710) (lf 106115624304800) (lf 106115624304800)) (node (lf 16577798375) (lf 950363984107126792) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3539297) (lf 846770197963816974) (lf 1138699)) (node (lf 10994736881380184383522) (lf 9150359758868735950864) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 12249124504285601153036) (lf 7600923341861002149928) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1648386740300103758) (lf 1098994317488193556) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 88520417992841) (lf 878301993096364056) (lf 129753110380592) (lf 88520417992841)) (node (lf 92487031301390908245950482) (lf 6715389545532692463640) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1777863) (lf 864790088797077556) (lf 1777863) (lf 1777863)) (node (lf 2039929) (lf 122606955462698) (lf 2039929) (lf 2039929))) (node (node (lf 10330573028832560988168) (lf 878301994170105896) (lf 1071960076548161574) (lf 10330573028832560988168)) (node (lf 35737953558569) (lf 1144006672784883740) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241755165) (lf 139646433230906) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 129756533588076) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 8707529812508821061644) (lf 11074183301)) (node (lf 1368103) (lf 954875284275494988) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 1116979577060016158) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712016103) (lf 1004400582834143244) (lf 16712016103) (lf 16712016103))) (node (node (lf 1155085) (lf 3162479) (lf 6567779561946705330196) (lf 1155085)) (node (lf 59926672416781) (lf 9150449830861283524624) (lf 59926672416781) (lf 59926672416781)) (node (lf 12322920488879339945998) (lf 954855486422417448) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1958121) (lf 129757338665068) (lf 1958121) (lf 1958121))) (node (node (lf 46730922074131) (lf 98966985670684) (lf 1099005863165591656) (lf 46730922074131)) (node (lf 64324987412501) (lf 819738701508034584) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901717) (lf 9371873829932193398836) (lf 8120901717) (lf 8120901717)) (node (lf 2056315) (lf 14160429104) (lf 2056315) (lf 2056315))) (node (node (lf 1946378251) (lf 94568939520044) (lf 9003074050948594499626) (lf 1946378251)) (node (lf 94300641436780481776877608) (lf 864791188308672540) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 876647) (lf 1116998268757999680) (lf 876647) (lf 876647)) (node (lf 3408153) (lf 1071972722945146948) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13356032135) (lf 3375437) (lf 8707601870102859120652) (lf 13356032135)) (node (lf 31338833174565) (lf 139646433230883) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259987013) (lf 9150539910550412492830) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 122605076348942) (lf 7449976939) (lf 7449976939))) (node (node (lf 918813498284261508) (lf 3449251) (lf 1044916484390191124) (lf 918813498284261508)) (node (lf 1062952877763625100) (lf 819738698689249304) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728595) (lf 9371765739143089799212) (lf 1728595) (lf 1728595)) (node (lf 8121131061) (lf 1044951123033391140) (lf 8121131061) (lf 8121131061))) (node (node (lf 117110136316053) (lf 136350381572124) (lf 1098968476816900132) (lf 117110136316053)) (node (lf 134702322458773) (lf 7822338305145354944536) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007709) (lf 900819987475267638) (lf 1007709) (lf 1007709)) (node (lf 140204578824383) (lf 116011094655026) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10551960982613777399830) (lf 1144013272338382900) (lf 1099008059235991600) (lf 10551960982613777399830)) (node (lf 1564735) (lf 1117002666804314140) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 1117004865827766348) (lf 1990851) (lf 1990851)) (node (lf 3522847) (lf 630578718380752904) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3211569) (lf 747672308155727880) (lf 1138823)) (node (lf 864779649745617040) (lf 116561319460922) (lf 1062957276816310340) (lf 864779649745617040)) (node (lf 140200551833759) (lf 756691605259616286) (lf 140200551833759) (lf 140200551833759)) (node (lf 15906676933) (lf 122606285029384) (lf 15906676933) (lf 15906676933))) (node (node (lf 92919001325701) (lf 3539287) (lf 1062952875548573708) (lf 92919001325701)) (node (lf 128104447402149) (lf 9150296708473952649232) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302214667) (lf 819747495050919976) (lf 5302214667) (lf 5302214667)) (node (lf 15906726093) (lf 116008409301012) (lf 15906726093) (lf 15906726093))) (node (node (lf 1187857) (lf 878301992559493136) (lf 93469226237994) (lf 1187857)) (node (lf 11215908654132547092496) (lf 6346436649659320827928) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9003002017000365523092) (lf 9371864818334892130348) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800631) (lf 950367284655325222) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671546503) (lf 89620801650718) (lf 103365233475622) (lf 10671546503)) (node (lf 105015642841255) (lf 1116979577059786780) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056395) (lf 1117002666804314170) (lf 2056395) (lf 2056395)) (node (lf 3260675) (lf 129756532932664) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 1062924286098341896) (lf 2483134469)) (node (lf 99517413531813) (lf 105559559266368) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 9371756724247253647390) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 1062965519663857672) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033271307) (lf 3309923) (lf 855787292823371790) (lf 5033271307)) (node (lf 15772000427) (lf 9150395787665754980368) (lf 15772000427) (lf 15772000427)) (node (lf 13758931085) (lf 9371810772940340330536) (lf 13758931085) (lf 13758931085)) (node (lf 1958123) (lf 116009886548010) (lf 1958123) (lf 1958123))) (node (node (lf 9731940489) (lf 900827138058944536) (lf 103366039699506) (lf 9731940489)) (node (lf 133602810945683) (lf 7822194189957278826520) (lf 133602810945683) (lf 133602810945683)) (node (lf 2023635) (lf 7822284277342989189172) (lf 2023635) (lf 2023635)) (node (lf 66528306077753) (lf 1004407181917274154) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88520954929289) (lf 92369916264488) (lf 855777391849898026) (lf 88520954929289)) (node (lf 66524279136297) (lf 864785690750451740) (lf 66524279136297) (lf 66524279136297)) (node (lf 794719) (lf 9150485886046581620800) (lf 794719) (lf 794719)) (node (lf 3162383) (lf 134154580099188) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3178821) (lf 801728703997820940) (lf 1105927)) (node (lf 10847144904496058220550) (lf 113262784675918) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412634141899923931268) (lf 9150449838557864919070) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835915945) (lf 950363984375562252) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 42333143965709) (lf 3342703) (lf 9002749779680795328532) (lf 42333143965709)) (node (lf 130303739125925) (lf 918813495263854608) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405532684431) (lf 1144006672785342504) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679219) (lf 950352990869733412) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190542357) (lf 107214597963804) (lf 8560036937906308562980) (lf 46731190542357)) (node (lf 64324987297813) (lf 954846689523875864) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288921) (lf 1116991671688233012) (lf 6510288921) (lf 6510288921)) (node (lf 17114816755) (lf 104459175182384) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671579275) (lf 1116987273641484332) (lf 104457765847088) (lf 10671579275)) (node (lf 34638576115755) (lf 1144014369366392860) (lf 34638576115755) (lf 34638576115755)) (node (lf 942147) (lf 9150503904843137646664) (lf 942147) (lf 942147)) (node (lf 3522841) (lf 1062977069569114216) (lf 3522841) (lf 3522841)))) (node (node (node (lf 22541666164743) (lf 3539277) (lf 846770197829599244) (lf 22541666164743)) (node (lf 26940786663433) (lf 1144050657881211000) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101532535098123534404) (lf 9372062969021915398174) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 8255266859) (lf 116011094360078) (lf 8255266859) (lf 8255266859))) (node (node (lf 918828891648401540) (lf 3391869) (lf 1062952876085444628) (lf 918828891648401540)) (node (lf 12819193999) (lf 918817891967795224) (lf 12819193999) (lf 12819193999)) (node (lf 679955) (lf 94564442914860) (lf 679955) (lf 679955)) (node (lf 112434528969722038816768052) (lf 1071972720797663268) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 954862087250813074) (lf 756694358199435294) (lf 103365099323428) (lf 954862087250813074)) (node (lf 1098977826827436180) (lf 927825092565123096) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 679963) (lf 9150503894947532996662) (lf 679963) (lf 679963)) (node (lf 1148555359906676926) (lf 1004407182454145074) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 88521357615247) (lf 878307492667850806) (lf 1098976173398360114) (lf 88521357615247)) (node (lf 35738356211743) (lf 1144026463994478620) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876069) (lf 1117005965339394126) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 8707493781512778776584) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155653) (lf 3227943) (lf 666607515399782408) (lf 155653)) (node (lf 8191210140627843104910) (lf 1116992774085738550) (lf 107764756545592) (lf 8191210140627843104910)) (node (lf 69823216705567) (lf 1117009263874179100) (lf 69823216705567) (lf 69823216705567)) (node (lf 7852630117) (lf 9372062998708729348180) (lf 7852630117) (lf 7852630117))) (node (node (lf 40134926082057) (lf 3539279) (lf 1062926485121531916) (lf 40134926082057)) (node (lf 31339370061861) (lf 9150269686876188377104) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490512009) (lf 7822194198753371848744) (lf 13490512009) (lf 13490512009)) (node (lf 16846282987) (lf 1071972719321268238) (lf 16846282987) (lf 16846282987))) (node (node (lf 43432789794823) (lf 3539325) (lf 90170691289124) (lf 43432789794823)) (node (lf 16040386703) (lf 1143997876691763224) (lf 16040386703) (lf 16040386703)) (node (lf 1744981) (lf 7600923344060025405484) (lf 1744981) (lf 1744981)) (node (lf 136905641074869) (lf 116009617195046) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 2080579607) (lf 819744752982736926) (lf 855787294299766820) (lf 2080579607)) (node (lf 31339772796951) (lf 9371900836136794882072) (lf 31339772796951) (lf 31339772796951)) (node (lf 1827037) (lf 954863183003811894) (lf 1827037) (lf 1827037)) (node (lf 1040449) (lf 1062972119552196658) (lf 1040449) (lf 1040449)))) (node (node (node (lf 1335435) (lf 3162419) (lf 74770549178376) (lf 1335435)) (node (lf 417827) (lf 139651063988282) (lf 1071986466303623276) (lf 417827)) (node (lf 4362592313) (lf 774706001218994206) (lf 4362592313) (lf 4362592313)) (node (lf 9003074085041038983332) (lf 116007603929096) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110512261243017) (lf 3539291) (lf 87970460073998) (lf 110512261243017)) (node (lf 1044928033423917192) (lf 7822176171160722800656) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1679437) (lf 9150404808059149271080) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 1004407180440879124) (lf 15906480301) (lf 15906480301))) (node (node (lf 1224988445433233416) (lf 107212048171024) (lf 1071950180540858410) (lf 1224988445433233416)) (node (lf 11215908654132547092496) (lf 7379454317788934766616) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 680007) (lf 9371900847131911159852) (lf 680007) (lf 680007)) (node (lf 16712130743) (lf 1071972720931880998) (lf 16712130743) (lf 16712130743))) (node (node (lf 31337759301653) (lf 1144021518340046878) (lf 103365233541158) (lf 31337759301653)) (node (lf 1107989974220161174) (lf 92362869375004) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510321741) (lf 113256140750906) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 134155384815672) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3326265) (lf 1062952875280138248) (lf 9463472261)) (node (lf 99517413499013) (lf 1144019869408149568) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 9150404802561591132190) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 1004384090159480844) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476770955) (lf 3309929) (lf 1098981672701820942) (lf 11476770955)) (node (lf 26941055131661) (lf 9371765723749927010320) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 7822338313941447966760) (lf 130305886822541) (lf 130305886822541)) (node (lf 2089199) (lf 10738098232) (lf 2089199) (lf 2089199))) (node (node (lf 3422724115) (lf 1144021517937393688) (lf 134151156957240) (lf 3422724115)) (node (lf 1089971177395601554) (lf 7379508360984463310872) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2023623) (lf 9371846808334429126708) (lf 2023623) (lf 2023623)) (node (lf 136905641238745) (lf 1062972119015325738) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 7969714099905612644488) (lf 94568939208748) (lf 1044928579018096682) (lf 7969714099905612644488)) (node (lf 66524279119913) (lf 1144008871808172060) (lf 66524279119913) (lf 66524279119913)) (node (lf 2089183) (lf 9371864829330008408128) (lf 2089183) (lf 2089183)) (node (lf 3522833) (lf 1062972120357503038) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 1062937482385784844) (lf 9597689991)) (node (lf 127005875314855) (lf 1117009266760155220) (lf 127005875314855) (lf 127005875314855)) (node (lf 6912811079) (lf 9371846796239801221150) (lf 6912811079) (lf 6912811079)) (node (lf 136904835899561) (lf 1099000914021089292) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 81000834017453136398098436) (lf 3277173) (lf 801722100888240148) (lf 81000834017453136398098436)) (node (lf 130304812884133) (lf 9371900831738748370960) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695945) (lf 810742497369554988) (lf 1695945) (lf 1695945)) (node (lf 16846315699) (lf 116009483042852) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980840614172431630340) (lf 112161125400604) (lf 8707628904894762926116) (lf 83418980840614172431630340)) (node (lf 134702859460787) (lf 864774697781821464) (lf 134702859460787) (lf 134702859460787)) (node (lf 16711885013) (lf 1116992771199549494) (lf 16711885013) (lf 16711885013)) (node (lf 1711434936395595868) (lf 127558314950704) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10478164980977407000588) (lf 107214463778868) (lf 107764756545584) (lf 10478164980977407000588)) (node (lf 11585104749883086422042) (lf 139646432919580) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1876163) (lf 1117002666804510792) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 1071986468652433516) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548883) (lf 3162411) (lf 87970057420808) (lf 548883)) (node (lf 106113677910169) (lf 1144021519950659638) (lf 134153036005432) (lf 106113677910169)) (node (lf 106115691372703) (lf 1144050653250650140) (lf 106115691372703) (lf 106115691372703)) (node (lf 7852564517) (lf 116009886015530) (lf 7852564517) (lf 7852564517))) (node (node (lf 79791760605869320014209030) (lf 3473749) (lf 855760899175546892) (lf 79791760605869320014209030)) (node (lf 57728185999397) (lf 864770297587531792) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595131529) (lf 6715425583125804515368) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 950350790772703252) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 3441023) (lf 1062939682751217700) (lf 9731956871)) (node (lf 130853293572238) (lf 6715326495137909162008) (lf 130853293572238) (lf 130853293572238)) (node (lf 102762089264516544363790356) (lf 9371810775139363586092) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1117027414004367540) (lf 122606687027238) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 3691241495) (lf 864780749256523806) (lf 1071960076413943844) (lf 3691241495)) (node (lf 34638307680295) (lf 756691601501437980) (lf 34638307680295) (lf 34638307680295)) (node (lf 1810587) (lf 1144014369366736950) (lf 1810587) (lf 1810587)) (node (lf 991297) (lf 14966816824) (lf 991297) (lf 991297)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 1062924286098276360) (lf 7158066364012550996100)) (node (lf 1466531) (lf 918841539252813888) (lf 1466531) (lf 1466531)) (node (lf 106115691421857) (lf 9150359766565317345310) (lf 106115691421857) (lf 106115691421857)) (node (lf 7449927751) (lf 122604673761288) (lf 7449927751) (lf 7449927751))) (node (node (lf 7379454317793297612932) (lf 3440993) (lf 846766899428884494) (lf 7379454317793297612932)) (node (lf 32438613270539) (lf 6715389541134645952528) (lf 32438613270539) (lf 32438613270539)) (node (lf 59928551661581) (lf 1116985074618155048) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438291535) (lf 1062965520469164052) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 79724190736521) (lf 774708756306296856) (lf 12617777200) (lf 79724190736521)) (node (lf 63225878470707) (lf 9150341748868272947224) (lf 63225878470707) (lf 63225878470707)) (node (lf 103367511432038938879508502) (lf 819754094670823476) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114783927) (lf 122606955397162) (lf 17114783927) (lf 17114783927))) (node (node (lf 10330573011789929414664) (lf 810740296400142376) (lf 882808892198256678) (lf 10330573011789929414664)) (node (lf 31339772813353) (lf 954855485616750620) (lf 31339772813353) (lf 31339772813353)) (node (lf 761941) (lf 1117009263874179130) (lf 761941) (lf 761941)) (node (lf 3293449) (lf 116011631607876) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3473723) (lf 846754804666581004) (lf 10000375941)) (node (lf 8412490009117514285188) (lf 109964249792584) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 918821190502924318) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751456828358694338600) (lf 950352989259120652) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476885643) (lf 3244397) (lf 103364831641620) (lf 11476885643)) (node (lf 59926403964941) (lf 7527136352371890192400) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197556239) (lf 927833888658145320) (lf 61028197556239) (lf 61028197556239)) (node (lf 17114718415) (lf 122608298491966) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013707411) (lf 107213658325020) (lf 129754989854828) (lf 12013707411)) (node (lf 64325255864371) (lf 9371756720948718764056) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777753) (lf 9371864822732938641460) (lf 1777753) (lf 1777753)) (node (lf 1121531563521933528) (lf 97862105317424) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 972865490711117960) (lf 954857689941966892) (lf 1062952877561839658) (lf 972865490711117960)) (node (lf 66524816023577) (lf 1116991671687872540) (lf 66524816023577) (lf 66524816023577)) (node (lf 876645) (lf 954868680561950784) (lf 876645) (lf 876645)) (node (lf 3277077) (lf 1044957722250641476) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3457353) (lf 738667307924226060) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 136350381572192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503843527) (lf 927828391100006430) (lf 15503843527) (lf 15503843527)) (node (lf 136904835670185) (lf 1004392886386851854) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 112711552868493) (lf 3375481) (lf 846774596413046804) (lf 112711552868493)) (node (lf 1062952877763674276) (lf 711652306021744664) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1679505) (lf 7822239236948668891180) (lf 1679505) (lf 1679505)) (node (lf 7852679253) (lf 950363985986175012) (lf 7852679253) (lf 7852679253))) (node (node (lf 117110136283283) (lf 6442737692) (lf 855774093315014692) (lf 117110136283283)) (node (lf 103915996881045) (lf 900803494800850968) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711884953) (lf 864791190456238134) (lf 16711884953) (lf 16711884953)) (node (lf 8523735103) (lf 134155384815664) (lf 8523735103) (lf 8523735103))) (node (node (lf 1279072873654419468) (lf 98966986031156) (lf 134153036005424) (lf 1279072873654419468)) (node (lf 12886450348) (lf 1116998268757737500) (lf 12886450348) (lf 12886450348)) (node (lf 1892547) (lf 954875277631717452) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 5460866824533992112136) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 1098966279136378888) (lf 1204357)) (node (lf 88521290481808) (lf 112163272884282) (lf 1071961177536184382) (lf 88521290481808)) (node (lf 140200686117023) (lf 756691602709479454) (lf 140200686117023) (lf 140200686117023)) (node (lf 15638241477) (lf 1004380791356112904) (lf 15638241477) (lf 15638241477))) (node (node (lf 92919001325703) (lf 3408215) (lf 1098955282677432332) (lf 92919001325703)) (node (lf 57727649128457) (lf 1143993478645252112) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663051) (lf 810740298346299432) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 116008409235476) (lf 7315693613) (lf 7315693613))) (node (node (lf 10671480967) (lf 878288798419763216) (lf 103365234393126) (lf 10671480967)) (node (lf 26941055115281) (lf 711652310450946072) (lf 26941055115281) (lf 26941055115281)) (node (lf 8117540287063797563540) (lf 7822338316140471222316) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 122608164323366) (lf 2023543) (lf 2023543))) (node (node (lf 12282175639) (lf 918841536971112478) (lf 9003074047650059616292) (lf 12282175639)) (node (lf 93696104730989123407855638) (lf 864777994168942620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728715) (lf 1116998268757737530) (lf 1728715) (lf 1728715)) (node (lf 3187075) (lf 122608700391480) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3522869) (lf 103363220275208) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 954870336271843392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953567392) (lf 7822230222052832739358) (lf 12953567392) (lf 12953567392)) (node (lf 15638257863) (lf 1004407179635572744) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 3162467) (lf 103363622862862) (lf 1006739467)) (node (lf 10994736873683535806474) (lf 9371720687753653223440) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12249124504285601103884) (lf 7822284270745919422504) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1648386740300070990) (lf 116009483894820) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 9731956873) (lf 107212584730648) (lf 130852622024752) (lf 9731956873)) (node (lf 92487031319405306755432466) (lf 774702702684110872) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2023641) (lf 98962489425972) (lf 2023641) (lf 2023641)) (node (lf 66528440393785) (lf 116011094589482) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10330573028832560971784) (lf 107213658472488) (lf 1098981674312433702) (lf 10330573028832560971784)) (node (lf 35737953558553) (lf 810742494416699420) (lf 35737953558553) (lf 35737953558553)) (node (lf 761885) (lf 1144050653250650170) (lf 761885) (lf 761885)) (node (lf 3260685) (lf 129757338894444) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 738678309214519308) (lf 13221666949)) (node (lf 30239321546759) (lf 112161125564492) (lf 30239321546759) (lf 30239321546759)) (node (lf 117111747289221) (lf 1144001175226892318) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257865) (lf 122604942196748) (lf 15638257865) (lf 15638257865))) (node (node (lf 15944059559947) (lf 3211631) (lf 738671706507608084) (lf 15944059559947)) (node (lf 59926403915789) (lf 9371810759746200797200) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322920488879339913230) (lf 9150539916047970631720) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1941737) (lf 130856850292846) (lf 1941737) (lf 1941737))) (node (node (lf 46731190509587) (lf 98960543219740) (lf 747687701318516772) (lf 46731190509587)) (node (lf 31339638464533) (lf 9150404799263056248856) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385241) (lf 954862083492184116) (lf 5973385241) (lf 5973385241)) (node (lf 1040507) (lf 14965735472) (lf 1040507) (lf 1040507))) (node (node (lf 3959660571) (lf 94564442988588) (lf 97860293378096) (lf 3959660571)) (node (lf 94300641436780481776877592) (lf 954863182198259740) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 942183) (lf 1144019866924875840) (lf 942183) (lf 942183)) (node (lf 3424537) (lf 1071979320014913604) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7305658333200028598407) (lf 3391821) (lf 846767998806310924) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 139648916504672) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 9371900839435329765406) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 950357387439915022) (lf 7315742795) (lf 7315742795))) (node (node (lf 7527046280383705464964) (lf 3187075) (lf 1098959680723943444) (lf 7527046280383705464964)) (node (lf 12819194023) (lf 83566776254488) (lf 12819194023) (lf 12819194023)) (node (lf 696403) (lf 864785690750566444) (lf 696403) (lf 696403)) (node (lf 66528305913909) (lf 1044957720103157796) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 117110136283269) (lf 136352529055772) (lf 801730897383931940) (lf 117110136283269)) (node (lf 846776247694688404) (lf 918817893310365720) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 761883) (lf 9150485880549023481910) (lf 761883) (lf 761883)) (node (lf 140204310388927) (lf 122608164421682) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10551960982613777399822) (lf 1144021519816441908) (lf 103366038847538) (lf 10551960982613777399822)) (node (lf 35738356244535) (lf 1144024264971190300) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990819) (lf 1144026463994642508) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 846753704886501384) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3244337) (lf 747672308692598792) (lf 1204359)) (node (lf 105563922038928) (lf 10939531322) (lf 1071964476071067716) (lf 105563922038928)) (node (lf 17114325151) (lf 9150341752166807830558) (lf 17114325151) (lf 17114325151)) (node (lf 15906676901) (lf 950349690455752712) (lf 15906676901) (lf 15906676901))) (node (node (lf 110511187370117) (lf 3359067) (lf 1071960074803331084) (lf 110511187370117)) (node (lf 128104447402121) (lf 9371657637358869921808) (lf 128104447402121) (lf 128104447402121)) (node (lf 99740291179273090748661770) (lf 7084369471799921393704) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726061) (lf 122605479067668) (lf 15906726061) (lf 15906726061))) (node (node (lf 9346855575561) (lf 89619861815312) (lf 103365502828586) (lf 9346855575561)) (node (lf 1369129474381414440) (lf 6641584554839210524696) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 729171) (lf 927836087681400876) (lf 729171) (lf 729171)) (node (lf 7986798647) (lf 1004410480183771174) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282224791) (lf 107212987695134) (lf 855775192826642470) (lf 12282224791)) (node (lf 105015642742935) (lf 1144001175226662940) (lf 105015642742935) (lf 105015642742935)) (node (lf 1663131) (lf 1144024264971190330) (lf 1663131) (lf 1663131)) (node (lf 3285391) (lf 129757338239032) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3506487) (lf 1098953083654176776) (lf 4630618117)) (node (lf 95119098552453) (lf 107215269396544) (lf 95119098552453) (lf 95119098552453)) (node (lf 614467) (lf 819741997492781086) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 1062972116733624328) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885804043) (lf 3342691) (lf 882808890587643918) (lf 2885804043)) (node (lf 15771984011) (lf 9371756716550672252944) (lf 15771984011) (lf 15771984011)) (node (lf 15906611405) (lf 7822320299542938452008) (lf 15906611405) (lf 15906611405)) (node (lf 17114718439) (lf 122606956314666) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715085) (lf 89620398997528) (lf 12617777208) (lf 10805715085)) (node (lf 133602945163411) (lf 774702705234247704) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728663) (lf 864790090944610356) (lf 1728663) (lf 1728663)) (node (lf 66528305946681) (lf 950367284923760682) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 88520954912905) (lf 107213658783784) (lf 1062942977795948586) (lf 88520954912905)) (node (lf 66524279136281) (lf 918828887084204060) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 9371846814931498893376) (lf 778319) (lf 778319)) (node (lf 3293455) (lf 134155385405556) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 87970325921804) (lf 1006706695)) (node (lf 88859811120682653817520134) (lf 1117005970372755534) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670170696942895236) (lf 9371810767442782191646) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712016101) (lf 1004407179904008204) (lf 16712016101) (lf 16712016101))) (node (node (lf 42334217707533) (lf 3482023) (lf 846767999343181844) (lf 42334217707533)) (node (lf 103915460059277) (lf 9150503874056812068880) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781650092016033906830) (lf 9372062974519473537064) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 1004396186398179364) (lf 16846332147) (lf 16846332147))) (node (node (lf 46730922074117) (lf 10939219996) (lf 765702099828031524) (lf 46730922074117)) (node (lf 11363716797751741530132) (lf 83569326637080) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8120901705) (lf 1144013269855109172) (lf 8120901705) (lf 8120901705)) (node (lf 17114816747) (lf 116011227922480) (lf 17114816747) (lf 17114816747))) (node (node (lf 86871821664394) (lf 1116999921515298860) (lf 127550328602672) (lf 86871821664394)) (node (lf 32439015923739) (lf 105557411708956) (lf 32439015923739) (lf 32439015923739)) (node (lf 106994141370981130044981282) (lf 9371864833728054919240) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 1062977070374420584) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40134925950983) (lf 3359055) (lf 7010528436916257636364) (lf 40134925950983)) (node (lf 57727649128487) (lf 6346364587667236257808) (lf 57727649128487) (lf 57727649128487)) (node (lf 12101460469257547055112) (lf 6641602578033813061672) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7181262891) (lf 122608164126734) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171471) (lf 3416479) (lf 1098981673104474132) (lf 1171471)) (node (lf 16040583339) (lf 927825091356753944) (lf 16040583339) (lf 16040583339)) (node (lf 1745107) (lf 1116987273641410604) (lf 1745107) (lf 1745107)) (node (lf 136905641320661) (lf 1071979317867429924) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7822230218758660702340) (lf 878294296917508126) (lf 855774093315080228) (lf 7822230218758660702340)) (node (lf 1098981675319459988) (lf 9150512885654113337368) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1007691) (lf 9371864823832450269238) (lf 1007691) (lf 1007691)) (node (lf 1148553160883421374) (lf 950367285460631602) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 105014166282391) (lf 900827140072210486) (lf 855787295239290930) (lf 105014166282391)) (node (lf 69823350956087) (lf 113256140750876) (lf 69823350956087) (lf 69823350956087)) (node (lf 7315726437) (lf 1144027563506270286) (lf 7315726437) (lf 7315726437)) (node (lf 3309861) (lf 8781280757807751200776) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90119) (lf 3260711) (lf 846758102933078024) (lf 90119)) (node (lf 8191210140627843072142) (lf 1116992771199623222) (lf 127555966140472) (lf 8191210140627843072142)) (node (lf 69823216672799) (lf 1144030862041055260) (lf 69823216672799) (lf 69823216672799)) (node (lf 7315693637) (lf 1144050653250650208) (lf 7315693637) (lf 7315693637))) (node (node (lf 79790579942186610048679940) (lf 3375445) (lf 846774595876175884) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 9371630615761105649680) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147913) (lf 774711501327269928) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 122606285127700) (lf 16040943819) (lf 16040943819))) (node (node (lf 9961376916589078724614) (lf 3359103) (lf 90170691354660) (lf 9961376916589078724614)) (node (lf 16040583311) (lf 6198817661073102192664) (lf 16040583311) (lf 16040583311)) (node (lf 64327672045637) (lf 7822284272944942678060) (lf 64327672045637) (lf 64327672045637)) (node (lf 134705544077493) (lf 122606686961702) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3691192343) (lf 878301993499017246) (lf 882808892064038948) (lf 3691192343)) (node (lf 65424767508531) (lf 1116976278525444120) (lf 65424767508531) (lf 65424767508531)) (node (lf 1810643) (lf 9150539923744552026166) (lf 1810643) (lf 1810643)) (node (lf 8523817057) (lf 1071972721737187378) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1597579) (lf 3195187) (lf 103363220209672) (lf 1597579)) (node (lf 1351843) (lf 900825489529700416) (lf 1099008064067895404) (lf 1351843)) (node (lf 4362592305) (lf 7527046288075924013086) (lf 4362592305) (lf 4362592305)) (node (lf 1892455) (lf 122604673695752) (lf 1892455) (lf 1892455))) (node (node (lf 6198790635083801870468) (lf 3318163) (lf 103364831592462) (lf 6198790635083801870468)) (node (lf 127554691580040) (lf 756683908678221840) (lf 127554691580040) (lf 127554691580040)) (node (lf 42336231399437) (lf 9371765736944066543656) (lf 42336231399437) (lf 42336231399437)) (node (lf 1067481769849749676) (lf 950367283447365652) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1225005488064806924) (lf 1116982327450206224) (lf 1098971778305130538) (lf 1225005488064806924)) (node (lf 1466419) (lf 7527028270378879615000) (lf 1466419) (lf 1466419)) (node (lf 679959) (lf 1116987273641721900) (lf 679959) (lf 679959)) (node (lf 17114783987) (lf 1098994318696153126) (lf 17114783987) (lf 17114783987))) (node (node (lf 31337759301641) (lf 774711505823563816) (lf 855775192826708006) (lf 31337759301641)) (node (lf 1107986125593821334) (lf 864783491727163420) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 794717) (lf 1117005965339246650) (lf 794717) (lf 794717)) (node (lf 3178761) (lf 104466221785150) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 1071960074534895624) (lf 10000343173)) (node (lf 125906229502117) (lf 1144019866924638272) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 9371765731446508404766) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196222757368004680) (lf 87970326142988) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 13624254603) (lf 3342697) (lf 9002866869972572291086) (lf 13624254603)) (node (lf 59926672416811) (lf 79171280125968) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854107422429315212) (lf 918826689403387944) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958095) (lf 14161281080) (lf 1958095) (lf 1958095))) (node (node (lf 82814444134824463330082835) (lf 89620801110044) (lf 104466222415934) (lf 82814444134824463330082835)) (node (lf 1482805) (lf 7822230218754297856024) (lf 1482805) (lf 1482805)) (node (lf 1630359) (lf 7822338320538517733428) (lf 1630359) (lf 1630359)) (node (lf 1121531563521933528) (lf 1071972721200316458) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 972865490711134356) (lf 107213926907948) (lf 1062942977796014122) (lf 972865490711134356)) (node (lf 66524279119897) (lf 864790088797028380) (lf 66524279119897) (lf 66524279119897)) (node (lf 1826975) (lf 927847082797678656) (lf 1826975) (lf 1826975)) (node (lf 3424531) (lf 1071972722542493758) (lf 3424531) (lf 3424531)))) (node (node (node (lf 10134560903) (lf 3375433) (lf 1071944681640542220) (lf 10134560903)) (node (lf 12282290311) (lf 1117009268907638868) (lf 12282290311) (lf 12282290311)) (node (lf 4899528711) (lf 918821191845249054) (lf 4899528711) (lf 4899528711)) (node (lf 16712016073) (lf 950340894765252622) (lf 16712016073) (lf 16712016073))) (node (node (lf 95117487743115) (lf 3309941) (lf 103364025516052) (lf 95117487743115)) (node (lf 130303739076749) (lf 1116971880478933008) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695889) (lf 9371756731943835041836) (lf 1695889) (lf 1695889)) (node (lf 9224480056519836713138) (lf 122606552809508) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980840616371454885892) (lf 112163272884252) (lf 9002776810074652622884) (lf 83418980840616371454885892)) (node (lf 99517816152213) (lf 9150449835259330035736) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564368537) (lf 1144014369366425654) (lf 14564368537) (lf 14564368537)) (node (lf 2089087) (lf 129756532932656) (lf 2089087) (lf 2089087))) (node (node (lf 1279072873654468628) (lf 864790095440904244) (lf 127555966140464) (lf 1279072873654468628)) (node (lf 94905178124557991190806554) (lf 900825483422728220) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876131) (lf 1144024264971386952) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 1099008065611399276) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 87970057486344) (lf 77978150488493595035746308)) (node (lf 106113677910161) (lf 105564055535674) (lf 1062977062656868408) (lf 106113677910161)) (node (lf 140200686117047) (lf 6346436652957855711262) (lf 140200686117047) (lf 140200686117047)) (node (lf 6778560549) (lf 14966816851) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760605869320014209028) (lf 3490133) (lf 1044912086343680012) (lf 79791760605869320014209028)) (node (lf 57727112224777) (lf 918813493921284112) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638143177) (lf 7084360464600666636328) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023324234301610) (lf 1004393986301149204) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671497359) (lf 3506559) (lf 765703206855852070) (lf 10671497359)) (node (lf 130854635782286) (lf 711652307900809240) (lf 130854635782286) (lf 130854635782286)) (node (lf 102762974726248130400632852) (lf 900814489917128748) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9150688575524852891828) (lf 103365233762342) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10268893331) (lf 878307491057238046) (lf 1098981674178215972) (lf 10268893331)) (node (lf 65424633258023) (lf 774706000279355420) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827019) (lf 9372062982216054931510) (lf 1827019) (lf 1827019)) (node (lf 794689) (lf 116011227922488) (lf 794689) (lf 794689)))) (node (node (node (lf 1089541) (lf 3391797) (lf 1071931485487235080) (lf 1089541)) (node (lf 1351717) (lf 927847087293972544) (lf 1351717) (lf 1351717)) (node (lf 106115624304800) (lf 9371720695450234617886) (lf 106115624304800) (lf 106115624304800)) (node (lf 7449927719) (lf 116011094310920) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454317793767399558) (lf 3490145) (lf 846767998940528654) (lf 7379454317793767399558)) (node (lf 58827831877675) (lf 7084324422609508073488) (lf 58827831877675) (lf 58827831877675)) (node (lf 12249124504285601153092) (lf 1144006672785031208) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1648386740300103782) (lf 1062972117538930708) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 88520417992845) (lf 878296495538143256) (lf 107762877497392) (lf 88520417992845)) (node (lf 92484965266054652776169490) (lf 9371702677753190219800) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1777875) (lf 9150404814656219037748) (lf 1777875) (lf 1777875)) (node (lf 16577781943) (lf 950357389318963242) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573028832560988180) (lf 878300894658461736) (lf 1044938478783889446) (lf 10330573028832560988180)) (node (lf 31339772813337) (lf 92365419511836) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241820701) (lf 1144030862041055290) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 127557510332520) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3506491) (lf 720657313635139596) (lf 11074117765)) (node (lf 8412526037914533249156) (lf 1144024269602144328) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943859833552900) (lf 954849988058759198) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196222757367775272) (lf 1004396184787566604) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 13624500363) (lf 3309933) (lf 6272631656766815633428) (lf 13624500363)) (node (lf 26941055082509) (lf 7822284257551779889168) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920488879339946054) (lf 9150512894450206359592) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040960233) (lf 122608701145156) (lf 16040960233) (lf 16040960233))) (node (node (lf 7748434236364146507923) (lf 94568939094044) (lf 130854501482606) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 7084369463003828371480) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288981) (lf 927840485727911988) (lf 6510288981) (lf 6510288981)) (node (lf 136905708339416) (lf 116010422517808) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1269787) (lf 954870334929666092) (lf 1071960076816597034) (lf 1269787)) (node (lf 66524279021593) (lf 1144013269854748700) (lf 66524279021593) (lf 66524279021593)) (node (lf 942181) (lf 9150539929242110165056) (lf 942181) (lf 942181)) (node (lf 3326229) (lf 1062965523690389572) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355835527) (lf 3244363) (lf 846766899294666764) (lf 13355835527)) (node (lf 1384489) (lf 136347495694403) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 9371873817837565493278) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150634525732254580904) (lf 950350790370050062) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 112711552835717) (lf 3408249) (lf 9002812830075578630164) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 756688302966538264) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1646737) (lf 819749696624312364) (lf 1646737) (lf 1646737)) (node (lf 64329148440629) (lf 1004407181514620964) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 99516071190661) (lf 10939531292) (lf 1044925280483147812) (lf 99516071190661)) (node (lf 134702859460773) (lf 9150485864056349065240) (lf 134702859460773) (lf 134702859460773)) (node (lf 1117012018828214424) (lf 9150449851752004452406) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 115457101795695841518534718) (lf 116010422566962) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1302559) (lf 107214464090164) (lf 1062953972912341040) (lf 1302559)) (node (lf 12685050028) (lf 1144019866924613660) (lf 12685050028) (lf 12685050028)) (node (lf 1990891) (lf 9150539935839179931724) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 720652915320127496) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 738665109437841416) (lf 1335429)) (node (lf 105563922088088) (lf 113260637044794) (lf 1098982775300456510) (lf 105563922088088)) (node (lf 12819292319) (lf 7084306415907579953182) (lf 12819292319) (lf 12819292319)) (node (lf 15638241445) (lf 950340894362599432) (lf 15638241445) (lf 15638241445))) (node (node (lf 84122371432581) (lf 3424599) (lf 882808890453426188) (lf 84122371432581)) (node (lf 57728185999369) (lf 711647909854298128) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302231115) (lf 9150395800859894513704) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 122605479002132) (lf 7315497005) (lf 7315497005))) (node (node (lf 13892837519) (lf 810737552788455440) (lf 93469226172458) (lf 13892837519)) (node (lf 35737416605713) (lf 9150296712871999160344) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002018649834406036) (lf 918828888426643500) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147447) (lf 950363986120392742) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671546515) (lf 927831144039825438) (lf 846770199574429734) (lf 10671546515)) (node (lf 93696104730989123407757334) (lf 954849988058529820) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056403) (lf 1144019866924613690) (lf 2056403) (lf 2056403)) (node (lf 3227907) (lf 127557509644344) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 855758700152291336) (lf 4630585349)) (node (lf 88255274414891845003001860) (lf 105559559241763) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953551008) (lf 810734800788160542) (lf 12953551008) (lf 12953551008)) (node (lf 15638257831) (lf 950367282642059272) (lf 15638257831) (lf 15638257831))) (node (node (lf 1812045835) (lf 3195235) (lf 103363622928398) (lf 1812045835)) (node (lf 90068884532266470469812234) (lf 7527082309176361648144) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13758980237) (lf 864783493874843688) (lf 13758980237) (lf 13758980237)) (node (lf 17114718443) (lf 122606553661476) (lf 17114718443) (lf 17114718443))) (node (node (lf 10805715087) (lf 864780748853870616) (lf 134151156957232) (lf 10805715087)) (node (lf 100617462112403) (lf 7084324427007554584600) (lf 100617462112403) (lf 100617462112403)) (node (lf 1777815) (lf 1116991671687921716) (lf 1777815) (lf 1777815)) (node (lf 8121131113) (lf 122608164356138) (lf 8121131113) (lf 8121131113))) (node (node (lf 88520954929301) (lf 864783498371137576) (lf 93462246850602) (lf 88520954929301)) (node (lf 66524816023607) (lf 819749693805658140) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832804045) (lf 7822320312737077985344) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 130856045215854) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221798021) (lf 3408193) (lf 765699906978791436) (lf 13221798021)) (node (lf 10846928731713944436742) (lf 112163273048140) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8412670172896167502018) (lf 7822284265248361283614) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257833) (lf 116011094343692) (lf 15638257833) (lf 15638257833))) (node (node (lf 15944059559941) (lf 3244399) (lf 846766899831537684) (lf 15944059559941)) (node (lf 103915460059301) (lf 7822320286348798918672) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893165199) (lf 9371900844932887904296) (lf 13893165199) (lf 13893165199)) (node (lf 15973843176) (lf 950350791846445092) (lf 15973843176) (lf 15973843176))) (node (node (lf 15944596496389) (lf 107214463729692) (lf 747687701855387684) (lf 15944596496389)) (node (lf 64325255864357) (lf 9371765728147973521432) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288969) (lf 9150539922645040398388) (lf 6510288969) (lf 6510288969)) (node (lf 1007675) (lf 14161510448) (lf 1007675) (lf 1007675))) (node (node (lf 3959676955) (lf 107213927219244) (lf 103366038798384) (lf 3959676955)) (node (lf 94300641405253634983526424) (lf 100062001020956) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 942187) (lf 9372062987713613070400) (lf 942187) (lf 942187)) (node (lf 3473689) (lf 1098994320709419076) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1122313) (lf 3440973) (lf 7010510422517748121612) (lf 1122313)) (node (lf 57727112241189) (lf 139646433230915) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166948361) (lf 1116979577060327454) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742763) (lf 116008006647822) (lf 7315742763) (lf 7315742763))) (node (node (lf 918828891648401546) (lf 3219847) (lf 855787293226024980) (lf 918828891648401546)) (node (lf 11476983951) (lf 864774695634042904) (lf 11476983951) (lf 11476983951)) (node (lf 680003) (lf 918828887084318764) (lf 680003) (lf 680003)) (node (lf 7852564565) (lf 1062965521542905892) (lf 7852564565) (lf 7852564565))) (node (node (lf 810731505810817156) (lf 139648916504604) (lf 846774597486788644) (lf 810731505810817156)) (node (lf 1098981675319574692) (lf 9150503878454858579992) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 778267) (lf 9371846809433940754486) (lf 778267) (lf 778267)) (node (lf 1148555360443678942) (lf 855781791305809970) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10551960982613777367054) (lf 107214597996598) (lf 855781789896474674) (lf 10551960982613777367054)) (node (lf 35738356244511) (lf 112156629106716) (lf 35738356244511) (lf 35738356244511)) (node (lf 1597603) (lf 9372062994310682837068) (lf 1597603) (lf 1597603)) (node (lf 3195173) (lf 7010393326728413020168) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335431) (lf 3260721) (lf 846767998537875464) (lf 1335431)) (node (lf 303139) (lf 13087014970) (lf 1062977068025610344) (lf 303139)) (node (lf 1144019871287656606) (lf 9371702681051725103134) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16443547845) (lf 1004392885984198664) (lf 16443547845) (lf 16443547845))) (node (node (lf 92919001391241) (lf 3391835) (lf 1098981672567603212) (lf 92919001391241)) (node (lf 128104447385737) (lf 6641584550441164013584) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772262603) (lf 7527091329569755938856) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 116011094409236) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26939175854093) (lf 107212047859728) (lf 882798996190953514) (lf 26939175854093)) (node (lf 1369121227708629008) (lf 6715371531134182948888) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 729159) (lf 9371873825534146887724) (lf 729159) (lf 729159)) (node (lf 16712130803) (lf 1044951123167608870) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 1116982328389730334) (lf 1044926379994775590) (lf 12282159239)) (node (lf 135802505322663) (lf 774711497837576220) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056347) (lf 112156629106746) (lf 2056347) (lf 2056347)) (node (lf 3293443) (lf 130856044576824) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3178809) (lf 855787292420718600) (lf 2483200005)) (node (lf 125905692598437) (lf 1116998271643877440) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 7084369466302363254814) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 1071972718918615048) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033517067) (lf 3178857) (lf 1044938477173276686) (lf 5033517067)) (node (lf 1053936882281627786) (lf 819734300911386640) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14832738445) (lf 900812290893873192) (lf 14832738445) (lf 14832738445)) (node (lf 16040911055) (lf 10738098224) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715081) (lf 107212585041944) (lf 104464342564920) (lf 10805715081)) (node (lf 1089971177462849698) (lf 9150359763266782461976) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1827015) (lf 9150449850652492824628) (lf 1827015) (lf 1827015)) (node (lf 8121032761) (lf 1004410480452206634) (lf 8121032761) (lf 8121032761))) (node (node (lf 119307280490633) (lf 1144021519011135528) (lf 1098971775351783466) (lf 119307280490633)) (node (lf 35737953542185) (lf 954857684640038940) (lf 35737953542185) (lf 35737953542185)) (node (lf 1040479) (lf 7822338327135587500096) (lf 1040479) (lf 1040479)) (node (lf 3375377) (lf 1004410481794383934) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 103364831576076) (lf 2617319431)) (node (lf 12282306727) (lf 1144027568137027662) (lf 12282306727) (lf 12282306727)) (node (lf 8412670172895966150788) (lf 7822320294045380313118) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241481) (lf 1004410478438940684) (lf 15638241481) (lf 15638241481))) (node (node (lf 42334217805837) (lf 3178869) (lf 765693303735009300) (lf 42334217805837)) (node (lf 130304812884139) (lf 9371864802941729341456) (lf 130304812884139) (lf 130304812884139)) (node (lf 13893214409) (lf 7084360466799689891884) (lf 13893214409) (lf 13893214409)) (node (lf 16443662515) (lf 122606552743972) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801155093) (lf 13086703644) (lf 765702100364902436) (lf 46732801155093)) (node (lf 11363716797751741415444) (lf 1116976278525132824) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 5973286937) (lf 9372062981116543303732) (lf 5973286937) (lf 5973286937)) (node (lf 139654823035114) (lf 122608297689136) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 15944730714125) (lf 1144008874291871788) (lf 129749620293680) (lf 15944730714125)) (node (lf 67623924949035) (lf 116553870163996) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892581) (lf 927851480844189768) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 1071984268823871592) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541666230281) (lf 3408207) (lf 8707628891700623392780) (lf 22541666230281)) (node (lf 31338833174537) (lf 7084234350616960499728) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101532535098123534344) (lf 6715389554328785485864) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040960235) (lf 950363984509779982) (lf 16040960235) (lf 16040960235))) (node (node (lf 43431850270727) (lf 3441021) (lf 9003056024455457079316) (lf 43431850270727)) (node (lf 16040419471) (lf 954846689523630104) (lf 16040419471) (lf 16040419471)) (node (lf 1728707) (lf 1144008871808286764) (lf 1728707) (lf 1728707)) (node (lf 136905641320629) (lf 1098994318561935396) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 954862087049461892) (lf 774708756708950046) (lf 1044925280483213348) (lf 954862087049461892)) (node (lf 1499191) (lf 9371873814539030609944) (lf 1499191) (lf 1499191)) (node (lf 614427) (lf 927841585239539766) (lf 614427) (lf 614427)) (node (lf 9408965512754617893054) (lf 1004410480989077554) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 105014166282383) (lf 918841538581725238) (lf 1098981675117740082) (lf 105014166282383)) (node (lf 69823350956063) (lf 1117005965339246620) (lf 69823350956063) (lf 69823350956063)) (node (lf 7852597349) (lf 9372062995410194464846) (lf 7852597349) (lf 7852597349)) (node (lf 3326245) (lf 846754804398145544) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p39166 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ba992c1d503cd4c7e0f3930fa62e1f4a922c1d1030a4c3c0f94c83a48a06ba63ec185267102c62e2841d0d8a1df2057c0af002202c2607c65d264926a6321874e8fe31fc464349a78dfe1c0c2fc47f1a63e4cfc64587210b8a269c3be84150fe2303a4d3d33f1916320464187210b8a1ba44d389a90fe2303c20a820d173e321c3bc8b1b0b6a075436e855b265a321438093508fe32e7c64081d7265e31f464287050fe131f699f8c8b190216d40eb86e9190e153c63f816302b631f458d86ff0e064ca2997c5b50dd215342b6856516363214996c15b18ff13d499647f1a67e322c64087570e42171499789a7135231f43f887790b161b749aa8c7f267a1d3c9abc6130e214d561bf840126a91fc60eb85c107e6103c63f922d06521fc40e688b1109d320e6418c86a6ab0d1c19f9353865247f2641c78f19064cbc21b53518d6e4d3e35e85f8a69b15b40e3534b875e0e529a4c90911514d1e2e3840d033a080a991c56d2645076e0ed810904014cce2aa84f526654d1639293438ad2199c3a749079212241a9a0c11d03c94cbe9978c850e0a0fba99fc783190d4cf639286fd0aca103c3a787790efa18c42cf9320a677075c3ab85c1031a0ca420083e1109223f43f581f291f723f447d53398b820fdc0eb81f2a66f0dc41f74889890221a644488fd10d14c9e2b69326911723cc445532f990e4cbc3c18c8aa66b23f448553338a1e06bc998c88911fa1f4a997cb9f190207542d784f50dd20fbc37f870326522c6c2aa815b265b143c995c88b11e61f840f353298e42269c4d4856d264a1d3a993c20d0322071a992c7210b8a194c2fc875d0d6e1dda991c195038d4c8627e87010d0e17e298fc78f19054c7645887f0a6370fcc0f95319a49a079a98bc8fd0fbd4c563f4890910a94c4e0ca872d07494c460e8923d261f079c986c7e912121f72985c72126131c14983c5650e954c162ad85c8846b010c11a53038b6e114428a48018112200447a87a68c7f18fc31e854aa6031cb43bc52ff8bfe1cdc3244073845218fc03952e584564b9297ec04d01f14bee3048698a5f30aec2fc47d991621f6297bc0c501e14bd6213831ca5e71f6c3fa480f901e23dc40d8320a5e3187c2888712a5df1fdc47b881b063d4bb611580c505ba0afa975c21f07b60b2c94a4805900a1db447588d70d5d4ba62528698a5cf15a43a552e58d06031417082bea52f4a5c3fb52cf871218bc96752e38c321a9a07dc73f0c91033606685a081ef03dc00980faa5c315b40e452df8dc61d2a96ec4ad0d314b5611692d4a5b7187c38552d98cf24b4a96bc063043e4b5c12d85cb0ba608cc96592d2a5af087c400880311ea23dc3fa880f0466173496952d5829a0dac93852d3817a0ad2968c62f0d5d4b3e10f827304b14b3621d84ad089d4b2e94187f490c7229c43152c9a4e61fd2963c76d0d5d4b1631985f8a58710ec284844ca58302d408f80e0a4af0154288817e91d31a742fc407380e609b23d1c05524ad1d463d188e88e931d2429a8750a57f0c7432492bd903a230e47588c2a577016c01647b191ee1ec295cc8110c7249923c9c793001d4ade08f831aa56b08841c18330a567200447a881906354ac647588cca55f4a44191445f887e131422f52ad8876182c284844ea557089c029836d04a14aa639d864e904b0b0421d86a70c1614242528795089d1f6e47a88248f4b1e943ed52a7905223ac40852a5887e117a951c0730a954a8643088e591b2239294fc31d253b4a5c465479d8d061a9a3cac1450db6089442d88610f2a1e7441287cd11ca0ccc37d83bd02c94a6e113804f05c60922934c677044602e42569268a5331ec494bc8f7103549a693482b491a31e8c468527391ea200245ec22700ae188c1274799894a49ca31cc7991009136e2ee87a3117901be220806f09b618e423752958cee0aca406c80d0f2a206418e5293863a4a4640088f510314a3e214831ca51b108c18e528b90064a2647b880e865f0514197482b8f3a20aa943c43f00ae188c22d5285887e015c311845ca50723d440652819006209e47b8826a4ff0894004805b06660dfc1365259844a0a041c19258a4fb499493dc8010f2a22fc3245259a4b200241995279919e1ede45387b6a4ef1ecc93ac8eb10bd49ce4648698a4e31b7c1a1526f844e015c311824ca4db142459d526b919a1fe647587f88d1b182401f8238819f1a3406782be91731e6445c85dca4d31a6440688f51191499e2568dc2a4cb088c031825aa4c724243f452618a5a1fb44798896a4bf0eec1e78b4e9ec3017c315825a90db23744364e5d9ec63d842a54e5b9cb639742a5525da47e082492dc1db00594966315825ca4af10fc288861f08bd1a1e34386850b4149562b581c8a4a715ac0e5465191fa2222327c6510b96193a928c5af0a1a0794927c88b11e61f82926c7df11fa22aa258c4970961128e25184dca49705cc0e452498dca0d0a80dd01b204a0a048155247836649163f489090fa1490e2b681ca921f1fc4458890ea4831cbc2fc41cd83aa0f820e1c1cd0a6e070a91fc19703b2082291ec5c103a248c291dc3ab07ea48e61948394a46f151429a9235814a124a919c32906b948c61fd922ca45f48c49178d6f075e34fa918cb6716aa0eac5a5522f87820ed4697522d831a07ca063c0c3018e1682915c21f0469) (ReplayFast.packedGroup 6 0x17040fa42578442095a199c22506650cc61128330866b089419a425b8442096a12cc22104b10ad611182b48563088c15842b784460ada159c2230565112e21d844a889b10ec226444f8876113a119c21f046508e610f823889a316f4268450f89ea143a285c4f50a1507e62e081f883e317040f841f78b8207da3b7c5bf0edd13562de84d4899f16f426744d38b7a134a11bc21f046d08c610f8230906b216441a4899916222623f2c8b10fc91e5e47587968f9723ac3e547ab91d61eaa420c8eb1081227647b889c916b23dc470485d91ee21723fbc8f70fed229e47b88ca90f3237443c47c391ba1f0a437c8f310dd051e4798146912f23cc478483191e620c244ac8fd112921d647e8874905f23f441748539212225a423c909108d1e8642987a0914b214c46d48a390a6231a432c85310c91ef645387bc8f5b229c3d6484391b2210a3e6c8d90f99177647a85dc8f2723d43c948a191ea234a3ddc8f50f75177645a85dc913f22ec2ee489d916e17722c1c8a50b05226e45085829133228c2c14897913a160a44ac89f0b0514b644c852c90e3226c296486f912e14b23e3c8950a591276437849c8f4321c424e41478f8e051a007c7a1001d1e6e3cd800e8f2f1e5c00753f58c560976110825ca7e706340f9c5c103e54fc62ad935888a3158c2db8450a7df064410152318b8248c29f6c56d27654ab602092aca5b3088c96c5271845a49c2251c5c309454926116924884a3089c128424f844e093a22bc43f08ad117621f845c8dcf1404373414f8a06053a125c22704950936113824c8493089c124426d845209b228dc4fd0a35145627e85148a3313f428c4459887e116222dc43f08b511be220846e857f08ac15f44dd8b8613723bfc5c50efd1dde2e287768ef717143bd4343845a0d0a1a2c22d06890d061168340867f08b419f5243832a490a103c5c7040d08062e382008407171c10142058b8e08123bcc5c50ef11df62e2877ca6b71c9c9ad40cf8456033a91fc5c7247d4fae0c781c4a7d31d743ad86bd27cf303c4d387488413171c10453e583ae0fcc9e153e383e215fc268417d803a05f2982c1871637156c2dd81b316364c129f0c045014d4f7e09f80aea7bb061c1cb49cb8c6619ba4e4c5651392272c3c18d0d0e421d2c3a793db8dfa303a9e8d3710fd54f3639080b0a747071c0e5816b26ed076e2e381da890f121c2a552b1833a0e9267ac7210e9d337e9e48d0719ea337c684485f8d324ac442f4cdf8ad2153c4e489cb0f06343439093cf279a337c9e893ca99eb341c9e487df1a024e8c29785350ada2cdc67a8d08a7b316d49924cf5810a056c2a885b51392272c3c18d0d19ea07549e3932d07860ee4374874919be33ac329865d181e4d7419c86e6a7474e8c68353d78df24f2a9eac6e90e914e8e6848d0127464f229e9c19503914e8e2da89c913961e0c6868721279a4f3c66f855127464f460ea8cf4a79f1c843a5874f0dfe303a9e6c6e90e954df62b085b526f94f2e2da93a2a793342c3c58d08a78f4c7c0d553c582e64e029e1c5c1030a07ca9e0c5af02b64c92645c22719154efe2af8085248d21ae479886aa77302141e493b8a77b05441bd53bba75210aa3f3c8590fcd4ee62d7815b276f06ac9879324a76b10749c7482991d620a299ac3c319bd212699a8848a7671c943a753b18eb2100c9b053018b8e106c9804127824e0a44092450d89ea14329d7c0db03d14eb62d7815b26654eae041812aa7534c5c42b4c7f8b5e31fa9d3c56d0e954e963a786350a954e8e0b18c7ea7431c843a5539f82c6079a3cfc00f114e1e7a9cec6110bf14e6e0c281aea637170438a852b26360e929ccc07f036548b62e0840724591f0698b87c0a72f21b43eb488f9162223a3e2c8590f8921f6484887c836b011407841ab836a148c0d5538f8b8a4e3a2c0c5810ae6079a9cac4f50aa6058c37a85af0a1d114627e8450a60713f498153938c8a1574041939188c611fa9c7c6c50ef54e3629b85490e954676814919d04ea45b29c5c10f04394d8e2aa9362821306442e3820b0402072c0e381092715406e8cf829720354e2e0b49376a713056c0f3451789fa145a9c3c5b502b24d549c2d30f035d4df627a815b26f94e0e0ba816d0059321e0ea93548747058c2d786f518fd0e861d0854907451f7e3ef8c86a70306542b381c6a6ff13d49bec6f10a1d4dee2da85610de24cb29bcc0a124a54dde04b809100594dd60eb9373872a0f8441cc83926e323f4424536f808a03d241bc909106d4db619491f6a6d71b249b3536988c6224e48488930a594d9e393872b0bf1220e46e8882a6cb02040d9536382b606ba91cc717076248e2644c6f126651f7e3ef878b19114d8619481cc8a2f05cc28b535f8e4a1d2a9aac15903cd4cfe29481ac9917185c12545c98aae17223efc7df267e322a642c6a9061d1fce42c87f2990344f48a88357221120ee479883a973f06bc58dc8ad0fab23cc3ea48e38e461c7c2fc47f191d6238a3efcb9f0fe21c843a58c870b7615b458d8565190a168c6409305115623f43ef81d526aa079a9a4c5c5082a080c2cf87788fd34d243f4535d8eba1d6c2fc535b8a021d6c37353598b7617229aac7210fe21d2c2b685651636056c642533d89fa16dc28b451389fa145a228c4510a254cbe06981e8a65313f428948af9162)) (q (ReplayFast.packedGroup 6 0x253ca43815b0b5e27044eb89d319de34a467d89c703aa30ac6838c7e938326a44a79487155a08540ad8ceb1382270c6798721082a33a43bc93e783aa1d6c63f8c0f27a933ae0ad85af030e271ca618cff0fc24c5c0ea87d5111622ac63f9363035a14342e486e9077201dc2228d1319d61f7a4e3c721082a1df43bc86bd0d6e1d6c218818702b60fbc4e281d527b231fc3f086e90faa1d249b18669299927164e389c527cd53566078748955b056c2d7811b041e2ab4a6a8c2529af4f64a22d317288953560ad85af29ae27044e18cf31a0e5352a6bc15b0b5e5354374874928da19a43f087df0faa0ee49b154d583a223c2683c7210dd21d2447986530cba341a9a0c18503a215540ad85af2642143c443889124c61f9c9a081f0a80f1544a0354d3a94a1f72a68c04f01e1533e1de8d26893b22e424e54cd87721f7aa65c11709b953263f394c7a7b233eaa62c18702b616bc0ea93d911e21f8437487d511164d8c0d6850d077201dc04084450fbe33ac68754c3a7b233faa60d42309a952161d79332a733102c2184bb9875e06ba1e7c3cf27312e3e9a8877695e3110c2d0494fa90e26a45788bc1171e2ee44a789518f162f0a4a7c40f0e5a1df44a8894f0ef21d6c9a88bbf181e1d24381948529552e3e5e08bbf290e1e2c5e18b8f17731e0c5e24b8f976e1c845dc80b1171d52fe43e871297732ee4a1f94bba4c622a4a5554b7a96e52eaa5ec6210e1152ee69494b98f02349aa5bc78b0f0634aaa5ac78b167d52ce3c58d22a9631e0c5a054af8f063492a56c721268552ae2d193588ccb19943a454a9a87e2cd2a53c4130d9a1df2a52d263287d528e39293a1081e1d3c3bc877d0e065286318935ca93f099c016549d8c62184c2fc549ba6ba1ddaa4cc61d292f013c128549584be0a8aa49c619292319fc2fc548f84be0a9a44fc89f10c6112a963c101258e134aa46c66d0e9d522e0808124a91304040f8543d83ae50f2556c187030a2ab41078c22a90f521c59d855b1a41521e2aa854f167952164558bb50ca250c2a41c07f24fd520643287fea8ff01fc2d3927ea8fb186c22d522d83a248b2a3dc1d103e52236237854a896b142c44684b4a8f31d5c42954778fba498c43e9443a88607c2a3ac61f08ad51ce0c980aaa8e30304078546f83b623daa36c1d103cd51ae3618776a8d3125c429525180a21162686c56d28ca342e2a481c69a1304040fa49a99a1226a43c587831a163434390946524a1519e2319294a8cb15b4a31c6690e9d5186104945f82260454016545d8fd24d62a2dc09f038551663908776a8af027c0e554558a66151c0e447a18f42003aa29c6650bf1514631192a4a89f029492a544d8a92072aa25c1910395511ea23850ea8931434a23c651288b22ac9ac54438a521342a20c241005950fe20081d727e54b1e2bf81f09a0f4d741f98778977701a415149a99a1226a496349c98a8a13724d4cd09135227246834b378836080a4d4cbbb166e056c68485a90ab6491445586511352143a444c4470b562224286543d880a4f0aa1dc05108b522063ea8880a873152410149a993521ba43788d0b286f19a43a4543588c60404a1a8880a6434c84287543590d611faa19c15f264250c299fc86b08f91206240847f0a124cfaa18c5ad02be1be4287542f8b36131aa16c04b01514ffe06984c6908b4ffc422542b81fa0822a14c4b310f21f8aa13c0650151509600e8176a847220c3f75421898203d2a0fcd050925507602680f0a8374cc40d55419882e4b4aa0bc72906721b9a063c0c701e95056296886d08fd504e33985fd0c961a6445388c0a8231204434c8690a15500e0cc940291031fb444088fca81f061c1de81b2a81b118c268540b8c9222744604f618c321d320cfc19f1ec150260c281d103e1501e223850d095e223643c888ca80b167426e490d90de24343b75403866e053aa00c7ff27ff228c32453fd8c3e116a9fdc6e927f31a443b2471388c61352386c7130bc61c329fbd22b252e0c929f1c57f09a14f260cb814ea7471fe491553558f3e227a99ac72d0ef14cb630a845aa6434cc40d6530584be0c42969c25f07514b3602b862304a14b1e3c58d0aa52b125c267525d8c860aa2922c5a927e1340e68193289a0b15143a74d0380aa116a680c25f074133ae2b4866d092615143a64cdf8d221b5a557c7250e9926a694a87df166e26a4557807f177616d466f84fd279215946758d01015e341468180f701b63fba682c55f0b6e13846848d0527e2118c456886b0faa11f4222924499d72abc03f866709d2342468180f727e249fc06d88b319d63fbc8318e490f8a1c94242812b24ba152a94ac21d13532eec2da8cdf279215943ef8b3709de3404042855f09ce3414684846327e249fc4568ceb10d61c944d4847ea4ff0ee498252458aca4ca49228514a4d301ac2a5525f88a64ca292ec29303062c6a928cd091776337c4e493c8a48b0544382933503553d860cc802c904b0d3441249098dfa4c8247ec5bd27c523de2b393a291eb15b49e748f38b824912478c5af26591e561a6879491d708a493f48e18b8e497246ec4f524a1236e2da935491b318a496348d3859a49a2465c3ab246517262dd85c8846b183c11a48c784424b4a45dc607259922de1e5925e865f089419748b185063d8242cc22325291a3610f868c83eb) (q (ReplayFast.packedGroup 6 0x1e24550559fab22566cacf8421017a0b8c17382c12ae6048471e86772b4b203415a5573884202f416095730cee3ed2ad1c1212b432aac3c18aa6ab3f171cacec13d0431566e1718f36ab33192cacbc8a3101556560328118ab2704f410a4f239fca0c0c7915573aae60c6aac8ce4905c63b2aac7c679068e0b042e185430b8e14c4ac080b90236047c09182b5043239a470d881100ca1fe408c80132b1a3adc1b6823b038e029aac6c03b04613e662e3811b04323b521c9c3931f323d541448ee69ecb15b43a7439387263d941468ede87270a141498ef487230e4c2958390ab1715a42b680ac837306e4a6f5589806a48aaac3c6092afa56169358698ab0718a4abf5581817255daabfc6032a3e55f601d922aaaf74a1c22d804b055155e62459286aaef19e4abac31f2ae74fa415a557180c655c294cc31f2532038aab8c62b25230c7c948825aaadf172c2e98698aadb21943d7556b81720ad2a42c3af29095406208950094a71d5c20085b503a24fcc3f5931726e223ec0f483e3059a1d92528ca5314a200b2a80c20f2a0155a62a4877706061de2ab3c6df068154de022812d2a6d55862468615009611727b0c56d02e64cf4ab08518896b154425a414b8c223d82064c14b019200b23f4c51f0a524d643f481f2aacb1c5c3228740838b159c04b81710389558e840916b05aa47a295ac6db2569558639281950e9a557e0e4955d80961854246845aaab70b6402780f8aab30f141d883c7163d555e8c49099059e479aaaac6c309e1554e1be814d0689554639b850919a9553e13b827d22d5553626080f6aa9706f40535213a3c646141689212aa93187412654478a9e511aaa3c73f211555161068202a977153ca5d554381b604aaaa0c621049520d637a883499d733ac3f553958aa64f2a8cad31703c545ce92681e8906b4e540b18891106a0d7a8b3d167232a0b1c8b95511979a2f8c1948bd8a70b30e4a888c44a2f3356c6d883291b1543ae0c3855b2709434e875954122f20d64869554186ae0d5487750eba3f643ac1ad91748747154c1d1553f8b66037c0f541ed99f6036456341e383c615d40f6553d89a615c62b89358aa771dec3be872b26b954e60289537818203caa9ac0c501e554ce27884d989b21b5a2fac05300ae14522f3c5e7002e17d40bb870b0a25530ea6188aa8af31fbc44187ed0b820404231886f0af21342a98c561035d549e99495270a2554be0a89302aa5b0cfc37286e30ef154ae385861f0a2954a62899329029a549e02a8176aa4b1e046ae552384c61902981c6c50efa1dec29a872b0b161454289861f26b9496e06d8124840b158c981419baa26081c102819b24b554869b3877c8133042c086802c81270264049802ca973013ca5c4d5f8f06357a9b5c77926d61deaa8fc64b2a3b228c3ff551b8d8e1372a8cc5370a8e124aa8bc2d122c554569e883e0aa2707640cb820297171e0c5c555118652314aa87d481089554363c08c0aa79307649e4550b8c064fdaa84d39502c653aaa83c64b011254163d688c4a7470c9430493a310394e160ac85a9270a321a91cc04501e520f691c883d287d540e2cd877aaa03043c1024c8382b615540e88c82a9ff1044a7ec10f040d53ee29a8537269153e620a8778a9ef104410353698b7a4da2a7ac6c50dad50562de8463282953ce0e893c2a9e31584040940ea473063491c492f82be24ba41ed31d10795306a6081f8896b16ac22384b4a9df1e2c6215239880248e2a76c8991205320e0c68c8327e552be28794af06b953aea579232a9d31bcc3788d54a9cf1e043c58db2a9c35384a7494e7237153a616182cf20f5539e1649080a9c345aca709160a9cb0b0c16891cca9c70b2c8f454e1858a41baa6fc149034105f6008817ca9bb014ca6dc62104a1123e2ac848ea9b3061464193c2a9af0154952490d81022c6a31ac4631219123e2a985611701120e24784830a9518ce31a86330a9553362d1850ea993153c2aa855116d953165c1855b1c01530e43a84b2a97318741738250a96b061c0d754b3888e1432497c5ad125d52be4478832a9531f640d75485830e20e619484030e364ec441c8394a7d34a2440d49cd83aa253e2da81e8925b26a44a7892d139933e61d79386939b27346148d21296634849e694ae939b521c6908cf919da2734a5953e78d8a1df24e6c9cd139e52bc20789c51a0f0fbc2184bb982b22ee267cc5a919f25174a1f4ceba62e07a2674c6a90dad322698f81ac968310146744b3583ce270e3f2884e83030f1c87a417b830200540bd49c180ee0aa2496c94f135224b44e0878316792706a4389c1138652e24e0c15b290e270439293430f06343c67d81d527b223c43f086e910d61f543a486430cd21f7c04284809383056c2d7878319de33ec20194c511e62ac41078c2a925f061c37c9484925b521c4a789a913822cf45a094b5125e24b42d78b3503aa4f5c59889c5082a2c24a2e840f29522cca4e2c7210ef24fa43be49c1a90e253c4d489c1138a056c4e18d2726fa2ab6a648890938b521c392815b138a275c4e98d29081e1de49f38cfa938b056c2d789c5288a530a4e2c725081e1de43be875d0eb627124e3c36507dd271635e815b0b5e10c41f794d7138927064a794871382056c2d789c319de349c0c383bd1911270e0ad85af0f16535c67e49c19352) (ReplayFast.packedGroup 6 0x326e2e282ff05f239cc78380b500ba04740838c9b080e0fec713c4011b2d207e42c83470582000cac68123103d21661a382c1000656343fb881b07d2170c2e38e271c7a21640598e5d063d38f640f8e1b8b8e046c10c8e1a90b3000c069822f10b21a441f482c105de389c15c8e3c9d93171c7644ecd8b8e038c764c11b023e08647344e3d868e56343fe87b70076170c2e38e3d01c6397608d811f043256547344e3d868e56343fb881b095a1294a8f84710922122c7e695832afe3f5431582f91e39389e00183e900760d1c160958d0ffa1edc42c8ec90fea49cc2e1853f0a82150c2988e271e5a3b3471e84a5095a397424584f1027e3b0271ec5c71c7a038a766c007016a39cc17f82f72b3a3daa764c691045e3af60698eb985560bba198c3db07020cc242cc85907d2171c71395731d8139261a3837106c63d547b68f5107b60e0436d83309c7b046c10c8ec09c5b0e2412c4859868e0b04001958d0fee206c1f485c70466131440f811b04323b4a40fc7f710360b0418f44c585820b7c7164233868e0b04001958d0fee206c1f4823325ea0b04ac687f7103656e2159c5c71d9908ce00180b9068e0b04ac687f710361fd4941927307d217142e3841f06fe563c15a85d304b20c7c08d8f9904320c0c75c400385820d1c15984c507d23b2440f82e905ba08cc3fa92732506216470a80031c7a3d147e28fdd1d064b5c96c8f229c2b3cb4acf8f5e80070b0417482330fee206c3ff88d10fea4a0c16e8e2d0cee0ad405e80b30c120c7c34c811b094a03cc008804500063852716c5c71c5921661a382330fee206c2e38e4910b238b618f811b04323af242cc34704661fdc40d87f5250621647ee928d1c59216676a928d1cf108ce10f8235046208cc01f86030c1a216276ac3471daa173433b82330fee206c9468f9c9c93389c7b48f2d1fba182433b8e7304664b2c76a481f8582394440f87f710363922001c5c30b8e02cc00181190462046c9774ed5817a0ad2764cec91ca23b241a382b3058200d411887f5250649cc26282e905ba3da4796959f1ebe19dc3048347006a08c43ff88d10ffa1eb43fa92830b860ad40038699094a4bac7a883631d2e3d540d4808b010e11c4a6b4ec9868e0acc160803504621fdc40d87f524e613141f48e491d9256e418f85c30b8e046c09082191cd20304183830102323b5475c805b2b2556e62e3831f1d9b046c10c8ecc9d930d1c01a82310fee206c3fa92732b72170c2e3811b0242086473480c10232016c0368eb904ae0e2476455b9884e0c6a724c2c1063e171c08d82191c9156de02f825cab6b0a74ad9c49101553f762e185c701823f72ad8cfb905fa3eaa730cf1505ea3eaa262c2c105663d6472c8347098a3984ad848598c122162ad8c2c105663d6472c8347098a0c7421085c704323b2aad7c4231f194bee33992faaa3f170ca8f55ab8cf20ad2a8fc31f29af046c2784fdd825a5652730c11b063d397e30186292a3e08ca709c6290c95131610f82c1103a20643fc9283046a08c41198003006a00fc2fd85cd0c061834304885905c20ad479f8e931e96131428894d690b321647ee481f846208cc3068e650c0639843078e5f006a00fc709881f1c8956a60319592ab3f567c7b58303060e3c1c96b8e72ab3f19e496c82b51ce6001c180959dab263c1aabbc06900593f4603182569937096412b862f00c63dac17f8e72929f17142e38c15193632ba42cce3d1d5e3fa47e8881f8a225582159c94f1c9656a440f95771dfa3b7c76e86cf1df219dc16085c50b8e0bb41f492d3063a207440c863925060acc15a8007017a39b418383051dde216476c8c5d0802095aabbd59d2aee1aa42e185c7061e0c2c060806d2b3e0462abbcedd1dbe56bc1808e6d017a0b042e395ab2aed56be1608edf0b8a171c76c862f083e0dfc12c927310320c7cad5c11b2b5556761f486d505d9564e317825a9deb027c154481f929e392cace84211dbe3bd416083471dce564c0d1873f103e0f62ac9c5c72b263adaacec94f2b3a392aad6c41f1ddd56ae10c8eb6ab3b171cace8eb6903f0c74421881ea5a710a477348599dde21642118ee690b315042a185c7063a20649418859080a100c60b92d3187d56a64a78e4b05ba3baaacfc12f1d6d566e31486ae91af170c2e3862f0d5e235c45086391032096c18f805b00c6046c08c8e6c929f253c16c82d71cb13dd631792909937101c64d494f929e3dd472c559199ba1e0c66c4f759eea56442e383e92ae704fc10c4f75ab22150c2e385311eea0fa41b68cd09eeb253c72c4cd18392085a4a7c2e31eb256444a78cd104761e0c2e2813d155533464a79591047604f4553494f99a2566c171823b2ae6567c0eb8f75080a07d43f593170f06253a925d24b0e9d253e4a78baea4971d2c32989a69eeb075c2e285430a62492c65395a9115222cc93187c503ea07c409283db030a01dc7ba8b2f06ce0722ad4c5c519b652ac66b95a90ab2156c66e8b2f1ec31c147b0524b8b8a336c2a18531287e1fbc93187c31152049403b94ab19ae56ac2ad924b165d56ae2e28cdb2b53169c9ac54ab8a9e52aaacfc23b0b8a32bc11d8783195555ce11d95a899a3566cac8823b2b3e04e4ab98cd12b53171c60d85c52b4f1e0c60f4cd18b8617140808cd10f063332ab9c2e305ce17145558aa72ae6)))) (q (q (ReplayFast.packedGroup 6 0x2d64722c15b1d0d389e2e285c714222924202898e9c3f0e4c1f985410a86171c2988e1e94a30e4c1f985410a86171c2988a511c3f085c1d283632ae60722528c4271d8121660808e68872717142e38e5d07261eec29fce2718b90e4e72e85c50b8e30fc6b882dd880a3582002c5c70b8a0fa429f841f00060b041a388591c9e0e4c76f8e5105d20b747b48f2d0c122944722837f06020c0c1cd8e731ed600147a84a519c9e394416e8f2d05d23da442c8edf0b8e17141f4841f00060b041a38a511eda0c0418183711ce63dac74b8e4b25b10e4e29f8e4f0b8e17141f4841f00060b041a38393050a387c528830105ea0c0c7998fa51caa39e47d0837105d24b6474e8f9d1c9720443fc868c9c3f000c14288590b8e17141f4841f05820d1c721860d06fe0c0417a830307363ccc7b88e791f42001636d92d910221fe44148239000a0cca1c9c53f1c9e216472582e91df21d8c29f885907d2393c72582e91df20b7476e86770b8e171420f837f00060b041a385910b1e2944780822906020c0c1cd826906e239b43478efd1dc60e4c7738e8b25b2184c14881451022205c9418e1f105223444528819008a0ccc36c85cf0baa17e434c86af004e12943c280f302360c82727c8590006034c1c98e4505ea1b541774e459c863d5476f82731e0d390e7218ed9050a3c32721c27904e23b9a528c5410a860e9c1b28eb71ed921662e385c507d2107c1bf82c1068e164c2c785410a8616142988227048a0b5c172836106de0db417183a710b2053c289830304ce0344016843f098e390c7b48e971eda39445288f629c87161429885131c8639947a58fe91fb2234e30388d29c8716142c784c70b2603442a1814f1c863a4c7a28e4f1e7e294628484ad14a1390e7418e5b1ca639147318ea91c853a0e7c28fe51d5e3a0c754c6db028a4b6495383329cb702e433b82b51022205441487b71cb600f42568ecc9cb73dfc75486db028a0cca29fc0030a7e15042a185850a623b2477782d705ca0dbc1b682e31ebe3cec7e28f911f92144c72d8293052218147e08e3511a655847df4ec980063b247c84f199e3238d47dcc6371eeb01a41364f298cee0ad2764c2851ebd3a3e74e82791d1d3ade7d282791e513a8656a878315a1383e339869899bb171c10b490f90320c82410cfbd0ec63ed240fc05d011119ee36a82a88b73047402e808684671e2c66e41df921e1dba001c2330006034c41082eb04763adc119881f0006034c41082eb1e6e02e470782c11eb20bc434884210b723b2437483730b6a3a840ef95a50cf619f4791d4ed0ec93b261198fbd0006034c41082eb047615042e285310e963e3439c95909d6f1714730cbb30f062eba410c8210466207c21082c108620bec7308f589cfb018c7ba4e61863a207431c95b11cfa56a47304e498b0a14c41b383690a25208640f83f3046610c240fc233103e2aac41082330006034c160834705d6392417e82fb1f723bac73e8e612b1a386e96495a8955756bc7ac481f903e2aac41082330006034c16083470b8e0bac15c8e1b1936085c11685430a62027c0e482a1029a05bc12f8261068a17cc0164e1b8b86171c75b8ec12b1a1fdc40d831b0236048c76495951c352aae555881f15562084119800301a6171417982eb0d0608ac7918dd51f9a1e046e94fcd947a0ddc4d3865b1f33098c1514f23955617143c182331042169c791878b1bad3c8e1ba837702a21ba438294471ba13b563c18c589da71e0c6c94e1597de1e0c5f54aab846638545558fab1cbb171c72e8ecf87fe0ff41fc8c3c9cbb17142e38e5d1ace0fdc6234e5d8b8a171c1fa83fb18a939261198faa9c2b2084119800301a615042a183a5074e0bd41754c9b8b8e0862555c5c50b8e107a4a7c0210bf113167c684291eb10ace099937705720342119c003058215042e285430b8e0fa4262823304760b5c1728361103e21641d282b3129e0fdc1fc8c1e856721647af88591e763f1415980b90cee55d242cc5410b8a150c2e3841f06020e9a119c4c504660fa40018edf10b23bbc18382fb1dfa563c76e485984663b7c96983e90466131476f800301a6207c42c8edd05de563c77e86cf11af0c1415148598582171c16f82b905ee0bfc77c8ed91dfa19cc317831d11ae207431c82590f77101c2018c48898b000c11988591cda02d41f482c1068e17142e38edf098a3b24000800500723a2c969837106c60c6c7808ee3103a206436d88290f760ccc19a810706fe1004ad6485987d2208611d881f104217143c28cda90431e3c40fc5c50f5332ec3c18cb6898b131411983e90b8e387cab98eb6898b08cc00182c100ee207c05a811d098a1ea43d687b11042038c42c8edf25a60c6a42cc4a507d2000c2a185c70b0a14c4122824705ca0dbc1b681c90a26085c9528ed3095a3b3a40fc23307d2150c2e385311cda0db40e482171cd1131603b823307d2000c06985c50b8e017408e80870346085c0a08eb704762a845538789155508ce40f8859068e0b04001958d0fee206c11783e901a60bbc64d82330989326e03b83472b1a1fd43ed928324e6150c2e385311e5a38547248cd11d81207e42c83470582000cac687fd0f5a1fd43dd927300760fa440f8c9b1ed638f47838e5d05ee39ca72ec5c700ba047404381a3042e3b0271ec05f2b25326e64d82fd1ebd) (q (ReplayFast.packedGroup 6 0x55fe20993e6aaeb0ea41d0872906852a065948083150155ce2458489055255c602b945088b3116422b928700961854154556b8da21dda44dc86f11355596029824e87cf088c11283e6aaa7554c1bb555b8c220aa2aaac5e10bc61d7aaa5c14d0685552634182beaa8b089c11582eaaa3f547c20284011b19547e6d984071ac54cb6244932ca6ff154c9bf55198c3a093aa7fc5350a6e0e92a76c6dd0ebd538e2f085ef0e153a5e08084d0957f3a5c2028407157d537e03280a6a66b103c99a439b87360d120ccc3a1075206641a154dd8c3e014495254d7830a5222a62c72d0ef9530e36f940ca4a7170492954bb8aa615746f054b3907a32aaa4fc61d04a1523e06280f4a8f31884127546d8c5222e2a29c0cb0621512630d86150dad2eee5dd82a8a863097ca1854478c86523a5ddcbbb015150ceaaa86d68b1f0c442c7830ea8631b1c18854238d2e0374259540f80d202aaa06c6210e153f661fd83f71acd3b3e7678fd918a9500e24b810103e2508c26853eb8cae19849ae53af8de61bc469d52f3857e178412851f3888213fc2a551d381ce03ac01651bf8ace05ac9f55167a2ce46fc16882c323a546fe8f982cb237d4bae0c7814e9a1714d46854075832601d2969c22d04520e9a95ac53b0a020d0c1d352a7a3ca47b428490e69fb30fdc7ec529180ca0114055528d89ea16ac44a495b92d225ac016486992b62564016408f90d211ea046c08d0002023a929c1d728f148d60ca945686fb0df41ba86df0689471e4c289870059436e1fc83f517b53fa60ce8417040d3f962d594b29fb30fd41fc8c469cbf0a2472f4fd585aa561a7e6c3bb2ac93f2613e95709f8b16cc9d74fc18aaa50ca5dcc18717710f3e2b083ce911315444444f518ac23d423ddc3fd0f753efe162956a9f7b011caa54fb987d210c27d5c34d25693e962d194469f430b0ca714f9d891e53127cac561281d3e462d4946c828f13ec0a34f3b8b8a3cea7c2c1912a8906e603381b89eff0314aad4f71841e53fa59bc19d166d3db62aa9430846b087c11a48bb807a22ea7b5c54f0b4651227b4c37329b93d8e19383e505560bc41b082ee9eab1cac393935d26a21dea7a8c717077a1d027a5c20b0322072c0ed93769e8b125ca064f3f8f1e1e2c5204f3b89fe11042b687210a953cce904908b095a4812796c55b0aaa298a78ed209069a489a78cc41308653c361f484369e0f1c847b24f01887e17cc2f285670a2a4ca40b9870a9dfb434c87a834921b53be621f84410ad6124a777d51924a53b9e33482a69dc73b7c8e382d1236d3b7e16182cb23bd3b760af90f49db315ac21f84410cd648d276ac5c509fe110475bc72d1d6d34262028d089da7169424b94c329553b362d1917329553b2e0ea88f09d93159428a4ec18ada13fc22087251d6f06542a54eafa48a49346434ea9a97607ca752c19d075139b62b4948c9cb3058c2d793109ca315b49d04cd185a247620a4d4df029200440bb4b418cb6514a478c55511e11a1631886850bf115066798b411845117e028861b08bd13167ac85411dd6000c26289a90a8239641618e6d25ca3cda410c6c10d7617e22a0c8211d9615047288cd08a8320841b385408a87097c1d345418a8217142a185c71d4a3aa41d3841e9d5317142e38ea504be107a752c5410a860e941c9c3931f5520860018821049a014c0248cd11d95208630e862110413a7645594aa9d2f2b2c2008ac49d270c0c1534e8f8d1e17e2745c063252122c611088b09d0f4bcc19a4e8380d2029a73cc22b057e17c40164e73802e03e2736cfb51eb20b447754e65809e5522731c617009e093272ed2cb2b19396e36d83349cb3396477582cf1eb139561b8874a898b1314210800307d9394e0eb93c29ca3171c10c809f042d392e30b8e4a99a3150c2e3853119a1392e14f8e4980920932721c29d1f7138d645088be972b0b14ac0494f85760ae45ca894f04d938c631d826c99371e0c5b0410b98121e0c606400585ea10c2001c003000a042c64d4cdd89ea1fb43f4886e993709bc7ac8f8d05260a4413c8fb11c623ee478a410b800a4e6408580051d95164e3c18dd28b0b2fac5f6878717dd0ace64d8f5e8217337400284c5000600142c28e4b04de17142e38e510216107c7c8827905223c62085c0030a82150c2c9822d066e0acc7c883a9050a0a441338eef1c6a39241b483670216558451a8fc91d4a14247df45938a8217142a18531074e08a41338593039205a472145938a8615041d382670452164c2e281bd2806390e722810a8567000c2a18531045a0e6c19b8e431c920da41b38eb703923a3cab082b31f2a09e478e4e51800a3d62159c509146a0aca725cf591f1a0a4c7d84c9b9f220a4c7e042b38566326a722ca491c3f1e0c51e4b958bda09ac0164aab8c6e09b2528c78d0f1e1e147034585800a2aac2c2458f8572527a2c2ce2707260fcc2e385851daa0fcc1c98e270b0a1014769410b8b26163c2a185c70a62085c10c82b3039205bc01682b90216039c06842b38b26163c1594585800a000c2c9858f0a8217142a185c7148a3b2c7ac821704323e341d28291066e38c4159c139056500162a085c50a86161429883e9000a0fcc1c98a511c3e0e941b283630a26071c5ca8e4b17de37447228b689c9f07549bd4b958b8e2e5462b8e451621392e2028bdd1b22) (ReplayFast.packedGroup 6 0xd6e1ad90d7231e0d4c8bb435b86b643b41a890fc86b70d6c1a791fead8731dc3c08c78ad832e243c08b86ad7f1e2c5c556bd8f161e0457456bb8036004c05356b9808258b2b5bd6b7007e010c87c56b7a1ae01048c356b5828a0592b59c6db06655ac6306835b007e08dab57c01305720932b56c603046d5a4e1c19692ad5709cc11b56a99016205cb53c25b000e0ad2b52c59f041152d61da94b4ad471b0c9b3949aad43185433753658abe4d92b4fc5a527e15a7609a81d90401506e0af941b1ed9585e43e926303a2585aa39c1c728e6070ab4dc2e31cc558b60b2962d089d128625084dcad33084421a5697831a20e2b4ac78318f5599e11382290541360650f8a0314e227bc41e899c9aa336046d3933b1aa1442eb33910aad2749cc3ed95b70baa0ccaab6c60108f20234ab6844aa69308340c88721269103269a4853501915a462b680c98396071c032804701915a3e024968d8c2e093ab45d45b013e4aac15056898a0613f40bf56879f2e1ce47f056858dbe0cfab41c1d7031a10040fc56818d8e0c3ab3fc5b101b651144e6556586e65592b3ec05d00620474044567b8c0222c4225885d100559e60919010aac722443f381e2997b558c65e45298a4614a423f56778de21d02a29d453057d145e2b385169c5b09e471656758d160afab39d1ff231e0d2490651a186520eb48d0552b8ace16dca95933cace3139439087831a2559663888ec90e154bce1b082d72cb20d0c01192f2acdf12b4b36c0b501c559ae031825a815b01a414c80acacd345a48bf827d22ad442e88291070526442a86ad0d506a6460aab1d6692ac60b3c84d566985aa0b448404cbda31632f4ab15299816a0b4c2569298accf599c14482852281599e898828d2255599631f888cacc71c6c1cb566190421b5ab2fc15911e5510e43e9263288559762de85a528d1596e27e85010e21132e29284cb112907de45481f6acb3005400982d7057e17bc1a1565788f2112a9e5c2db293d3d2e0ea93ca821304240ec8f4aacab1c84a325235842248d2a5ed4bd06f149269248778aca7056c47952d393f2198e0ca872525a51966331865926b958f63c787831ba115d63c1878f1b7907de0fb81f50a4615d2b10c87d24c65882a9ec3650e2113563f7953d1106147c26a52c78202498c43e93e307e61df435492c6a4bf1e3cb1e4fd98e02159492f4ecf9fb23b3a7e6c55d1f994e3e209938ea99b153ca66562b8a9e58aaa5dc55929753f962a88fe4a52304b4948494f8452253a240c55f0901209601e88248bcf00a42f34cf9830e33e2a08c55128214c862aa9320aaff1c84abf49c993921df2b28c4b90dad13462ab810109a1593e35d89a6893f127c347564d86d2341636f8710910b14cc68244d38202221426944d188c61342b25c65d0e9959260af8fa491fb04042ab85c908c622a4268887d11f9591e3629458997b0b4c8374aa5954a020465e55d5a9b657541285645888610fc26356438cd20aa2b20c5030a020d02b1fc6530bf158f63c18dd6ac772d04154563580fe58d2b1cc565267958de042927eac6b0ee40d953e390fa498c08086ad83ee07d429493e28207040c35693548cab197c32a56339a3608ec66546558caa17e2b18c69709652bc627f8af0ac5f06f415354bda97a0dd22a1c1950a8558b63e68860ac57168c285562984c201d2b13c4550a2958969f586a10dad588e42e88c0ac430404963561f824242da963d2c70a521352b0ec24705e515c6041847e89a31fbc9318883115215c4268561b8b4a4d64454926310fa585a2bac57526b15866396840f0ef9585e24b94438202510aa9ec7ef24c6220c454953cac2b02640a056138d520c32b08c1d127e5583e9ad9350a89b14d4a26560d82b6143aafac0d32be9582e6c884011ad5582600b802902ed581e289851b0ac64a1ab02c0fd26094a9630d92a4ac0732dc3c38cbaac0300d43048236abff0bec09682eaabfb0b5489955fb8c461172afcc8a510154ff628a93fd0a2557de0a88d0a91ab229c46a55f5828203f42684fd987fe3f62af9c27b1c7957c6211912ca673498c99c55ef82a24f62af6c46308f957ae036826cabd3186c30c9328a72f06c49cb9390abcf01340bc4885910a1fcc0f855e58d8a1ddaaf1c40f08694f469e883e2abc3019401655df83ae06349318837108e07e41cb95dd87c603f412982ab06194ea69d481e8a4a312ec92848df8bba237aaedc5b301be07a293cc0e324f21a62aecc4e717f9575e38395d588a6146aae9c3350b9e08e2684c1d71a11574606c81e8ab9f097c396841907514dfe2d6937eab9b20f45eb533fa67e22b2ae5c6c52b754b6e28a92db0a2551de080849728ee07a2ae4c0db28523f1216ec40705b9571e16c948eab8b0654a2755c38c721ecaadcc101092e16c42e081d707ee1d5c0fa95b90fd6149c44a55c18a761dda094c7bf02514f9693193e4ab7f0aec34755bd8e5a10649f355b98b8256e2addc72d0eed56e624b8101280607c429288950fd556c6362830cab5f125c94655ad87fe0fec6c648019162017c40055a58f3e2022a54c2ab05d520cea548832a52b125c43e88530a4a4a52acfd59f1b260ffc6d9559f87ee10146ea559d810a06caacac04f28f1563e8bd91f5069e43c2ac3c5e50be61c2aac1c63f04d91cc62f685f30e6247caac0c3bb1a59))) (q (ReplayFast.packedGroup 6 0x1e5445d5061809651f282bd5970c992dce256850916e53fbe82b80d901ba2fe26a3c73b22352ade8a682cd2239237e46f91450e7e454a46fc7390e6e450245ac2c12e5e5ccc4308d47209e187445a92ab005e015c02488df058a432488f900b02463fbc8938509159e14642b185650d4e17a482b8ab7048219bc88d905b8e76448255bd05b01be1bcc55b505b8de62a2a82bcadd01be2a4a7f7c61d06de5504353826f0bde538c38887330cd21414b9b912091bf5ccc430904f1a8e22d40248057005e5cbc30e82c120c23fbc46f906906de5504353826f0bde538c38887330cd21414b9b906291bf5ccc430904f1a8e22d402b82c12e5e1ba446f83eea09f413c82b82c320a9413e16782c52205351e82f82c5223922d6160972f0c3a0934137949f068e5cccb9683611a8e4174834905b0db6237c943945108e2141433590630bfe1cec45a864e91bf41a41b0905b0db6089430e82c125564174353906920c2182c8278509087619fc8338671068e1b5483187390c52237a6a3d72f0582527c30e92ab2e5a093443082c5224e432489a867f224a351c28285092e5544d6160861d0d4d351e43082c522360d8488c972f0c3a0b0495590c9224e0d1c0a286db044a00e430e82c10d4e19c46a39287223e10ec3058795255a037c0b387c90daa177431491209a8f09bc238866b224217fc314873b116a192a430d7332e5e0b0488b9059059244b4882861d2556432c01c86a70cfe44d4b9c913710c24a1c937805728a211c4335826f293e1414898834706c217fc31491292256192c36d873b116b230445a86fa90c30b0489682c9220a187495590cb00721a9cb9c91370bd244bc284973b159e036406e92ad10c21f34b9e8d4706b244aab9ec34706c2059c0a29128ae7744dc897860b0592441489682c10c3a4aac8658509007214642b185652e76527c1b0912922561e5495680dd01be1ce4549573b8c16187495590cb0a12012480683ef06c20904894912b0cde1e54898847925855ce62f7836f2a825cb4a71871104de015c02487330cd21414897900d22625cde3008479089a5cd6b11864eae670b0407b573191862042b97c2c12e5203dcb93572d86de536ab95d451223d5ca6b9482d3059a445ab94d123058a44cab93d05920ca0b1c82b5725a8be238243fd26f0a311ab643f87eb0d59507e2b4941ea91b15a4392948ca903183c226948104695c8e888910504ea4032b90cb370b3e4c027f4c10f1fd1320e1fd83b519055c7e2d7815b07ee23cab8ec081024957d623184972bea12c2b8dc09f02815c662098434ae2f125ca1149f38f0627ca782cf531e9e0e0c782450d82b61432b8ac5af2c19585e3828512aa071b344e4d5031391522e06d96170f7e522ab89c7052c7110be1f4842eae23006c07941e58b5e056c0f2570fa4c651eab86c56d02114eae18a93aaae17026c0e4569d83220834a7b41db8322082c0ed969d26ed51de0e880db28ed2b86209856d15c15c261699044ae0f027c0e4531588564c5463e56a78ad21d3ab2bc6dd0b4155968be91a704e2476aa9cc4bb2a7149ee31095649a0f08b411483a09a0b1804b2b4c298c5e19e4b5348c7a4e64a0c93285d3118d309693d825a8a8f107408b877f0b36167c26e854704112bae575878315cd308e3c18a9498431c942b693ed0e96184c6824981831e05a49a6497fa9c20bac4d440cf9e762922066c0cf0d06033415f46e7984226044bf87830f1630bc6168721184a4f3c4e281d50aca0fcc614815b11e24f6437487dd0e92211cb6e8c0f039a1dcc19386e6984330843c789a898433084683855b0f0630bc2078c251846075467c57058e4a4c1ab81c11d03595c0606180f2adff064410041f98e2e0634200855d0202075c2bc81f8adfb0ca4a8a56fb8de61be46394eb78b8a3ada934c19324d15be6b7c9104a2bb0b348ae56f9a22e0b2482c53afa75e373c37c8d3e890b1214035846eadef08a4115830cadeb1c94a3256f38e4a4c22a72c7e710e13e86b7994e51f4246e2b79d16b23160b1c8b056f18e7e5bc28bbd6f3069a0d5c8bb56f3a2f60d448fa56f18e72488a924c40f0e5a492498956ef888e5042a60c46302025302b76cf650c263942b75c19503920ea404880a12cc95ba60e893d7273e4ce629193390fb94e7e2d7939eadcf1b4cb6e56e5806617fc23c8509089a588c32656e38e4a0e92b70d3232486011c0bf54a983aa27341f180d329515b6e2098430ad230bc49fd837895cb27341f180d305560bc2064c415041a06447c280c9040d2b8eb48820695c31df49d087790e9e1b2c309935c959f2b3c571878b15c12b3eb6d8acf2afe2b943c18ae0839b1d5c0e648df91be1beab6fc2f106da0bbab6ecc0f0eb65162b6dc78f15c106be0c383bd035d5b663cf8814adaf14f429781c8adab1a842fc533f8aae118c99f9358ada71c0cb68c6110e915b3e0ce938b84064e2c104489f8876227aaf8d1472be244f2b66c31d103a18e4ad452b9a572231a743c7210ef934ae4ec89dd2a7634aa5b5c5cd0bae3a1c11c4ad789fe14042ca85971d1d2a96866915106b244f2540ca81154a021403f8ad695032a045b5445d8c2a1172b65c48908ad4a8628492c325421beaae9c8110ff220a4ae956c980e609b4038854aad8f3cfcb62ca3d0f1a29c270dce1b046d43f600d80130155) (q (ReplayFast.packedGroup 6 0x1e2c4d484130d8a55fc9c793e71a565c64218858b0a6a24b41f7870728924ca208acb3d19de04546158ce3299e450208ac6c513ae274c20e80b11d0e1dec2a488e70b3e082410189a9022a044c496930308624e0c1f7514199f62cf467789d713a6075c2008ce31a4e239c2b089a908265c64496952f29b1338e67d87570d8a275c4e987212afe5b743a789a90e9215943748d2119c616b43f588fb226f337c3b24ce398fa50fc5994bb5a48e50f23d7cce30f5e2ed289ac55b177144c60c39634a25f16d4b2f5129882a4e3c058859f2871449e98e943e93b3274c3c589d8a24b275c3c589dca24320ec1c8511f804e00ac0ee8af0a2374ec40ea884f0fca4e7a444c08502b6222288cc6130e1217ac3375117830e50524a8c95117814446678878b19dd443e2d596eea20701fc9e34ce382b2338a865c5a902b24eda864d331036142962d79652a0af16cca3b4ce382b6338a806d52d20170fd49a94eef86524dd26a3c1d1030a4e1a5dfcd29167a33bc5e0948519f52c960a89232956f0744a6c48e78f1e1e3469348c18a424dca430c78f0f0a34a240fc6fd26a11ebe0af8159177d19362d293588c8f017423c80892a0a193a045c34d2d65015ea71808b058e015c88244c389764cb2125c73f0c9d06fe315828124f9015e0df808b058e44bc323808b059a0b1c160862300ae4aac128972d06c241648959137219644a430286db00ae0b043118251068e49bc13784bb265a4a1ca28957910c244c42388505201a046c39d86fb035202343d688e6837f022c16394e3220a06fc04582c72262092c323808b059a0b1c34897270582185c95580370c0e013ca4b972d068e0d8489590cb226e44a40d48509028a1a5cb16424b837e022c163824b201a0b0472591308497538c04582c7220906fe323844501160b3416394e30582092c2388479098644140298f6906da4164806813b01ee03c425f801b004602a40bf81bf2651130e04582c72196022c16394e3220a092c23c86470c0e022c16682c70d22130c892913720b24034895929b02761cec13782992e5e4444252862b255a218c46286488987191c04582c706de44dc04582c72256191c1b084c28c971e548a0844e89871424020824b08f2181c04582cd058e1a4482c900d2b2e44a2125c64701160b3416394e30582092c8829059009e4a6cb96834706da44dc865912b0e76130a125c6470116538c125802f006e09bc30382cd058e0b04882900d2e5a0a643d79137222244ac39d862b20ae4992125c64701160b3416394e30582192c315910520b2444402782992e5a44ac806824b226d192e13786470c0e022c16682c729c60b04325910520b21ebc027900d2e5a44ac89b873b2dca193486588c106da351a325c26f156e181c04592650c962304462885d0f5a112c252826f01160b1ca7191052222218414c811b103e4032325c26f0c952ade30395988f5f0b048829059214a0124b99464b8c0e192a323c08b058e44b2261c0410c0e416c95088630baa2314323424b8e76181c01b82972e6a1a5c225408ba236022c88f8607098611c4a7191030d220b043d78ab7224e447459282490496014c02486172192402c777912106b20a5c0d48b1c956f0b048928621164a09340278ab68f5f4474a7191030116447c30384c308e22c94137869105825ca4b93804f2e5a449ca4b861722421cec32788c110ba416c86487af2016028c052972f08a205ea82dc04125852c96592836d00824322045c4c308e2538c88182c10c46015c937825104de0d1c88d808b2016392c14c9121221e17f4315864b223a22fcb96836124e61f6c89391190db64962045d11b29c6440c02b82c10116449cb96911c8117538c88180570582188c937826f098611c4348808b221e0a6cb9491212e4e1cec88e864f2556231486487ad006606a489a408ba9c6440c02b82c10c4609441a3926f04de130c238805f20b6432401981a901161e9c851911906c24472851c1452d25416ea7191030582188c955911c9a8f21743d74b2586da0dbc864912725860dbc893850906c244643ca911a8987428c80594e322061a441609729222e5c9c027911d09865a6c93782492242447c1b68479052a432488d81c303522c92261c2c129c6440c34897292e4e013c88e972d224e1814851900b04de130c955836d0c2e188c890911f08f21ebc43188c51a8e193a3d7c03708f211346828505094a05fc01192fc898709bc16094e322061a44b949727009e4474b9691270c0a428c80590c900661ebc88f92872bf6130c28295d5068e0d8488c911b028a1b6c0d481650f921f3cb498751221e1bec14d905a8f5f00cc13782c129c6440c34897292e4e013c88e972d224e1814284972b10ca1ebc88d81a90f2a44d488c847906c2448430b9496ae570b04a7191030d225ca4b93804f223a5cb489386972559428ea7191030d220b040248e4b224217f4b949727223a5cb4893972b04de0a64887911b0c561cec32488bf24e659ac8519733825a51c2b95c2c100925cb489397292e4e49bc124911f06c20db488c90c92236010428495978f2a4ab4252813b2e5d538e16882cb222d527e0549153803603c28a2c37f0689450625280f69cb7051472d51358116023402e811b28e2428a892c2c10c42525cb949726956f2adc82f4c258c563092833c509007a) (ReplayFast.packedGroup 6 0xaac33c82b5064e0e0c1858811085a1e5c1bc837500f21c0c1268049203d0e56230811510c226a469489df092a1b9c5e0820d18561c6c203922d0fd64c5c3f6883b0eaa1fcc488876f26e206340e8821115621f7c4e889d52cc60e5412a8cfb139a0f8c19580d501ae1ae633c96d90569144699d8cfa892b277c3ef8461022a34a43aa86e7296e15b428893a726be1c54677849519ca0eb435c8c2b080e33ec4e9c18d1ddd1ae608a8861167a26a224ac11508c221844d48495167a30aa24ac461022a52dc69489e10cce343c3738511274e342c0b98d210aa213d45e085b513025134023856d0f4619744e989d70e3e17e49af8cef0e2a15144ef85290eaa16fc0c681d1185e2ac4055922d00ca1fac2bc88951a3a125435c84dc8a230454a5b84611a522784333865d0c8614a4373856d0f46275c4e986e90a224c8c9a681c319de060c0c8818f18562ab438286ff134e34845e08ab51562025c617d377104202645e2c2bd06192ad668785510e36070c03b922d221e15e468b84e11a392ab608a84611a5252dc3738511264633bc9a681911856101c38d818313be1f7c3aa8ce5075a3bbc67d4511822a218428889a893c31b9c08a94b710c226a47b28d0b0a221d224efc529022a52dc37394370cd2277c1518f691a1914a608a8861135252dc3738529286e277c2888d0c93bf118408a8d29296e19a4a1b86e710c226a4a32872519de1ba438a8755178208342da8c2b080e48b43f587f311f624443b786a9226d271e20584348a53045443089a90dce52dc2b689c726be1c940ca8528938f277c08a94b70dce15b42308d290f4621844d48cef04da390c0c9806d138d277e08a94b70dce15b42308d290f4621844d48f6527da1524677826d00da01a44e3d69d039230ac5e08151245a1fac98b94c68a53102c1d289c708611346294947a83ef040426893e303ed1e8e39186530e9d187e1b795408a234cdc21b4461822a1b9ca5b87830b4e27844ef8aad08c25194a1b86690e4a1c8c38f8cf30a221b5c30c85f90d36147c6898ce70b91147e2a49237014a1e8c92a4511822a1e0c5568c2f296e1b9c23094650e4a33cc0c6871f0cd250dc4ef89e10b4e14442f0861f0c4258ec91b809f1a261b1c55a88fd1a3d144608a878313c2277c23094b70dce519438f882088c304543c18aad185e169c43089a90dce52dc2b687df0a224fb49af86430dd24d1468985570e4a06542b69359115222b4931886b0a3e08445e28ab503a2020c294939108fe07c468f846101fa170c2a585952a35147e2ab8725032a15b4991924302a201dc7d2939108fe349468f846109fa170c2a54511822a1e0c6799017178a147c0a881150f062ab461781d10dd206342d38861135252dc3738fa51a4a14447c887dd262e498c45581f326b20fcc2ab84351a2606f4333941e8a3f04543c18aad185e06342d394b719ce0744a5593591a4a147c2ab8d1326860814b388d1b09de347ca018ab499cf04546738c2ea02f04543c194b70e92199c689855719e62ab461785a726b2339e4549263287e33fa556c11510c226a437389c1841a2cf2373c115155a2184a5b90170f0652c467385a713821c949a28d1321961f7c04293091a4a2f142ad815b1f4a1ba494d86e7030a3e440d6d30f0359432e392943726121ba45e28d251d9633fa4e0c9a919e6061c5e290cb07721f7ca1b86690dd21c144968d25086e056c1b789c12641432e5e28cf3030e432c3ef94370dd21c149d68d24a1972f1467981871352432c4968d2526c62cf43e8843519fe4f9437350cb8e0a1d2433396371a25405e08a8aad296252dc80b87df26ea43ac1e193451a2602145e290cb19fd43ae1e18cf3178a43ac67f53758f062ab280bc6690f0652c42ad8bc5202e075467f5017a7ae33e46928cf30aca4eca5dfd025203a09c480b4b3d882210d2556cb3d022a52dc6948aad0e92199c687855f286e1f7c0428bc1177e30ac9ba87d124c650f467d5375830a06b40d9815b07723484b828cee977f0454a5b8d29155a1d243339437271a21844d4929b177e33ea94dc9a90e4a1034983929a977f2cf468787df010a33bc1dc840308223dc40579036955b1ba45e085b5022a2cf4a5b8bbf0e0a521c690960d02b62ab25dfcbc10b6a04546948b3d19ca05645df8c2b11e6101467d4bbf99ca045443089a9177e0fbc9a9c40d08614cc641b923aa65b0ebc87552fd841e10d2584c4052cbd1b9e3738b08a587084421b52a18dea0ec4a84526ba4d608d294dc92d086949f61da818724cb4f0498793629a0b00dc68252478422515a8a0c09f0431449693188a927e1444628a870502ed3d56010802b034247ca695c6f902be3db41d794ea9a23103c1d44cfd8aca1d3a32cc7210ad219643a74c2d89da1a9a559d1a905124662287c5510a1d27660f888a90a464d624a8c2112bc5239e3908e8729421de208ac8e70f1e26a4abf88e70f1e26a43c585a7022a44944ec95bd0192444467e9719185a08444a8943f15661fac9319317115227342e480db1a2213a468c48e7822a274c4eb86c52b7a33bc67d875719c6239c4d4841301924f9c61597190a6a15247aa81d7080206341088bc128f62ac43f5931726e24f644e683e302a2036c15581c91a2e0c2c3508e430dad338e39096dd1ec92b863908ae0822b56f43b381150f1e))))) (q (q (q (ReplayFast.packedGroup 6 0x5a641f98211003200ac013802109de271c4fe88690aae11240c18191238e1266a2e947a88933cec21cc783141902865188c7d09d6084421a8a3118fa13ac108843f003200ac0138021014210e473484491e1a4d2c4e78a6912b639449a486e914a62662224c0190bca093c224841313e911261bf85ed004209b401585f3068a0ca420989bf0a22468221cc7831d6d028675b8a3118fa13ac05081d51c124d241c7c78312f1028675b878307e63adc5188c7d09d608442b680a12896072c0e1818302a20e3c4bc839913490e3e2828019005608440e1817f1ca20dc421b40a1946231f42758eb71c4e02841c7957f149d0e3e28284390c860fcc1c78183031a3cec20889a48873084400c802b1eca1d2421b8d0b06e205fa1c7c37f0bda008404f826d00ee153c27a8211023610e400c9083282a219c38a93a70dd210dca088d1708921d5c423871d0e3216f442983e707c60f8424c85dd070e0e3c40c919922ae0b0c1904eb7946231f427582110be600ac2f6802109de293421b8e69138e0d14501826d1d6e42a4382837114c64d3468581c309ea15440c18f6500ee190c923957f14f1491e38d9414a15328c463e84eb042217b421a8e69138e00ac2f98345140600841368eb709de29342b6843f0e924e343a58c2b0c86072c38a8a6300ee13d42a89415031a10444ce4eb7937a00642f289ef049e1b9a734c56d28ca15249234e278b4e16d44b84e0983ae07544a444eb947a382451684eb1452155c4b18eb7131e169c713945d0b4e4d64a1f88ab13f64c5caf793229c4f169c1059359131e22a4931943f13f606547344e09947a169c24b896321523824105864d131e22a49319253287e149c4fd947b1c4e3b02854ca3d0aae13bc5144e099c12263c75bc1911cd31e0c0674e09892e169c32688a924c6494ca1f8e091d8227ea63ed39b270e1e3c63e8a31087e13fc220893f0ada39a424b878514f21c8475b8a032b7216c449284ef149a57942c584af14c63b244b88151262112be2d884f5088e15449298873110e12bc3b1850a9cd31e3c52b939b270e1e3c63e893f03ae0fdc2108a31004e008427682190232249408081f5215239a49318ec110aa280c20f9655137a0ecc18c842aa7371e3c63e893f27061e1453c4e47823616f425284970b663f1406d80f30fba391c42953878f1e26729c1c1911e7531f663e9383030e1e3c50187250f0a02c453c5383a7064e1c2f98a3118fa068c210801900561e3c53187850aca29e491b834514064e6c382817707d627bc0ac832921d94e6e2b285b50eae07542de843f265214642c585b702a2516452b93d90d524a543ee5387a706075447893c124ca1ba498b83c911561d2433494ab13794e0e3c7897098fb1e3c4ce878f14621e1453c8c7d0fd6075c3ab81a3270e295c9cd938314c54e6e0d19111887e006401585650b6e444499453878e4217142de8497251a298c2b295bd1ea94e0eb8f8970a6eb074498f939aa3e7159439291f294bb159491b4a5b8aca1c1428c4a3194b629743c78a30a6971c14615533781b2417a615c56718554a8e19491fa9dfb434c77e834b069e460a94dc29f2d1d497e2e4924191564c5c9ec52378e4a48da52eca5d14b548de2e3819d23e5297e2a893d694bb1e0c3c58a5f2afe29722c8c5970b22152a841c557272141f683e82cf059246ea83ed083058641f28f8c6f110711ad61f480788d671acc2e986b4a32702149e351498b523aba887d10f24be381a89bc561078e351a887c78d0f1637522fac5f52d1943ae09e80f6a14303742d894ab1d9a22ac2bf88752845425684a87370e7247748bf82cf211d425687590a10e7e460c1679094a143464c16790a0a1d747c439f91e091d31a8c47450cb8c3217e2864c05306da092280bc6212c99405636f968524e206640159240a0270bec2184d258cee3efa68fd317295112762318465093912ce2de849710a612ca68ec55121923f9246ec1d50abe111c06d815b11b9345e1b794789a27404c3b19014956b211c0e647c78e924fec36b452d8b7a118c27a85ab088e1f1c449852d10ea219c4418ab48a230eb428844db844218bc26d4d0fa03209ec8ac43b7876a0edc59f4cf38af250fa675c27323b9031e2d084b7018d339e0ce938b0b3e572a672c18706524d2a617c69127fd30ae0b98518966b05ccb8944b390e612ca440d2c92b111576040855d030a50d439f8880956b57b403b95f48ed30674392941889a716cc0e885bf092e500ca4484d30a4a1fac3b4889495631c94a314aad88365312440c10108c606144409364811f16c404749e18452089c15149df8b5e4e22438c4f510e127562d980db03a233ac91849d187e64292485d2a32cc9023e2a8844708c6023a430c4472291212636994589073074447846e7875a14a619491a10a2345d413891d4892b075459a93b088c3058c7d2439983a23e4498681f2872b1c6c3ac93b110921dba1bac75908061c6c9b0937112161dbc427931d109620ec194818d2d0620e41cc83ad2b51045628f84f080f31b9c08a94b710c226a4230852900f233bc0ca872508160ea203cc39508c2045443089a91a5214a44ef84950dce2f041068c2b0e36101c91687eb262e144467287550fe624443b786a926e207441088ab10fbe27444ea94b719f64f644e683e3039a0cac0a880d501ae) (ReplayFast.packedGroup 6 0xf3c33589bc8e631e2c4b881d5024e24fc2248a310b7a1d5c2da8731133a44dc3c089ef14f228a472987eb262e13b452b84972bb622544eb841307d23e9a398c7e90e61049e3c58449024e08443c0971914f115662059698839f06447b84127839e1e2c0938a57124a11240508a31004e008408c899d02021564398c78114f115664ce85f30bca28a44bc8a630e121bc486290ab085a431a0e7c9c10891049e5188027004229742b58ed9039e07bc0eb8119024e15643c3961b0c9a24ac4548ed51235049e0eb8019004e1294079849712e224944de80db0202510c3df81272095073e5278a6914ba15ac00c8027094a03cc22480a10be617940e78971133a036c2e387310b1a3c043848a630de241a20e7ca6914ba15ac00c80271462125c22480a10b7a00ac01085590c9a22ac98b8af11292171c3ab87310b1a073c9468f0112b51cc63988c7d882a3e12578c1d51f8929a6224820d129226742ac967e94bb12942784a5b8d525862527c78b1249246e931943f12351cc69a3873094531004ade8a0293ff082c0c8841d29f927f61058fe8939f082ca7e473183221cc24ccc10f2dfd265624b85b32bb6037ca1449798b6e3c02224c0a1089225e479f8a7092f31e44b62486981a62732224ca3d01423cfa067c41b26020674b5240a198fa0284067844910d225e42d38995127228c49f888a924c626644fd943f279a263a4ccd5cf0ed2060c4c781d72911265649c89b900fe49fcade89fa92f355fc2244871a97e22a2434c44918fa55fc51e476b88261df2265c1d50b52491406c91728893132c0508783089115e606e8ed28997028449f88691462033c2248759023600640138e2712e207542bc82150996391c2af8f2d14ae293438284508af331f405080cf10d21dac2bc923714051dae49f8971147a046c00c802b004e00842b2856914c605e40548a4d02b60204803900107d224b407880d91fd915e64b880a1127e033c4348c7d147a112408d80190be217cc015802706fe100c1a2841108620fa415f80f113ae0364846908907720e0c28889bd20ee0dbc14d87488997028449f80cf146226740eb8405030a34242658a03268a2934a60876b0af121a651880a1019e11243c1893f13de25c40ea948511b6280c3ee87e124c6222c6848f6d133a29745314449928a29e44bc85a910d1033e05080cf1c4e11244a28a7912f221a69228eaf115627d498b93d9087e05440ad8a5b14d11ab600c802b0d5a4c2c0bb4859831a100475447e9882a4bf2224d57f08911ab639085c5087e159428a858b0ef253e42078f548afb4c5c455924486a33bf4869834d06a24352224c0a118fa24e451e89631c4e10fc2be92451d5e159445589e9262e1c1422440cf98fa033c70f45ed915219322beca3509a7056c920924483ef056c98c94aa819f1e0c0678925133a04a61078b3c819f04a451881f7019e1e0c71384cb8e36061420281d70eb216f4a1e933b0fd61fcc4f7931712221dbc26584d31e5a21c453144d3887e15943828971089357bc28c41f7938e04a420581ef01420854a1e87eb26e21c9420281d70eb20f8c1f082ab064e0e9429b874f0da6077609b830e825302843c1893e819f1e0c50140a1819e270409481f7014207740108027023228c422489250f0624aa224c449071f0e3c4b844499c4e11243568101287e1fbc44187eb26e20634704843f0bda134c75487e91d2e15f49b0878314d24d2c4fa44d3820250fc3f59371262e063421f8a790eb2134c52b86a5139a43041f188d3217917b600c802701e201e406c904c83ef0774b6d80ce83bb0774abf80ce83bb07dc7048e27019e04a41bf80a1146211243ab81dd10b23c34356943f2dfa17b242cc5f1004e008408c82bf07de0dc468581c31eca390c38ec6d306191c6633380aa8d5b26743c189a483bb17cc2f8875f0eae1124013802b03ba38241bf83450b7a179421686ad07d21c442f683291ef60f847bb8af1109e22642db931d092e50fc4ca46ad803217c401382bf01e25cb403c8511a0fa45b48b182c520e107de067938d0e920284288842d03ed14460678e510eae04a42248e091c4e00ac2f9837f068a14441f485ed06520f848fb9201109e0d643f2931d03ce50fc4a445ed93ea1e0c4f74511804e1d240948021014204642f882bf0cd214422eec123172914461bf85ed004209b418444498802100c4d241f78ada006401086690cce02ac0e540cf98fa28c409480a1124207dc4c781911c3e033a0fbca3d0ada10fc220840103ee28a433384e9092628b44b18077291504a6050856d18fa28c40138021025224844fd8ec1246e263c08c821910b104a609480a114620064015802700425bd4501891b2caa3b644e08a0d13fa471c20281f6825302842b680190be600ac0108449138204a40ca8725268a4d7c1d280ab06860dac0e441298bda00844d9826d123628c400c802b004e008408c91c702521014abf8a0c8253040485c90b127c609fc13c81288893028451880190056009c01083f30816280c48d84490a9206449a191c703ee27f2224c0a10816246c50183f314620064015802700423cec5068759089202ac27489ff09d610448e344eb8b4a125c2de81d702021ab4b0d851d112911262b680190056009c01081cb041a471c0fb89fd0cce3be2050cc7d146213ac7138eb70142)) (q (ReplayFast.packedGroup 6 0x12ac37d87570e6a1cf444d43ff89fa142409f8ace868313f4281804720e5038627e80e101ca02d405d84ad07fe39c412ec137159d010e021827309fa0d02000c27304a613f429d853d075241fc00088030fee09741a0c60f0c123cf47a1845f1c9a56341678f2a84bb000440187f70a7614f412983a920fe010eb55802f006a00fc7118e9120ee3aea000c53b0a7a094c1d4907f1e720e2413984fd06821f6c3fa800127ea09747a085cb2d56010c01a8f3d2ac2388a000c27309fa000402f96ab2d5a388c3078f412ac23cf283fc3470692590479743419e720e2413982591e6a3ce41c482730baa0d0479783330012095a1a0c62b1e823ce49678f47071214ec29e8253075209cc2808503045a0d041b183651d223d2436796b11e861ff4431825709fa018c02f8e711c46558483e8f3d1c9a12b4956507d808a13fc28180c12bc141de27e850320e706f40bc50719d4606a4719506b9d3e06a4717505b9c4206a474650559d2a06a4712504fabf21ac2825d1e921020b348dc502ba0560b3c16982c522c940ae8159073058641fa815c2c705a241aa810c2cf05a63bda80ec6192cb5406e3998781221d375e3c78c768b27406c2c98dd6a0371e1488750078df23012800d1772ce53fe66e1878b1b813fce309870e9fdb18e44664a4f846a293c90d4a59895a29627ecc6791c7a4a2c15a4fa78e524b127c2d04f2df13dee01b967a9eef00dcab64f718aa659da52cc04314b116e601885b8835f15840d74f558b625c5a1cac403072916962d294829e7f0254b144f2d8086520277ec2112e3514362aa850c9cb71c84b7645ab8a0616aa704c60f1c1102f616380bc86a70d4c72d4ef9826254e276cc5552e293b4e305905a815b01240564e6585ce399275bc5b71fb11aae27380a082071aac0814eaf8802577a2c7d6f70b1d3a5e2af93969c8f16f494a4e278b6258c270fd57308b116ae29e92b487ff16aca0342dd87fe0b72704c043089d33ae9868fc4997b1b4c7834c858816390a617c7230c6e3d922f5c5df0bd61c8c32d8bbf99fa1c4224cc5a909312bc60e895d0956f09a41d44ab3808a51c253dc0fd05563212534cb4d02b62f3a533ccbd14bb0bcc03c487f808a031409d80f08c3f187c43f4a598c1e543c11a4a4f8c1248aa05ec0bd1e5128c68bf8737230528a616882d320a92856b918a29142a4402514c27b04f22efa512c5b72c4d285614291129427284c50a901b05260a448104a15942640748cc82952351284e5098a1504f609f481c4a159426409414191dc942709e4140827f205509de50982772cd209e4140916e9427284c5598285051a467a509d15722aa0a4c8ad427784e209dc67549e58d064b8a4eec6092b11276664a89d78f0632624e7cbcb0f062f3a4dac19d2ae91b3663886f118ed151e3668546926b107436681171391247e3668191083a045c2a382090a8a5012460c56d041a512a2b9c3290802075c0c683af2cbe2adc2b988c088930b148e140a1889202843c58a1e8be31c5c0c388928a2b4ca41b985148bdb561c0bb851a8b0306444e7457183a207d20efc4070e36077c91644498892028450f4449889215c43c180a1144a1e3c3f48a108ae302844c58a31014215c422485ed0b0213bc5098557142a193445488ab24c621f498b8f4501fa247c49a895f030a17c401386ad28f627941f98431061e0fa415f491fad32102c1f989f72c22257a2f6c4ef014228c435485ec8d5b05647c845ed942a284c2ab946710fa17b2224c57108920284518891f0d5a1e0c4c585a7142a289439092c711525a7c2e489351426199c7b246ad889215c435680a10b0125e62b484928d5b169c48f80a1142a257c4eb820d126a4fc4455931712f2286c35689b493af028489489b58f0628924bcc0db02b6078a48fc0a1123d15c62b88448928319a49ea457189da028451884e91426257c48f85710b031e3c50845718b521724456886b115623ec98b855708c610fc2218941126a15c4374897902a23e9450d85b70b02078c617876492f316a42e488ad10d622a4931855712f24e4432193ed1e0e3d944fb8a251a1648b4106898a92f315b403b8083039226d44adc54928c915c63a494370c8615c44da49418b521724456886b0aae068c04091112722286c321815b27aa3e92495c8ab02b6465248dc5b71d9121a63c787831491135689c834f220d11260508a22824f16a40e8810109aa58844ec40a18142049c4ba8449123624ac4a08869125229c43c18a7b0fd226844ad84ed14b1256e2ad864d1152498cade943f141121a653885b5087e110c2ad84cb27e259fc4ee88ab14b21a9498b85b710d2131a495c91b0142049c2248f0114e2162c3c1938f14f5246e050812712ea16d40ea84491462299c538854f0f0629ec48d892b13422546106912892574d644549263287e28244a8872d258e24a248dca6712ea25043c3c57d0e6112be24b84ae8e6316a49c44127824e1e2c4b88a310e621e1c52b891b01a6249449f8561003200844e687e109d221ac3ea80a9149a4e4ca788463010226f4501944708fd246e49281d5127e0064010937b14c616dcb2284e90d4a1b540548a4d13ae020406c8ff90e7e3fca3c3c78b0e6224944b88127127e28c425284f101b616cc24b81d50b7a1d5c4e695c90fba1f84348929510a61f5435485270dae) (q (ReplayFast.packedGroup 6 0x13a494243439e56388c091824b00663d040008edb1e6a05fc74881a90a5e14f40e482910a723cf42498f7708f212b45a28f4306b240747a4424b80663d0471180011db63cd40bf8e91035214bc29e81c91e560a4427e853b06de3d243a6873b17062cb4284823b1e7a2cfcab8928502ce393425c82d31e8500ce71180011db63cd40bf8e91035214bc29e81c91e560a4427e80331c9a092c14d8b2906860dbc7a485091e7a0d5e24492848687393479a80011db616542c38c8b117a0b9479e84c71e8612b4593417f89fa140c029836d02fd092e781805f00623cac09182910352021c3d3824b05d23cbc1a590a285d31404281834284973cac1488f3500023b6c1a3836121463cba019c0011db6185c7118f2b05223cd429d853d0a5e013c171969b04a24aac14d834706c23a440e48f03074e3cbc01981a92146017c1c187a7107e2ccc043831707a1069e2529570834b08ec03c416789fa14e42978493097655c20a9c62b2cd5050e02592a481ff04ec177400b8c62002a070c4fd01fd02de28484ad1a29010e80d8592807f11e47bd40019e62000479a400b8a0213fc308949080033aec795800b008604e400082c105a203dc2608f4280030d04748803f02720004781804500d20a141ab82310ffe228c05b80e12b6a3d02070c285049502de1a08e91007e0d5c14282310ff6210c0008f0300d2011409c8471015602a414e81a30985010e0058f2b09fa388c05b80431e82038407fc47108f2494479e40e1806a0d5c14282310ffa1eb40008f031cbe011c7a383051ce102de16880551e85011e02e81210111010e02180471d220dc47a480550ec63d0a023ce2300023c0c31b8043045214f429781510352072402381211ce20c1402a8f4315ae184c3b18f4880ab0ba426090ea808f04f453e83e90439002e795828500860d5c0008f0309fa393401d82cf04621fd43fe87f70fb61edc3d6881b008e03fc7118123028611c40058f3d0c2a117422b8055094a3a4407181a9000e021a005c03b06ae08c43fe87ad10c61edc3fd87cd0fea1f6c021800b0352021c003800901c6111c0b2400b9c1a13cc74880e106e20d8c7a48f2f001622ec36a8f42801711d423b8507088e038c003800b016e021cb5981e7034e0e1ca7241438246023404481a900123a441b883631e923cbcb5983b5063503fe31b8f2b1c9a0b3c114822f0a0213fc14e87df11d20bba023ce4d00760d5c7958285059e08c43fd88431e8211647a08f2b050a010c11784fd0a0614e429d852f0346011c71182a903523a441b881791e921d3402a873b1e7a124c23c8cc0808f068c72680011e0608a42cc859509fe140c03483411d22069402380ff1e7a012c01680d10266122ca1340ff86823a443018e4d00760d5c14282cf04621ffc45187fd10c61fec47287cd0086383427984fd1e5a22ec22784731e8604fc56780db02ce1b440a281431e8e3cbc314836517be19247a486eb0955011e1a08e910c0600ec1ab8285059e08c43fb881b0ffe228c3fe87b700023c0c0ad92c11ce20c147a386290c920f3418e404386ae000478184fd0a7614bc0238e910086388c1eb8f2b050a16ac7a080ff1e921d3439d8d5702b62f3207fc0471d2200fc1eb8ebb1e560a141ab822f00023c0c0218e230b563d04b5687fd10c61fd4301836b034601a4114821f09fe13f4281901d1e860b4439a804520fa04e40168bbb1ce21ebc059847101d203fca6e844d1e7903fe0ad8153151613945e480ff12aa1e4a39ad01d04b916ae27e829d1926056c5d043d78086388c0238e91007e0d5c0008f030a0213f479582850b560a74ab08e4319263cf41bf860f0a1208dc7a487fb0c26210c1eb870e8b57011c79582851d2200fc1ab8f412d5a1fec4218f2b09873d0422cc73f08520f621b5c0471d2200fc795828506ae3d04b5687f500023c0c0218e2300d208a4117821f09fe13f428189ad1926116480e8f4305a21f7c17791d3008a41f454f802d015639c45d080b309ca05541b58c9088b33d0429d852f1e921d3439d8c9686d703fc3c94043808e3a441ab80011e0608a428084ff09fa14f42978077051606a40e48b1d168e010c7a496b10a121ff479e87ad06d618dc30a8f2b07e217e42618e4d02460b3c0468b3108e21a7c22c44c39e5608bc7a182d105de2cc21f8c05109850dae7a4853b0a5e3d043a6873b1695010e1ab852f008e14f403b81c91d2206a41458b1d007e0004781822f203a3d0cb0087fd0f5a0dac738805d0086021a1b5c0770452165c2ca83050d1e140427f84fd055258ec7f9425d85de01e2023c4fd0a061cf40bf805504ba40740238f4884bb3cf41ab8e4d045e16542c38f43098e0b5425682ef19c1011e1ab84fd02f6068c29e852f0a0605fc02381cb1c460a2c02a8f3d0c1e1cf4726803b046e1fec421836b0ffa1eb43db825d07e10dae210873907b109762dc8e7109fa0b047958123010e023400380e3088e09721abc34706aa0d5c1a48e911e923cbc2d58f41051a1cf4726850324ae0dac79e87351c451cf602696888e6b40747a185ab1e8211e416a8a588b57184cb2d400184a600041a385ab20fd000600083831e5e14041bf85030689010e0908f2a8003010c3fa9273000209cc12c82570c5e018c7a383071ce10dae27e8503008e0dac0bf43d78e660f5a255c44f094e) (ReplayFast.packedGroup 6 0x16642ca84ff0a0618ec182826d01a25102070c2c501720aac11180d3068e16642ca84ff0a06038415887f506ce0cc401c8145079a0d4c19a832f0bb6175c1bf838307020adc408879700b60d0c114863b060a09b40688303005a0904776444d9e420ffe172807886630d1c16280b901c20ac43fa83671d3e3a241b783cd1d661b6c1a38fab06623a341818ea285634a0c15840e181c20b1405c83471d623edc0a283ff1df60d9c3fa92830fb60adc2eb833487ff0b1405c836f1fd60f5e1a983cd9056204c15842e985261cec32440e1858a02e4155834709fa56ac40892830ff2206421482e901c23a7c1b38e8906de3acc01983571d4d0d9e01d82850461038641487f9058a02e41118347007205141a9832f066a0dfc1c183810b9e176c11c879700b603841378aab06873c44793836f1dad038695b80e11cd63b5c1808eec85d30b1405c95ab250620642148341102220a43fc867904460d1c1748eab1f5e3f8401c814506de0cd477985cf050a48aa1a0c29306390ba636d8353066a3aac00682930c5217fc39d940a81c3038414d823b04823c44b968f2681c31f7c55582451e22345c793407d8c2e0384019807d053608ec17492ab1ead0ba67a984fd0a7614f429781c91eae3a5482a83610a123c141d38b5080fb00cc07080010172185c11182e905820934029852f0a7a0724305803d08760d1c27e8e251ea63d5c74a81a906c214245948f4f028a1e54b5a8ed30f9201f43c942e98066038430b82e906820934029852f0a7a072427e8f531d2a4154936434185ca3d5a174c0e10066034c2c384450b2a131c27e853d0a5e0ba40e48e951ea63d9c82a8b7285d3038401982e901a65b7a174c6170a7a14bc1268053039201ec74a824b81a6161c2228595098e13f42848b3b1a2a06a42568f9a80f7034c2c384450b2a131c27e8e3b016e385a019c0e1088a034c30b80010b2a13f42c382c500f6131c12582e91c7612b4019824d1a2a014c2848e16806738ec25680d3007a000405c82f12dbe0d8470b80331c510ba60698001058a182c27e853d0a5e048c17482f12dbe0d840e4834105220d0c756850903522ca21a1c2c5007a02e4256867724f10d0601e80b91f363a6c7b784ad0067142401942e981a6161c2228595098e13f412687df00a60a4474d80b71f35092e000823b02ff0b1403c407b80020b14070860b087602e411384fd0a7a14bc005807b04de0a6c11d817f0496054428481c9167606a482d8e3f1c3218bcad5892d10220ed431c825884970a6c1378001058a02e4125836d1d62385c7ec8e8c84970a6c1378001058a02e47db86792b56205c1258e171c420d9c26d86db1c51092e16280b91fb23c420bfce2b1f3e3f64785407b844e002c00082c501c2182c21d80b90c2e088c28084ff00f6092c74d8f9f00a60d9c33c95ab049a05fc7b7424b81c2089c005800100f60b1417483410fbe02e41254341844e185c28084ff052209e470b8e2100a618dc474824c85d30db41728e9b1c2e0a443ef407b858a00f421d80b909fa14f429781510a120724174836105ca2cec3ef807b05220f244968e1880f7088c7158f6f1f3e01ec0a286b885d30544297853d039213f47c58e2f20d60a4459442e386020342070c6d501c1092e113800b0582182c21d82230a0213fc74f8fb706ce19e47b982b502ff1b6c40888b90c4e23a2070c0e11c96034c17840e1853e392c22280d30b2a13f42c3836d06c20b94263817f01c23dbc7c18e991e123d3c256850904f23312070c53b0a7a05fc1d380d30b0e11142ca84c7053e03842848e9b1d2a3ab42568e8d04f20e0c64f417f8c2e089c29d853d0c6e390c56b816786060e92070ce4b058200f400080b901c200cc4698eac81c30a7c27e853b0a7a12b47b38f9b01c20e9c790827907063282070c617044e140427f86370bf21aec56b40338c164ab442d879525063ca47cd400189fa000476d8f3500660384725929b2ac20b8c172836f06da0d8479e8e4d1e863d247988e911e5e182c83340e180023b6c79a803304963d240bf80e11e7a059c174836d1d220ffc75d416780023b6c79a824b1e923d04798873b1e560a4c297853b0e9a059c72680e11e7a16542c3861d1e86131c16984ad199208fc68c42e980023b6c79a803304963d247a08f310e7614bc29d874d02ce39340708f3d009216542c3825105ca3d0c26382e9095a3cbc1a68d4a8497140427e853b0a5e18841b7834082ff000476d850109fa14ec297824b02fe3d2431083418e9e1c3a0bfc0e11e7a00cc75d83411d221424374824b1e8213f429d852f1e621d340bf424b80663cd479581671c9a3aec1a08e9101c23cf401e8f410c02000476d84fd0a7614bc1b783611e923cc43a68f2f0a120a4c39d879519aa4ab411d80dd1a45059e7a080e11e7a18040008edb0066012479a82e32e5a3d24125836d06c2059c7988e911e5e046c28480410c95092e0008edb0066012479a82e32e5a3d240708f3d1e8213f429d852f0e7a3a44798874d0a1205fe1ac873b1aad059e0008edb0066012479a82e32e5a3d240708f3d09fa0db4748850902762b3a070c0011db600cc27e848b250900ce7988e231e6a000476d853d0a5e05fc74881c9035200cc7a0824b0686393402782e302ce0384b968b4506b23d221a1c0011db613f41a1836baae2)))) (q (q (ReplayFast.packedGroup 6 0x140428181e11df63b9476b95ab04f218bc408863902cd0786162803b04461fd41b381e10461088e16280b90a02140c93992832b563e7c79282851f7e174c0b3d14504b1038600582c501720d1c0708e9f1d323ac474d83612b56090474440e18016059c16280b9068e038411182b106ca3fac7d182571dfd0ac616280b91f6e3e2c7748257ab560906965836684470da41b08fba81c3002c0b382290556140427f84fd044603841b08faf0c6e0a6c30b803315ae17e47d695710d3e49ba070c00b044600e40b382c501720d1c12095ab10221fe4420825701c23b9212bc25704520b1415580d3068e140428183671d6a3bcc31b8eed084601e417791450e72140427f84fd07aa068c474892c84af1404281839a848308a416280b90a0213fc7cf8efb1fbe0d9c31b87f525060ad433886770bf218447f142238072059c16280b9068e069c1b082231f3e3bec14983670fea1ffc94188a325fe174c15a42238bfe56ac40887f9118608e40838ee4834f17fc7db8f8b2b565cc40834167858a02e415583471f0e3dccad588110ff2230c7b783671dc20dbc7c481671f0218a42ff82e882cf0dbc7c482290c6e0a6c30b803315ae3df4172926e820f18a417440e18c1a08e2006c2f100f1002e006800b045e0c9c16280b90556034c1a38e9b06f60d9c3fa9273250656ac75883411d1a08a40b3400d801600ec16280b904460d1c0a2800d01c256ac40888150ff220a4118823904de0a2413885cf0ba20ccc3cf837f00b63c2c5558f9681c3003400580e1020e3e7c1ed81a71f1e0c1c73b41a7834e07861388f0a834f0b141a392d71e15041e198800d801608bc07083db064e0b1405c83470a0213fc27e853b0a5e0a141b3837b0fea1fdc9399283103656ac00682291e520ad4338810706063f8c30c87090bf218dc3a7410784523f1c7e1863b020d059e31d825d020f140427f9492801b02e416295ab056a174c1718f251e2e003408f83071cdd0036162831e80170d1c083800b1d1205140068ed707060d4c41583330bae17547df928b05c500360058e890072041c193837b01c20f6c77682c501720d1c27e83031df656ac40888150f561f2c3db800d1c3a048c14881a9011a038cb5a8471094a111ca3a8ef0801b00e416280b92b5620543db82290dd20f6c7768e0b07ba0f7c15580d30b32165427f84f30a0601a418080d11cd600b408f92c10096038c0f08ef1095a129c791400b81c20f6c006800b02ce3ea41818fb682cf041c006800b01c20f6c19383470a7614f41b781a70482059c16280b90556088c06982b100b601a41818ea31c6641c401c8145052216e43d39283065e1e4a120c11f07ba0b1405c822309e613f47088eb11fd600e40a286db04820ad44088815105249d43f887b72d66038c1c284a52ae23f4c21d860b1da6142445c84650955090633b83ff1fc5069e006800b01c20f6c0d3830506023f1a0d3c3db1d0a0c0c73f400b820e0c9c29d853d074e00341a381a704f20e0c005824106a620acb598009028a095c7568803251234921a9c80710260d0617185d31f7d0906005838304f2089c07083db07ba0b1415580d3068e16642ca84ff09fa140c29c834106a60dbc7d482f1176e1f7c67688f104820c1c59980d11e7e00b21a9c3831d663f9c0a28d25102220a431c83330baa0b8a005c383044e0c9c16283470a0213fc30e800b068219fc2fc862705c6200c41392891f7e175c19981451d3e0dbc75943419f6e0dbc7f5400b844e1ba41bc82e50682002c7258eb12dae38fc0d48b3286831ba429d852f0e9a33c439d9686834f0b141a18f11089a0b1430280b91e52205c468867709fa069a006c107058a02e427e86792b56204440b863911a2003419a83431e220ffc7908605034f234c34c81a71e350cd613c83830c5e0962171c27907060962045c2470d52089c15585390a7619041a982e515ad003605c82c52b56205435480e107b6003419a8247048a0b8c31b835306de0b941a080b9058a56ac40b88d1102a204433c84fd01163f847ed95710c0a4ba21a0c0b9058a56ac941881906810d4e05c82c52b564a0c40c8faf068310a41a042e3844e02e4155822301a616642ca850109fe13f428185f915ae1a7c17292a51d3e3ea47d68039028a10ec3cf805b05c600b219ac00d01720b14ad58815102219e415587df24de0a4c148808b1c9638bc71b836f00fa3902045c0b904460d1c7558faf1f9600e40a2836f066a3f82006c26f053608ec14c96d7001a0dbc2ee8e2e801b0b1405c95ab250620641a988110cf2088c29d852f0e9a0edc00685dd1c81003641486db011600340a28eab0bfe51b21a9c4fd125a0d047684107858a02e41118347020e3b9419886792b56204440a881711a23a6c7c58039028a0dbc7d181a509fa0cd47c9957124de12941728f9b0c0a1a6219ac6db105210ec305879f1172189c475433181c20f6c7c783031f3d0cbe2ec82b4856f165cae041079dca03841ed8327058a02e429d853d1f160e9c7858f8f020e3ca41ff8f9a820f3e2c16280b9102a205c3de88a51d8e10b4083841f0ece0adc7cf867925a10ade113850109fe4d441238078820f07bc0ff8e77023e018c08340e1858a02e407082b71dca3a6c7c5836f07ae3e8a15bc0e1058a02e41a3803b056e051474d42b796d6574c15b42b18452) (q (ReplayFast.packedGroup 6 0x428c79040b781a6161c36a85950446131c006800b09fa02dc14f8e4b05823ecc74f8fb71f5a181c03d84ad119a0384662884102b63e2c1a385970a761ddcb1984290f020f62120c4fd175a111c2488ba8816f1b54111800d001602da11cc12311a2208c18f40e1975608ec5de40b79f6638bc74f8fb71f5a0b4c09180310c0e12b403d88cd119e49d43d587b71176038c072800702b6021a05ac1a907062cca045c2df00f10036006827104f23b94006827d04f609e400480011c563e2c16b8e4b1f2d0036006826f001200042808e8d011608bc05a82c105a649bc78883431e423c6c97986830c3a3c244128f0a816b022c00684fd016a4a141118f1f09160a5471040b5801a02d4790808b045e3a340058f251e36181c256807b119a49d49568342816b022c004800105b601e2045c00d1dae0a14785407b8ce64b72006c00b001200041a384fd01c200e403d800d05ee18dc0459021016e0a141438e2b2ac23e6c34682390ffa3a147e987b7016a047c25680e2847313f4ab083470c121a3433987ff11a21a642568f92816f18dc045902105ee13f477d8e6b0472233c77b867304823bc4ab080b684830904125c6070d31022e115850109fe022a11cc11f016a00e4115850109fe1edc43182391de2090495680e31dfe408430c86830bf1090625686d51ded08e63db811f016a08ac28084ff09fa18542fc86832042038c25296ca801b01ec00641539dd20a247d7400d82a600347794153850a0a247cb40b79c3a0a44772407b81c209bc00480010456034c2ca84fd0b0e054c109807b00d208e417a826d05725abc9378621098e09047d98fbb1f5a0b4c05b42418a0214ec29e92f3074901ee004800102a6084c1378241049638bc71d8e4105ae0b4c937807b1c6d092e12080090002054c10980e104de14f429782911f160b5c9378fa303923e6c7c982d3049509061b78e2f05223e2a11cc4ff0a060124abb422389fa0d5a109c22b0a0213fc341861d0bf1054e31b815305220a547cb41678a123f2a0a9c63702a638e41498e2a82a709bc00480010bbe012412684ff0a0608ac03482b9005903861a3800900020384005826f02a6385c1488e9a82a708ac06985990b2e165427f85030a7614f42c3804900d200b417b82f505725abc3bf82091d4649bc30e8ead011a131c1698cf7184e101468d40e18456140427f84fd00663a241678289050e3aac70b82f70c6e55847338ea7016a047c30782390ffa1edc071808d01171a0c9ce400b8012000417f800a80fb09f40a9400b80fa00cc00583470116059c070417f823e0c7a0b3c2c11dca39dc138811f25de08c2070c00b0012000417c8f0a8117022c03ec009000208ac34480e100160d1c2808e9b1f2e01f47c78f8b25e60dbc17f82f91ede3e8c73b8f0b028a0e3413e815325025aca03ec00905fa0002005c00900020bf400480010456002c28084ff00fa188441040e18a0213fc31886170bf101f629d853d00120004005807d05a6059c12983a904f214bc214874b01c23eec7d484310e720e246b740e185fe140497980e10a7614bc3a5853d04a60ea41108fc31d023ab47f38f8307123f4405a806300721ce40a28a072b490386115850109fe03820b3c22b0a0213fc17c8f2101c31874410407d80160024000807d05ae01e203ec00900020be4005800900021a24115850109fe01f42fc8243048e185c07087de80fb002400082fd0012000417f86310c4e177c005822b0b32140427f853b0a7a0ea4104807d04764d447888fa90712150203ec5010a0614ec29e83a9068a0de437480e1001200041a387df048a3c443ef822b09fe140c03e82b92575038613c82931e3d01f629e8599041213f412d880724e6210c40c8fa908460e2418d8ba319420f449a08c1280170024000850300fa002c1be407d80120004280850301c201f41bd400b8a7614f400540e18012000404582ff07d20b04344822b068e0d940708167054609dc0bf8e6b1dae3bcc0d3c11f1f9105fe29d853d074e0004115868901c20bfc1b387f524e6069c0bf82131e12054c7c0421387060e0417e8f16834f14ec29e83a71cea39bc1c1817f885232720b3c00905f20002046cead095a3a9a045c00900021a24115808b06f60be4070808d2042140427f86191041038628084ff2939022e280850300fb14ec29e834500170be417e83a88013034c00580090556022c0bf400b801601f4004408d854609dc3ef407d86c20b14155807c81171b441784033807600e4744400d85263b92005c00b1d32002401982c50556034c368800c80670aac05c82c5006601f606986d104b900ce27e853b0a5e0dbc7b78f8900663df403e85090e9a3e04149873b19aa08ec6914033807213f4ab89285094a11c401980e30f66230c3d5808b1c520a440d4808c811711c427e95611f020a4c95440338246122c714400980160b1405c834709fa14f4070816700660d841b78f871d323c247b78f890cf256ac01c862f04f220447ec92b90c721f2c7148e751c5a564c7bc80091d8610b409981ff0426068c0b285091efa4a14ab0944f01161f7a019c00b1ee6059c0708369058a02e415584fd1e223edc7dd8f8b04f2069c7ec8faf1c5e00ccab08fac83c33e8c2848f9282cf0384005834702ce0b1405c8f871e123b84ad582711cb9059e16280b9068e) (ReplayFast.packedGroup 6 0x30241c0825708420fac3ad858b056243dc0b18e0086630e043c7878d04ae10841f5833121ee30240ac8b8686630e0421083eb04ae1e341cd80e1042e0674396875b06610e6e9179202871b4d3ca9043818f1e1e34070825708420e0410b8db118122e1c20d815922f20daa1c0c41d01c21e343c78c0907021d8c374838d0ee2095c21083eb0eb6165c2c585c514e236c463b8a6d1c024cec2b382b11b160544aa581b7074e0dac8bb863f1e3a18749ae43818eb60e0438586130c321dcc36b438188420fac1c0438d88420fac28286f90e1a0e06906842923d90dae9ec834393860732070c42107d603841a1859f166e1e341b5841d27dd0dae210922f22790d0e3c6842107d6095c0708dd70f1e1e348a38db1267610646c543338f1e0cca070c25708420fac1a180e10702451c3c78b99267610645eb40e188420fac070825708420fac1b5434388420fac1c681ef068603821c6c42107d6095c3c7875b228e1dcc1cd83432dd244bc99d838d076e24f449f8b81181e159467a43b78b8a198c7608ce2871b451c3b9838c87371e3c390875b143a314450f912f181e3d945ae40e18b3e2cdc3c780e11ac50d0e12b842107d60d0c1b5c36b0eb6167c59b833f228e44ec3b983290f1e0e365008b531406338a1a1c25708420fac3ad838d06861e3caa5913b065256f4621438da28e1dcc3c78b15133626746714257ab7a095a1c0c78f17c10dae1e0913c86cf2c5c3c58b1486af17e4134819886a71e2c5cc434382b243321a0c78d1c010cce3c68c088663552c1d242b18ace4b6a12bc25708420fac3ad833f07e60ac4805878f0f1a362a197c6f30df2361a171d035241a4bc4385940d0c261864902917b240e482423c828f19a23cb212bc42107d61d6c19f83f30562402c12b93cd05c50ba65a088bc82ef00ac00c843f02ee3b22172c78f14010b8e3c78c4285af1d6c9a842b184ae0ac43c78c5085631e3c9e6878d1b6109663c58c5084af0fec1fb824b8f1e358a120c8bd0c42596211cc42923c508c62b68c0f19e9089618294c484470bac109d4e100f106961768fa100f105fe5dc852119c903861d5913c816f449c42740b5a04e0a0c8f3408d877e4762019c56d26bd00361d5832923e9002e0ff8137043100260058347001a023401980b5016e08c43fb881b0012000407084271f520bec0bf8e7a81c30d1c00680b5011a00cc05b823101171fdc40d831c801702d400480010116038400585970a761ddc05a86d700f20fa40b3c6690085038600580b5016e0d1c006808d006608c43ff88d1001200043ef82df07d21b5c3fb881b0ffa08ac27e81671d5a069425280e11f9e084c19284291f35084e09180db048238ea0d2c7df0b2e14ec3bb886304560aec28084ff034a3f9c9568fcf0c2a17e43298042834b140427f84fd0425059e28084ff09fa18240b381a50d3219c43b18feb0427184cb1f8708834b13f425284ad01c23f4a0b3c6090fbe0fa427e867300f63f5425280e11f2610a45d380db0649038630a96ca816f02d40058009000202dc03c80e105be1b5a070c08d1dd102de04680b5016e002c070800d1dee01e40b383e90b2e14ec3bb850109fa184c3848ee50cd210a43d441678ec63bfa083c429174d03860698a5c816f023405a80090002022c77440b5811a408436a800900020234810868300160b3c74482c1001a08ac28084ff0a7214ec05a80b70bf2038432040b7859e02340048001001a0b0481080b5016e3bc474484fd0c323bfc28486a1198a037c5d640e1816e3bc42cb853b05ee0bd4735877f023e038427695a081c33bcc27e853b0a5e279477f87472aa102de341861b09721a9a05ac08d0012000481080b50d0608ac28084ff1f32432c1bd40b58a02140ca4a8344811b002c00480010a7214ec05a808d016e059c070810682cf069405bc00b001a02d404680b7001200040b387df05b61b5a0b3c5390a760b04083926f1d3e3ebc30e82131f5a00e4126864100920bdc7178e7b0246191a083c2d31f6502de04680b51f161cfc7d7408d816a002c00480010a7214ec1b7808d020e02dc109952302cd02de05b8fda82cf0b5c0f04107811a14bc05a836f0a761d34004800105ae003427e810724de33540b381e18c3a0934009954882cf3ab47f385091f9d041e046836f0a02002400092f3016a0034005834702ce3f6c7568fe31f063f9c7cd86db0bfe041c45f88c524e61f6c3d692591e420bdc14c8e811c7606a42dc4167816a14ec0048001001614e4070d523042502de7f3873b1f35023627e836b05a61a4429780b506de14ec3a685010012000497982d7001a002c06985950b0e131c04680b7095a3f4c7e58f7d1fae3e4c33986290bfa089436d873b13b6502a05bc7df0a5e14ec3a6822f09fa345468c81e1016e3fac7f08fd71f1219cc31485fd28261a6423c88c91c8249cc14c8335068502de39d8166811b034c2c38595098e14bc29d874d1d5602347598e9b0e76346205ac00d0016002400080d3068e1654280853d0b0e14bc36a8223098e02dc16b92f306de392c0e480e105a61f7c14d80b51d62385c753808d0ce608e412540b58a7614f41d382571c6e3df47c980b51e35095e27e84ad1a2a2ce428481e103523902070c52f0a7a072411184fd1d5a38ec7e78f831fce3e6c01c850903525ad459487c90536))) (q (ReplayFast.packedGroup 6 0x162c5a189e913ce34f43c38d3b06b715941ad87a30bf10f3698b8e9c82d7080c006816b079a108c0ac8b650f162d9a1e6c00d040606ac0b58423079a374c8a48b66879b080c2da81ab03aa079c3f087d510620fac006859f0de61e2c5b28331226e0f1c0d7818318b20d7c6b68b3708362ab4104822f043a0bfc097897e85c737340dbc78b1b9d05ae006820303560fac2c5875b0ea6167cade833f036e3c040b541b7a75e1c348ff81b70f1634f41948d6c836f34fc1948d6e82d70cfc0ea85b50a0a0ac40a8816b02e2079c3ee88470846115c194936122760fcc0db81bd05c628fca3083cc88af35b43c58d6e85c71bcc3c582e3076235b2211cd3f0f1634f21e6cc5b267635ba0d5c00d03560f346ca878b1b250f3600681ab14221d6c5078c0f0e4234cc7b2874f0e922d642b286e91b2259246c941abaafe06aa1c0c56506b506ae1e682030702108c6d88561226e31443f481ab19f256f46b141ab884636c489b815918a2105456381ab0d8613944e48aad1b3203f46b18081035e13843eb8d9f0f86496a0d5c42302b236c41e38ac71b4a06ac6cc95bd1ac606bc3e9931703c6036c2748d9e835715fc2bd85770ac2020423181ab0fa221f42f884cf14b6358a211cdb116ba1bcc2da859f18fa31440e88423272a36aa211c59f18fa162c628875b0ace0ac40a8816b2492108c6b143d78eba162c20983d68847074450f8a1d0eba162c0f384610fb90f3610183cd2afe115c3c5875b0eba162c2118a2114462d7c0e88567056205440b58f9124921f746b28461a4c64fcc1f983d78d8a0f5a22bd57f0f16115cade8d6488af0e04101855b0b6a113689a87d5115a4d62211c59f16be31f462943cd8702080c3c583cd2afe11746d643cd8f160f341eec6f908c10f363ad8dad143628641188b5a870355fc69b878b1a690d6e1e687010e8d080e101835b15ea2f844af895d0eb61e2c1188be286b7115c2cf8423089a0d6c63e957f07020f743c58475a6762e6a1c0cc092b9a2e621adc4570406108c580844d15e61e2c581835b1d0e105499d8aec86b7115c1c0835a88e71e2c581444d88ae103c1c0843488472f2c226842287031d6c239838112a6255c118838108462f2a1c0c47508e64cec1c095bd07bb2f643c58bd687031d6c2c58e511e0e184c388838108ee0f74331895888ef162c22b8e510eb63c1c30987110702103c3b9895919c511d62cf845708e631f43ad8b99128e25243c58231173511ce22b820316021e2cabf8b0288af003422b845997da1e2c5f54457801a080c57b896312c21d6c118439b8e421d6c2e2833f18420e6c6714203801a1164101845717d61c84239874f0e921594374964917d111ce00684590406258c4b081fc88cb2e3499d8ba288bb1be4b244459aafe080a22bc203089b0034abf8bc68407080c5e582030eb630245f086f3078e1134ade833f25462f5a226c75b0e1618641ffc61329e9080e00682030f162fb2101c4230f161d6c10183af07862f645d8872d081e097c0cc420384060f7e207872d27cd080e5f183df0ab6169c3ad859f0b162f640c3933b173610541ff86e908ae080c29b844c88af4cec5cd81870ab6169c1078a93121a2fcc2b1844da5b60544419923287ff156c0d1858b07fe083c549890d17e6158c22892db17f205445cf969e87ff167c2c582032a2614dca9343df83461d6c0bd870d07fe0cfc21183df17b2544480383af23f50f7e37983c707be47ec5ea832917bd0ffe1ff84238f162f321ffc40f0e5a1c340d1817b0eb6066412f878b17620f0c60290071db90f7e1e3815f0dea43d216bc2d726bd0f763ad8e871e0e396c34243d7aa420f56af486d7079b18543099328876f1a8c36b40b7880202dc9b0439b8b3e162c2b293070e9e18c44844381887e3cec0db8ec886b71dcc21a4331878e54c2174c0150155095e108819526f105262d485c8801b00340a4878d0f1e27bc4f68d5b0d8a338a0a4c00d0eb60ba412b878f0f1a2f2c5a489ef13da356c60783b5030e1c84932814885d30034ade878f1a59095e3c78d3484731e3c6ad414999fa3552070c5fd0ce6192471a86ae80c7018c612400d88420fac12b80e1066200343ad8149067e08e420d8216847308e4901414988420fac12b80e1066200343908149042e106c95841fd8eb6303a0a4c42107d6095c0708331001a1d6c2c5814903fa179400c843f2cb20d6ca1b824e83fb10841f5825701c20cc400681490f1e1c843ad82e903fa089c1ad839b177d0ba617487490c42563c1d583c116a50ba630b839a85af184c3a741fd88420fac12b80e10662003416b82170eb61d742fc87210b2e171474381fd274a159438894d482931c843ad875d0b2e162c2e2817b2c1215940bb93070e0217e43a7863311ce07f40a4400d8e421d6c2cb85c50ada0e043b983b7067e0ba40db93a71eca3cec319861326ba1e3c500800d14390ba63ad8773076e0cfc390875d0b1639447b286132cb210fc1cd822705d10e6eac783ab077e303c33489b087030e0487b839b242e0d64901439b8eb61d742cb85c507350e9e310935c873715b49018355069646148fe82270c420cfc80a8ec1032a18fc2fc43818eb6552c8fe9203069a0d2490b91852caa49ea198c25708420fac3ad83810662552c8fe9203069a0d2490b940d23090cc63c6878f0662) (q (ReplayFast.packedGroup 6 0x173ca1f80b707321e0c3f589d902a22cbc9b890a5039a335c19385650e0a17461bc837b07d2187a2e7c4010b6a2cac729912f214a23cc3f58c9519a605449b885650e0a5c4c28c81cd0e920c9c333928706f511965d28baf08021194577933b1ca61e0c5d0926317664c2c45494ab175911964a5894d08ca1e0c5d088f5176516ae3c18bb28b27164c651878f1939164e2c985ab0b732ebc3c78ba68b5716d42d589bb137a32ac65b931102a21e1466d87212bca23d42c58b2b2e3e16e466945ab8b561e0c0c68401073205443c789b9136e32ec39095e511ea162c59190a5196a16e62b296168b27164c64a8c8f0f1215ec64c45938b264cec65585ab8f1e32a22c9c347194632743c48ca70af705acb2345779e0e4f6c72845638e6615042b18c948a831e2c2a04563994652cc60d4541983a325c656933b194914f6108809f2d160a8430b82a68a770cfcb4286e3274d14e606c93aa8a5f5b743e34507a05645c48de82c92109140e9d4842a89ff4eecae844f3833a105ca3044db96821d22267d24f1fc9130e1b494788957181c01e844a894f180c147922a88c30a0c018880088b715942a5443f858e048405e93e9063d0ffe7ce848f0a9e15545c343d78786351a1b3d14d0ec645421add0490ec641120b5c00d02d61054118875b0b3e56f436280b12a020cfc2a4836702f6053c21883ef06b60e36114822b06150d6e3ae86c50b3e24d4050838d016215243ad952128c20d6c32a93eb0c2a13c405780ef00b10e36113835b0c2e54821b3c00d02d602c429a89350142118411884a6865f1d6c3ae838c840753249eb41ab8fba148cb87416b801a5b6cade800d046206ac101858b07de0cbc23083ff02d60d9c0ac843f226e15cc8978a0507e64f9c29a83d6887f10fca778c44887f05640ea875d0ea60ca49968187075e31dc4cd86f30e2e0d749b9882f07e623bc7a886c50c860d6a1b3c36726762d543c58b5282d7162c118832f08c20ffc0b583b687ff00ac00c843f0bd905ae230832f001a0fbc10181ab0b6a1d6c2c584ab0a6a158c0b583ff0e16133c47984c302a21a9428d845b002e4d443b544c383aa1d6c3a9858b11e6394c0a887eb0a364c5c9b881e907c6034c15582ef044e581c45e935127d659421ffc5b50d460ffc35184c3099f0fcc9f344c383aa1d4c2c588f31ca605443f5851b262e4dc431181e91d7a0f8a255c23108c20cbc00684a78b16179c1eb4461aafe0032197c00d2b7a08c410181ab02f655fc386832f08c230c461a8b0b18720ef4378815b21e911861db84611a5e355c1a8c40121490cbe3ad833f0e1a129c1a8822f09560cbc26186f3107a24cc5a88163106a556439f93eb21fd0cbe0ea8159226e15cc6c3832f11e1130e5aa8b830652058c37c90ee89571c34b7d84ab162e2c4c9508b0c8957056487790f5078e4e12253c22706a224c44f8898323e227aa23bc011284911860ea937b0f1635521dbcb4907371e2c5a5438982b20f0c8814231ab7a08c21adc3b72a4108c610185b5035600342cf8c7d073611841c482310f161d6c19f957f06b6267c4d0875d08261b14a7a95210d46187430c83ef20010d6e4cf89a106521d6c3ae858b0caa4fac6318c1d0aae0eb420986c527ce548429a83d518e65bec0b194ae84630e242cf8c7d0eb626144c3823106b50e260ea8753016e1e2c1ed84772afe28141c48d8688ef55fc5044461840606ac006859f18fa0e6cabf95bd08c21e2c61c4461aafe07543ad858b08ae10040c6878b073205441588ea91aad115e3c58d2e8847063424c439b8eb60e6c4f689ef0462162c006839b13de167c63e8c3713da06ac3ad875d0ea6356c20995bd0d8a4f9c69695210a6a1c5420083d50e1a53a490b83ef0d461b5c32a93eb1a8232541dd8fcd1d5e23b21cdc00d0b3e31f40d582030eb60e6c4ce899b0462162c2cf8c7d03aa1d6c63b842318861cb42078195074a552c15883a318e1108e2cf8c7d13362674950838918e10e6e0d5933b2b7a0034abf859f18fa080c0d58d811402362c1cd83891b090e6e0ea83a28713159c1eb43818cc628021adc78b188905de3c58aba82d730e43c58c36801b0d6c0b581770e42080c0d581d5001a1d6c3ae858b07124b4c1cd8d6d13f60f6c6b583810bf215b43d1438986b605ac0bb83eb0356108c20e81910eb60dfc19f83290b3e3a1c8fe8209060a468c1c491f4884706ac1ad817702d6003499d875b0e4226344c78422848349ec120439b8b8a3b041cd435b801a05ac1ad81768847303c7b2439b8736338c3b9931286b71d6c4f389e9046105de00681771686080c0d581d51a7a0d6c3c38d3a86b705dc00689e713d205ac390875b0eba162c1ad417782d6080c0d581d5001a1d6c3ae8177127224dc5b283db08462d8c23085f8884700340bb8b6502d61c8410181ab03aa162c1ed838116c50f6e2a793d682ef05ac10181ab03aa003446d81770fc2222c7b691490e42162c1c08dcc84cb09941d44177840606ac0ea88db0fc2222c7b6800d07d6108c0ac83db0eb61d742c5816b02ee17e422b84618aca1e8a22bc17b1ad643349a88aad042d05de51e81770ab64f5c51a43db845a08ac4fc960921c2433487683db042e106c87b44238356108c194875b06fe0cfc0b5872107d644ec058821688471d6c0b58721040606ac0ea800d0eba) (ReplayFast.packedGroup 6 0x13b41cf49f9a29225fa4f8d5bd0d9527ae4f5957f271e104c9f3892d12fa167c3ad816b0a921cac27084ed09d202849228acf065e255445984cb29ea1f1403c86610c2e0fa41798a810866034c092942b042927ae3658985265a25fc4f389b5882226d24f4c4cb159d279e4d789db8802130a4ebc215086d27167dc85ce93871e3c62b49b5a5fa3ee456784cb00f126ce2768ace93631e0c6f149af8f0631d24d6c40f117126ae3c78d6a931f105421849858f0636224c1d32d12ff1e0c6ac497d8f1629924bdc78f17d1257e3c58c0492bb1ba49d342d7881606542b687252dc64d7c21882d70dbe54f24acc16b28b1255e207856d2946173a4aac69b2da9254e3c78a33146a23d24a6c4dd0141252e3c58c7292931e0c603469f8d3e0aec17849478d4a1b5a46dc78311b51b2e3c18b848d9319a43e344db8e423a1c3bc86cb0d921d6c26d4933822e0c3a473c8e511cd24c620a89c4925b1e2c5c1490991c6152a477c8e3268523b620a85ce836f1e3c0db48e78f1e3642472c8d31199236e3c58e0491a71e0cabf8dae919f1e3c5b148cd8f1636b2462cb851b1231d46038d5910c7156c0e88cf8873f0e7c6f887831bd90e7e1cf8dbf10c655fc6f744db934e136a45cc9c50b9d218e3c58dec873f1e3c6f6439d873a0e7c485485ba50e1452420c27123491f7ea7082eb0fbd20d6027968c90671e1460547a98f521e143c78cda905f2da43c18b64905758f46e64827ac0632e23b8c77104e209d613a9026904b463c8f682cf213d2086108945a903f04f488448138022006c07c480780be18aca834801827210da3fec5ff0e6e018a323c0370c8d1fc695e83228fb7408c8e787cbabe6465a3decff5213a57cc83a47b3853618dcaf547af8ed60c2a387c70f00f1023e5c08b7516f6023c5b647a7a3b2422c16992088f2b547c6218c51080631e23c4c2fd08611e1e6208c35265a313a3b8d1970586466a3b5c6c70142208239ec0251ce51cee5f08c0317fa2e6460581d7287a1d643f58bf70e6b16f4ad74711a3b2439c1a591d68e1f412c3878711058a426a388d1cd0e1f0b4c163907a8d73008c00a80f88d1b1a34868457382b215ca2f3c6b90bcd1c2e6838a0a8deb14aca3d419ba8be066a2f3c5e722d118c612f89b48c17182c31846eb80ae1bd437591328deb015c89146eb85864432371c6e31452443416790648dc74414afe9058859740ac16546db8092392ca6d87488a0f101485242d584be0a8436d8139008a4bda165c50705960b548ae42cba0da0b2c83c46318c6245b236dc2a1061204e455946b99dc6457c16391808d1b177416390d88d0b1d640eb84052a2a50f232ad317265d18ce319866e8c9b008c00a80f08c97576c926864c8c7f4d0c0574631a3de0b2c8dd4623832a5b8a306c1d727a250fa305c60b23220b0c8e8460b858e545a302d38d2dc517c62238f6a8bdb0b2c87445e79dbe46da2eed0e321be0b4486745db885e173a2ebc7212d4d130e0c2855b09310d360b981c286931e2c554424f8692093c64092d50985093e1278349a27a44ec1a4834d06964544884927b2199175693d929b0e91130e89e910906aa4332127c24f154a49c400a84c2849f014caa585e3049d173e390816b0ef1025e10880970385164e2cd877309b9158e675922c8a8308340c88ae327dd0e661cc8c1b182a2e34609878b08cb11945838c1d0ada1e0c60f81d512fa25ec7838541274230441ed93db183115064be897b11e911960ea85a7265a30443c58c1d2b4e156c390930918325114398439988ca0e64655878b19590e662c9818d03de11943ab81d708020e644dd89bd175e33643c685630e2e32dc3c08cdb0baa05442a08b2b1ca642941de87eb19a64dcc98b937111f60c9c4e683e301a60aac2e786e926b6175c3ef83e929520bc412386a511d24d44b03872b0b161dda2ebc5b503ae576c5788cc709da2a9a2e7c5b50eae173a2a0c78d196e16d420081d70eae06342a045d58f1a32dc2da840103ae1d5c0c688f3165615062a094a511f2173a2e8c6970ec9150638b87570dd21bc439c8cd326e605cc19385670ba10e662c9840103ae063423283991d521e2c66a43998b4e10043ab818d03de1504a1f87eb11f61e2c5d8878f19720e6437485cfa7f2176a1ccc39902a21e2c2d381d70eae170424c854d0a3a155c99e8895198233242728497199d164e2328ca30f163292232c4651746328c4d989b103a21e0c65387210b2632340b583db28b21de465083f3225e173c58f45938f06329c4d889b32616271447a8ca107e6429458f44658b26119465587832afe32ba2e9c3e92db5173e7288e5b103d11960f784650b26173c2e985d50bae1d5c05b89d68bab175420081d10b6a1774a1f87eb262e4dc40f381cd02a20c9c2ec45dd8ada1e8c4de89bb0dd21bfc52985db11d21f7a2edc4010eae0744a1f8a530fd61f7c98b937107d22b922eac40103a206341cc878302a217547548cd68bb31d249c6837906f6197497083e91c9117569a587052e261d249c6955d25c1174e200875703a216d40c68e510dd21754a1f80b714a61fac3ef931726e223ec4e683e30eca034c15586910ba60fa417845d3935e174c7548c928bab17542ebd33b192917564dd89bd11e9173eabf85ce8ba7159439093a126161d3c37e89ab181d173e2008757031a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f74931870d11b61e0c16b857c8e1b31c470185630f02361416b8e008bb30b24567848f073e036c2ec848f073e036c4e687dd24c656f4abf89e88bb327343ee926318e250fc4be42c98302084446282c90b7e1d5c08d8539091e0e7c2d984210f061e046388e01080a4b0c4e38d850e361e1c2ec8d550a760fbc9d8837513a60ca4160870c8bb31e1c2d987d31a42037c34b85d91c4d1e1e24b84e71bf11766439887b10f2498c42387e712025a0c0e681eb0eca03f419381510dd21e1c2ec42c98eae31d470188db138e362405b82c912fd23160c0889984225c623e9c2111e191e1e108945b1dfa054406981ea8e1b0eb44279273113220641928f4c8d971b447fe46c980225c422becc75287e362229cc1d103aa313a232c26311d106062328c0303021e0cabf8c0688cb060429c88d30a720604232957f0d95119629c818108ca26d42be88ed13062612232c539030211942be87870f0623142e783f3098515f61ff89f888cb1b2423289e713091196364848f073e15f403c83e9138a0fcc3868721268616cc39987570986317c9229637115222ac23288470476347a386c4c318811b26247839f0d9226bc92284c311560fcc98b8fb9048601e2364c48f073e25a403c857d8afa090a29ccdab17020604247839f0a7236143648c710e1a3554a4288ed1c051c366c286c918e236145308a631262380c38d84030eae07540948acf1f8a1f743f18847120e21e43b786a90e1a01e43bcc4111f711c360ea875707c60aac7aa8411126637e2364c75703aa16cc200860d267650fc47982ab1aaa1fac0a8931726e223ec4e695db07c2034c03c83270d9114e66d58b8114c62984247839f0b6606044d68e030a7235545848c71081a4bf43e98ace8a734d146f0875703aa16cc3868c71081a4bf47dc8acf00f23f1434b87e30fce1f0c48285390eca2504669470d8eae07542d9943d080a1a143f588f3064e4c5c9b888fb02a22734aed83e301a601e415586c987d25a421ffc16b2669090e0ea95da83030ffc247839f03022334496878b180a59fc56792451152498c46d88cd2b7a1fa44f44181891e0e7c6018b811c02090c0bd8d550e1a53a40ac8180848738043c08e031b5607545c08a6314c20ffcade8d850d9231c420a832f0fd22b3c7e287e10faa3e54a78913100ee3784669866b04860aa2364c7811c0656f46c2875703aa298c5308401287e1fac98b93712bb601e41f494a9048e15be209832e891f123c36484a511ce300c5318a610ef215bc63888b9882215022b7c9c71b0a36ac2b78f0d00f250fc52987eb0dd24c5c9d395f727b11de625288e7091e36ac60187570b6a1b240ea820d042231c456789b10ef2380c20281f50fd64c5c9b895d1139a07341f1807901a60c9c15586a505e210b41f48d552676188c6c24779891e1294473820d18e21b242b68dab14c629844ab93cf0ade3612364c48f094a239c5308a631b5638043c08e030d92032463846c9894a239c3c08e030d92578c6c28c0303aa16d42768acf107a50fc6aa87eb262e3c34ae880788d9313a427094bb094a239c6f0848f04222b3c1068c710f02380c6fc897d031a1c5c679448f894a239c24786c9167a31c2364c4a511ce36ac60185b51702123c3648e03080a50f489787eb1aaa4c5c786807915e226ca364d57f094a239c45c84a511ce123c2708e010f02380c5c08df90d9244a463846c99c0215744d9448f894a239c6d58c03170216d42478e010ef2380c4bd8c71041e2b3c3e98d550d9222e62748de08fa70754a4283891b0a1da466946c98abe083c56787d31b0a104438d84030b6a1d5c7dc807913861f743f087e7120e1f54482876f22621aa43648cd28fa716d42068fb900f2270c3f187c30ed214e46694779894a239c5318a6112f622e4638456fa6763552247c4e9094a239c3c08e03091e1ccc60185b51b5607545c08a6314c237842b787791b0a33e46aa897b18e21054107832f159e1a84a7887d3262e270c4e6807901a60fa4b0e47798b8a1294473872d081e58643bc86c30b2e25ec638819d121634424d8c10109c237e24bed5bd1b090cbe197936a92f707bc276821492d71f04095494b88165b8a473c8e70462252a4b4c40f1389254e3488ebc929725ec4af894b129325244b4896b15c1252e4b4896b12961e0c60389ad12bd252e5ea894b12be25a44b589491173105445c494b95fe169c5cb88cfa24a50fa438c5c70cc63b04b864775847627aa179c871029108c61798231119d093e1f5824e846358f40db87212bca254c11842f3919e239c1cf89b113e20bcc4be84e101420322179c9f113620bccade85a913d21fac98b84ed159e270c2e9807885e726c40b5933513e226c44a5816b03aa16a44f487eb262e3e440f4815101a613b456789c300f21a9450385350a92342c0e484e105e610b44fd877a85e710c4179877525361b5a503d46b0eee27ee35481270f1635424f4c78b13d1255e2b686631daa255a4f8d57f1363270446d82d7130a26bca1f92631152052427489b0859350fc3f59371262e10040ea85a9086e3c3403c860d1f2207a41f089c305920b140a88327159e4414410836f0bb127ae7b1837a93d3361ca1f8c7293870754ae848cf93d2233cb1e86c5036e3a1c9e683f30986270a4f4c39f11ce27ac20595bd13e227e47dc807913d2) (ReplayFast.packedGroup 6 0x36346d983f5076625f208ac90b022e48fa070c76b0886532c050404b88360034025878f0f0a16bc6ae8db302c61be47a593250a4614843ee87e1106e20c491d835d1b19012e3c280e1083600342e38ec110e2198c39281910ada16bc49d84170ed205bc1d283a925c20ce4134804500920274025814f0f1e36cc5748cdb1bce37d408a83190f8225aa0a7c5c709c2242c4aa85870b2a131a08ac1d50b8e270c7e28d291bea1a9427082ef12160bdc2cc820881c31e3c0068d8d1b66003420d8a7914ea5c3457481d507ea1d5c2d780e119b60ecc18c842b09fe140c42a8d2901a6036c42382071be90386006841b14f229d43ab81910ada16bc13788d3022a03f408b945f1bfa07640b4814f25c2513c19380771bce0dac0e6855108c6212c426884710d6220c47c847d08fe1c4c284862901c21d9208ac66914f229d4b86856d286e2214a3287a30e061bfc4d3876b09421b5c34d811492ff1e143c78df492fb0754281496b8106550a267c4cf03c5106e006878512d6255c3c78d8d1b661c940ea88f10dd24b9ca1b841a92f713b45ba496b8f0a255c93e89698f1e36ca4afc7850f1e36324abc78f17110c4e694831319b525261da83b3165d25064b589c286bb1c940c884170ed20e941ae8cda9277064439286631d82099a499cd5d18f239646c649318322099e20b83a507520cdc133972491c3064c04881ca8f0f058c5344597882e5b3a20dcdb31712379c9dc8cda848b4cac7f2405b8e3616fc916818d24c1003602d816b2b961e3c006805b0472058c2d78d8b07561be43c3824480b756f402d42458f1e36c20fdc1d1247a4c34ae8405b8f1e00346c581fb18ee48f43f593170b5e36c4992816102aa054429c83fb0b2e106c21087570c1a0aac63b81d10b8213d42d788950cfa02fc98b8a6b14de0b0415a8811102a1e5c3db805b048a37cc7e2873515ce23162738dfa848b034c16084a50d4a038c177811b0476091427482190156070a2cbc78f0b2d1dfe18988c48b2f07ec0068d8b18ee00342d781d100f248f43f593172ba22b9caed834389da37ca18bc0db1d99081e1f186a505560bbc17891df06de1d8c8f041fb883600344ff841d0f1e362c573892d040e07ec18c83b323b5081e21083ed00f20c5c8f141fb883a1b141c6891f014206442e28cd91b6208ec2cb823b083a1b141c6891f0142064429a87270e56234c49888e9040e098447081fb05ee517c177816925d6034c19383431399165e3bf85970b3e4fac9f782a305520704052890a92630e34151830b0cc24be2496cd8b07ea36c2476c78f15cd234e0b7970a88370034469841b001a1e3c6d8971f18ed106e006841b11a71e3c5c3441b801a23b420d88d291db1084673800d11a71e3c6d8927d1b15232e8958427227d151e396841b1d49081e20e82072a2602840cd4207883a151c08b8549040d22362c987768623107418845918efa1dec2a496a48afb011487e80f282f31804031400d82f20032172c2ed106a0bc20bcc17911a5097600e818f1119092e496913c83fb0bb4aca82f082f307f40bc8721274e10842b696551eca4d0c0f795e50b36092c47a82e5031a0972165c21928e5097621087210ada59549d38f65268607f40bc81ef2bca166c12588f50456089c014875303a21ba42d786c50efa0fcca3d87eb262e23ec0f381e902a2034c1be83ed27f20bba125c4410032028435586c304321b549f384dd28e60bec1b88373034907f62e286631d8223d20bcd6550e424d0c0bc839903fa232c47a41fd8842008400c86ab122a261c4c982190156020c1d9900e82f315b43d1872126863d949c188f5003e009400b8227045607f423784e709c203cc36a817883fb06443908f650ada1644424417985960972006c421001a56f42be87212bca1d6c125811b02f207f447689330e424d0c08d80af0842087480789491262020c49d48ed8e424d0c21095e50eb6166c10e86690e9e14cc47684210d8a4f9c36b892d07da0dbc35282a309e20c0426e48ed8cd21c849a189e1227a0fb41b786c517760a8c36b801908c907f6282894111d905e639085052e3e320c9a086e902f21d24af289f703f925263c78b2a92831e3c49f492d885244b2125c24b11a71084006c00d2c8d092e2be95bd125a1ba446986ff0e06092c374883903de108410b893112671e3c466c8cd16a524c637f913d06de1e3c49e8b2b181e442a496c7210a0a5794469875b11db05e4a6a48e78e92194c32e8c0f26ba505a472c8e90dad236e2738b7a8497234c33489e126a21c849a194c904961e3ca2c87530cd216bc27a8b5d1506075427387c716f613b447c85bd28d22dd2125c15b11e23b640ea88910f4a52d412548d38d561e3c49248cd87662caa0bcc22d002e00a4113817906f515f639093cd27ce1e3c2be8b1491971e3c4cd48c5876610aa416d35d28b11f4e155830a86bb0c9c1df835c8f0f0ca446594af105a148c29093308e1b07442d781e7267231fa2ecc327277915f620c8c5124fa310a1a0c5f905c70aec3d741b783020b8c0db834085c706041714541a3a65852268d26310d6134229cc1d503d1123e3c28e02859326ac6c241818592060424789491805123e164895f1805025e0b78096859306044e082c885af3b042a042c9859223946d542c98a72123c1cf818105922b3c2ec80db139a)) (q (ReplayFast.packedGroup 6 0x10c0ed808d0f1e36c43ab85b503aa055c0068e010ace05fc0e2809d1b1624b411c8c7713aa07ec918860d1be6349c3f582ab267a1a9498b824701a614e211cc08d0f1e106a04ec1c50b8a076c046878f02ae0034700856709fa05fc08d8a7114da10840ca872d278a072410c8547123e24c404e890a838b02343c78db11ab608e46c5933b038a107463b41db811a1084021808d0f1e36c43ab800d1c02055c0b98d5b0b6a054499287dd108e076c11cc16b2b95076e046878f1b62362c4969360838b10841f5900d047105fe0468ae7001a38040ab842102fe0714021417f811a362c0468157001a38046d88ae702fe31dc91e87eb11f64dc498b83f70ace068c2da87570cfa4cec4e681cd0c1a05440a2803901720cb40b287c90f9e1f3494187510f6a076c6f98243056a3ca42e686fb0ec9076e252933d01c61ba452941c58ace13f42e2872d0832572c0b584e702e65baa0bfc1d50ace29b4538819113fa13b4105810f133227fc6c584ef03b637cc0e2858d1c0e4ff40a085b302a205cc06981eb1ab605fc3ee415782ae023452843bf8e361d6441b8847120e0e5c1f183bf0edd03862f285f301c1055e3c78156876b1074362810f0b21055eade808d170e110c63b81851b160ed491e87ed0faa055c57389d526ca0fee6f984e91bc9055e0468b871b160ed42218c77247a498c42a83fb02ae10aa247d3672ad5055e046844318ee108410b86c51b6202345c38d8b07f648f408d87eb262e1fcc1da81d10b8216d433e8757139a055c30682c501723b148a185832b56205427387b71bf6125c0714443811a106e5368a71001a06dc20e86c5276a4c0c2c8816b02db05d40b6945e87831104221894c877f094c1559612849f1c842bd87050dfa1c840b58b8e848f0bc41b782ee817f5214628408d811a003412385210f1e123c21082190782093cade83130a3e106c3c28d5d19b60efc05f441b8842106a28fc565156216d40e887851aba2e241c48cda849f0f042b2848f0842086461b84211562093a247c78f2de60f06ade848e86271e1457442e58ada1c140b98b352696070c6858596848f0234123852f0a421e1428f83c10842106c3c787250af606542c386630aca108401993ed0f461bf42fc83eb1aba336c1df91d9062623a4172467d8b6a4c4232ac6550fd514863c282470a5e14843c7851f1b1a357499d8db28b331a3c24f85891a06144a2c3c0a10b8647ca2bdc5650e02592a290c08d0a42091a1e0c51f0af614842c3878f0f0a07446ae8b8919b605641e085b5278e02142778de68a431e3c28f85208b0f1594558457b8af61e3cad687851aba44bc5c4457b8f1e1482297c2472de614ba2a1c7050aca5c4ca1d85188a5f091c297814f8e0a053a297c78f011a091c28f8705286e14bc2108217083e232a297c587119914863c28c788a3f4c2c2bd43f5a6ee5852164c1711449053e9c6814e848f0034123878f0f0a15ec7014247811a00343c7824718e2298c6d58a6105922e0447a848e85930fdc3ab85b514c2298ca7987eb11f61e1470188e7279e1bfc381874526a21f1a123c78f08420b246388a631b5629843c283fb247a16d43ab860d1c061fac93182ab0e4223d498b88fb10aa57945c085390eb60ed4069842b058a01e41fa86bd26a223a412382ee87eb298c5308dab0eae14ba1d5c9a7286d06ce3c2859882ff211c9d84115822a49c2046c7850119053e38281b2811b1e3c29093cd0aca05fc2108ae90a3e053c6c68f6107d635745588cdb063202320a7cdb30eae16d40ea8ae914ea29e42b2837f07ea053c6ae832907564d841b5884f26e205443f288571f8a270c2158df51a520c6475b86a5267a336c37e86692cc1147e29093cd0b6a36cc0ea817f15d215945c4851f1b1a5bcc6ae83891562336a28fcdb306fe0fd40a7851f1ab9053e2da85430e0a37d4a1b80db19b60c640a74597aaba1d32290c00d279a1e3c70141b3966a05cc9a592e12aba1d220bfc785279a003421085990f1e16d453c8a7502fe0644105946e82ff36cc21089570366357464387dd0fc220dc3ea817f0b2e36320bfc3f502fd06ce4ab96f30e0a257ca1b8949030e15942778cdb1bce14842af808502a206cc28c87d7088a21b4af685bd89ce37f22ccd63d1c05165e0ce87250aca043c20b8597247e1634a9392710749161e1da83c91945150eb898705166a50dcb79815108a2255c4af83b50f1e14866d98cdb1bce07542da91928a3f0ca40ac836a848b16bc12245038b7a51a2267d30519b111f60e881d518a5012e2149202801b00340258a5088371c942b686690a861d3436f954b264645049e942e585760b9205fc3192255012e3c2841b0096003405f847d12d21e3cb748d5c88fb140c3928c55187631e40ea81630a9e257463f43b391d2598205fc00d0096106c23e878f017e0654392856d0b5e10846d9803327da4d0c37486431bce1c340a893230392086403b84ed2dde37d205fc78f1d9e108420f81d10b820d1c2b685af09ea36cc6c68a7314ee1d5c91e93110c1a1fac931815102c205549b8889510aa0f8405f867d065a1e8c267839907661dfc15a881110521e5c4758255234d11f6006804b08f9140e3c7893289ff238c92544cf92b615b4b8382192699131e391871f11d111f63c78c7886bb036c26742078cd213a428f414f99b6) (q (ReplayFast.packedGroup 6 0x192439f920a919b299c02e81a5119a0b0449d887f203124ee1608a67034a0b4443f9044919b299c02884bb094a01740d288cd231640648c386730c0e1a6446488d124e6208c97a918505f642b4ad49159125b217c36b48cd80a2017442bc4a514ce12ec4668079034a1b5c27084e910be24b440488570c5e4bec37788c9046a49ccad490bc925b028407680c50456019494881190cd219840b6901300852336822904124d64bea028c05d034a299c0628051208e011409d80f2863f0fc490e82350fee206c466831c80a301745338051027a04ec808405180ba069453380c5125a0b04079802f008a014480c9045149e19cc3fa87f71142206c97a903f063e0bd480f492d80f2523c02288e7a0320b4482248d38c5218bc8d748718c521cfc21492be90af430490d880bab524b2411a4809a35a08d43fb881b063a10a48d2480587e2217c82082350fee206c18e842920691bbe33987f50fee228440d895a863f18bc4ad405d863e129453384bb00ba45ac8f491eb23ca182437791e708f2215a377c05d14ce0c7c8f584a522d647a433987ad100a42d425d91e50876182401a821f1012466c31795a91c36200c1a3885d113a113c36c86ef0a0a4d5c8f64809834a299c18f805d094a45ac8f491eb0ce61eb416082f5018a59d4909877b0eda2ecc334843100851106220894c900b47a433981a505ee20148cd47ad8c1256144ee405d863e21c403c896b11a601748c590ad0ce604843d691590c5e57cc4059273114a2064357878506451eb627688e680bb01e453384bb094a00d4168892d24360174090860f127646c4af98e1b100620241a3885d0f5a113c04385050346057c0bd90fa9277299c03c82d112760484473c079034a0bd49098431084e2a32469c07912d60694469918b05ee19cc402915891a701e44b581a505a20bdc8d8807914ce03144028671057d21c618f8a670976129416088d3244a463490e89dd0fea1ffc93988d12ade255c8d9887111ce430a4abc05f04b5234e16081a511a6462c8c386730c0e1a6446488d124e6208caf987c922b20bdc85648d38582069401a8a4f0fea1ffc3fb927311a2206caf987c911a64bec17b91b0808f11e4023431f8dae0c7c533481f87e2255c40f496ba44a0b448c6431f863e25ac40f8932900b18bc17d8e3d100a484a4a4c62f209e38f240fc94900f20b4440f497d8ce61f3a4b5c05f07e20b044ab916b23d600d452787f524e6564a4abc2c112be255c4b490c3231a1f2401a9297149d25a6af9880324e61fdc40c89dd0f9242b24afd225231657cc01a92c9149d255e1608957231a19cc31795f3101649cc452881912b71abc3c2831c92af0b040d28035149e1fd43fb9273103657cc97a82fb242910962129158863f0c7c4ab881f903e03da4abc31f126601e4168894981ee24ee09e914c926743ac896492da16a0b448604425a3360b448d8431f85820c7c1fe84251195234e85e90c32182183c70748cba33645648d890af11a62772212c2c107e20694062822b05ea24b449d88cb11ce24cc309843123b247ac8f1876d084a26e41978cba927742f485a90bb046a4a5c97a4933a3d224c63b191ec91d754d40d243fd8582069417b919b22b246c44ee87f710364bd417d91aa863f01dc150866105820fc40d280c5045621c449688cb05ea097c47582350fee206c49887f5114210c41fe831f23b2478c2128a8c87fb10c409091eb23c61db435984c901420cbc1fe4931a16e4a3c85a492da2d6461c8bd90ad024200dc3e4805d103a1eac04381a921ae4424026813d01e523ae09e90a711ce44b2465c035243648148f290bd0c1210a446548e7846a234e3fb881b0f912336214920a919704849fb488d89e2010cb6396a290e30bdc0d2486d8c421daa3dbc0650f6d217e034829d1021215e68296231c25215642f8d04909b0b9c09d80f6905312249434047806e180402395051c252046022813b2b651f5e09895328f9f57ccafc84a68f93048418f47c7a4e60cd23e0c03d05a612b4221927701c91ede09a80aa8f6b02e4ad5452d8aa214b23cbd5ad1baa101c6b6477f883a1b142c8472f80fe1cba3a8c04529bd1d36361888c87fb1d3486d8be507fa2f423a6cbdd17de100c5e9472f810232fa396ca8301062db2346cbfb088e2fd22f6c5fd1849177634685dd058617b2326c64d2bcd1c8e022949e8e1b01145dd46fb801a036406f8acc8563054415846b1895a486233ed67920bd198e56a807f197518c609882ee8c3f05440ad85f3ac7206021aec15b06b9179e1e191928563159c0ca82b10a261ca436f83a48bcb104431842d7881a341c2e382d68b9b1cbc55b4597a1164764167917a84cb1cbc1324197832e07649c5458d8c2e179a2c3c169066e4f222bdd027023a42d229cc6790a5f017c290c62f04b657e4357451f85820b0c16291092932417a28bc42b01825344150450d8b6e145a255c08101062c82253c62f0d611276864861e83f70d2c0fd40e188820382228c035094d110e25684aa885704b455942df85be279220dc36929850b262d7850c856b06045f441058ace0b22081c1050205091e21e849c8473100477741fb84fe428a0edc5b515e10716102837108a105fe3b59304801b1e34006416d883a0cba0abc41d0d8a4c0c0b68590813b0204095408d82ea2892006c08d0842) (ReplayFast.packedGroup 6 0x10dc21880e905e20bec21380491c964a6c05780a7015612140de81c1000600741ce87430012152a1ced3a700660de438f834484bb308c54840e98dae0144113807b09c2028402596dd0c2e194c4198431086e19a427684e9009e20d4731800301d20b6456b8411042a15b41ce874324f60974016819324d24b821cec0510dae01ec27084e90096089c05096dd106610c421b86691cc60b6420884ed042a15b41ce803307320c3494889b0873b194c30b82270cd2398c16c8ad7058220d400180a12dba209c42f839d0f665b243a1839912d64a0c487894d06b5012e02583118b0a10c2025c07b09da1e440258459063226b2025c07b09da138405080510dae185c113829b009620cc22c824b00160c4410c468b84c64d722cac78b18f501ee03d86d68473063411c40898062022220cc4192989163e299853505231904a4d40a780ce029c0dd843680f7014403d8e4b2536000c14f80490c2e089c148858f027e3c322c7c4910f6e0f0405580af086e01ac03381c109e2128426e859524d2238c319429180a2163c03d829f009212443db83c10c2e0bc41138291027e22341258458852312443db83c1015601ac446849113960f04278874d0085041e2ba8db880f7041c3dc80510b1e185c14882270d560bc4277928711aa5b744da92c312fa139c08d807b086210dc107868b02a2014c93d824d13ee060439d85f117520bd44d849f7a60e27a615d88e2936b2fdc3c18bfa92fb2c043c18b048013002472b48d58c2e089c2b7810a8f73014408384ef0d560a4411387b9111b5b74419ce15104f1e3c41947b980a2185c337863708b226c44d640e5a12e4874820921b217a0b4c13d8e7c80f7422c3d390352416482479992050062039430387b911a201ea3e0cdc50f063702345c68b03521f3a345d0fb20a212b487c42918cd60a4421886690b0b104c085c10b0f165432148c6690b1e041c08d805105364a1c2c282912069161621484588523422c3d3920b1e66469401895f32b860392025c04b065e1612083c2910912041a19ac68b1fea411482389f12082407c3398607094e235403d429180a24a1c083c58f05e20cd408384310e1e0bd454489b5052225f2387c2fb084d041e387866700a24a1c19a858f05e21f04943842705ee041c44647c18f823fd48229035208210a42568acc8f8327dc214804b05ea25f2387c33500a2163c38782f08f232a4c546879115211c3e30b82270e1e02844f4847109121f0421382f7111a048c83a908b04f610a417d832f104d1f063e0842915191f0684592090f8248124fbcaa1159a0a4479949e98c2e4a1c3378637111a041c4be829108522a824bed1a51e6609ec5514107824641d4845827b020d1c3e30b84c909ca4a1c3378637111a1a2c54482910e1d1d3619782fb0e9922367fa9045203e40d48208279085212b465843358cd20cd23e7cff5208a12b4820465788523cca19ac0510b1e0bc432b833508611a2e091909d213625f483a442793d23fd408f8ffe866b19ac943870f08520a6c13784f10992109c20d833515261e2c548433585f627a44f88334884f1f3c39c84271525195e2c7805105e219ac32b8617044e1a2a387d08b206a3ccc0918a8e8d17223427896c700861a2c19787770a8a0bec25042f185e21c3a4f8d7091fe927aeb5e8aea866b0c7440e8639066a27a609081232099279e09190468f9f489c9148673209248a43e791b4884f0d6c3b181232135086e08b821a8097109c025458f8b1e1b5a4f2c74f0a6619024eec74928b21c843ad8bbe8b1f163c09d858f00a20a7c248857c93ab02ac057856d24d1163e36b858f00a23dfc028804f027a04c44ea968d1cc60c3435584ef00a2185c11386370cde3c34b6e824b1c29275614d830c8b1f014402795c70b1e03cc4e9c0c10619271614a827b235d26c64d889b5a03e26ce13c9034936309ec4d7c291234926b63c6878f19b11cbe4d5872f01021e0c66149ab96561e0c5974999a046411c80f831d103a206431c928318510cd68239035203e0cd4819498797162e1a3ffd2932be5163e028804f0ffe03dc07997010036008c01380c1127609bc0288227155613cc2c7840b0832261c18c87851529261e546894d043240424c2c121202123b63c688ec93072b4c3c58ad092d72104148895ba416470c96c90b6929b0a44b0f493b9276410c148920692770a5414990348fff014402795c701e6006c060893b0dae0c3c555840b020e1ffa49dc05105361b5a420d023208a02f47ff47ffa06a42dc904843f2385137e8e59043243e10fc85f405180a221048b587ff09be466c13991d88fff2534420893b14cd137e4a680690ffe299c02288411eae3d64028826f034a031411580a7015615ac26f80a1005a063cac182f705ea44b491f939904311ffe4a6884114ce24ec53387ff129b21048b58051204e0a2c8ec492d85a2487a420c05114ce2534496884122b2255e13c917a90830a14420494d80a2253480c829122f52536028828711d70a1481a405d9a1e0a1c138901e80a30174028902711d60b04533887f034924ee09c912c91d7299c02e8051204e01148f491eb0ce645ac0d280c5027603cc466c609094a12ec34c926b23c91ffe02288ea863f4bd48d5405194ce014425284bb119a48948c6896b243a182411a87ff11a2228cab7831f2442)))) (q (q (ReplayFast.packedGroup 6 0x2bc4ea814f037a1d0c0c0956121e24834284920485033d5c7ac827f009210dc8ec828123ce4a6c33380af13aa053c0de87430302558495341c1936609cc13f828512ae09f413c920705e2012405386171c964a6c1608003009600342188437211648247c59013216e047c2088321042a20740e092750c6611c4246844324090a164d9827f04e60a1413e8279240e01240538e630c2e20d40018431086e3e2c20882150382124431949b384e610cc025800d136609fc50889e904fa09e490380492536199c05780ab0ada0084032908b279e42dc08f8ea093d30bc413f8433135a3d5c7ac80490c2e392c33380ab13aa00844f44a11936609cc13f8433146a09f413c92070092398c30b88350cce0b6494880af015615b40108a1109fd28d621989ad1eae3d640248e630c2e199c16c92910156275401088e314231aec18649b384e609fc4d9827d04f2481c02486171c964a6c2488003015e02ac4e5806b1f16152c89e49b384fe255e4d68f571eb2012430b8491015e02ac4e5806b0a9644b2142d1e923b2012414091e714221b4c24880f3089e47aa13fc27f04f626ca13fd02704fe4762139c2732336456414291a484e709cc4ab916a84e709cc13891d884eb017413a916a8113017c044428385064452512c58b285d286e2568ff88507452c14190109433171402494ad13a918fe7b2863e9423124487e4a0780be30923c2c7a91d0e01ea083c785020d27f6b78922e874f089c1d349098cba15b448441bf8e7e06fa4fdd2d92159269e91092d9217d25e64bc90469057413485790bf13f642b2147c9fb0c56269c7fa428d8c56269a145c28b2312406414b917a85170a3c145828d20850a3e903828f206906ce0d9882a874f1c84a2c8749110a19041d349fb8c56180c324951d2af927e6496877b00460d123c2c5750f0a379a4d3c603051e50042284979a0464b647ff445b89fa116a26ec4dd12f213c24bfc88d088e06ca4b5c46b08da13c2496d6750ef507f60278f7f01ee03cc8dc82c1018219dc95c90b48097012c362896b03fa012c4d38e61125a479c8ec843105020c0c8cd492d809624b44d3897f12d607f48f486b70e8a24c24d3c97f125a012c4b581fd23d219a48f385fd134d25fe025897f12d527de10b912c934f479c399826f134e10c418389b4937f39b427280a111c526d685a8063233526c6aa78c248af715ec84049ada3ce0a048ec49a7853212ea4c1cdd90f16376a487ca6702760a92436cb0501022fd22a5c1c10376152a219c22704560692124c13d1e1907f6496804b03fa046c4c186c512d61084730886d0f120bc4027824905820c8440c9283121e04f409d81310866210418189c4921f012c436878905e2013c12488351e1a10c409c8303136121b60d2890f034a299c17c886c930b1bf4983498383fa24b402586690d8a20cc21b813f09751ade11386c701421aec360843105fa0bc4430874913061d2a0fec04b0d8a25ac35b892d04ba398418a807912fe089c36380a10d761b04218843705fa10440fe82150e924e9c4c1c65d11c525fe3c481a492d7012c36288328d6f012c49686b70862259ca1b84370dca104438f94650429259e17e81a48d6f259c113892d009620cc35b86c30d7a02841d59655043a50dc12586e9049e2fac57b8bc72c920ad24b3c92d0cd2012c0d282f9054524b602586c5021521b609c805c88b30ccc22c475f8ebe09c413e91888ebf456414491ae8dcb089c43643798ebe53b4aaa86e506f2525a124ce63049209343818748921f0bf421945eb8bd61d22476d14b222a3f2485348d5950e1e0c54148c98ad21e8a446c107088e20aa35fd219217a3f248d6465794ce4a1c1788689079613c426c86bf044e1edc3a486210bf21bf432b810710563a842238869a12e047c85e43139d421e3c1894861844e269caca47c1844e09343a4893b03fa26f43c189be8f7320ac430810683fb269c0fe47b790d229e43c28e448f231824031474d925a4622386c73f24cd1c2647689828b0b426413e90748afb3ed41638f3689773a4c21840019f660b1c00044a3930a429a1ecd159215a46243fe918e868b1b941a243d38e1a0aa21cec26f068e0da41ec83d323ae06a41c190270532466a188c0491d050146256882923c9012e02591e923d6014411386d70622128c27084ed01425b7412e883309760bc484086670cd23d5c7ac843708620bec85a811d204e012494d80af015607040de801d24d21d0c1ce44bb894a199c33486731cc612ec21882c105b247948ec91b90c0e1a64464928325b242d4180919b089f18bc22744a380a2012c18891e90dae20a48f282270946420425689672dba26d2251c05106221b5c3348667044e013c24296dd106610dc218813d09e215f407980c1094614cc2a2874b082249eca2a8214890b009c35580f2879725fc3e0431186220f2a227c4a50ce6398c25d82c105b247948dc86070d32232446892832d524b6413f90b52522409a1e5c04b23b2014436b91e923d619cc1e5826f053e0a6c813919b00be113a1e5c459135a0f2c3c78c088167013c7bf80f701e646e416080b31fb1113e41987670a4103a601b843b0442106c8eb83832b6e200c42e889d089e1b64282870880f726b465b89ad0f1632e2025c07b09da1b5c028822709c2028402596dd0ca60974419866909d2) (q (ReplayFast.packedGroup 6 0x19c429740938df613c484d8ff5213a1324037c6731291017e025800d005e09bc02f811b09de01bc16080ed01260b6494380eb0fae04ec1aa84df028a3f247ff40eb80be01bc04982d90da6039e098830c8127017c017890f00be01bc01780eb01ce0b0409d826f0da6024c11b9045051a4062049d16b090e409a037c05f00de04ec2e5406f80de017c04980f989da3dfa049c06f009e017c04984ed01f1024e01786690182113a037c05f005e243c02f81a50d560314219802f0cd213b435c827f012601e413781bf046e24ca02fc04b001a10cc017826f08861b5c2b4804f0bda0b0416c823f00be01f426c80c100ca54dc7ee907d014200b408c84e9097e12dc183876b032e076403795130b421b842a5407d81160c7440e88190c724a0c03e88c7218242fc794862b000e096a03ed1cb00fa42ca02fc04f0096003425181fd01823be407984a50c12017c18e881d103618e445388b104b655bc90f4609a3d246e48f391e50bfa19dc42a41fd809e128c0a291e9216a46e48f381fd0bfa231c33b8798828b051426f41fda3d207f431591e68bdb110c2b4804f0dae10cc01780f1004e172c35d86c104fe0eac36d45cb854e00ba2b4c2a3005d110e219802f0cc219a4221804f091a0b6429080c101e65b1c02193eb0da6127e3bb849f26cd1486017804f091a0b64334844e8947409c8229023063a207440c881b0c724a0c45388411e52030400380f304b61294ab7448d8cd2145c07880c5089f56c40214443834a0314168804501e20ff6369802f0cd25b1c219804327d60694330877705764d9a168c2a1005d0a3636983f1208e410431786ef04690a16251912c837f239c813406b8a923d92017c02f00d60a0403581bf0dae18cc0178285015e5aec274856924721adc533406b837e1b5c0358442837f1b4c0df4285886215b435b8966837f18cc017806b0866012c00687450502199c05784370862083428440b3809251e2045d1e92336479c8ec90b5237217f40df402f805e0a1427380a109da13bc08d806b01660ff4399804b001a53d435d86c105a20c8c40e88c3051a407c8d7808b0c9e4a1c23c91ac851b012c0068323103a18e43fc8733091a22c402f921f04b6172c14692870a42486417f8f7f006e42fc94c9098851b46243a69588850b113cb6d806b005e02cc1fe95a10e661b1c35d86c101420a3416885ed2362407c091907510c20a122f6c73300960034246805f0242148417f90bf0bda4302290c73305e2218402787c10bf6309490f87632445123682290430c5617f4324806311463ffc41182ff063a0b1c81142d1a3d2466c81391e700be17b2146c1a505fe1234146901f024242ba146c521024242b485f90c105a20a32290d0452032410c3c88ffe891b47a48cd902723ce017c2fe89b0889f01ac05984438d8a1ea21fec02f00d653d40fd4355a3d2409c8f391e504fb17f423c8037100d07eeac8878b0919051694988b081671b5c017c6d3005d022e8cd91b1084a022c8ac402f80d607ec36f806b005e466c80f827d016601ac017901f04fa1d0c8cd91b100d646943b191b5083649ec8d190dd069606a41a4927b21ba106c8d181450242048c857907501823be402791ad01e6181c25284e92d72141488c427d884a01e41fe88ca83f701ac219804b001a1d14035807a805f1b4c319806b086600bc35596dd006b1b7c3d4402f805e18cc0358035016701ac025800d08661d1421896db2b4202cc38782f0816710c41f98437001a034c0278e63106a148416c8121082208540a78181016605440f187dd262e498c45585712956306a059d2e10326063c4e9802d01e613840504035809600342198745204e47acb6d91e900be110c8f191d901660bc4840844f2b4100be319806b0866299c01786ab027a5b7421b87a8805f01ac319804b001a10cc3a281fb14ce06940628431005e00d41aa83c104fa5b74ad1435585f6069213ed0ad21860b444b4402f94ce0694062804b001a41144738355005e03ca0fdca67034a0314813916b03f613b424380eb126507ee8f4805f23d6110c8f1916b0c120694533804b001a476413e81fb12611d164dc96dd0f511d0e035807b0dbf10c421b820f0a1118ce035807b0862183e20885088a43398c16082d913311426205839886930d24553444f823a0bec85a40b3816613a4227423794ce13b440f4035a31600d4025922507e257cc90d895f1006183c16087f710ba03dca0e8237094a43ec0b18e08891b1e0466d4487a3d218248f584ed026203e485a82c1110256a2221c6730eda1482045c035274500be017901911ce1824045922a86ab406442b904684fb031407980f1094a0b043d6867305fa47aa0fdc035002a013487381a906aa08dc3fa87fb03f6210c8eb83d10dbe451213dd1af0526469213cc27d04f2481a0e0c7430e8a121c4ea40b5816a09f413d904280d701ac0e08443027e4452221c1c1233626bc80f427f8d8a010a0e0c27f00d6070413c813f22790a0609f8436838304fc896406b84e60704140901f00923c54788919b2362469414991af00d6199c4ea8743050901ae13981c10502407c8d2919b052601ac8d742858ec646d2035c61700923c547888491015e02ac4e5911500d6152a140c1c1135e466a0e0c2731366070413f828104fa09e402484371f163e34903929b0cce) (ReplayFast.packedGroup 6 0x9bc037403f800e1ccc00091b12336012c006802f04de00fc533907505a600f48d78031256e42bc88a800b063d00c62fe8030807f00fc022803d000e00048d88f151e22012c0068433005e09bc36b813b0ad2069c045874909b2030403295370c4202840168119096e12fc3b581d92cad00fe2e5803d800e19a40174007800246c48cd804b001a00bc137803d00a20bc4533907505a6001c8d785fd234a404c39f90af256e00c640e881b1186229c327864908e200fcab74007a362466c83a82d314ce3c3c789804b001a09bc14f901f234a048c192881d10361eac3d88007095a00fc24491ac800f00c4071800703a602ec2da8761010e160c0d487e703cd01be09c81a7232e022c163830710e246ca028c03d000246c4025800d005e09bc028806f0dae04ec15181a708620c1c045d19b232e0b1c857880d017901be000919b005e09bc14f9159084a0fc44044051805e0a9c000901f007a00bc1508437027a00bc02780012362466c025800d04de069c8cb82c7087e42bc06080f3094a0fc436991ad2366181c94f8e0e807b00048cd91b100960034017803d00a20bc45339075053e46bc36b91a505fe1cfc857811f15a613bc276803f1b85014601e80012362466c025800d005e01bc8d7813b0ad201448d291970e7e0b1c03c823b222a34fc10e962f21ba0d641a591b50836468a037c001005e00f414f842507fa01e201ec02f007a0a9a028cf7f09da069a01ec001203e46c48cd804b001a00bc01e8a6720ea048c335803f1ff213b4384403f894a12b494391ac807b00bc3308001203e10cc150804f007a03043698131034e03cc24684e104760284021816b093d00f600091b1233600bc13790af0a4210fc07c9196800300fc0378437027e00bc773806f007e0a0401782a7007e0004533802f086e01bc025800d04de04dc08d84ed0da620a402880eb01ca0514191881b0f6200f47ff87ff218500f601e96cd2cda12b491240518c2e08848f4902723b2420485a91e523d60144303843b0c5e56a4339880301d2217444e91ed0dda22ea037c03f005e000453382f100de0a7c21882fd0dad01be0178ee700de1b5c00082f10f1200fa03ec4270af501be00082f100de404c01f406f805e00fc0008a6708620a7c03e842700dd01f65338431053e409c84090b5023a01be20989ea80bf05ac3bb4001807e01bc400806f005e03c4151800105b221fa000c03f005e01bc025800d01e21b5c151843104de017c00082c1060e01f2000c4bf09d200bc21b86d7008a01e421594d10116006c06180010afa02a406386872c5e10c436b877306f103c6022803f00960034017826f053e069421b8431018a404c91c80f105821b4c1f8817908220c7410a881d037a1fe4b5b8a4f215a5b348c64179a3d245ac8f58673119901be01782a700de13b41688179034f031416c94d082f300bc168804f00de1294025800d04de05e416084a307e20b04025800d005e09bc36981a70ffe489490e91cf0c0e19dc18e929d0d31069e8f491e5237247ac30386771c7a3fb434c4179805e145c38e406f80960034017826f00de0a947bf8179023613bc098928706aa0c8c26f881d103218e494188b1108105e67bf804f01ee03cc16080c103f901be01f8437027a01ba044c557093101be1688f7f009e03cc060871c80c74fac3bb405f81ee3dfca9b82c100f900fe025802f04de017c1788a6700de046c27780890e6619a436b84ed250e00fc09f8135225a018c0d3921f218205e490d41a785a623b201fc11b06aa0bfc01f40ed8c56024e3008648811301bc08d805f14ce012c006802f04de022414f84ed027e04d4abc80ed00c623b400687a705a6037c12d921e811300bc04982a6807f09f4006803f0d7e0c9401e881d10361eac3d881a7011211e490f966f217d069e82181a71ffd00fe4f882d301be487c01f921a84fb426484d8ff504fa425a049c06f09da017c017866100de0bc421986ab0126010c17d832e828b4abc17940eba55e03aa049c02f00be01bc2778a67250e1b4c049811b0096003413780e50646207431c80eb1ff21f3c256814485e703ac4f882d3028b57cc91240eb9fea57cc84e4093809600348f4908114364792037c05f14ce0bc4219804b005e09bc03786d70d1203ac17f8145286e1ba4310809309c20284471874f28ca159410e912d00c60bcc19ac11f214d0bce0068ad114fe2b3c0ad8fa48127299c1378145286e188436b82f105fe1a24025800d086655e417980630126238c49080db1459024e9a1809285e7012c00691e9210247942568a2d11c644b4146d4650439051636b82f105fe1aa4025800d028a13a4270828d0e12018c08f90bf216e1cfc6e98dbb05e63722031d09921364134aa385fd00c50a368f491d923ce42d42fe873f00c50516533804b001a55e4076814510d208dc08f80db217e42dc12dc73f1b8508de84c904d2a8e05e20a2cacd15a63ccc39f921f0d624262076d1e923b2479c840870d23c903ae03785ca81271b5ca19865680df017c219802f0cc219a404986d300de1384050804327d61ddc34f936680df017c01786690cd6299c14f86d304de4a1c27884c900de0cd4384406fa3d2409c03791ea812700bc02f8a67053e19ac33486610866012c13780790da6024c27080a100861c243b393eb0eee03649b38ff5213a))) (q (ReplayFast.packedGroup 6 0x4e416086a52af2059c076c31d103a20644619283028a46cc9059221243a1cfc076414582f21ed48e48145238505e68e586791f7d059e84e90972132422c0a2c60110e104e6000805d00be013c074826f01e2046421b8431061a07fc09080fd13d60fcc03b8079028a594407d88bf1142042c06c909d20f619e409c414580ba000430e807900be10c41f980770d4e55e433880fb117e228409c82c501ba473c8e591c311a61abc39f87831be504e684e9075024a426446986af094e1efcaa3878327c631da090d19b237247ac8f391d90cf2234c39f812100f25aa435288a32af2192430091e4824342044f5811f81b2042a07dc093058a473c8e491cb2386234c30080fa8127427484b909911a6551c049411981e20a9c074c0f103f603a413c827a81d326b48cd40e789822132027c00100ba0b9c02794710619017e000805d0c3a089c0218767023209bc186811f0d56039c09a84ed01d208ec34e936700bd03a609080e900f21a9c1628671232e473c29790228243427483a907b0a723fd2073c0e7023d03a6074919a823f0c34021800100ba1874113811d2d8e1c2419786d5023e01e422c800b266d047e30e82270d4a1a749b380f90eee135c9ae846b09e1047602782e70182508208cc05d061a046409a807b01e2284a08cc00100f6399438481190d4a11640068ff901b6420436a85848233187403c824d062a01248cd86d5016903ae84080eb20e9017602e80f1054503e69b3829081e31b5400040e9a37247ac29c902681cb104c1854063a6ce018a071c0c30d4d017602e8273018f183c18540c38c325b4205dc6d501790176186805d0fbe04c402e87df06160fcc00087a900f61074a2c87210ea6553435286a30daa02ec3c789bd154e26ec6638cab183620b4adc864108da333205dc721196e26dc65889b9154232a460b882d09d619042368cb280bb0c2c186805d017657fc0968212817b1d7c8cd954f23cd02ee05d82eb00ba0c3400086a52a6d017613a805d233502ee186807929c202ec0609291008a13a407a40bb84ea1dc48ac408b8f1e2a9a043c23b13b901c633e912c80df39b41e9403f8c7a57aa01ec93b23ce476414b90268003000401f803d009b0c0c218403f807a000436b804d0536012c01f806f05e20014000406f9cc6092441a404b860210c201fc001007a001401e84370862013436b800105360bc441a83f101a6185c1e0806f007e18dc025939908222aac10a80710d92138427485090cde4d2c970818102a249ec0f187dd262e498c45594ab010e0d6c041894d1bbe318408090b4810f2b04574922d1531013600081a5000a00f601e86c50099014681390b523b247948f3873f0c8d0136028803d0096003400082f9034a0bc402684ef09da04f49438043079650dc37286fd0f7101360008051007a0be40d282990d8e028435d8305009a012c006822900863a84a1b82850c4208744718f6480a300f43628001007a014417c82f080a3000401e82f900a1014e8f2847923cd01460d2803d0d8e028435d8001009a18ec02188610e910136369803d8096003400082290dae18dc01e82f114ce0a6c30b82f700a20f0402684ef09da19bc4148745010e0004533829b0c6e185c337810700a60f2a043c29b0c6e185c3378e43253604fc056932306e600ca029c001045218dc1788a6705360bd430b804b001a1f3c042882f0ada014c15d88e30bf214040438033032a49ec0e4408787265b22029c61705360934008805327a62aaa026c00105e2299c17b804b001a00fc03e8ea0807f0a6c2488049281d00f601f86d70002013401e80510c2604f41b3404d8dae059c00082290dae012c006804d0c6e00fc277866f0e8a00f42768f7f027a217c0438fe9248627dc88482872021021e01e800105ea08a436b804b001a013431b803f09de19bc3a284ed0d56190c0398aab002200740388813129e0aec280871f0726242422d8107079620bc44481b2807f00fc01e80010dae217c11482f707825b9c38482850efe0862028c2f7078208a417a832e807f1b5c0b386d7007e013632e8042807f00f4000804b001a1b5c01f82f70782031442f86370452014407b86c901e60aec555804d1f4e17e42808ea1050a087410c81950b8e120c970866e80a313a43d480511d4100fe0d3885f204e06fc80c88eb100900f600086d710be18dc025800d0452069414d804f1cc6185cb4682c115ae131401e811b0d5613bc09e81310cde5b743a28107010e20bc042803e810f490c2b6944d2d9100fe813880f108100f636b8001034a0a6c027968d0c2e217c1148087007e411401e808b0f660c04070945f0b0e065a045d1e90096003486081211d41021e03780a109c21212037c63704524d7424f95bb0d922aaa01fc6d70002069414d804f2d1a08a401f87b300da030407984e100861edc08c8725033e099a01fc6d70002069414d8e630582013c42f83f100960034187803f1d420a1410c841715561b2427487a900a3020c083403f878208a48138841208e410440b92830c0e234440c8e0f0642129414286c901e65c0410c8aab004613ca01ec219229900c6ac5874e805f070401940078022454a000c02f04de012c00680012362466c0038733007e00f48d782a300a20bc483a901305a642bc01892b680a346bc2fe82a3054e10c421b91a52336) (q (ReplayFast.packedGroup 6 0x4d0c08380f11eca00f43a780ad20c215944bf80e723c903a60138001086210dc20886d5027e00f428440e7a4320a248c340a38642206494180bd0526256a023c00d104d009e051813b0002002c11486ab010e009c05180d301e20aa427684ef297204f421b80e704de046c30e957b00a2092c19188191142010c35387670ce203a48a790a72296011c80840e9a43a566c90c40e78c3a1a44a1b87050d4e1ba42f480b50796041c25a81b28147009c03c80870016000405180e705320a74a70868309da04fc12586a70bc6186406190950086097c17a89f92aa6400469f40e78002021c013807904de046c27686d509de0aa4943861d0f3a03160288035007603a439f84290fe2017a051c437027e108403c826f023613b436a84ef05524a1c30e80510d4e1a0c01a8323103a230c01d805f2a8e1cfc224405f8c02193c32484790c52411a01dc0c5212d009e04386ab04de046c005800105821a9402f8299053a028c830813b027e088c21b824b004e00ea031c6a500860f2c2638cfd1119009e35286a30452098c17a88e92a76010c1e584c7004e223201dd097230e486401d91e480bf000434e86a3010e1aac005822900be0b9c15480630cd2039c021405f8d4a0b04137811b0daa13bc154928705b6014402f842901d3482c8458b952385039e35282c1084210c421b82f5027a017a063c81d10321fe494180c7046a487485e92d92391031e8c689fb22c1017e137811b04460a6c277928700a20c9440e881911861eac941805f12f202f4062860108f2384cb3e90c2818b48745ca91c8817b269c8e540bb969a1e0c5a4403b8076542a05ac0c3105902a629985450295024e10b81408047008c4b7402b85c200aa045cb65077a35b2005c00b010f1b44000406788220e6201ad1cb058a4262013c5650dfa1d1a011c00d1471002e01a96db0015004e20994528017002c000802705b6187401a86830456022caa486a70782006c0098023018a4d9c9e5824d0eee014c2c5875b0832163cb28834509da13a428a83a704de1c2403e80a901ce52f4b178092804f00d40058001004e032c04586a32a91009e0138001001600d4115868307820a8c029c61100c5009e00080270d4600d4005808b078208ac34193670eee4d7417086a500a6031cb6e84ef0e660b0405e882b0c4e046c033813f0169019e05e8067010e1f24745881d22b246bc3fc84508117022cb6382fb1d0d022e11582fb2a75014e00080270d4a1a8c00580350d0608ac1e093670eee4d7406396dd12d603e2013c001001600d4341822b00f2552401380c50196022c05d807b0e665b740298c2c81170f0403c8001001600d4341822b057e4b9406387332dba02f402986a709d243f403e808b1541031e05d807a80bb0ca43424053aaae17ec30c882500ba26d416783d8806b00040058683006a187416d8c2d01e2002c000803505b61874341822b018e1a9c27080a100a603c4000800b0d0600d416d861d018e03a435384c12ca209bc03c89eb2026047c07340e9818e03c40058001006a0b6c30e86830456010c3db805391c60a9c024805304a1039e83a8237212d031e0058001006a0b6c0f0405393ca0eaa01ac0f10546000401a86a500f203c4260955709c2028427484ed017a1a840058683045607ecad0873311c63d940578e6101b241bc3018052816b4184476919b22d647ac85a880b23c9024e19a912c806b03c4151803480bb41d43fe904c806b017407880bd00690176000805d00160b8416080f1017a07ec39987a908425684049822b202618fc1e084c6812702f403380e9010e048c3ff9074810f406480f828f2085019e05e919b22d60a3c8f3405d81e202f40fd800100161a0c0714053a0ea281c7fa404f99961e0c663402b818a4dba010cf651cda02a2005c0f100ba0004029804900161084027861d044e021c1378437286e10c4442813f016a0b0417386a50d3a08ecabc89bf09e2170c010806728ca4fb4263802b2ace024c076919b23b2475c388838313c5019e2088214804358bc054802100ce05f4263845a816b014c02e8001009e002c0788087286e108439980790db63da438280e7016a12e40a140b586d209bc04980b52336479c8ec91e521ce18ac3008845073902d616280fb232e473c8e180b52381024e840909d20ea422c0499087016b1f1c45f408780921874113824d086e04fc31f84c70042028427280aa80a7002c0278ee701e2014c06340318e42021c02480308017017405a804f044e002c09c86ab2dba0e9a09cd4590b361c8415b804914320a7cb2a83a70bae509c220400b80ba02d40278001061a0c2c09a80650f6e012411381190242002c263934328ca509a005c04900ca04643a480791ed2002c686942709d222d2090c0490c3a089c126958b098e1d3a08cc6690e3102d6027805d01e2014c15380b481d727dc28f911c816b1ea42dc800d13720e9a029c0b500a6466a004c0091ead014e05a805281d3279c84e40e5858a408a02fd09d20f64b648264053938a407a027c05f01ca017c210805d009e046c18680f1026204d409b84ef09da4a1c090826f01d6014c07483251332207431c8119236622c49104053a336409c8f3805308c1048614181fa82332e543e540e98646207431c87bd058a1f6a027c05f08420174000804f01d209bc07881190242) (ReplayFast.packedGroup 6 0x17e3ac83e280a3061c025404d8aaa056c0d681e2809715544ef815b0359012606c8940807f28ac0068964807b068c45b83b91add00ee2aa815b035a4f6201ac89f0a15009e013853f1ae1009e16e8026805f544c0cd402b830a07442d7815b263e4d8a013c7bb187d00860ad85b503aa49949e38187010235a200dc71727b900465498bc317f23d545ff400b86c60e92004c3631a01001699d8d7c800716c41cf40018012002c001800500da08a417b8301009600041118fdd025a41f43a892910ad6004402195bd27ce1524ac14011825a1d44114907d008a3f740088195005e4fb2008c12d0ea230bcaf540018016000c002800900960c0400080112b7a00fc9f340118c3a392434e80492a3201b411480430f6e562c27f40098006002c1808009000a002c00183050f0a000436a803c800b000c005822900020bdc182830104c60014008829d0532088c21880450182006c26080432d8e03d4351832e80373a1c013871f09821edc47480f48023000c005830100120044000867b001608a4000861d00865b1c1974011ac8600140018001023a002c001830506023a1c0048005002201c4af88ea08023002c0018301060a3a1c000822905361edc3a480111ed20874a32854925c1004634e84c70d4a00d4a32821b09e10026005804b00050016005800305ee002408880a1060208a40008005065e1874aad40058016000c17b8009000a012c0214009825a0a6411140058016000c18083051d0e012c08880a1021e046c17b826f0452000433482a90e9213b42778131026e0f2c94395f1000a018c44680791ed21c1468680ea800b00ec8f2400381e2004400580010036008400180051cca01ec145805100be01a402293e1281e15ac021877f2b7a560cab481b9031e0df40b54005801608a4008801b00061c24010807d00d25b1c021827f0b8a56f415b826d0bbe18f4197877705ea166c2cf822301a20c44024802d281e063c2b595828007008400d80f10022002c000806700d2000c732804527c2503c053804d0ad61304015830f0826102c0fd805100be560a001c00b00ce00840088001000a01a430e831100923924a0780a72a3215ac786800327323ef4004958280cf008400d80f10002019c732828b03f61b1420992e5061d019e010801b01e200440058229000201f44f583490d8a104c14583c10c3a0cba02fc1531ead008600d80110016000401096c70086019c26080f70d461a7402f4067801603c400d825f004209fc021877f00ce0a64b63801104520004111868305ea54844e485e30c321a8c35084f12aa601e405289fd0b2d019e008870904320a1202fc2290d16123a010c00b04c603c400882290002108402f829908620c0c17a8223098203dc11184c1078209bc16086a311d21b64010848b2af5017e00d80f100220004b6d89eb055201f426082e701ed00c629a83d48043031c18e91eb23ce45ac8ec91e5237218a410f86030e7e10ec33c940a803703c4008800b00360084034805f27c200c202fc06927da15b43d1826c80630004005802100d2006c00880f100620f0409082230d0608a401a80ae80a33ec47ac82891dd500d606188ee806301a417c8e3127da4f8418882228043006c0788001004200c4732828b0f521dfcade839880630084043801b01e2002c018828b04460bd43c2403181e2006c043802107820044005822900021874018877f2b7a3a1cb23882d00e60bd42c988c909e21a941cc821900f200d4896403180fa0c4a010c01100020084260803105c203da018c01b01e200040108e650516021c9cc8067061d008600d957f01e2004403e803d2b41006e0788011001608a4000801b05321b441e080210982009c26380f6804f519403740218002002c114801101e2006c36883c104c602d4010874901860a6413082230d0617e447185010dba1bf4a3293430e9e041c0d9942d0a62009c22383cb0d4a12f40664027a3ca21a4189402185320984114843708620c0c17a83c1044613040228021098e43aa00dc0310002004426080f701e2002c1318027010e00c4000822900221304028801b050a0f04263828c80a30f04b23882d0b36186c05484dc80630044043802700fa00c47438312806301f4000800b0452098c04383c1004e0bd4111861d105a006a013c00b01e2004411480010976030c3a4888508620aa417a802709820b9ca5c86a70e0a1a0422f84dc804f0aa43a4826f00fa009c03c80c50972387c38292cc804f01f415480c3084209bc39982c10d3a1a9411e89bf28fa014401d831b103a2064461928300be02f200dc0110625001600282228023000401380111cca006c078813b027a0a2c0fd8f1900f5006e04386ab0002009c0088e65001608a400d877f2b7a5b7409d828b0731006e000802700223994078813b051603a43d44011810e0f04013800b0452000405695bd0062006c19782f504460934008826d09da17a4353401b8bbe1874136822300365522018c0870016000435183c1045202b434e93670eee4d7431b826b065e0bd411182c10efe03a4013811b006201ec01e813f0496028c89640318782338c0188092806b00d414a80e51fe902b60748027000202b407884ed01ce088c34180e30085039e000861d049a012401e87a8815b03a404383c1004e002c11480010d4a010c3d483cb098e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc42e8406389c213a45fe81f917e1004e00880630026254412c40138022226400889510f16004a073c50d0301004e00895bd00c60fa454c9719133626743ab81d50b6a10b44e1832f0fce178448286c527ce00c429a854903021b342a98c7f0eca054434881c929ea390c009830a80c7004403188992b7a1e2c0e88ac71ac6076c0c687dd24c64fcc0f8948907e603f436289c91b49018e3c58011113200441f495bd2e32018c0c08071a71e03a42c58f0080c710b43ab81d10b6a154c3788c7f14a605445608a011406076c19787e70bc2241436293e70eca14d42a48691039253d472586131c86004c8b34035a9a6076a008c3e900f2018c038803500c6039c5cd87e918120fa44ba8973082a0cbc2ef85a72b7a1b143bf8935022624b418593f12bd622ac330887529ea1a8400840e78f16018c01a8b990fd2018c4b880e701d2300a073c5ad0de213d40318a91006a2e6420a8be10eae15840738765120623fc3ec888f112e142c22295bd27ce2f5c29a8545030e0ef47ca8f5126ca01dc321849317e1039e0318a91006a2e6420a86910d2e2fdc27084e917fa2fc404095bd27ce53d45eb87150c86445a066c78b17c100d6031803500e311cc580403580c603ac06681850b82018c0eb86ab006a30242ad85a72b7a104c9f380e917b21c540c0840119ba50fa01ac78b12da25bc2b086ab0eae075c0c285c12b7a104c9f380e901ce0cbc5eb871503022ff42fd83bd08021834a1f937309ea1bc42d69333055e0ab43f5832d00e205743288735112a091c234803481d72f84071c78b17c503360f782152e31018e1f4807900c6038c06680eb0f161fa458b40eb819a1aac074818101d61e2c5af40ebab7a07443c5885916a903365c380cd0fd22c52066c6ab16ba56f40748b53019a0602072c5b701c9018e07180630f161aac2da83b501d211f40fb818081d31b14209838d0061039e088950280c7038c07580e71b62287406f86ab00c60604018c6c5271e104c9f3832f0b1600c2073c0eb01c6075407380e90fba576a074d263076a56f463b943f1b15039e07580e30eae1a5c06f84a50d5616d41f482430fce24143b286e90e721cdcb8c842d01ce1cf419785e101d24bb4308861d23ba47141618a3081d7038c1a180eb09da367a075c4ed03aa4dec0c0971914aa158435585b5085a083c63380eb0e724c0c0a8937481d7294cade8d7881d31784848920f25da1632072c4530e0e4ca428d836329fd038e1f4807901ca16cc06f80e301d22d7c5c38a852cfe07543ab86970a3a155c2598b6f09ca2df2074c0e307d2039425280f70f1603a45ae40e381ca038c2d980eb15ce2b2412180eda62e22ac9f840eb81be03acb4f88ab262e21d47e2857f1c4d03ae6d882430fba1f8c93188791eaa37ec36196191b1650fc49a8c7681c7039406f83e9094a03dc34b8063030203a43c583e901ee038c83280eb0d4e1a0c45a40eb8e0e1844834873720c5038e50e8a1f01c503a634b80df0b66129412187570fce24143b287390e6e4174073c42d2122423c36786110ef61d7435340e587d201e407280e715061e2c54240e781ca036407380e916be2e1c0ea85a92ba24c5c455814916de0714766823081d31e2cb8c893d127e2d7406c842d139a13a4270832f0fc22db45bd86a110d64e4c595866129e9039e5ba878b16ed039607280e701d21e2c564841303aa24a4493855b0b5203ac19740e981d22b9c56381d5124624949bd8181082616dc197870708a64ca429a877d0da6237a074c42d09c2028407485a90ab61e2c4938ac9065e0754075d35911564c5c9ec873102a206042db95d681d310b427080a115ce2b1c49181d5065e4dec35081810b6e1c1c22993290a3614d41b6877d0da61892073cadd0f162b6a072c0d901ca16a407380e90f1613a42658d9b029222ac98b81e9225211f2074c0d9042a13a43c580eb029222cc3e280e92e3903ae2658d9a81cf03943c584cb1b41039606c80e501ce03ac6d88a7114da27343f187c309d2379404080ed0ade16dc6f2808107d21a8438384531a26146c391809d06da28a483240ed83aa3804478806700761b340c397211b1503ae07380d900c606040e280eb01da287c50e856f0b6e138438384531b4a4ca42ae94fb18a103b606c80630302071407589cd0fba1f8493187d529e210d41f9840f082a394c62140eb81b229345258d9903aa27343ee92630ade16dc270870708a6377c99494d729f63182073c0d9042a039c6d889cd0fc613a43e18de5010203aa073c21501b216d40318181038a039c0768a1f143a055a076c08113861f8c3e180eb81b20494074c0fd0efd039e5268a4b02ad039606c85b51be6367c03181d5138606043ee87e124c61f5407280e7130653c4af18d7881cf13946f594d72252319a072ca5714aa038e0ab821481bb4cec6ba40d195924cec56140cd8de2294a063d30f035d0316157935481872c144978fc101462f6a060d30d03b502d634b80dd016a1db47fb40bd8eae075442940b58d963fea056c9c3261a48b2054c7d507725672053c4072149028e582886d00fe52345d9409380fe0f0ca0d40878d2e265203ec44702b60b24927953e80f707442b140718b82063438b9261287d01be345858e80d306140408fc080cf07440c2804a80c7056c0f187e111164df2001c5ad0005) (ReplayFast.packedGroup 6 0x3ae06c8ecc81630cac0a340ab831a13d40eb855108c621bc44d87ed099a5a0a054c40b074902965f0800d1b2501be18a900280c710b401983650c4500be99183710065006e1f48d9680231ba43828ecb0301000e00d8003002200345f040118022006c001800d12de25c447a8b0100c62e6401783f7175e0f2498a83191522591c27684e70cb24c2c5fb8bfd17e212bc6014063a79a004201fc7030cc900be39094370cd257943818cf5065e1dcc037401b8f1e000a008c003001a0cca001c0112afe000a00cc1d503e619547c240118022006c00c8dd3147228f447a4019ab7a00bc00896550ada1c849a193a706e2018c00c82cb0d5623d401f8a0e8033005c00c88f4807f004439093a706e2018c9a1814f0d5613b427388f5007e28bc4c68a33095e289a031c721268659542b681912706071c0e488f50416007c00b80aa805f006c6b7811317da00bc62d818d287e10043f59263262e22a45f68c5b03aa018c7e281491b8613a46dd406395a602242778dba805f006c0088113005e05440b993d9079a373a017c01b00c626a43628a41147e00bc058872b0e4e2392017c01b0022044c03189a9005e27fc48f8191148228fc05885350e4e0724077801d002a05b432f80aa805f27fc5698191148228fc0178371289e36ec2ab967f01d6370a017c23b083a06442d38a41147e048415182a904c6098404d80a5005e5c946dd81bd27920cec0a488e9015104865208a3f27d64ed2077c9a9083a1b145208a3f01621cac474816d0b224ed432f861528be13c40778a248227006c6ca40fb8eae25743b240a98eae22ac98b88a9108e07540f493d901a605443ba40118246004201ec4010c1900ae05487ec802356f40084021810a019a008c02b1b2600ac6b68b65002232dc1dc803d0e424c2c9a18dcd01f62b440108bea81f732dc6dc80851ada0ee40c380f99b7237345f584ed02b634746e0402b807a00ac5a7930b16c64f345888af7031a153c5ac8401093100ae01e87210022169c985934300562f4c5d3963717cd00ae9e680f9195231246b08d91077200aa07cd3cd0e420e6407c93e71ad6274461f40f98b4e061c1dc92652c6e36da01ec0110036374c5b38d6f1972169c0c3803d17da365493281b72c6e36ec0e28ff90b4a13bc569404b81f208c2008d5bd0226012c008930b030204b43a486e906de048407d899b12de20e449e40fb81f60042096c6690021012e089801b1ba6012c3a486e9261637346c98b651d962faa025c1130036374c6c9866d1b724c2c6e68d6d16ca012c5f541138226048eabf801082431c843a7853729f210542cf8e8711ae082208ec42d0dd5044e08e8113261636445ac8d61030e19a4a1b86e906de168c5ee82a902b601dc990411d823a0fb208fc6910eca240c45794aa823b044c390823b023a047c49c89370cd250dcaf282a30e061a2a08fc23b26161c84a1b86e90e06047c765896112c619a4af2868b0545047e15a8c572c16130a08ed3cd0227006c5b38d6f08b2365426981b70226276c62d41138036290451f815682232f845ae883918a1012e0ea815b030e012c1228111010237046e384e315a104460ea875702b613d42af818724ca4f643ee884726d20e1c1c583e081f71c84a5384130142136a07cc1d50e6103d6231847f282a219c1c28ab481e31a9475c40c789ca371a05cc4ed1b81014e21e84f70179006e399801b0f1a1ccc001878b083a014c2c08ad1123e371c6c9875717d607542da8a3d147202e46e684f5018e1f743f0850310d6370413f80eb09d21e149c98db8818f1ccc001878b00c626a45f58d9303aa1074029858115a216d451e8a3903d23f140698dc1065e09fc9da86a5128e185451240b98e66000c3c58a3d1472055a045d363261e1cc2029c0031b262fac0ea801b16ca28f451c937b02ae373201cc0c727b1006e03180030f1a01e43c596c72b7a1b1451d8a37147231646c98d6d17d603c400d81a30b6a063420087570d8a56f41a3860d287e0aac3f587ed262e4dc447d883b139a4f640e680d3007202e4195808b01ea0e6411d82ef1dea1a7402940f58e2e0eec12a839681171e7c3cd88150f9a3ca40b286f10ec9006e3ab8beb1ada31645b2808b042e50fc00d87ef0fa21f744418f95139a01dc06984ed09ce05046e08dc709de03f47a28db881e32fac62c81d12b7a35b46c98709287e1fac98b8fc51b8213846e381f909d236e2075d3b502da1b14b1240e7861e1ecc185401b8802075c9318837108e5a0caee801a819b139c6e340c98d2e16c43b2406385820fb4001c3e9000601e2009c6e90de2039a001c0110006004c4b98975181203245cd8be303ae25d44b995bd00622f6442c81808027000c008801300c6226456440639b62288451180c918a611f42da95d10fba4c5c93188ab0292366cade8d65031a52242728da68027000c0088013113207542da89512b7a018c54d899f1342574498b88ab0292318c01884e9030242846344063ae321d5c2168063124e24a4561832f287e100452987eb0c1a4c5c4e68fef058a1a843b191ee80c707542da95d1006a4c5c5028a09115600c40a481811aea42842748d7a802729c453680c918ee004c44c8ae6802700d4ade8d8a8007004400980cd0f1622644b7897101922e643ab95bd15222f5ca5288f90062018c0c08bf70006)) (q (ReplayFast.packedGroup 6 0x1d3c32184e709da023a031c01907d201e45ae8129162a01644e3842d0c0901662028327039a213c3f2824312f501363a4866729922db446d8047831a1c6c27a85bf015618d2013c1510a85006e0ad8245017100663c780030f06006400d8d97000600643c18cff00b2000c00c80470f0631545f281d1004e053c6d7804d01d62b2a026c02704220242015c063138d009e3c1801900062d843c18003003201643c18003008e006462a85a7004e1e3c6cb402780062f940e880271ace00ac0c08705286e1d2465786672c6e3672013d6f3268a36bc6ce883900ce1ba40428026808f1e3c3c18003003201345b080470036365c67f820d01de0162026c01900061e0c0238acb0f1e0064001801b1b2e33fc02c8be501b2169c0458d67030e01340c08705286e1d246578667077224346ce404d81b242840268da3010213a46ce408ba68a5bcc6ce8daf12561722023c78f0f06006402340598f1636d2023c0030252365a015c18711e2022c37483b9004f50dc6574019800600ac021878f008e01643c1802b000631745f7801915aa086404a82e51ae2009c6e8818d0a9e126200cc02b00061e0c5f7804718ba016400c8f611ae2009c277818d011236f200cc0470f06000c0158c5d003226a45f78a49148a01646e8854f019635c40138422819715b40ca87250066492c1b8836f0d3a0aec07f92e0808f000c02380590f0600ac00180cb029e3742065c00300561e0c02c83ed17de07542b68a49148a042456a83171b8a1a942a781910b4e13846e59359115622b498b886b03ce054497080770136190c33390831b79026e2b687a30e92593c36b409583aa290c52385a70b761c947b08dd109ea153c18b8f650c8619a43338cbb1b7a172404188a9115622b476680bd262e23ec43580d501ae079c07d908308fe055433a84670f4101660018047000600ac02180590f06000c0158b690ab62fbc04a8ad52cfe3714352821d013650dc3318d1309d202ba04ac003008e00ac001804300061e0c0158b6917de169c04a8d71013650dc3d4963709de041a04dc6e90e0a3b2c6e8409580062fbcb7993451ba213b42ba815b0be2371202cc01900f100ae35a801985820fb401580030f060064108820d023a16540898019085a04b408f8059005604b408f8095013600642168d070582097c6809495066e0ce433087af0ed639e40659304825b000c3c1811d0466047c03b812d062a042c2d38048825b00ac00c811d0422000c4f5411f80560654001878300320834108811d0b2a075c2d3878b021627ac4e180d9262e22ac2e48de924aa05cc7668180823b00643c1802b05821d5c2d38003029e018c0c08119023a50dc01f86690dd21bfc4f0876b023e1b5a08ec56d0f46083421682110eae0e6409682ab023a2e7401e8bda823b1d5c0ea811d01d62b1455f860c825b15b41068211058204bc0dd812d173a2a545ed8315080214447ae8f5f000e10acac18308825f0b040968b9d152a2f6c18a84010a224674003826c825b169c0ea811d01d607545628abf287e1954288411d83aa03ac54e411986de0db43a4938d1c964b8200cc7830056000c4e38019167a03bc2ca81138f16042c4f580351b1d03be16080a301da19a43338e4b21fa06d41608f852a921b8a032c8c1264e03b4032816f0231006601582c1086a0064a2d853d013e0db417a82a90daa047200cc02b138e03bc048843507e6025c3c182c10eae169c001878b021631ec6c7943f031a18343f582ab262e00644e6824d0c3a5ca2048c435012e0b042b68981014603b4048865d190a04b411586ab022639e2096c2c11c963e14375842b0d9e0c32090c65d013e02444c0856d09ce04d4369881101425bdc18683f502270af427f40ef839e00aa076cf650e920dc468540a38ada513472a81c280b30d8414c83a080570b041f680a30f06000c3c5811300b200ac0858c7b13b6363a015c05900061e0c05181130b4e00ac5ce88cf17b500ae02c80030f06028c0898011286e0e643a4866703aa156c2d380ed024206143258d7d1bba00ac077412198ca58dc62340ed8b4e187c07693d880b3000c3c180a30226156c3c5840b086a0854273805902160754325812080b30284205800306fe1c2c3ab96f3268a060402c8b9d18022fd425784ed17f50166b7981810e4a102c21a81d500221cc49c687490c0a1f743f0800b0cba0c9c19b83610672211c44583e50ed60b24155830f088a04bc04c813300b1044e3c587830006028c58289871632044c5ab8a530802063437487490cce02245b8411380062c643c58987138e5bcc9a2821503022dc42738b7f095e13b45bc40ef98d650fc6be40a385820fb43c18003025204b407781130f0604a4001812d01de1d5c2d380a3099625dc5ed81310dd21bfc38187050ed6060409b8bf509ca199c60086d709d21a442bc8bfa826f169c2e488ab290623ec5d987650cd2337a098d43729062eca051c003082204a40ce96e3268a5bcc3b48365015e06043a4864327e2132c45680a317ea2ecc43587d5062a120481840ef8b4e000c54a89eb002250dc3a495a10cce2b640779637158903be00189eb01de5bcc98b8e9d030104b609485a7160a23544e187e3262e21e445585c916e213945bf8f55024713a45bc412189da37da089c4cb021503be0018a9513d60754aed96f30095) (q (ReplayFast.packedGroup 6 0x2c02484030e3615b40848191000600340ea8ad100aa07fc0a780531b9a190c32e86690cce13d427f8cb7020e1a7415d86bb010615441868e4300e64b8425081511b8e31fc07a8763207501560c8856d13024d340b7837128be080407693a70b3a167c32e871f098e13fc3b595be808b0144011800b0ada0114029865d1c8613fc2f782e280a73d94263809a808b15b43d1800b03224b840b7837102d25c949d394370e92517ca3085450e3e131c32e859d0b3e01d43b585f9129e1a3a005c1910ada1c9420b83a500160ea4133836506c20ce49e98269008a2abc47482ef0cba4be2028c971001a28f2024cd6d001a2f5a016c00700320fa4015802d19f62f846b18a1d143e22e4628802700922b1a013c56d012e0844b4c898111c203b40518c850cba009a024c0c1245900b6003814f030216b41f48119005615b400c802d00420124028842d00f2100c1f4875500a6015c4b789711732015430640578806075405689c3133a266c3ee884700be0156155860b0a225b4c07b869b09fd014e201875515222a640ef860d14a61aa415586e906160c3c036805880a3001c01680ef0d6901260038019005a008401583e9000633bc5eb8ac1188607540ed951f0fba03bc9318847085a34240fa805f1afe00de07e82ab2d0100b604b82112d3203b40518c850241009e016809909fe1aec5e24021841a064403294f68037567c1fc8c58800f006c00380031065006e003875500320fa45e08be11602006c548802117ae100c01386e90dfe1c0c382836f030216b401b8b99042a075c9f9860d0fd60aac47d80570ec900de5f08bd7080625c44b78bc108222cf43b58037175e19a415186d704c6255416f80550a2100de1dc831523b5009e5488b0107d22f04a1b8749006e2eba010c04d16022a449a28bf1010225c44b783e91782067420696e306ca0ce4a1b8749175e02bc329865d062a40c42fc90290ec61db4816867f205d006e003801917c20fa45e0875502522e640eb801b0dd21c140c084f50b5a13b45fb80c911f2140caec401b8032001c00d8bd7160204a45cc84e70e3606145f084050eaa075ca1b8baf07724dcc19387490cce2fc4042855f0c860fa45fe80210302159424e837b02a23a5a010c4050eaa16b4023401b800e0064580812900065bcc27384ed0e75001e0068003000e00847508019003635b45b28d930006009c37487051d9606ca013c1d5030e16d40068019000650dc3d483b900fe49949e38dcd02a21594b8985191b8211147e280db0fc21f8c3ea887926ca12c40638db88043003400c800716ca006c6b681870e361d54001802118b207443cb93c3014e077c3f68dcd0d5220ec38294370f520ee405283970c1a094c20f87d280430064003800d1b26003400c800716ca006c6b68187000607542018027286e1ea41dc810f077e219c3e88020804f0fb40ea85b50eaa000c374870506de06cc0ad8ed9110e224444588470fce23fc02f81eb12a61d92010c4ef1b72157c04280f9036215940a88519088a57b4066401b801a00640038b6500065bcc9a281b31b72006c10e8ea106ba02046e083ed1b261a9476586e9286e02bc689401b801a2d9400693451b72364c0ea801a800f16d400c800307d201e40108049004e014c0038c51158e07440ed951f261a4f0a003c0190b6a0fa403c80210092009c0298215002250dc3a483990cce02bc02881810aca127421a8a1505ea01640038f8480a72d745418b15015a2d4a013c01907d201e4010804900c6009c6b181ed00a61ba4382818102b6558c76c4053958e50dc3a48cab006f199c1dc831500fe02bc812402780320fa403c80210092018c2da800303aa0044a1b87490cba199c0578411006e06042b29309093a1c7c0298061030e01bc5538cbf0e5e03642af8ff7004e3222037c3b9206e476c143917c80c32b046b98ca3010201ba029c4030eda2b045008d73194602043b58315205d00de0ea85b50eaa16fc27a94c913be056c76587dd0fc21bb437b8847120e014c44582c900fa1c6c0c38403112600ec05883e700be1dbc3168061006e0ab4062407d82b614140578ac11ae6328c06c8081062a3fc4326900280df0c5481440638b6a1d545ae8a8316a6075420189c30e361f743f38847120e241402f876f08220aac354830f061601b402c86e906de1d94348860a80b350dc555874880930084024804d842a271a024c01900425bcc0c093450e4a0fa403c85b5033a1034b71800b064e0d941b094370e9202bc024815b009a36646558ac7095601ba026c15b0eaa07549ec87dd108e0f9415586d50bb901269a2819d081a5b8c1b2943707d201e40018b5d150626ac3968315009100861f48079003204a4010804d00b21ba438280110222060202cc019286e1d241cc866700b231446b18d99030a48b41dc93be80b31d24333943707320fa42da801903aa01440c08565093a139c02c84050d0a1764479405998da021c031405183aa141c6308c43010a0142026c5b50eaa2d7458a8b53080a50fc52987eb0dd24c5c12193d9009a2dd40a885f2804304a400c96f30302016401086e900220442010c0592de606049a2812907d201e400c943700fa31446cc8021195501f60ea850718c201f4031c4ed18cd01669a296f30e4a04a41f4807900322d7458a805900c61ba44e3842d29fe) (ReplayFast.packedGroup 6 0xf6c2a780612d320fcc3c184231a61019e0c0854f0066019c3748f4b00c101e6abf803500e6060403e807903aa1e0c1ed8b4d06a234c203ec1d507b6018203cd345030200d40ea878307b61e1c6a285f109da3532039c181006a01ca03accbd12b101ceabf81d5008e1e0c1ed8c3a80df49ec05981c280db011c61c8b17265a3112033c211032a5b84991814d1295011e0228046803708b4113801a808b270402240658f0634e2031c783158901863c18abc806f539c01b40598f161e0c6c7405184ee1b5407f4045808e00d4029804480931e2c564932d15850116028855b009200d42d487830096016c02c804480b71e2c3c191491b69016602a845d0301012e3c1855b0b52010469c8abd2cfe35342748d4501021724455931727b2012c0a8891b09c2111499f8d5280a3014402bc03500a705ac9c740519936014402b80530f062d5c194894512860124543800103aa00d42d496bf00321d5c02c88a91156211c98b83e5264a27347e282ab02a2034c5bc85b71d6e58e435286fd2cc20bbc334824080b3012454381d50b5205245b880590fba13945bf93590a3a140c091405983aa4c947e28151040a2de202bc053006a5afc02ac19d081a13f42e385650e4a5b8c9a283a9022a4c1a029cc9b00a206040ea83da80a300d405d84150b9e0e6a024c129008f004c0004045889a010e8a48d6680831e2c6af40378f0636d201ac003000100be20a8547044a033a015c5b50179009e32d85ea8047000caa940218e3e261200dc00306ed006600183ee8027000c1f540118bee0382007c5e10b3100360019352801310143ac9263108e241c0fa805f14f61dba003d6050249000e00c8009000e000c0068c0a8013001c00c80031baa0fa46d98d2918161d5c0048c7900220084703801b15d200d406c81db1b1a1f9c0ca8905001e37d407b80c90e6e1ba43788739211e06042b381732abe30aa007c0190006001c6ea83e91a52302c0048c7900362ba40ed87e7120a1f8c3e187e1111621ac44b87dd10fa498c6d98011006a36340ca80d90042381c0d185c10b6a07543ab8a7714e60d1c25280130eca1a5434984e11bfa0404a4481f50a46149c2958189031602f424d800f0302159c0b981c900ee0492007c5b526fe142c0b0800f0f262194452883f08964e4c38983d111b23dc2010c011000e000c00c800918f2375460583e91a5236cc53a8a790056363401a802715d1004600380030032002463c8dd5181636cc0ea83e91a522e240c280111c0e006c574803503b636343ee87e10816498c3ea81f129ae0f3c07e8dfd2862336a00dc007000600646ea8db307d234a460585b509ce37f42768df501be1a5c121849728510046003800300323754605800918f206142da8db303aa0fa46948011286e1d2466d86671bce157c04280671912060430f96f31bea3634a6982428013001c00180191baa270400380030032375460583e91a5204a457480d90012381c2da8db30eae2e2472789c303021f843f187e710d61f543e18879120a10440118de729e23634010801b1bea03dc06487392119008e0038019000607142728df51eaa37f2010c003000e00646ea841107d234a460585b51b6604a45748b8913861f9c48287e310f21f0c3f0886b0012381c727818101b207bc3ab837f08122144452801b1bea03dc0648f550e7237f435986c72125006e0ce80030032001c53a8a79038a16dc27080e51bce006c6fe82672e3a4e4c39480fd02fe336a004c0070006006460585b51b660fa4694812915d2008406c8b89138600443f194370e921f0c66d8667062a02746f34007800e000c02180070032000c1f48781021601e46d881d5001231dc202802313d600d40ed8d8b0fba498c423840b1a1215c402f80371bf5008e3c08019000e002463b8db10006042c0ea85b514d629bc1f480790eaa008c10884350816362c27684ef1be6379406f869709ce37ec257849708c6060471384b3069a21cc43b887b10f2147427c84fb00ee498c723886b0fce240423f95ed2d0607ac06485ff0082040a016c551008d008e6d88c77080a07542da8755170e141ca1e88f30d0a06043f58151064e4c5c9b888fb139a090c02f82cd1be60b143b284e30b6e07143748dfb0a26379429a85370a9a118c0548d8b00b63d6c2168ebe8013001c00c8003021604a44f589c107d201e406c87811b6207542da8755170e270c20887dd0fc6211c48387c310f200246c5871b0806017c3b782ab0d520c3c07e81171bf63d54b8e83fa80130fa403c85b50f0236c45c389c30fc621e42088b3d001203dc6f98f551bf6139408b86c71bca4c1404093df0169002659e819d07d201e42da8db113861f8c3e1841101b20754011818111e21d8c0044023833a29c453685b7038a039400d8de504ce0274b8e8729062a03f43b584ce801303645388a6d02b6008c66c8d01001209941b0833912aa0b54829402380fe0c54095401b82ea023422a94ff06ca146a005c403080a310a003c019005a02940018019005a002c00d800707da00bc20f88330092008c0288755001a316402282190c1a077c15586a900a60c2c1878669021a2aaa022c00d18b201243aa860d03be0aac35480ed0146390c185402f805a0fb400c802300a2002c003802f01960862005c02d000620cc00c8007005a0fb402280510046)))) (q (q (ReplayFast.packedGroup 6 0x2ecc5ed947f1529003e3c08d8c800b1e2c007800500ce011c039400f800a019c007878b003600a400f8005006a003c3c5801b0046074422b8401287e06343f58089262e022c7e284ef02ed008e6a5933b1af5006e0078035000a1e2c00d8783003e0ffc6fb802313d6415cb3f8dff0aae13946f4402380ce16a41088257270237a40a8925e8037003c002806700361e2c0118029a6762824502803100b1008e0078035000a1e2c00d845713b62d2a00dc00f006a00141ff96bf22920102007c00500ce003c0388036801f00d40e880050f1600dc69b8b5f07fe0232002c067000a4c2c03a4005800a011c014801f000a010c007801b0b5207443c18da31ace06340118acb20ae3f146d4931709ca22ac2e48d9c804713bcb4c8d9d07e6022200dc0470f06019462a8b6110c6359a007c067029e019c382801b0086159400f8047286e0084984874900461974333885b250e162c28c8175049a3c3410a876b0d5613fc26382bb001d010e03385650092010c0ca93451562271c9af82110102007696a9271003a0722021c049000a010c033856515621e0c5b08d3900d632ba024d6f300cd010e02380298f063152002c1d5003e1e0c000800300b6012400280291f8a59fc82b87dd0aae498ca1f8d8309ca35da014c05b0f0601240008003008600a403385650f460064023804b2676018c21c8a0b04222384b4c8e6909de0fcc1cc826d1aee02240c1934d11ee072c2ea82b900a1010e00f805b0f0600040018049000a156cb3f8043009a0182021c04900b61e0c99d8042809b000402487830006016c2778185229234c46a2840101110126000800300ce15949af8021009e046c0269345138e0124216801524e2188a026c04d009f019c2b287250e9e190c9af86e900b61e0c00f804f268a271c1088adf00fa2b62027c0670aca1c943a7864326be1ba400080030f064d14558804f00fa35145b8806b198501f63ab85a90b76155c9ac88a9115622b498b88fb10d627343b284ad095211ec292802a809f1e0c6a68b79009e01ae2ad83d680b7000400c80030f061d5c0ea801f00ce011c6358c3b00b6311c9968b1900d62a747e2967f0fba14742ab965d011e1394637406b808e268c03385651876311c9968b190f46269401088e904222384277969918ca0fcc2ab9361109621ac03587012cc217e43b5866915560aec037806d8c620c32035d3070e92513432184e700ee4e44637405b808e4d1463285572cfe452454e85591631012e55e8d310802063427780891a8900a65ab933b169900160028d4c803f015c00f804b006d007e025806b006a00a4033804700b605aca2c86a9024e16dc2e2816b223e1c8400f946b142e15da02dc0670aca012c03580350052046c2d4878300ca13a40008d9d0b9222ac98b86ad16c2041427080211b52012447e818d1acd012e03580350096016c02980670f161e0c3ab85b70b52010405b84e900b237a42e488ab262e102c15893d880b700d40258053006a010402d96be809701ac01a80290236019c2db85651d6e000404386a509d2012c08287a300420124abf85650f061d5c2d4807d016e282c506806d1aed01f62b287830b5235144f989f500db17242fc88ab05764c5cb3089cd0cd2034c2fa82ee809700d4014806b0f061d5c0338047003e012c02680b722922d5a026c04702360132025c0350052046c02580ba80d7011c035807d008e01ac4c58989006a019c3c18c550aee007a035c067008e01b4043878b00d601ce03989a101d101ae3c180670ace16dc02385a90d4a13a404785c9115622b498b886b139a4f6406981512c8a138448d844500d631bc4cb857680d7155c231933f08f601dc321806b0391023e4c989910aee3192036c035008e1e0c047807307fe01b2047c067008e007c58c9149187500a627680350052019c2db80470f16023c2e2816b266a447c048857702ee034454d4091808e245c489891926762472047c783006a13b40338029020a159c02389eb00c22a7456584e926760084000806300930654392935f1562271c216862303324b54a0781c8805300d4276878b00522aec54289eb07fe0122014c783005200d42768067008e007c0478aca803f44440b58721266a51ac00f408f808e0854030933b138e018a046c55b19f23592014c0670b6e011c3c1878b09da2a6c4898915153a3adc985808c803f256435e87211d6e17142db808d003e00a4b0481a1040a11bc22d408d92b2159412795292c1d022e06e8d42810306544a5401d803a0ba2033c18107ba019a03ac4130b9d019e01a8053006a1e0c03a80670302153c02385a91a7230ec020967f1a9a13a46a285c91152498ca1f8d31032a30844a5407980064e6203ac07900ce06042a780750102491203ac075017655fc1db408780320002040c8ad0faa22ac98b88a924c607440ad818528125c0c0f2407980ce046c023807516161e2c61c957f009501d60338003008e046c4eb406780ae00d40c0806700ea07440c083db00c901d60238a970f06315403c8c3302d6058c37c9335299a30f444887a5226a2c3c03a807c80f3011c03c807d8f16314a03cc0470f0631544c5898911ea1c84587934302b6312c2f884ed1899019e01a80670302014c0ea83db008101b63c5806c80e71e2cb4a4067806a01e403a8079006a01cc0ea818100ce) (q (ReplayFast.packedGroup 6 0x940ce840d268a0b5c02a96e3002b49c480b801517750096005800f286e006c0219685004a302c5e58be117ae2704194840316020ebc20891f6804b006c007800b286e19a44f0802700861e0c1c789cf17b627044be892f0302007601087010765006e021800b001e19a400d8b9915222f2c00e8ab1268a4fb42b28bf1160201a40c0401d810e2f2a00dc00b001e19a4021801b15624fb42b281810f062a545ce8bcf160a0614061401b80860162007c0430215002e00d840b003a002c0078029268a3ee401280051956085464a81d500aa080c0c040298016006c1ef81fa803b002c00d83df1cc1006e005800f003a00a400d80451946010c038402980160e6200ecbaf1cc21e2c5d88399009e263a00dc20d008a2caa005c01b001e002c10a8045003a00a4206802f268a3ee40578055030205ec019803703aa080c05d8d4100fe056c76588dd0ec635243529008806f2d740498d3480672b1c55c81d5040500a6007800b042a1de4007801b0016085400e8057008a0004024842d002200cc0ea804b0066075401b807f0052061c1dc89ed1aba00ec2018181206e159401087a31eea022201bcb4917120eb41948403223647dc0c08021067d00ce5ae8a1d1ac634d403f83b902b224bc0c0856500421e8c0448f7504da11dc802401d806a006c005800f042a011402180368017003c005801d00f20096000842d0065007600d80050086003c10696c300160654007801b008600140208001085a27ac3ab8003009a17340ea801d080a1e04012818109fa159c01e80650bc61ca433783a9074a0acc193890b07c21b1c42789470fca3f146f940658002000c3c0803d0ace29c40ca85cd1a0e075447480651bf61b1c27086d71be619bcb508fc50c2614643ee954b24c64c6c00440658f0200040018d0920ae1fac6f993172bde54aa01ec4e91be6139482b8dfa803b002c0ca800f0036010c0028041000210b44f58003009a17340ea8e07078a0e8c37981810ace00f46f380830c8a01949089039003a06f405991f921e60d3c8bf40658ace19bcb5086130a3206f481e403d89d237d427290571bf9002e00d80050086003c10685b500ca15b43d1803d140236346218a031ac6002c0e88001000610b46968025030200840448f7504da064c0e4815103ce1f7493186f500110226023865d068100f6007801b041a010c0028065007a314463c800b0002000c216853b186e0eb49b6403d806a006c0e8800f000a010ca8f93f30fd64c5c10680650ada16d4000808903d23f1421680d3011a34d46ae8d490eae00f40ef86a505561aa436b80e705dd02360e893f30fda20ec0c6933b075a00946d98a1d143e367cb3181810d4a3adc2db8253004259842fa956480cb010401180010006013499d96c2808f1d2450980b304ed010e2e9805280370194023800f04ba0004001842d139e006c0199345042a25f4057805500fe0f0c0c0817b02be401200dc08d041a273c4be83c304ba01fc021941b0302008419f801b18162f5c201936c811b273c043c05917c22e6499d8bd680371e0c00d4065801e011c02bd6db009f000c21685ce808f015c0854043808e2f82019c56d032a188c01993450039003e4e3800e806f010402789ea801f003c01b804300ca2cac6518baf00e3336c6559485006a2762032c005008600dc2d54043806e44a41cc4037801e021c021803717ae2d4c5608f0d1a5a358c0ea8028806f001401b4043810e010c0078065011a3c3403883b9009201fc80780af0cce442c059874880930124563407196ba02ec1d68b3d00e102360328087001e2c045f08c0b07723c345e58067167a2e62032c087000a011c786843508220192043c0430826176a021c00f2e32010c085804113d63c34027c1d5009d003e4e38087001e10dc0018399264e4d240a8808d000a328c6558cdb192a16d424a408d87324d247304087938e021c007856d086e000c002807500de14ec21a83f3082202345608a030702358c6968c4303aa1e8c88580250c86197433381811ae6008404188e90bf20aec17780d3139a1f7426887e0811b16d4044808d186e314463c83ad27620ca48ea9175109609c4890408d83a24fcc3f5931726e23f140f381e901a6023469a8d5d1a9203c402f408d875a1352044ca99158e2ba40448ab8810f021c21b8003167a273c02c808b97ae302c5f08b9901130eb403340598f0601645f2406f8ada01bc3a4874b25365132043c00f1e0e10dc001816b1091003e4e38087000a003c21a841108265b0a043c00f021625441a98b9a801f003c04380051b62362c99d80351ab5021e5ec8c0917c64cec5e68783085e104c606400f810e0014b8c94e7001e3c3441e9524810f5c640854081878a560203ecb5d162a2d4c41e8b8680e731446d8913716b9016e6c5857318ed00c601880e300b611d45ec40678eb2019a038cb49162a5a5c5c4406ba25e2d72033c71b047101963c1805880c716d458440618072381a02dc78b006100969eb81ab273d005e0128017044e08acaa280f30d4a0bb202ccb9d179e4cec5ed40519a562e42027d6c100520136a928d5a809734b40148b52809323545748ab9290a2b02023c78317c9010e002810a808336cc3c08db0806f1e0c5ed403197322f5c5f08bcb107a3022014c5b50711008e0078d8a803f1e04604401b960a) (ReplayFast.packedGroup 6 0x1c94019400f808600340058005001e006c00f400f981631e489b8e06801b002c002800700060b04210893d160224fc58a8b5d00862e24b608669286e009c006856500422ac4474803916a500363748b5d0eae2c040e885c10b6a09bc08d8b8102f613d40b1800d291a2db401488871122222c42987e711fe07ac3b284a912f500365ae8b532d0a0ca41ba92b321c9002e002800700060844410809f289a599c276946509de002c3c08df31bca31dc5388db1001a38042b391bf02e223842a0400d895e2312005c003000e084404f944d28ca13bc276800b000a381c6d98c791bea379c41e8d8d246a159c0c084af0b790016002800d0086273a006c005001a001c00794370dd2008c0128ab10aca0604b24897c804b008c001800502520162011c0070006003c33489e1286e001400687e90d560f7c127818100462bb40288b928047000c003800f0cd2256427689e10d5650dc12781810d86175c3748005001a592457a8afd15f212bc57d400f800a042c00180050fd20f7c018400d800600140038211013e5134a32810b0017226400140078016008c03a8017000e00344f68bcb13de2d246ae8d35186e16d40e8943d080a141c3f588f31aaa4c5c9b881510aca00844e6805f0f4623a406982ab05de22f476485190b12162c38086e51d1d0036003800b002e01d4011800d16562ebc66d8cab00c6306a006c00b001e4d140038017004600345cc8b1518a231842da81d502b2179a006c00b001e271c2058d070e4a4d140038017000601d4011802d03ae009401982030cba0604010876b0d56003415d81dc804b0094580402d97c22d746cc85b502b20f0c2af9374801f001c005801700ea008c3ca802d001e2e6458a80bf1885003e3ca8037267600bc007403780d62f82016c0111815007689794851885001e0058017000601d401182110ada01bc27689c70f4623841cc826d008e199c27380a1000e353c4f68d2d1aba350461b803b1a91001e001800b0422139c00b8023138e0e642b688e10f4609b4023800709da01bc03a802d007a007401b8c42803b002c0118003042201bc276856d0f4623844e3826d002e0e6402384e700ea001c016803d01165a641f993b10652212c41d801c806f0284333865d000628046b98d791afe12bc01b403d8142199c00b89c71ac628746288d991b3e369401dc18d0e361974001852d006f060436986d5004217e415d806c805b36cc3738d8c802316d45c48159002100966058bf1078606142af80851769003e5f08bd7001e2e640338c0a8047002c00b8023000a01d402c934512fa39844e785a7002e001403a83c30f062e745fa8185010a2c6a011c0030016001403a82110ada01bc0e789c70f462384003839904da273c3c18be517b60094294400f87860eb4579400b801e00b400580170086006e2da801b009a5b04b6191371612381a00bc1290005002e016800f0086000c10881cf086a102c1cc800b00060104011804d042210d41f98017107a019c703402d800a003a012cbcf075a2f6a00ec53b073201bc1d6917523aa09c41c8401596ba597c6284011971223cc63c400d9a0e0d5a005c0811ab60eb46c54007867e5a1496f4003800e0044005801d00060034392819d081a0e94a46866900aa0054a1b4003803a000c00380110e4a002c10a8f0d000a19a4019401d800e004439294650015004601a8003000a001c0058075004e00942088435041a19a4a1b801113c21ba400e8181006e00b469a8ecb169100de6b18ecb16a500b60b185b5125e2e2424a8b5c804b000c002800700ea16d400587950cd2009410a8435006600ec49f899d2cbe27ba012c66913c250dc03a879528ca1c7c1038025005a34b46218a031ae607442638a5f2cc21c040c0402d8e3e1c5403a85b5007a1aa4363876b006e353c3808d35186e35746a081810eae00b201ec6d7128e131c52b8a7900f6267201dc71f0cd2278426396610dae08fc18182a2807333a41ca4037806e31441ca8c78806f07449f9933b0fe636cc48887550edd00ce3a4874f0dd215342b2818102223b2c7a58b48805f44bc5a9402595822a64563933b1571002635484c70dad001e01a80030b6a002c012802f000a013402081d50eae001c0ce840d086a0834b608c8702b21f743f08831112e1f544458f6d03020024703825f0bca34041d4923f067a05341938535022e4b6c1b58dfb0b6e1db47238df2801305642da86f30ac20f1c19893c706be14ac03b822f24ba1d02003c005009a27ac2da96c3000e5b0410a965f07e610d2003c40b032a0014b61804103aa013412f8d01075255d429a87150e5205349e995c500ee001c7038de50012297c3ee81811f8a54ac6f94007809a1e041d181812a5637d406d90571f8a37f43f186c70f86001a017c3ff004b000c0298005009a0104011802526765b0c10696c102b252140304025800a0104011804d086a0fcc2088024805316d40b186f90a1d0096002933b002e16d403e965f00b6056401c8c42803701cc69a401798ee314461b8c430de60ec438b92a103aa1d5c9b0832926e6060442581830ace20c459281c68007002c021801b000608ec00786691f7250dc01f82a30e0a1bfc0c08303286e1ba433482a3002e1b5c352869d137e00944b88464804b52ac45586512c561e0c346401b8016006c0078669286e))) (q (ReplayFast.packedGroup 2 0x2e00b8005000e000c005800d0086003ca1b86e9002216fc3aa8015156215940c084f50b5a3db40af88871122222c3f388ff003a20e43b2811103aa00ac0f584ed0952319a00ed263173250f45f040158f2a007c2da801d0029007e5cc8be100ba2f5a008c007001e19a4021800b000a302c00887950037) (q (ReplayFast.packedGroup 1 0x5c002800b1796001c00483df009a19a4001801a8013002c0028c3713de2f2c4f680071a5a010c6ae8755009a19a400180330012077a001ce690005) (ReplayFast.packedGroup 0 0x40098019006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39166 : (runProg 6 (evenMask 217) (s39166,get4 s39166 0) p39166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [15] [40, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6365 := (m.poolC false [18, 29] [40] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6367 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 24] [40] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  intro h16 h30 h62 h64 h78 h87 h88 h92 h93 h104 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,(R Z6748 u16 16),(R u1 Z3 1)⟩,⟨Z772,(R Z4494 u112 112),Z7710,Z772⟩,⟨Z1584,(R Z5177 u78 78),Z1584,Z1584⟩,⟨(R u49 Z2525 49),(R Z5854 u112 112),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z159,Z3683,(R (R Z6973 u30 30) u88 88),Z159⟩,⟨Z998,Z4745,Z998,Z998⟩,⟨(R Z1863 u40 40),(R Z5316 u93 93),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2713 113),Z6154,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z309,Z3877,(R Z7293 u16 16),Z309⟩,⟨(R u87 Z1191 87),(R (R Z4916 u78 78) u112 112),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5464,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2986,Z6344,Z2986,Z2986⟩⟩,⟨⟨(R Z511 u78 78),Z4196,(R Z7449 u92 92),(R Z511 u78 78)⟩,⟨Z1361,(R Z5042 u112 112),Z1361,Z1361⟩,⟨(R u45 Z2311 45),Z5690,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6514,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3550,Z6801,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4542 u93 93),(R Z7788 u30 30),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1625,Z5209,Z1625,Z1625⟩,⟨(R u113 Z2557 113),Z5974,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z185,Z3737,Z7029,Z185⟩,⟨(R (R Z1036 u88 88) u92 92),Z4789,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u109 Z1930 109),Z5357,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2772 120),(R Z6200 u30 30),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z359,Z4012,(R Z7327 u16 16),Z359⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z4941 u93 93),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u43 Z2213 43),(R Z5494 u112 112),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3031 107),Z6386,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z559,Z4244,(R Z7512 u92 92),Z559⟩,⟨(R Z1407 u92 92),(R Z5075 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2328 109),(R Z5729 u93 93),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3327,(R Z6560 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3583,(R Z6849 u30 30),(R u1 Z44 1)⟩,⟨Z923,Z4580,Z923,Z923⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5252,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2626,Z6022,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z221 65),Z3794,(R Z7141 u30 30),(R u65 Z221 65)⟩,⟨Z1095,(R Z4844 u112 112),Z1095,Z1095⟩,⟨(R u104 Z1985 104),Z5387,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨(R u120 (R u87 Z2820 87) 120),(R (R Z6248 u16 16) u88 88),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R Z400 u88 88),Z4112,(R (R Z7357 u16 16) u92 92),(R Z400 u88 88)⟩,⟨Z1304,Z4965,Z1304,Z1304⟩,⟨(R u107 Z2236 107),(R Z5620 u112 112),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3076,Z6430,Z3076,Z3076⟩⟩,⟨⟨Z609,Z4322,(R Z7579 u30 30),Z609⟩,⟨Z1425,(R (R Z5097 u78 78) u112 112),Z1425,Z1425⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5763 u112 112),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3393,Z6612,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,(R Z6925 u16 16),(R u1 Z92 1)⟩,⟨(R u87 Z968 87),(R Z4674 u112 112),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1784,(R Z5280 u112 112),Z1784,Z1784⟩,⟨(R u120 Z2667 120),Z6084,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z268,Z3843,(R Z7218 u30 30),Z268⟩,⟨Z1131,(R Z4889 u112 112),Z1131,Z1131⟩,⟨(R u120 (R u104 Z2078 104) 120),Z5435,(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,⟨(R u113 Z2930 113),Z6306,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z477,(R Z4150 u78 78),(R Z7414 u30 30),Z477⟩,⟨Z1338,(R Z5011 u93 93),Z1338,Z1338⟩,⟨(R u43 Z2252 43),(R Z5653 u93 93),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u64 (R u62 Z3160 62) 64),(R Z6466 u88 88),(R u64 (R u62 Z3160 62) 64),(R u64 (R u62 Z3160 62) 64)⟩⟩,⟨⟨Z689,Z4368,(R (R Z7650 u88 88) u92 92),Z689⟩,⟨(R Z1489 u30 30),(R (R (R Z5143 u78 78) u93 93) u112 112),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2507 113),(R Z5802 u112 112),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3454,Z6682,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3505,Z6760,(R u1 Z9 1)⟩,⟨Z776,Z4504,(R (R Z7737 u30 30) u92 92),Z776⟩,⟨(R Z1597 u23 23),(R (R Z5184 u78 78) u112 112),(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R u49 Z2529 49),(R Z5890 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z164,Z3708,Z6984,Z164⟩,⟨Z1002,(R Z4752 u78 78),Z1002,Z1002⟩,⟨(R u104 Z1875 104),Z5324,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u113 Z2720 113),Z6174,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z328,Z3881,(R (R Z7298 u16 16) u30 30),Z328⟩,⟨(R (R u87 Z1195 87) u88 88),Z4922,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2175,(R Z5468 u112 112),Z2175,Z2175⟩,⟨(R Z2993 u126 126),Z6358,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4210 u93 93),(R Z7456 u30 30),(R u43 Z525 43)⟩,⟨Z1365,(R Z5050 u112 112),Z1365,Z1365⟩,⟨(R u109 Z2315 109),Z5697,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3274 64),Z6526,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3557,(R Z6821 u88 88),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4556,(R Z7794 u30 30),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u64 Z1643 64),Z5216,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2576 49),Z5986,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z189,Z3758,(R Z7060 u16 16),Z189⟩,⟨(R (R Z1041 u88 88) u92 92),Z4796,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1953,(R Z5363 u93 93),Z1953,Z1953⟩,⟨Z2787,Z6208,Z2787,Z2787⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4040,(R (R Z7332 u16 16) u88 88),(R (R Z378 u16 16) u40 40)⟩,⟨Z1255,Z4946,Z1255,Z1255⟩,⟨(R u43 Z2223 43),(R Z5502 u112 112),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3041 107),Z6396,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z579,Z4256,(R Z7526 u92 92),Z579⟩,⟨(R Z1411 u92 92),(R Z5079 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2333 45),(R Z5737 u93 93),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3352,(R Z6570 u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R Z6854 u30 30),(R u65 Z64 65)⟩,⟨Z930,Z4588,Z930,Z930⟩,⟨Z1745,(R Z5258 u93 93),Z1745,Z1745⟩,⟨(R Z2650 u56 56),(R Z6040 u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u65 Z231 65),Z3810,(R Z7175 u16 16),(R u65 Z231 65)⟩,⟨Z1101,(R Z4856 u93 93),Z1101,Z1101⟩,⟨Z1996,Z5394,Z1996,Z1996⟩,⟨(R u87 Z2828 87),(R (R Z6256 u16 16) u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4124 u78 78),(R (R Z7363 u16 16) u30 30),(R u65 Z434 65)⟩,⟨Z1309,(R Z4986 u112 112),Z1309,Z1309⟩,⟨(R u107 Z2240 107),(R Z5627 u112 112),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3100 u92 92) u128 128),Z6442,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z615 u92 92),Z4330,(R Z7598 u30 30),(R Z615 u92 92)⟩,⟨Z1430,(R Z5120 u78 78),Z1430,Z1430⟩,⟨(R (R Z2457 u16 16) u40 40),Z5771,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3412,Z6624,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3653,(R Z6930 u16 16),(R u65 Z117 65)⟩,⟨(R u87 Z980 87),Z4692,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u43 Z1801 43),Z5289,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u120 Z2672 120),(R Z6108 u16 16),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z283,Z3849,(R Z7234 u88 88),Z283⟩,⟨Z1141,(R Z4897 u112 112),Z1141,Z1141⟩,⟨(R u120 (R u104 Z2087 104) 120),(R Z5443 u93 93),(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,⟨Z2946,(R Z6314 u30 30),Z2946,Z2946⟩⟩,⟨⟨Z488,(R Z4166 u78 78),(R (R Z7424 u88 88) u92 92),Z488⟩,⟨Z1342,Z5020,Z1342,Z1342⟩,⟨(R u107 Z2276 107),Z5663,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u64 Z3213 64),(R Z6480 u88 88),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4432,(R (R Z7656 u30 30) u88 88),(R (R Z695 u16 16) u30 30)⟩,⟨Z1556,(R Z5151 u78 78),Z1556,Z1556⟩,⟨(R u113 Z2511 113),Z5815,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3460,Z6696,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R (R Z6770 u16 16) u30 30),(R u65 Z19 65)⟩,⟨Z820,(R Z4516 u93 93),(R Z7761 u92 92),Z820⟩,⟨(R u87 Z1606 87),Z5195,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2549 113),Z5943,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z172,Z3715,(R Z6997 u92 92),Z172⟩,⟨Z1006,(R (R Z4763 u78 78) u112 112),Z1006,Z1006⟩,⟨(R u104 Z1882 104),Z5345,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2734,Z6182,Z2734,Z2734⟩⟩,⟨⟨(R u87 Z336 87),Z3886,(R (R Z7308 u16 16) u88 88),(R u87 Z336 87)⟩,⟨(R (R u87 Z1199 87) u88 88),Z4927,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2201,Z5478,Z2201,Z2201⟩,⟨(R Z2997 u126 126),(R Z6366 u30 30),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4218,Z7464,(R u107 Z545 107)⟩,⟨Z1381,(R Z5061 u78 78),Z1381,Z1381⟩,⟨(R u109 Z2320 109),(R Z5711 u93 93),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3283 64),(R Z6540 u92 92),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,(R Z6827 u88 88),(R u1 Z36 1)⟩,⟨Z904,Z4564,Z904,Z904⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),Z5235,(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2602 113),(R Z5996 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z193,Z3763,Z7087,Z193⟩,⟨(R Z1063 u23 23),(R Z4808 u112 112),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z1965 u40 40),Z5374,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R (R Z2810 u23 23) u56 56),Z6222,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u104 Z383 104),Z4070,(R (R Z7338 u16 16) u88 88),(R u104 Z383 104)⟩,⟨Z1276,Z4953,Z1276,Z1276⟩,⟨(R u107 Z2227 107),Z5597,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3047,(R Z6410 u92 92),Z3047,Z3047⟩⟩,⟨⟨Z589,Z4266,(R Z7535 u30 30),Z589⟩,⟨Z1417,(R Z5085 u78 78),Z1417,Z1417⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z5744 u93 93) u112 112),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3373,(R Z6584 u30 30),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3612,(R Z6908 u30 30),(R u65 Z68 65)⟩,⟨Z934,Z4626,Z934,Z934⟩,⟨Z1768,(R (R Z5263 u93 93) u112 112),Z1768,Z1768⟩,⟨(R Z2654 u56 56),(R Z6056 u88 88),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z244,Z3817,(R Z7190 u88 88),Z244⟩,⟨Z1108,(R Z4863 u112 112),Z1108,Z1108⟩,⟨(R Z2018 u40 40),Z5402,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R Z6274 u16 16),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z459,(R Z4132 u78 78),(R (R Z7368 u16 16) u30 30),Z459⟩,⟨Z1316,Z4996,Z1316,Z1316⟩,⟨(R u43 Z2244 43),Z5635,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z6452 u88 88),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4349 u112 112),Z7608,(R u45 Z622 45)⟩,⟨Z1434,(R (R Z5127 u78 78) u93 93),Z1434,Z1434⟩,⟨(R u49 Z2493 49),Z5778,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3432,Z6640,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3670,Z6938,(R u65 Z128 65)⟩,⟨Z990,(R Z4700 u112 112),Z990,Z990⟩,⟨Z1837,(R Z5298 u112 112),Z1837,Z1837⟩,⟨Z2681,Z6118,Z2681,Z2681⟩⟩,⟨⟨(R Z294 u78 78),Z3860,(R (R Z7248 u30 30) u92 92),(R Z294 u78 78)⟩,⟨(R Z1145 u88 88),(R Z4906 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u104 Z2097 104) u112 112),Z5451,(R (R u104 Z2097 104) u112 112),(R (R u104 Z2097 104) u112 112)⟩,⟨(R u62 Z2958 62),Z6322,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z500,(R (R Z4172 u78 78) u112 112),(R Z7430 u88 88),Z500⟩,⟨Z1352,Z5028,Z1352,Z1352⟩,⟨(R u45 Z2299 45),Z5671,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3250,(R Z6496 u92 92),Z3250,Z3250⟩⟩,⟨⟨(R Z746 u16 16),Z4458,(R Z7680 u88 88),(R Z746 u16 16)⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R Z5160 u78 78) u112 112),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u113 Z2516 113),Z5827,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3465,(R Z6719 u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3545,(R Z6784 u30 30),(R u65 Z23 65)⟩,⟨(R (R Z827 u78 78) u112 112),(R Z4530 u93 93),(R Z7777 u30 30),(R (R Z827 u78 78) u112 112)⟩,⟨(R u87 Z1616 87),Z5202,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2553 113),(R Z5966 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z179,Z3721,(R Z7004 u30 30),Z179⟩,⟨Z1018,(R Z4779 u112 112),Z1018,Z1018⟩,⟨(R u45 Z1904 45),Z5351,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2757 u56 56),Z6190,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z348,Z4002,(R Z7321 u16 16),Z348⟩,⟨Z1218,Z4936,Z1218,Z1218⟩,⟨Z2205,Z5485,Z2205,Z2205⟩,⟨(R u43 Z3015 43),Z6372,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u107 Z554 107),Z4232,(R (R Z7502 u88 88) u92 92),(R u107 Z554 107)⟩,⟨Z1386,(R (R Z5068 u78 78) u112 112),Z1386,Z1386⟩,⟨(R u109 Z2324 109),(R (R Z5720 u93 93) u112 112),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3322,(R Z6552 u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,(R Z6843 u92 92),(R u1 Z40 1)⟩,⟨Z908,(R Z4570 u112 112),Z908,Z908⟩,⟨Z1678,Z5244,Z1678,Z1678⟩,⟨(R u113 Z2613 113),Z6010,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3769,(R Z7129 u92 92),(R u1 Z200 1)⟩,⟨(R u87 Z1071 87),(R Z4833 u112 112),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u104 Z1981 104),Z5379,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R u120 Z2816 120),(R Z6240 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z390,Z4084,(R (R Z7343 u16 16) u92 92),Z390⟩,⟨Z1284,Z4958,Z1284,Z1284⟩,⟨(R u107 Z2232 107),(R Z5607 u93 93),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3065 64),Z6418,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z593,Z4276,(R (R Z7569 u30 30) u88 88),Z593⟩,⟨Z1421,(R (R Z5091 u78 78) u93 93),Z1421,Z1421⟩,⟨Z2382,(R Z5756 u112 112),Z2382,Z2382⟩,⟨Z3380,(R Z6592 u30 30),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z87,Z3620,(R (R Z6920 u16 16) u88 88),Z87⟩,⟨(R Z958 u23 23),Z4640,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1779,(R Z5272 u112 112),Z1779,Z1779⟩,⟨Z2662,(R Z6068 u30 30),Z2662,Z2662⟩⟩,⟨⟨Z261,Z3823,Z7198,Z261⟩,⟨Z1127,Z4875,Z1127,Z1127⟩,⟨(R u104 Z2032 104),(R Z5409 u112 112),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2893,Z6296,Z2893,Z2893⟩⟩,⟨⟨Z471,(R Z4142 u78 78),(R Z7402 u30 30),Z471⟩,⟨Z1323,(R Z5002 u93 93),Z1323,Z1323⟩,⟨(R u43 Z2248 43),Z5642,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u45 Z3121 45),(R (R Z6460 u30 30) u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u109 Z657 109),Z4358,(R (R (R Z7643 u30 30) u88 88) u92 92),(R u109 Z657 109)⟩,⟨Z1439,(R Z5135 u78 78),Z1439,Z1439⟩,⟨(R u49 Z2500 49),(R Z5791 u112 112),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3437,Z6648,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z147,Z3675,(R Z6959 u88 88),Z147⟩,⟨Z994,(R Z4708 u112 112),Z994,Z994⟩,⟨Z1853,(R Z5306 u112 112),Z1853,Z1853⟩,⟨(R u49 Z2694 49),(R Z6132 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3873,(R Z7258 u30 30),(R Z298 u78 78)⟩,⟨(R u87 Z1187 87),(R Z4912 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5458 u93 93),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u62 Z2965 62),Z6336,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4188 u78 78),Z7442,(R Z507 u78 78)⟩,⟨(R Z1356 u92 92),Z5035,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2306 45),(R Z5682 u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3260 u128 128),Z6502,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z750,Z4474,(R Z7692 u92 92),Z750⟩,⟨Z1576,(R Z5169 u78 78),Z1576,Z1576⟩,⟨(R u113 Z2521 113),(R Z5838 u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3491,Z6726,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,(R Z6752 u88 88),(R u1 Z4 1)⟩,⟨Z773,(R Z4496 u112 112),(R (R Z7733 u30 30) u92 92),Z773⟩,⟨Z1585,(R (R Z5178 u78 78) u112 112),Z1585,Z1585⟩,⟨(R u49 Z2526 49),(R Z5856 u112 112),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z160,Z3684,(R Z6974 u88 88),Z160⟩,⟨Z999,(R Z4746 u112 112),Z999,Z999⟩,⟨(R u104 Z1869 104),Z5317,(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R u113 Z2714 113),Z6156,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z315,Z3878,(R Z7294 u16 16),Z315⟩,⟨(R u87 Z1192 87),(R Z4918 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5465,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2987,Z6350,Z2987,Z2987⟩⟩,⟨⟨Z512,Z4202,(R Z7451 u92 92),Z512⟩,⟨Z1362,Z5044,Z1362,Z1362⟩,⟨(R u45 Z2312 45),Z5692,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6518,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3551,(R Z6809 u30 30),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4544 u93 93),(R Z7789 u30 30),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1630,Z5210,Z1630,Z1630⟩,⟨(R u113 Z2558 113),Z5978,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z186,Z3739,(R Z7055 u16 16),Z186⟩,⟨(R (R Z1037 u88 88) u92 92),Z4791,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z1931 109),(R Z5358 u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2773 120),Z6202,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z365,(R Z4030 u112 112),(R Z7328 u16 16),Z365⟩,⟨(R (R Z1226 u23 23) u56 56),Z4942,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u43 Z2214 43),Z5496,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3033 107),Z6388,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z565,Z4250,(R Z7513 u30 30),Z565⟩,⟨(R Z1408 u92 92),(R Z5076 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2330 45),(R Z5731 u93 93),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3328,(R Z6562 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3585,(R Z6851 u30 30),(R u1 Z45 1)⟩,⟨Z924,Z4585,Z924,Z924⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5253 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2628,Z6032,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z225 65),Z3795,(R Z7142 u30 30),(R u65 Z225 65)⟩,⟨Z1096,Z4846,Z1096,Z1096⟩,⟨Z1987,Z5389,Z1987,Z1987⟩,⟨(R u120 Z2821 120),(R Z6250 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u1 Z411 1),Z4118,(R (R Z7359 u16 16) u92 92),(R u1 Z411 1)⟩,⟨(R Z1305 u93 93),Z4981,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2237 107),Z5622,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3080,Z6434,Z3080,Z3080⟩⟩,⟨⟨(R Z612 u92 92),Z4324,(R (R Z7588 u30 30) u92 92),(R Z612 u92 92)⟩,⟨Z1427,(R Z5099 u78 78),Z1427,Z1427⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5765,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3395,Z6614,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,(R Z6927 u16 16),(R u1 Z100 1)⟩,⟨(R u87 Z969 87),(R Z4676 u112 112),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u43 Z1789 43),Z5282,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2668,Z6092,Z2668,Z2668⟩⟩,⟨⟨Z270,Z3845,Z7223,Z270⟩,⟨Z1138,Z4891,Z1138,Z1138⟩,⟨(R u104 Z2079 104),Z5437,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u113 Z2934 113),Z6308,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z478,(R Z4152 u78 78),Z7415,Z478⟩,⟨Z1339,Z5015,Z1339,Z1339⟩,⟨(R u107 Z2270 107),(R (R Z5658 u93 93) u112 112),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u64 (R u62 Z3169 62) 64),(R Z6468 u88 88),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4424,(R (R Z7652 u30 30) u88 88),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1490 u30 30),(R (R Z5145 u78 78) u93 93),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2508 113),Z5806,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3455,Z6690,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3506,(R Z6766 u16 16),(R u1 Z12 1)⟩,⟨Z808,Z4510,(R (R Z7738 u30 30) u92 92),Z808⟩,⟨(R u87 Z1603 87),(R (R Z5186 u78 78) u112 112),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2530 49),Z5895,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z165,Z3710,(R (R Z6992 u30 30) u92 92),Z165⟩,⟨Z1003,(R Z4755 u78 78),Z1003,Z1003⟩,⟨(R u104 Z1876 104),Z5326,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u113 Z2725 113),Z6176,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3882,(R Z7302 u16 16),(R u87 Z329 87)⟩,⟨(R (R u87 Z1196 87) u88 88),Z4924,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2176,Z5470,Z2176,Z2176⟩,⟨(R Z2994 u126 126),(R Z6362 u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4212 u93 93),(R Z7457 u30 30),(R u43 Z530 43)⟩,⟨Z1367,Z5055,Z1367,Z1367⟩,⟨(R u109 Z2316 109),(R Z5699 u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R (R Z6534 u30 30) u92 92),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3559,(R Z6824 u88 88),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4558,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5217 u112 112),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2579 49),(R Z5990 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z190,Z3759,(R Z7066 u16 16),Z190⟩,⟨Z1042,Z4798,Z1042,Z1042⟩,⟨Z1961,(R (R Z5368 u93 93) u112 112),Z1961,Z1961⟩,⟨Z2801,Z6214,Z2801,Z2801⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4048,(R (R (R Z7333 u16 16) u88 88) u92 92),(R (R Z379 u16 16) u40 40)⟩,⟨Z1266,(R Z4947 u112 112),Z1266,Z1266⟩,⟨(R u43 Z2224 43),Z5507,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3042 107),(R Z6402 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z586 u16 16),Z4262,(R Z7531 u30 30),(R Z586 u16 16)⟩,⟨Z1414,(R Z5080 u78 78),Z1414,Z1414⟩,⟨(R u45 Z2334 45),(R (R Z5738 u93 93) u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3353,(R Z6572 u30 30),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3593,(R Z6891 u92 92),(R u65 Z65 65)⟩,⟨Z931,(R Z4602 u112 112),Z931,Z931⟩,⟨Z1754,(R Z5259 u93 93),Z1754,Z1754⟩,⟨(R Z2651 u56 56),Z6044,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z232 65),Z3811,(R (R Z7176 u16 16) u88 88),(R u65 Z232 65)⟩,⟨Z1102,(R Z4858 u93 93),Z1102,Z1102⟩,⟨Z2008,Z5396,Z2008,Z2008⟩,⟨(R u87 Z2831 87),(R (R Z6260 u16 16) u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4126 u78 78),(R (R Z7365 u16 16) u30 30),(R u65 Z437 65)⟩,⟨Z1310,Z4988,Z1310,Z1310⟩,⟨(R u107 Z2241 107),Z5629,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3101 u92 92) u128 128),Z6444,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z616 u92 92),Z4332,(R Z7600 u30 30),(R Z616 u92 92)⟩,⟨Z1431,(R (R Z5122 u78 78) u112 112),Z1431,Z1431⟩,⟨(R u49 Z2490 49),Z5773,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3415,Z6634,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3654,Z6933,(R u65 Z118 65)⟩,⟨(R u87 Z981 87),(R Z4697 u112 112),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u107 Z1818 107),Z5291,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2673 120),Z6110,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z285,Z3854,(R Z7238 u92 92),Z285⟩,⟨(R Z1142 u88 88),Z4902,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z2088 104),Z5444,(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨(R u62 Z2947 62),(R Z6316 u30 30),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨Z489,(R Z4168 u78 78),(R (R Z7425 u30 30) u88 88),Z489⟩,⟨Z1343,Z5023,Z1343,Z1343⟩,⟨(R u107 Z2277 107),Z5666,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u64 Z3216 64),(R Z6484 u88 88),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z696 u30 30),Z4446,(R (R Z7657 u30 30) u88 88),(R Z696 u30 30)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R Z5152 u78 78) u112 112),(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2512 113),(R Z5818 u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3462,Z6702,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3522,(R Z6775 u16 16),(R u65 Z20 65)⟩,⟨(R Z824 u78 78),(R Z4520 u93 93),(R Z7772 u30 30),(R Z824 u78 78)⟩,⟨(R u87 Z1607 87),Z5196,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2550 113),Z5956,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z173,Z3716,(R Z6998 u92 92),Z173⟩,⟨Z1007,(R Z4765 u78 78),Z1007,Z1007⟩,⟨Z1887,Z5346,Z1887,Z1887⟩,⟨(R u62 Z2743 62),Z6184,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u87 Z340 87),Z3982,(R (R Z7310 u16 16) u92 92),(R u87 Z340 87)⟩,⟨Z1212,Z4931,Z1212,Z1212⟩,⟨Z2202,Z5480,Z2202,Z2202⟩,⟨(R Z2998 u126 126),(R Z6367 u30 30),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u107 Z547 107),Z4220,Z7481,(R u107 Z547 107)⟩,⟨Z1382,(R (R Z5062 u78 78) u93 93),Z1382,Z1382⟩,⟨(R u109 Z2321 109),(R (R Z5712 u93 93) u112 112),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3317,(R Z6542 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3569,(R Z6830 u30 30),(R u1 Z37 1)⟩,⟨Z905,Z4566,Z905,Z905⟩,⟨(R (R Z1675 u88 88) u128 128),(R Z5236 u93 93),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2603 113),Z5998,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z194,Z3764,(R Z7098 u30 30),Z194⟩,⟨(R Z1064 u23 23),Z4810,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R Z1967 u40 40),Z5375,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R (R Z2811 u23 23) u56 56),Z6226,(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z384,Z4076,(R (R Z7339 u16 16) u88 88),Z384⟩,⟨Z1278,Z4954,Z1278,Z1278⟩,⟨(R u107 Z2228 107),(R Z5598 u93 93),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3052,(R Z6412 u92 92),Z3052,Z3052⟩⟩,⟨⟨(R Z590 u16 16),Z4268,(R Z7536 u30 30),(R Z590 u16 16)⟩,⟨Z1418,(R Z5087 u78 78),Z1418,Z1418⟩,⟨(R u45 Z2338 45),(R (R Z5746 u93 93) u112 112),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3375,(R Z6586 u30 30),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,Z6913,(R u65 Z69 65)⟩,⟨Z936,Z4628,Z936,Z936⟩,⟨Z1774,(R Z5265 u93 93),Z1774,Z1774⟩,⟨(R u120 Z2659 120),Z6060,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z247,Z3818,Z7191,Z247⟩,⟨Z1111,Z4865,Z1111,Z1111⟩,⟨(R Z2020 u40 40),(R Z5403 u112 112),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u120 (R u104 Z2872 104) 120),(R Z6280 u16 16),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z463,(R Z4138 u78 78),(R Z7390 u16 16),Z463⟩,⟨Z1317,(R Z4997 u112 112),Z1317,Z1317⟩,⟨(R u43 Z2245 43),Z5637,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3105,(R (R Z6454 u88 88) u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u45 Z627 45),(R Z4350 u112 112),Z7628,(R u45 Z627 45)⟩,⟨Z1435,(R Z5128 u78 78),Z1435,Z1435⟩,⟨(R u49 Z2495 49),(R Z5780 u112 112),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3433,Z6642,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3671,Z6942,(R u65 Z130 65)⟩,⟨Z991,(R Z4705 u112 112),Z991,Z991⟩,⟨Z1840,Z5300,Z1840,Z1840⟩,⟨(R u49 Z2682 49),(R Z6124 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3861,(R Z7252 u92 92),(R Z295 u78 78)⟩,⟨(R Z1147 u88 88),(R Z4909 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2102,Z5453,Z2102,Z2102⟩,⟨(R u62 Z2959 62),Z6330,(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨Z501,(R Z4178 u78 78),(R Z7432 u88 88),Z501⟩,⟨Z1353,Z5030,Z1353,Z1353⟩,⟨(R u45 Z2300 45),(R Z5675 u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3252,(R Z6498 u30 30),Z3252,Z3252⟩⟩,⟨⟨(R Z747 u16 16),Z4466,(R Z7683 u88 88),(R Z747 u16 16)⟩,⟨Z1572,(R Z5162 u78 78),Z1572,Z1572⟩,⟨(R u113 Z2518 113),(R Z5829 u112 112),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3467,(R Z6721 u92 92),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3546,(R Z6794 u88 88),(R u65 Z24 65)⟩,⟨(R Z828 u112 112),(R Z4532 u93 93),(R Z7778 u30 30),(R Z828 u112 112)⟩,⟨Z1617,(R Z5203 u112 112),Z1617,Z1617⟩,⟨(R u113 Z2554 113),(R Z5968 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z181,Z3724,(R Z7005 u30 30),Z181⟩,⟨Z1019,Z4781,Z1019,Z1019⟩,⟨(R u45 Z1905 45),(R Z5352 u93 93),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u120 Z2763 120),(R Z6194 u92 92),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z353,Z4004,(R (R Z7322 u16 16) u92 92),Z353⟩,⟨(R Z1222 u23 23),Z4937,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2206,Z5487,Z2206,Z2206⟩,⟨(R u43 Z3018 43),Z6374,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4234 u112 112),(R (R Z7503 u30 30) u88 88),(R u107 Z556 107)⟩,⟨Z1397,(R Z5070 u78 78),Z1397,Z1397⟩,⟨(R u109 Z2325 109),(R Z5722 u93 93),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3323,(R Z6554 u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R Z6844 u92 92),(R u1 Z41 1)⟩,⟨Z920,(R Z4571 u112 112),Z920,Z920⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5246,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2614 113),Z6014,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3773,(R Z7137 u30 30),(R u1 Z201 1)⟩,⟨(R u87 Z1072 87),Z4835,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u104 Z1982 104),Z5381,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R u120 (R u87 Z2817 87) 120),(R Z6242 u16 16),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R u104 Z392 104),Z4088,(R (R Z7344 u16 16) u30 30),(R u104 Z392 104)⟩,⟨Z1290,Z4960,Z1290,Z1290⟩,⟨(R u107 Z2233 107),Z5611,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3067,Z6420,Z3067,Z3067⟩⟩,⟨⟨Z596,(R Z4294 u112 112),(R Z7570 u88 88),Z596⟩,⟨Z1422,(R Z5092 u78 78),Z1422,Z1422⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5758,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3382,(R Z6594 u30 30),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3632,(R Z6921 u16 16),Z88⟩,⟨(R Z959 u23 23),(R Z4656 u112 112),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1780,Z5274,Z1780,Z1780⟩,⟨Z2663,Z6070,Z2663,Z2663⟩⟩,⟨⟨Z262,Z3825,Z7200,Z262⟩,⟨Z1128,(R Z4878 u112 112),Z1128,Z1128⟩,⟨Z2041,(R Z5411 u112 112),Z2041,Z2041⟩,⟨(R u49 Z2902 49),Z6298,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z472,(R Z4144 u78 78),Z7406,Z472⟩,⟨Z1327,(R Z5006 u93 93),Z1327,Z1327⟩,⟨(R u43 Z2249 43),(R Z5644 u112 112),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3143 109),(R Z6461 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u109 Z659 109),Z4359,(R (R Z7644 u88 88) u92 92),(R u109 Z659 109)⟩,⟨Z1477,(R Z5137 u78 78),Z1477,Z1477⟩,⟨(R u49 Z2502 49),Z5793,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3439,Z6674,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z149,Z3679,(R Z6962 u30 30),Z149⟩,⟨Z995,Z4728,Z995,Z995⟩,⟨(R Z1858 u40 40),Z5311,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u49 Z2699 49),(R Z6134 u30 30),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3874,(R Z7261 u30 30),(R Z299 u78 78)⟩,⟨(R u87 Z1188 87),(R Z4913 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5459 u93 93) u112 112),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2970,Z6338,Z2970,Z2970⟩⟩,⟨⟨(R Z508 u78 78),Z4190,(R (R Z7444 u30 30) u92 92),(R Z508 u78 78)⟩,⟨(R Z1357 u92 92),(R Z5037 u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2308 45),Z5684,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3261 u128 128),Z6504,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z752,Z4476,(R Z7695 u92 92),Z752⟩,⟨Z1578,(R Z5171 u78 78),Z1578,Z1578⟩,⟨Z2522,(R Z5844 u112 112),Z2522,Z2522⟩,⟨Z3493,Z6727,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3501,(R Z6754 u92 92),(R u1 Z5 1)⟩,⟨Z774,Z4502,(R (R Z7734 u30 30) u92 92),Z774⟩,⟨Z1588,(R Z5180 u78 78),Z1588,Z1588⟩,⟨(R u49 Z2527 49),Z5861,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z161,Z3688,(R Z6978 u88 88),Z161⟩,⟨Z1000,Z4748,Z1000,Z1000⟩,⟨(R u104 Z1870 104),Z5321,(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u113 Z2718 113),Z6158,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z318,Z3879,(R (R Z7295 u16 16) u88 88),Z318⟩,⟨(R u87 Z1193 87),(R Z4920 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2155,Z5466,Z2155,Z2155⟩,⟨Z2988,(R Z6354 u88 88),Z2988,Z2988⟩⟩,⟨⟨(R u43 Z519 43),Z4206,(R Z7453 u30 30),(R u43 Z519 43)⟩,⟨Z1363,Z5046,Z1363,Z1363⟩,⟨(R u109 Z2313 109),(R Z5693 u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6520,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3553,(R (R Z6819 u88 88) u92 92),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4552 u93 93),(R Z7791 u30 30),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u64 Z1632 64),(R Z5211 u93 93),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2574,(R Z5982 u88 88),Z2574,Z2574⟩⟩,⟨⟨Z187,Z3741,(R (R Z7056 u16 16) u88 88),Z187⟩,⟨(R Z1038 u88 88),Z4793,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1943,Z5360,Z1943,Z1943⟩,⟨(R u120 Z2776 120),Z6204,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4032 u112 112),(R Z7329 u16 16),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1227 u56 56),Z4943,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u43 Z2216 43),Z5498,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3035 107),Z6390,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z568,Z4252,(R (R Z7522 u30 30) u92 92),Z568⟩,⟨(R Z1409 u92 92),(R (R Z5077 u78 78) u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2331 45),(R (R Z5733 u93 93) u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3339,(R Z6564 u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3587,(R Z6852 u30 30),(R u65 Z62 65)⟩,⟨Z926,Z4586,Z926,Z926⟩,⟨Z1731,Z5255,Z1731,Z1731⟩,⟨Z2648,Z6036,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z226 65),Z3799,(R Z7143 u30 30),(R u65 Z226 65)⟩,⟨Z1098,Z4848,Z1098,Z1098⟩,⟨Z1988,Z5391,Z1988,Z1988⟩,⟨(R u120 (R u87 Z2822 87) 120),(R (R Z6253 u16 16) u92 92),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4120,(R (R Z7360 u16 16) u92 92),(R u1 Z414 1)⟩,⟨(R Z1306 u93 93),Z4982,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2238 107),Z5624,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3092,Z6436,Z3092,Z3092⟩⟩,⟨⟨Z613,(R Z4326 u93 93),(R Z7592 u92 92),Z613⟩,⟨Z1428,(R Z5101 u78 78),Z1428,Z1428⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5767,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3399,Z6616,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R Z6928 u16 16),(R u65 Z115 65)⟩,⟨Z971,Z4682,Z971,Z971⟩,⟨(R u43 Z1792 43),Z5284,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2669,Z6096,Z2669,Z2669⟩⟩,⟨⟨Z273,Z3847,(R Z7227 u88 88),Z273⟩,⟨Z1139,Z4893,Z1139,Z1139⟩,⟨(R u120 (R u104 Z2081 104) 120),(R Z5438 u112 112),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,⟨(R u113 Z2937 113),(R Z6310 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z483,(R Z4158 u78 78),Z7419,Z483⟩,⟨Z1340,(R Z5016 u112 112),Z1340,Z1340⟩,⟨(R u107 Z2271 107),(R Z5660 u93 93),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u62 (R Z3183 u30 30) 62),(R Z6476 u88 88),(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4428 u93 93),(R (R Z7653 u30 30) u88 88),(R Z693 u16 16)⟩,⟨(R Z1491 u30 30),(R (R Z5147 u78 78) u93 93),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u113 Z2509 113),(R Z5808 u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3456,Z6692,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3517,(R (R Z6767 u16 16) u88 88),(R u1 Z16 1)⟩,⟨Z809,Z4512,(R (R Z7739 u30 30) u92 92),Z809⟩,⟨Z1604,(R Z5191 u78 78),Z1604,Z1604⟩,⟨(R u49 Z2531 49),Z5903,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z166,Z3712,(R Z6993 u92 92),Z166⟩,⟨Z1004,(R Z4758 u78 78),Z1004,Z1004⟩,⟨Z1879,Z5340,Z1879,Z1879⟩,⟨(R u113 Z2726 113),Z6178,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3883,(R Z7303 u16 16),(R u87 Z332 87)⟩,⟨(R (R u87 Z1197 87) u88 88),Z4925,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2177,Z5472,Z2177,Z2177⟩,⟨(R Z2995 u126 126),(R Z6364 u92 92),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R u43 Z531 43),Z4214,(R Z7458 u30 30),(R u43 Z531 43)⟩,⟨Z1371,(R Z5057 u78 78),Z1371,Z1371⟩,⟨(R u109 Z2317 109),(R Z5701 u112 112),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R (R Z6536 u30 30) u92 92),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,(R Z6825 u88 88),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4560,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1654,Z5219,Z1654,Z1654⟩,⟨(R u49 Z2587 49),(R Z5992 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z191,Z3760,(R Z7073 u30 30),Z191⟩,⟨Z1050,Z4801,Z1050,Z1050⟩,⟨Z1962,(R Z5370 u93 93),Z1962,Z1962⟩,⟨Z2804,Z6218,Z2804,Z2804⟩⟩,⟨⟨Z380,Z4062,(R (R (R Z7334 u16 16) u30 30) u88 88),Z380⟩,⟨Z1267,Z4949,Z1267,Z1267⟩,⟨(R u43 Z2225 43),(R Z5593 u112 112),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3044 107),(R Z6404 u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z587 u16 16),Z4263,(R Z7532 u30 30),(R Z587 u16 16)⟩,⟨Z1415,(R Z5082 u78 78),Z1415,Z1415⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z5740 u93 93),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3357,(R Z6574 u30 30),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3594,(R Z6892 u30 30),(R u65 Z66 65)⟩,⟨Z932,(R Z4604 u112 112),Z932,Z932⟩,⟨Z1755,(R Z5260 u93 93),Z1755,Z1755⟩,⟨Z2652,Z6050,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z237 65),Z3813,(R (R Z7179 u16 16) u30 30),(R u65 Z237 65)⟩,⟨Z1105,Z4860,Z1105,Z1105⟩,⟨Z2012,(R Z5398 u112 112),Z2012,Z2012⟩,⟨(R u87 Z2833 87),(R Z6264 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4128 u78 78),(R (R Z7366 u16 16) u30 30),(R u65 Z440 65)⟩,⟨Z1311,Z4990,Z1311,Z1311⟩,⟨Z2242,Z5631,Z2242,Z2242⟩,⟨(R Z3102 u92 92),(R Z6449 u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z617 u92 92),Z4346,(R Z7601 u30 30),(R Z617 u92 92)⟩,⟨Z1432,(R Z5124 u78 78),Z1432,Z1432⟩,⟨(R u49 Z2491 49),(R Z5774 u112 112),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3417,Z6636,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R Z6934 u88 88),(R u65 Z126 65)⟩,⟨Z986,(R Z4698 u112 112),Z986,Z986⟩,⟨(R u107 Z1827 107),(R Z5293 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2674,Z6112,Z2674,Z2674⟩⟩,⟨⟨Z289,Z3858,(R Z7239 u30 30),Z289⟩,⟨(R Z1143 u88 88),(R Z4904 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u120 (R u104 Z2091 104) 120),Z5448,(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,⟨(R u62 Z2952 62),Z6318,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z495,(R (R Z4169 u78 78) u112 112),(R Z7426 u88 88),Z495⟩,⟨Z1350,(R Z5024 u112 112),Z1350,Z1350⟩,⟨(R u107 Z2278 107),(R Z5667 u112 112),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u64 Z3220 64),(R Z6488 u88 88),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4450 u112 112),(R (R Z7658 u30 30) u88 88),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),(R Z5154 u78 78),(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2513 113),(R Z5823 u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3463,Z6714,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R Z6777 u16 16),(R u65 Z21 65)⟩,⟨(R (R Z825 u78 78) u112 112),(R Z4524 u93 93),(R Z7773 u30 30),(R (R Z825 u78 78) u112 112)⟩,⟨Z1608,(R Z5197 u93 93),Z1608,Z1608⟩,⟨(R u113 Z2551 113),Z5960,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z175,Z3718,(R Z6999 u92 92),Z175⟩,⟨Z1008,(R Z4767 u78 78),Z1008,Z1008⟩,⟨Z1890,(R Z5347 u112 112),Z1890,Z1890⟩,⟨(R u62 Z2752 62),(R Z6186 u88 88),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u87 Z343 87),Z3984,(R (R Z7311 u16 16) u30 30),(R u87 Z343 87)⟩,⟨Z1213,(R Z4932 u112 112),Z1213,Z1213⟩,⟨Z2203,Z5482,Z2203,Z2203⟩,⟨Z2999,(R Z6368 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z548 107),Z4224,Z7484,(R u107 Z548 107)⟩,⟨Z1383,(R Z5063 u78 78),Z1383,Z1383⟩,⟨(R u109 Z2322 109),(R Z5714 u93 93),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3318,(R Z6544 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3570,(R (R Z6839 u30 30) u92 92),(R u1 Z38 1)⟩,⟨Z906,Z4568,Z906,Z906⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z5241,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2604 113),Z6000,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3765,(R (R Z7109 u30 30) u88 88),(R u1 Z195 1)⟩,⟨(R Z1065 u23 23),Z4812,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z1969 u40 40),Z5376,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R (R Z2812 u23 23) u56 56),(R Z6234 u16 16),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4080 u93 93),(R (R Z7340 u16 16) u88 88),(R u104 Z386 104)⟩,⟨Z1279,(R Z4955 u93 93),Z1279,Z1279⟩,⟨(R u107 Z2229 107),(R (R Z5603 u93 93) u112 112),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3056,(R Z6414 u30 30),Z3056,Z3056⟩⟩,⟨⟨(R Z591 u16 16),(R Z4272 u93 93),(R Z7537 u30 30),(R Z591 u16 16)⟩,⟨Z1419,(R Z5089 u78 78),Z1419,Z1419⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z5751 u93 93),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3376,(R Z6588 u30 30),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R Z6917 u16 16),(R u65 Z70 65)⟩,⟨Z944,(R Z4630 u112 112),Z944,Z944⟩,⟨Z1775,(R Z5267 u93 93),Z1775,Z1775⟩,⟨(R u120 Z2660 120),(R Z6064 u92 92),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z249,Z3820,(R Z7192 u92 92),Z249⟩,⟨Z1114,Z4867,Z1114,Z1114⟩,⟨(R Z2021 u40 40),Z5405,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u120 (R u104 Z2878 104) 120),(R Z6284 u16 16),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z466,(R Z4139 u78 78),(R Z7399 u88 88),Z466⟩,⟨Z1321,Z4999,Z1321,Z1321⟩,⟨(R u43 Z2246 43),(R Z5638 u112 112),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R Z6456 u88 88) u92 92),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4351 u112 112),(R (R Z7633 u88 88) u92 92),(R u45 Z628 45)⟩,⟨Z1436,(R Z5132 u78 78),Z1436,Z1436⟩,⟨(R u49 Z2496 49),(R Z5782 u112 112),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3434,Z6644,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z139,Z3672,(R Z6950 u30 30),Z139⟩,⟨Z992,(R Z4706 u112 112),Z992,Z992⟩,⟨Z1841,Z5302,Z1841,Z1841⟩,⟨(R u49 Z2687 49),Z6126,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z296,Z3866,(R Z7255 u92 92),Z296⟩,⟨(R u87 Z1185 87),(R (R Z4910 u78 78) u93 93),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5454 u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2962,Z6332,Z2962,Z2962⟩⟩,⟨⟨Z505,(R Z4180 u78 78),(R Z7434 u92 92),Z505⟩,⟨(R Z1354 u92 92),(R Z5031 u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2301 45),Z5677,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3255,(R Z6500 u30 30),Z3255,Z3255⟩⟩,⟨⟨(R Z748 u16 16),Z4468,(R (R Z7688 u30 30) u92 92),(R Z748 u16 16)⟩,⟨Z1573,(R Z5164 u78 78),Z1573,Z1573⟩,⟨(R u113 Z2519 113),(R Z5831 u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3488,(R Z6722 u30 30),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3547,(R Z6796 u92 92),(R u65 Z25 65)⟩,⟨(R (R Z829 u78 78) u112 112),(R (R Z4534 u93 93) u112 112),(R Z7779 u30 30),(R (R Z829 u78 78) u112 112)⟩,⟨(R u87 Z1618 87),Z5205,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2555 113),Z5970,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z182,Z3733,(R Z7006 u30 30),Z182⟩,⟨Z1025,Z4783,Z1025,Z1025⟩,⟨Z1913,Z5353,Z1913,Z1913⟩,⟨(R u120 Z2764 120),(R Z6196 u92 92),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z354,(R Z4006 u93 93),(R (R Z7323 u16 16) u30 30),Z354⟩,⟨(R (R Z1223 u23 23) u56 56),Z4939,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u43 Z2210 43),(R Z5489 u112 112),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u43 Z3019 43),Z6376,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4236 u112 112),(R Z7504 u88 88),(R u107 Z557 107)⟩,⟨Z1403,(R Z5072 u78 78),Z1403,Z1403⟩,⟨(R u109 Z2326 109),(R Z5724 u93 93),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3324,(R Z6556 u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,(R Z6846 u92 92),(R u1 Z42 1)⟩,⟨Z921,(R Z4572 u112 112),Z921,Z921⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5247 u93 93),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2616 113),Z6016,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3774,(R Z7138 u30 30),(R u1 Z206 1)⟩,⟨(R u87 Z1084 87),Z4837,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u104 Z1983 104),Z5384,(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨(R u120 Z2818 120),(R Z6244 u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4102 u112 112),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u104 Z394 104)⟩,⟨Z1296,(R Z4961 u112 112),Z1296,Z1296⟩,⟨(R u107 Z2234 107),(R Z5612 u112 112),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3068,Z6422,Z3068,Z3068⟩⟩,⟨⟨Z602,(R Z4296 u112 112),(R Z7574 u88 88),Z602⟩,⟨Z1423,(R Z5094 u78 78),Z1423,Z1423⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5760,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3388,(R Z6596 u30 30),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R (R Z6922 u16 16) u92 92),(R u1 Z89 1)⟩,⟨Z960,Z4664,Z960,Z960⟩,⟨Z1781,Z5276,Z1781,Z1781⟩,⟨(R u120 Z2665 120),Z6072,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z263,Z3830,(R Z7206 u30 30),Z263⟩,⟨Z1129,Z4880,Z1129,Z1129⟩,⟨Z2048,Z5416,Z2048,Z2048⟩,⟨(R u113 Z2924 113),Z6300,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z474,(R (R Z4146 u78 78) u93 93),(R Z7411 u88 88),Z474⟩,⟨(R Z1330 u30 30),(R (R Z5007 u93 93) u112 112),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2250 43),(R Z5646 u112 112),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3145 109),(R Z6462 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4360,(R (R Z7647 u88 88) u92 92),(R (R Z665 u78 78) u93 93)⟩,⟨Z1483,(R (R Z5138 u78 78) u93 93),Z1483,Z1483⟩,⟨(R u49 Z2505 49),Z5795,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3451,Z6676,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z151,Z3680,Z6963,Z151⟩,⟨Z996,Z4736,Z996,Z996⟩,⟨(R Z1859 u40 40),Z5314,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u49 Z2700 49),(R Z6136 u30 30),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z300,Z3875,(R Z7263 u30 30),Z300⟩,⟨(R u87 Z1189 87),(R Z4914 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5461 u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2975,Z6340,Z2975,Z2975⟩⟩,⟨⟨Z509,Z4192,(R Z7445 u92 92),Z509⟩,⟨(R Z1359 u92 92),Z5039,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2309 45),Z5686,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3262 u128 128),Z6506,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z756,Z4480,(R Z7697 u30 30),Z756⟩,⟨Z1579,(R (R Z5173 u78 78) u112 112),Z1579,Z1579⟩,⟨(R u49 Z2523 49),(R Z5846 u112 112),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3495,Z6728,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3503,(R Z6755 u30 30),(R u1 Z8 1)⟩,⟨Z775,Z4503,(R (R Z7736 u30 30) u92 92),Z775⟩,⟨Z1591,(R Z5182 u78 78),Z1591,Z1591⟩,⟨(R u49 Z2528 49),(R Z5867 u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z162,Z3707,(R Z6983 u30 30),Z162⟩,⟨Z1001,Z4750,Z1001,Z1001⟩,⟨Z1873,(R Z5322 u112 112),Z1873,Z1873⟩,⟨(R u113 Z2719 113),(R Z6172 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3880,(R (R Z7297 u16 16) u92 92),(R Z321 u23 23)⟩,⟨(R u87 Z1194 87),Z4921,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2172,Z5467,Z2172,Z2172⟩,⟨Z2992,(R Z6356 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u43 Z522 43),Z4208,(R Z7454 u30 30),(R u43 Z522 43)⟩,⟨Z1364,(R Z5048 u112 112),Z1364,Z1364⟩,⟨(R u109 Z2314 109),Z5695,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3270 64),Z6522,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3555,(R (R Z6820 u30 30) u88 88),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4554,(R Z7792 u30 30),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u64 Z1634 64),Z5214,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2575,(R Z5984 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z188,Z3756,(R (R Z7059 u16 16) u30 30),Z188⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4794 u112 112),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1950,Z5362,Z1950,Z1950⟩,⟨(R Z2785 u126 126),Z6206,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4038,(R Z7330 u16 16),(R (R Z377 u16 16) u40 40)⟩,⟨Z1254,Z4944,Z1254,Z1254⟩,⟨(R u43 Z2218 43),(R Z5500 u112 112),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3037 107),Z6394,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z573,Z4254,(R Z7523 u92 92),Z573⟩,⟨(R Z1410 u92 92),(R Z5078 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z5735 u93 93),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3351,(R Z6569 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,(R Z6853 u30 30),(R u65 Z63 65)⟩,⟨Z927,Z4587,Z927,Z927⟩,⟨Z1742,Z5257,Z1742,Z1742⟩,⟨(R Z2649 u56 56),(R Z6037 u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u65 Z227 65),Z3800,Z7150,(R u65 Z227 65)⟩,⟨Z1099,(R (R Z4854 u93 93) u112 112),Z1099,Z1099⟩,⟨Z1994,(R Z5392 u112 112),Z1994,Z1994⟩,⟨(R u120 (R u87 Z2823 87) 120),(R (R Z6254 u16 16) u92 92),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z429,(R Z4122 u78 78),(R (R Z7362 u16 16) u30 30),Z429⟩,⟨Z1307,Z4985,Z1307,Z1307⟩,⟨(R u107 Z2239 107),Z5626,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3099 u128 128),Z6438,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4328 u93 93),(R Z7593 u92 92),(R Z614 u92 92)⟩,⟨Z1429,(R Z5117 u78 78),Z1429,Z1429⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5769 u112 112),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3405,Z6618,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3652,(R Z6929 u16 16),(R u65 Z116 65)⟩,⟨(R u87 Z979 87),Z4684,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u43 Z1793 43),(R Z5287 u112 112),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u120 Z2671 120),Z6102,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z276,Z3848,(R (R Z7229 u30 30) u88 88),Z276⟩,⟨Z1140,(R Z4895 u112 112),Z1140,Z1140⟩,⟨(R u120 (R u104 Z2085 104) 120),Z5442,(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,⟨Z2942,(R Z6312 u92 92),Z2942,Z2942⟩⟩,⟨⟨Z484,(R Z4160 u78 78),Z7421,Z484⟩,⟨Z1341,Z5018,Z1341,Z1341⟩,⟨(R u107 Z2272 107),(R Z5662 u93 93),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3211,(R Z6478 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4430,(R (R Z7655 u30 30) u88 88),(R (R Z694 u16 16) u30 30)⟩,⟨Z1492,(R Z5148 u78 78),Z1492,Z1492⟩,⟨(R u113 Z2510 113),(R Z5810 u112 112),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3458,Z6694,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,(R (R Z6769 u16 16) u92 92),(R u1 Z18 1)⟩,⟨Z811,(R Z4514 u93 93),(R Z7759 u92 92),Z811⟩,⟨Z1605,Z5193,Z1605,Z1605⟩,⟨(R u49 Z2532 49),(R Z5918 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z167,Z3713,(R Z6996 u92 92),Z167⟩,⟨Z1005,(R Z4760 u78 78),Z1005,Z1005⟩,⟨(R u104 Z1880 104),Z5342,(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨Z2731,Z6180,Z2731,Z2731⟩⟩,⟨⟨(R u87 Z334 87),Z3885,(R Z7307 u16 16),(R u87 Z334 87)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z4926 u93 93),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2178,(R Z5476 u112 112),Z2178,Z2178⟩,⟨Z2996,(R Z6365 u30 30),Z2996,Z2996⟩⟩,⟨⟨(R u107 Z542 107),Z4216,(R Z7459 u30 30),(R u107 Z542 107)⟩,⟨Z1375,(R Z5058 u78 78),Z1375,Z1375⟩,⟨(R u109 Z2319 109),Z5706,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6538 u92 92),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3564,(R Z6826 u88 88),Z35⟩,⟨Z883,Z4562,Z883,Z883⟩,⟨(R (R Z1672 u88 88) u92 92),Z5221,(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u49 Z2588 49),(R Z5994 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z192,Z3762,(R Z7086 u30 30),Z192⟩,⟨Z1051,Z4803,Z1051,Z1051⟩,⟨(R Z1964 u40 40),(R Z5372 u93 93),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R (R Z2809 u23 23) u56 56),Z6220,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z381,Z4064,(R (R Z7336 u16 16) u88 88),Z381⟩,⟨Z1275,Z4951,Z1275,Z1275⟩,⟨(R u107 Z2226 107),Z5595,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3045 107),Z6406,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z588 u16 16),Z4264,(R Z7534 u30 30),(R Z588 u16 16)⟩,⟨Z1416,(R (R Z5083 u78 78) u112 112),Z1416,Z1416⟩,⟨(R u45 Z2336 45),(R Z5742 u93 93),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3359,(R Z6582 u30 30),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3595,(R Z6901 u16 16),(R u65 Z67 65)⟩,⟨Z933,Z4620,Z933,Z933⟩,⟨Z1756,(R Z5262 u93 93),Z1756,Z1756⟩,⟨(R Z2653 u56 56),Z6052,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u65 Z239 65),Z3816,Z7189,(R u65 Z239 65)⟩,⟨Z1107,Z4862,Z1107,Z1107⟩,⟨(R Z2017 u40 40),Z5400,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u120 Z2867 120),(R Z6268 u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z455,(R Z4130 u78 78),(R (R Z7367 u16 16) u30 30),Z455⟩,⟨Z1315,Z4992,Z1315,Z1315⟩,⟨(R u43 Z2243 43),(R Z5633 u112 112),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z6450 u88 88),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z618,Z4348,(R Z7602 u30 30),Z618⟩,⟨Z1433,(R Z5126 u78 78),Z1433,Z1433⟩,⟨(R u49 Z2492 49),Z5776,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3420,Z6638,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3665,(R Z6937 u30 30),(R u65 Z127 65)⟩,⟨Z989,(R Z4699 u112 112),Z989,Z989⟩,⟨Z1833,Z5297,Z1833,Z1833⟩,⟨Z2678,Z6114,Z2678,Z2678⟩⟩,⟨⟨Z292,Z3859,Z7246,Z292⟩,⟨(R Z1144 u88 88),(R Z4905 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 (R u104 Z2094 104) 120),(R Z5449 u112 112),(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,⟨Z2956,Z6320,Z2956,Z2956⟩⟩,⟨⟨Z499,(R (R Z4170 u78 78) u112 112),(R Z7429 u88 88),Z499⟩,⟨Z1351,Z5026,Z1351,Z1351⟩,⟨(R Z2294 u112 112),Z5669,(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3237,(R Z6494 u92 92),Z3237,Z3237⟩⟩,⟨⟨Z724,(R Z4452 u112 112),(R Z7663 u88 88),Z724⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),(R Z5156 u78 78),(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2515 113),Z5825,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3464,(R Z6715 u16 16),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,(R Z6783 u92 92),(R u65 Z22 65)⟩,⟨(R (R Z826 u78 78) u112 112),(R Z4526 u93 93),(R Z7774 u30 30),(R (R Z826 u78 78) u112 112)⟩,⟨(R u87 Z1615 87),Z5198,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2552 113),Z5962,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z178,Z3719,(R Z7002 u30 30),Z178⟩,⟨Z1009,(R Z4773 u93 93),Z1009,Z1009⟩,⟨(R u45 Z1892 45),Z5349,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u62 Z2754 62),(R Z6188 u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u87 Z346 87),Z3998,(R (R Z7320 u16 16) u88 88),(R u87 Z346 87)⟩,⟨Z1215,Z4934,Z1215,Z1215⟩,⟨Z2204,(R Z5483 u112 112),Z2204,Z2204⟩,⟨(R u43 Z3009 43),Z6370,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z551 107),Z4226,(R Z7492 u30 30),(R u107 Z551 107)⟩,⟨Z1385,(R Z5067 u78 78),Z1385,Z1385⟩,⟨(R u109 Z2323 109),(R Z5716 u93 93),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3321,(R Z6550 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R Z6840 u92 92),(R u1 Z39 1)⟩,⟨Z907,(R Z4569 u112 112),Z907,Z907⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R Z5242 u112 112),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2605 113),Z6002,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3767,(R (R Z7128 u30 30) u92 92),(R u1 Z199 1)⟩,⟨Z1067,Z4830,Z1067,Z1067⟩,⟨(R u104 Z1973 104),(R Z5377 u112 112),(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨(R u120 Z2815 120),(R Z6236 u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u104 Z388 104),Z4082,(R (R Z7341 u16 16) u88 88),(R u104 Z388 104)⟩,⟨Z1283,Z4956,Z1283,Z1283⟩,⟨(R u107 Z2230 107),(R Z5605 u93 93),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 Z3063 64),(R Z6416 u30 30),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z592,Z4274,(R (R Z7568 u88 88) u92 92),Z592⟩,⟨Z1420,(R Z5090 u78 78),Z1420,Z1420⟩,⟨(R u109 Z2360 109),Z5755,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3378,(R Z6590 u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,(R Z6919 u16 16),(R u65 Z71 65)⟩,⟨(R Z957 u23 23),(R Z4632 u112 112),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1778,Z5271,Z1778,Z1778⟩,⟨(R u120 Z2661 120),(R Z6066 u30 30),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z258,Z3821,(R Z7193 u30 30),Z258⟩,⟨Z1126,Z4870,Z1126,Z1126⟩,⟨(R u104 Z2029 104),Z5407,(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z6294,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z470,(R Z4140 u78 78),(R Z7401 u92 92),Z470⟩,⟨Z1322,Z5001,Z1322,Z1322⟩,⟨(R u43 Z2247 43),Z5640,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z6458 u30 30) u88 88),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4352 u112 112),(R (R Z7634 u30 30) u88 88),(R u45 Z634 45)⟩,⟨Z1437,(R (R Z5133 u78 78) u112 112),Z1437,Z1437⟩,⟨(R u49 Z2499 49),Z5787,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3436,Z6646,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z141,Z3674,Z6951,Z141⟩,⟨Z993,(R Z4707 u112 112),Z993,Z993⟩,⟨Z1852,(R Z5304 u112 112),Z1852,Z1852⟩,⟨(R u49 Z2688 49),(R Z6130 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3868,(R Z7257 u30 30),(R Z297 u78 78)⟩,⟨(R u87 Z1186 87),(R Z4911 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5456 u93 93),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u62 Z2963 62),Z6334,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4186 u78 78),(R Z7435 u30 30),(R Z506 u78 78)⟩,⟨(R Z1355 u92 92),Z5033,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2305 45),Z5679,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3258 u128 128),Z6501,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4472 u93 93),(R Z7689 u92 92),(R Z749 u16 16)⟩,⟨Z1575,(R (R Z5167 u78 78) u112 112),Z1575,Z1575⟩,⟨(R u113 Z2520 113),Z5836,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3489,Z6723,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3548,(R Z6797 u30 30),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4536 u93 93) u112 112),(R Z7787 u30 30),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1621 u93 93),Z5207,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2556 113),Z5972,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z184,Z3735,(R Z7007 u30 30),Z184⟩,⟨Z1031,Z4786,Z1031,Z1031⟩,⟨(R u109 Z1924 109),Z5355,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2770,(R Z6198 u30 30),Z2770,Z2770⟩⟩,⟨⟨Z356,(R Z4008 u93 93),(R Z7325 u16 16),Z356⟩,⟨(R (R Z1224 u23 23) u56 56),Z4940,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u43 Z2212 43),Z5493,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3028 107),Z6382,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z558 107),Z4242,(R Z7507 u88 88),(R u107 Z558 107)⟩,⟨Z1404,(R Z5073 u78 78),Z1404,Z1404⟩,⟨(R u109 Z2327 109),(R (R Z5727 u93 93) u112 112),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3325,(R Z6558 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3581,(R Z6848 u30 30),(R u1 Z43 1)⟩,⟨Z922,Z4578,Z922,Z922⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5248,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2617 113),Z6018,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3793,(R Z7140 u30 30),(R u1 Z213 1)⟩,⟨(R Z1093 u93 93),(R Z4838 u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u104 Z1984 104),(R Z5385 u112 112),(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨(R u120 Z2819 120),(R (R Z6245 u16 16) u88 88),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4104 u112 112),(R (R Z7354 u16 16) u92 92),(R u104 Z397 104)⟩,⟨(R Z1302 u93 93),Z4963,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z2235 107),Z5614,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u64 Z3070 64),Z6424,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z606,Z4312,(R Z7576 u88 88),Z606⟩,⟨Z1424,(R Z5096 u78 78),Z1424,Z1424⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5762,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3392,Z6604,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R (R Z6923 u16 16) u30 30),(R u1 Z91 1)⟩,⟨(R u87 Z967 87),Z4672,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1782,Z5279,Z1782,Z1782⟩,⟨(R u120 Z2666 120),Z6076,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z267,Z3842,(R Z7215 u88 88),Z267⟩,⟨Z1130,Z4882,Z1130,Z1130⟩,⟨(R u104 Z2076 104),Z5433,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2928 113),(R Z6304 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z475,(R (R Z4148 u78 78) u93 93),(R Z7413 u92 92),Z475⟩,⟨(R Z1333 u30 30),(R Z5009 u93 93),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2251 43),Z5651,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z6464 u88 88),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z676,Z4366,(R (R Z7648 u88 88) u92 92),Z676⟩,⟨Z1484,(R (R Z5142 u78 78) u93 93),Z1484,Z1484⟩,⟨(R u113 Z2506 113),(R Z5797 u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3452,Z6678,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z158,Z3682,Z6967,Z158⟩,⟨Z997,Z4741,Z997,Z997⟩,⟨(R Z1862 u40 40),Z5315,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2708 113),Z6138,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z307,Z3876,Z7285,Z307⟩,⟨(R u87 Z1190 87),(R Z4915 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5463 u93 93),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2976,Z6342,Z2976,Z2976⟩⟩,⟨⟨(R Z510 u78 78),Z4194,(R Z7448 u92 92),(R Z510 u78 78)⟩,⟨Z1360,Z5041,Z1360,Z1360⟩,⟨(R u45 Z2310 45),(R Z5688 u112 112),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3263,Z6508,Z3263,Z3263⟩⟩,⟨⟨Z758,Z4484,(R Z7703 u30 30),Z758⟩,⟨Z1582,(R Z5175 u78 78),Z1582,Z1582⟩,⟨(R u49 Z2524 49),Z5851,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3496,(R Z6739 u30 30),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39166 ok39166)
