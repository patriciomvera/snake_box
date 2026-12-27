import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s41549 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 57349) (lf 57349)) (node (lf 128104984289417) (lf 8855301933377975222302) (lf 128104984289417) (lf 128104984289417)) (node (lf 1646665) (lf 1826976) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 1071986464424575084) (lf 15638257831) (lf 15638257831))) (node (node (lf 1138699) (lf 3244397) (lf 1138699) (lf 1138699)) (node (lf 3288703017) (lf 8855364989270316662824) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300615) (lf 2097375) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826572574827) (lf 96768432144426) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10671546503) (lf 1008898686447255592) (lf 10671546503) (lf 10671546503)) (node (lf 135802102669479) (lf 7822284278442500816950) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098995421161226388) (lf 17180983304) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 111830139851395719213236274) (lf 129754720993336) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1351717) (lf 1008916280780783688) (lf 1351717) (lf 1351717)) (node (lf 140200551866551) (lf 8265096213702441074752) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843423) (lf 1153025968144105492) (lf 1843423) (lf 1843423)) (lf 14093884494345342271550))) (node (node (node (lf 1597579) (lf 3178821) (lf 1597579) (lf 1597579)) (node (lf 129205167038635) (lf 8855392005370522796062) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595147913) (lf 1004417077119418404) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257865) (lf 8707655926492527198244) (lf 15638257865) (lf 15638257865))) (node (node (lf 1679493) (lf 3449251) (lf 1679493) (lf 1679493)) (node (lf 132503030833321) (lf 9371765739143089799212) (lf 132503030833321) (lf 132503030833321)) (node (lf 62127843434573) (lf 81372987424776) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114734831) (lf 7674674293757002055728) (lf 17114734831) (lf 17114734831))) (node (node (lf 101165808386184) (lf 1080971124496269356) (lf 101165808386184) (lf 101165808386184)) (node (lf 12953526455) (lf 9371873831031705026614) (lf 12953526455) (lf 12953526455)) (node (lf 1827015) (lf 1071944681774759950) (lf 1827015) (lf 1827015)) (node (lf 8523800691) (lf 127556100358206) (lf 8523800691) (lf 8523800691))) (node (node (lf 10847144912192639614982) (lf 1144030866671910996) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 175926222979120) (lf 9371900862525073948744) (lf 175926222979120) (lf 175926222979120)) (node (lf 876647) (lf 828753601639153702) (lf 876647) (lf 876647)) (lf 17248952513))) (node (node (node (lf 1613957) (lf 3539279) (lf 1613957) (lf 1613957)) (node (lf 130304007577765) (lf 7084369471799921393704) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980235) (lf 1004403883784994864) (lf 13758980235) (lf 13758980235)) (node (lf 7181262891) (lf 134151425392676) (lf 7181262891) (lf 7181262891))) (node (node (lf 3288457225) (lf 3539327) (lf 3288457225) (lf 3288457225)) (node (lf 7852204083) (lf 7527172396562072010796) (lf 7852204083) (lf 7852204083)) (node (lf 7583965257) (lf 8781388844198808289288) (lf 7583965257) (lf 7583965257)) (node (lf 62129454063665) (lf 7674728336952530599984) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14832378005) (lf 1080971125167358006) (lf 14832378005) (lf 14832378005)) (node (lf 138001528610987) (lf 8265042167208377647162) (lf 138001528610987) (lf 138001528610987)) (node (lf 104576584825608356753915930) (lf 130851414065166) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249001657) (lf 130857453863016) (lf 17249001657) (lf 17249001657))) (node (node (lf 57727649128487) (lf 8855193846986918133790) (lf 57727649128487) (lf 57727649128487)) (node (lf 1597507) (lf 8855446074954330406990) (lf 1597507) (lf 1597507)) (node (lf 1597603) (lf 1062946279820984368) (lf 1597603) (lf 1597603)) (lf 3375377))) (node (node (node (lf 13355835527) (lf 3375457) (lf 13355835527) (lf 13355835527)) (node (lf 16040419495) (lf 7600923341861002149928) (lf 16040419495) (lf 16040419495)) (node (lf 15906480331) (lf 950373882933149752) (lf 15906480331) (lf 15906480331)) (node (lf 7315497005) (lf 97867675353126) (lf 7315497005) (lf 7315497005))) (node (node (lf 5704425491) (lf 954870333990141982) (lf 5704425491) (lf 5704425491)) (node (lf 34638441930775) (lf 8855392013067104190508) (lf 34638441930775) (lf 34638441930775)) (node (lf 1080987069898653896) (lf 9002803816279254106120) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057856689) (lf 101167015591986) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8191210140077751713934) (lf 900825489529700416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638576148511) (lf 9372026955618059157562) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321749) (lf 93468420816916) (lf 6510321749) (lf 6510321749)) (node (lf 8523833403) (lf 1153055657777070142) (lf 8523833403) (lf 8523833403))) (node (node (lf 92919941079177) (lf 7822239229252087496734) (lf 92919941079177) (lf 92919941079177)) (node (lf 125908377247941) (lf 140752454746120) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 15570567272) (lf 16443613413) (lf 16443613413)) (lf 3326245)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8560081976655523119240) (lf 7822320294045380313118) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120437257) (lf 122609506451536) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 6789149506826970382372) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1171595) (lf 3211631) (lf 1171595) (lf 1171595)) (node (lf 4362477609) (lf 9371900844932887904296) (lf 4362477609) (lf 4362477609)) (node (lf 114912858267791) (lf 1062965524495695952) (lf 114912858267791) (lf 114912858267791)) (node (lf 13503584177088541573222) (lf 107763548586026) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12416376981) (lf 878301994438541356) (lf 12416376981) (lf 12416376981)) (node (lf 7010591510958326464662) (lf 7600959378354602573878) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729111) (lf 8781695088973470040072) (lf 729111) (lf 729111)) (node (lf 16846348531) (lf 7674701319752812838968) (lf 16846348531) (lf 16846348531))) (node (node (lf 88255274378863047984037892) (lf 954875282128011340) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292319) (lf 9371954901322555981888) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 765702107344224292) (lf 1843297) (lf 1843297)) (lf 141304358953151))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 9372026940224896368670) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 950356289538883622) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388489) (lf 1153019372147982372) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2080497675) (lf 3391869) (lf 2080497675) (lf 2080497675)) (node (lf 3959873587) (lf 7600896322462261133356) (lf 3959873587) (lf 3959873587)) (node (lf 5436465225) (lf 792721504474628104) (lf 5436465225) (lf 5436465225)) (node (lf 17114718415) (lf 104465416306736) (lf 17114718415) (lf 17114718415))) (node (node (lf 1269907) (lf 878304194132918326) (lf 1269907) (lf 1269907)) (node (lf 12953526441) (lf 8855446061760190873654) (lf 12953526441) (lf 12953526441)) (node (lf 1630359) (lf 7010510423617259749390) (lf 1630359) (lf 1630359)) (node (lf 2089207) (lf 114362363281476) (lf 2089207) (lf 2089207))) (node (node (lf 100616656707719) (lf 1144037463741677664) (lf 100616656707719) (lf 100616656707719)) (node (lf 141300197744817) (lf 7822347340931912024140) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990885) (lf 1062940782262845478) (lf 1990885) (lf 1990885)) (lf 3187075))) (node (node (node (lf 1105927) (lf 3473749) (lf 1105927) (lf 1105927)) (node (lf 11879669927) (lf 7822239234749645635624) (lf 11879669927) (lf 11879669927)) (node (lf 1679437) (lf 950373882396278832) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 1153035864822644772) (lf 15906726059) (lf 15906726059))) (node (node (lf 149538950201352) (lf 878296495940796446) (lf 149538950201352) (lf 149538950201352)) (node (lf 3825508373) (lf 8855337969871575646252) (lf 3825508373) (lf 3825508373)) (node (lf 132505178595533) (lf 91268592222216) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192107241) (lf 8707800048277673082928) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302559) (lf 878307492936286266) (lf 1302559) (lf 1302559)) (node (lf 1126004372998078634) (lf 7822338323837052616762) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056413) (lf 8781587005880947834894) (lf 2056413) (lf 2056413)) (node (lf 16443580601) (lf 134156257230956) (lf 16443580601) (lf 16443580601))) (node (node (lf 31339370061861) (lf 7084324430306089467934) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630403) (lf 9372026969911710318676) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 828760198708920370) (lf 7852597349) (lf 7852597349)) (lf 3522833))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 12819161231) (lf 9371810772940340330536) (lf 12819161231) (lf 12819161231)) (node (lf 15906513101) (lf 14161576004) (lf 15906513101) (lf 15906513101)) (node (lf 130307900154029) (lf 8781478932684030279718) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1220741) (lf 1080971123556745246) (lf 1220741) (lf 1220741)) (node (lf 34638307581975) (lf 9372026947921477763116) (lf 34638307581975) (lf 34638307581975)) (node (lf 1990867) (lf 101164197019656) (lf 1990867) (lf 1990867)) (node (lf 141303419314385) (lf 127555295051826) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12953329823) (lf 927847087293972544) (lf 12953329823) (lf 12953329823)) (node (lf 106115691405495) (lf 8265042170506912530496) (lf 106115691405495) (lf 106115691405495)) (node (lf 761941) (lf 1153018271562596372) (lf 761941) (lf 761941)) (node (lf 16846315707) (lf 8781695128555888640080) (lf 16846315707) (lf 16846315707))) (node (node (lf 128104984289447) (lf 7084387480700872769566) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412634141899923931268) (lf 14966439950) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 2097312) (lf 16443547813) (lf 16443547813)) (lf 3309863)))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 7822338308443889827870) (lf 1400875) (lf 1400875)) (node (lf 99135164195684672269221896) (lf 1004393987374891044) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282160193960349040680) (lf 8781397866791225835556) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10403045515) (lf 3375473) (lf 10403045515) (lf 10403045515)) (node (lf 11216124835161333661736) (lf 6863008545114027376684) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8781650092566125297862) (lf 140752455336016) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503584176538450182222) (lf 130853293113386) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10805747849) (lf 878307491996762156) (lf 10805747849) (lf 10805747849)) (node (lf 9076653869361651826838) (lf 9371846809433940754486) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778263) (lf 801728704132038670) (lf 778263) (lf 778263)) (node (lf 2007157) (lf 8560226100085774745656) (lf 2007157) (lf 2007157))) (node (node (lf 8412490009117514285188) (lf 1080976073842098252) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9371810785588751548574) (lf 8855355999663247949896) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1585320401457348688) (lf 11007164452) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9445881521099733975230))) (node (node (node (lf 4630683653) (lf 3375437) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416805) (lf 7379472340983537303592) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044949476249747592) (lf 14966636582) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16175145129) (lf 8781478931584518651940) (lf 16175145129) (lf 16175145129))) (node (node (lf 10671480971) (lf 3506557) (lf 10671480971) (lf 10671480971)) (node (lf 133603213598867) (lf 9371783753541599313964) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750395977) (lf 1044923083607834632) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 129754184122416) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671579275) (lf 918841538581725238) (lf 10671579275) (lf 10671579275)) (node (lf 1531963) (lf 7527136375461634375738) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 7674638246268285353998) (lf 5973385289) (lf 5973385289)) (node (lf 16577880247) (lf 134153572876356) (lf 16577880247) (lf 16577880247))) (node (node (lf 8486322021408760414342) (lf 6715371534432717832222) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 141300197695649) (lf 8265096220299510841420) (lf 141300197695649) (lf 141300197695649)) (node (lf 1990887) (lf 1062942981286101034) (lf 1990887) (lf 1990887)) (lf 3350935))) (node (node (node (lf 4764803079) (lf 3408215) (lf 4764803079) (lf 4764803079)) (node (lf 12819243175) (lf 7084387486198430908456) (lf 12819243175) (lf 12819243175)) (node (lf 100344827939109294114947140) (lf 1098994319367241776) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846250155) (lf 1153055656032239652) (lf 16846250155) (lf 16846250155))) (node (node (lf 1204243) (lf 878304192522305566) (lf 1204243) (lf 1204243)) (node (lf 1387172460663029796) (lf 8265060173910305767468) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 123709085556937) (lf 1153012773199069192) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419363561) (lf 8707908134668730171440) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10551960982613777367054) (lf 927848738104918074) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9224227823600260169882) (lf 7822347331036307374138) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826971) (lf 801728704534691860) (lf 1826971) (lf 1826971)) (node (lf 135256306679992) (lf 8781587032269226901566) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 57728185999397) (lf 7822194193255813709854) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681079912863791333380) (lf 1004393985495842824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 12349341752) (lf 7315693637) (lf 7315693637)) (lf 3473695))) (node (node (node (lf 11342520455) (lf 3195235) (lf 11342520455) (lf 11342520455)) (node (lf 855780697633505422) (lf 8855337967672552390696) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8707854109071898132676) (lf 15570985064) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307497500845) (lf 127554489745446) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1237015) (lf 878296496611885096) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 7600896327959819272246) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 1153022668803866632) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818464107210014928) (lf 1153025970157371442) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 15101075617) (lf 1008911880586788928) (lf 15101075617) (lf 15101075617)) (node (lf 12953575607) (lf 7822338327135587500096) (lf 12953575607) (lf 12953575607)) (node (lf 1843421) (lf 1153022669609173012) (lf 1843421) (lf 1843421)) (node (lf 208915397509228) (lf 1153052360450097232) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 101716705222821) (lf 8264979101420431556638) (lf 101716705222821) (lf 101716705222821)) (node (lf 5302198343) (lf 14161182740) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 936856485370658884) (lf 7449944167) (lf 7449944167)) (lf 3244331)))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1335431) (lf 1335431)) (node (lf 10994736881380117200906) (lf 7822347315643144585246) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128106595147973) (lf 14161313828) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960214593576) (lf 96768029491236) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 13624500363) (lf 3506545) (lf 13624500363) (lf 13624500363)) (node (lf 12953460905) (lf 7600878308063751618604) (lf 12953460905) (lf 12953460905)) (node (lf 8781650092016033906830) (lf 720654014831771656) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735783) (lf 97868346441776) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 87970997764232) (lf 954857689941966892) (lf 87970997764232) (lf 87970997764232)) (node (lf 3825655849) (lf 9371864823832450269238) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038938879508502) (lf 882793497424855054) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443662549) (lf 8707908139066776682552) (lf 16443662549) (lf 16443662549))) (node (node (lf 10846928731713944436742) (lf 1144027568137027662) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1441187619047669808) (lf 8855365006862502707272) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1013431976714698912) (lf 1098968479770247204) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 17249067249))) (node (node (node (lf 11074084997) (lf 3539277) (lf 11074084997) (lf 11074084997)) (node (lf 11611234469) (lf 8264916056523206393896) (lf 11611234469) (lf 11611234469)) (node (lf 5167996939) (lf 14161362986) (lf 5167996939) (lf 5167996939)) (node (lf 7449976939) (lf 114360215797796) (lf 7449976939) (lf 7449976939))) (node (node (lf 113810124955783) (lf 3408255) (lf 113810124955783) (lf 113810124955783)) (node (lf 1089973376418857106) (lf 7822284272944942678060) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510223437) (lf 6493992579054663139336) (lf 6510223437) (lf 6510223437)) (node (lf 62129856716849) (lf 7674701315354766327856) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805797013) (lf 954870335600754742) (lf 10805797013) (lf 10805797013)) (node (lf 105015911276715) (lf 8855301948771138011194) (lf 105015911276715) (lf 105015911276715)) (node (lf 761883) (lf 107761669537806) (lf 761883) (lf 761883)) (node (lf 17249001717) (lf 130855843250256) (lf 17249001717) (lf 17249001717))) (node (node (lf 22542605918217) (lf 7527028273677414498334) (lf 22542605918217) (lf 22542605918217)) (node (lf 1153027620231119008) (lf 9371954907919625748556) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925315) (lf 855780696961564720) (lf 1925315) (lf 1925315)) (lf 3326217))) (node (node (node (lf 11208302727) (lf 3391835) (lf 11208302727) (lf 11208302727)) (node (lf 16040583345) (lf 8855274917277769089064) (lf 16040583345) (lf 16040583345)) (node (lf 12249124504285802504260) (lf 14161477688) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 7584194637) (lf 7010555472807673069606) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013707411) (lf 900827138461597726) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930803) (lf 8265069181109560524844) (lf 34638441930803) (lf 34638441930803)) (node (lf 1008921229322191048) (lf 7010555456314998652936) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303419363505) (lf 9003074054247129382960) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 8191075032088930599054) (lf 1008913531397734458) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823350956091) (lf 8855392020763685584954) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056395) (lf 936836693356052500) (lf 2056395) (lf 2056395)) (node (lf 1040507) (lf 1153049060707205182) (lf 1040507) (lf 1040507))) (node (node (lf 57727649128457) (lf 6863008537417445982238) (lf 57727649128457) (lf 57727649128457)) (node (lf 125907840344261) (lf 14966390792) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 1098979474886524984) (lf 15906709733) (lf 15906709733)) (lf 3195173))) (node (node (node (lf 13490004101) (lf 3309929) (lf 13490004101) (lf 13490004101)) (node (lf 1071961176731336846) (lf 8265060171711282511912) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100948774286038799349235726) (lf 16376291444) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080994218401956012) (lf 17181229094) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1237127) (lf 837761900606865448) (lf 1237127) (lf 1237127)) (node (lf 101717107957911) (lf 9371783759039157452854) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470204565) (lf 127552476479496) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818464106941382832) (lf 104465953177656) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1351843) (lf 1144019869408149568) (lf 1351843) (lf 1351843)) (node (lf 17114341567) (lf 7822347334334842257472) (lf 17114341567) (lf 17114341567)) (node (lf 794719) (lf 127553281785876) (lf 794719) (lf 794719)) (node (lf 2089087) (lf 1153052362060709992) (lf 2089087) (lf 2089087))) (node (node (lf 128105521160357) (lf 7527136360068471586846) (lf 128105521160357) (lf 128105521160357)) (node (lf 15503843527) (lf 116010289201200) (lf 15503843527) (lf 15503843527)) (node (lf 6912794663) (lf 1098992669026058320) (lf 6912794663) (lf 6912794663)) (lf 3506477))))) (node (node (node (node (node (lf 90117) (lf 3506485) (lf 90117) (lf 90117)) (node (lf 128105521160329) (lf 9371810767442782191646) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120453701) (lf 116011228725310) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 140753327358060) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885804043) (lf 3309933) (lf 2885804043) (lf 2885804043)) (node (lf 4362477613) (lf 9371873823335123632168) (lf 4362477613) (lf 4362477613)) (node (lf 131405666967755) (lf 140752455188542) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826572574823) (lf 97867943788586) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12282224791) (lf 1008913530189774888) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841255) (lf 8265006136212335362102) (lf 105015642841255) (lf 105015642841255)) (node (lf 729171) (lf 8560226073697495678984) (lf 729171) (lf 729171)) (node (lf 16577896691) (lf 130854232637496) (lf 16577896691) (lf 16577896691))) (node (node (lf 3020234789) (lf 1080973874818842696) (lf 3020234789) (lf 3020234789)) (node (lf 12819325087) (lf 8855392024062220468288) (lf 12819325087) (lf 12819325087)) (node (lf 1827023) (lf 1153035863748902932) (lf 1827023) (lf 1827023)) (lf 115457101795695841518534718))) (node (node (node (lf 1335443) (lf 3195205) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 9371900839435329765406) (lf 12550758539) (lf 12550758539)) (node (lf 128107132035269) (lf 1044951123033391140) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257833) (lf 9002803831672416895012) (lf 15638257833) (lf 15638257833))) (node (node (lf 1679533) (lf 3187075) (lf 1679533) (lf 1679533)) (node (lf 132504104607917) (lf 7084387488397454164012) (lf 132504104607917) (lf 132504104607917)) (node (lf 5436465229) (lf 9002677715489687502856) (lf 5436465229) (lf 5436465229)) (node (lf 16175194319) (lf 8560118009296671146032) (lf 16175194319) (lf 16175194319))) (node (node (lf 1269787) (lf 1144008874291871788) (lf 1269787) (lf 1269787)) (node (lf 12416639145) (lf 8265096208204882935862) (lf 12416639145) (lf 12416639145)) (node (lf 2023647) (lf 140748226936846) (lf 2023647) (lf 2023647)) (node (lf 8523800679) (lf 129755123646526) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282306727) (lf 1080987066810892384) (lf 12282306727) (lf 12282306727)) (node (lf 106115691389105) (lf 8855446071655795523656) (lf 106115691389105) (lf 106115691389105)) (node (lf 106994141370981130044981282) (lf 11141382182) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17248821441))) (node (node (node (lf 11074183301) (lf 3375445) (lf 11074183301) (lf 11074183301)) (node (lf 15906250925) (lf 7379517376979811090472) (lf 15906250925) (lf 15906250925)) (node (lf 15772278987) (lf 14161412144) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 17181212708) (lf 16040960235) (lf 16040960235))) (node (node (lf 5435940873) (lf 123158389325859) (lf 5435940873) (lf 5435940873)) (node (lf 3422855189) (lf 7600959372857044434988) (lf 3422855189) (lf 3422855189)) (node (lf 7584096337) (lf 9002749773083725561864) (lf 7584096337) (lf 7584096337)) (node (lf 13577312605488510795824) (lf 8560172052492199690288) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1810593) (lf 1144014371850010678) (lf 1810593) (lf 1810593)) (node (lf 102816351084699) (lf 8855337977568157040698) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827037) (lf 17181032462) (lf 1827037) (lf 1827037)) (node (lf 16577798329) (lf 134155988795496) (lf 16577798329) (lf 16577798329))) (node (node (lf 31338833174537) (lf 9371702681051725103134) (lf 31338833174537) (lf 31338833174537)) (node (lf 565315) (lf 9371954909019137376334) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 1071953479075741744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408145))) (node (node (node (lf 11208417415) (lf 3408225) (lf 11208417415) (lf 11208417415)) (node (lf 12819193999) (lf 7822284270745919422504) (lf 12819193999) (lf 12819193999)) (node (lf 130306155323589) (lf 1044957721445335096) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016382146554406048989228) (lf 101166210285606) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1243039678052057092) (lf 1008895937332641822) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 31339772698647) (lf 9371900847131911159852) (lf 31339772698647) (lf 31339772698647)) (node (lf 696403) (lf 1153018270757289992) (lf 696403) (lf 696403)) (node (lf 141303419347153) (lf 1153022671622438962) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1319071) (lf 900827140743299136) (lf 1319071) (lf 1319071)) (node (lf 69823216705591) (lf 7527172407557188288576) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321741) (lf 96766955749396) (lf 6510321741) (lf 6510321741)) (node (lf 17114816755) (lf 8707800059272789360708) (lf 17114816755) (lf 17114816755))) (node (node (lf 128104447402149) (lf 8264961087021922041886) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111747289221) (lf 87970460360718) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 15839002732) (lf 15906676933) (lf 15906676933)) (lf 3162407)))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 1106053) (lf 1106053)) (node (lf 8560118005452542083208) (lf 8265042151815214858270) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259970569) (lf 127558315409512) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 91270471270436) (lf 1908841) (lf 1908841))) (node (node (lf 1269899) (lf 3244399) (lf 1269899) (lf 1269899)) (node (lf 62126769446953) (lf 8855446054063609479208) (lf 62126769446953) (lf 62126769446953)) (node (lf 131405666967695) (lf 1071972723750453328) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503521126143666995278) (lf 114360618450986) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10805764233) (lf 864785690750451747) (lf 10805764233) (lf 10805764233)) (node (lf 9076653869361651925158) (lf 7822320307239519846454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 680007) (lf 1153051256106614792) (lf 680007) (lf 680007)) (node (lf 16577880243) (lf 8707718987882426777656) (lf 16577880243) (lf 16577880243))) (node (node (lf 125905692598437) (lf 954875284275494988) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325175) (lf 9372026958916594040896) (lf 17114325175) (lf 17114325175)) (node (lf 12986944728738600517712) (lf 792723705108496420) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304358887615))) (node (node (node (lf 2483101701) (lf 3375433) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 6715389554328785485864) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044949476249747652) (lf 1004399485067329574) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638241481) (lf 101166076067876) (lf 15638241481) (lf 15638241481))) (node (node (lf 2080497671) (lf 3416479) (lf 2080497671) (lf 2080497671)) (node (lf 102816619585683) (lf 7822257251347178405932) (lf 102816619585683) (lf 102816619585683)) (node (lf 62128917192783) (lf 10738532360) (lf 62128917192783) (lf 62128917192783)) (node (lf 9372026984762366017742) (lf 107763951239216) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1269899) (lf 864791194952532022) (lf 1269899) (lf 1269899)) (node (lf 12953526441) (lf 9371954895824997842998) (lf 12953526441) (lf 12953526441)) (node (lf 2023575) (lf 93468018163726) (lf 2023575) (lf 2023575)) (node (lf 2023655) (lf 127556503011396) (lf 2023655) (lf 2023655))) (node (node (lf 12282290311) (lf 1144046257687216240) (lf 12282290311) (lf 12282290311)) (node (lf 141300197744801) (lf 8265069198701746569292) (lf 141300197744801) (lf 141300197744801)) (node (lf 1876163) (lf 1071947981517602854) (lf 1876163) (lf 1876163)) (lf 3227907))) (node (node (node (lf 1006706695) (lf 3490133) (lf 1006706695) (lf 1006706695)) (node (lf 12819243179) (lf 8264961092519480180776) (lf 12819243179) (lf 12819243179)) (node (lf 59928551710789) (lf 1044951123838697520) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846282987) (lf 8707908128071660404772) (lf 16846282987) (lf 16846282987))) (node (node (lf 149538950479886) (lf 819744752982736926) (lf 149538950479886) (lf 149538950479886)) (node (lf 7852204069) (lf 9371846803936382615596) (lf 7852204069) (lf 7852204069)) (node (lf 123709085573321) (lf 7010510420318724866056) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419363565) (lf 8781587024572645507120) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10551960965571011592206) (lf 900822190994817082) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1126004372998078618) (lf 8265060181606887161914) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810587) (lf 1153035863346249742) (lf 1810587) (lf 1810587)) (node (lf 17248886969) (lf 17181802604) (lf 17248886969) (lf 17248886969))) (node (node (lf 26940786647049) (lf 7379472335485979164702) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663171) (lf 9372026976508780085344) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 11946688562) (lf 7047258181) (lf 7047258181)) (lf 3277077))) (node (node (node (lf 4899020807) (lf 3514795) (lf 4899020807) (lf 4899020807)) (node (lf 16040583335) (lf 7527172394363048755240) (lf 16040583335) (lf 16040583335)) (node (lf 14832738501) (lf 13959323728) (lf 14832738501) (lf 14832738501)) (node (lf 132507057823949) (lf 104464745218086) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1745045) (lf 1144003926154002462) (lf 1745045) (lf 1745045)) (node (lf 65425170161703) (lf 7084387493895012302902) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728659) (lf 7010591485112017682440) (lf 1728659) (lf 1728659)) (node (lf 141303419314353) (lf 129754318340146) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 15100813471) (lf 927848738507571264) (lf 15100813471) (lf 15100813471)) (node (lf 12953575611) (lf 8855337980866691924032) (lf 12953575611) (lf 12953575611)) (node (lf 761933) (lf 97866467393556) (lf 761933) (lf 761933)) (node (lf 16846250171) (lf 1153049061915164752) (lf 16846250171) (lf 16846250171))) (node (node (lf 101716168335497) (lf 7379535385880762466334) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670170696942895236) (lf 140752454795278) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 936853186835775550) (lf 15369543845) (lf 15369543845)) (lf 3326247)))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 1597573) (lf 1597573)) (node (lf 10994520700901422022666) (lf 8265060166213724373022) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 99135754527527676485877768) (lf 950356289404665892) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807456308923179341512744) (lf 1153012775078117412) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476787339) (lf 3408241) (lf 11476787339) (lf 11476787339)) (node (lf 11879686313) (lf 7084369473998944649260) (lf 11879686313) (lf 11879686313)) (node (lf 8191291231262545068174) (lf 140753059438696) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735787) (lf 134151828045866) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12416458901) (lf 900814494413422636) (lf 12416458901) (lf 12416458901)) (node (lf 9076653868811560468630) (lf 7822338321638029361206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974919) (lf 828750301896310798) (lf 974919) (lf 974919)) (node (lf 7852679253) (lf 8707800052675719594040) (lf 7852679253) (lf 7852679253))) (node (node (lf 1026913085091496068) (lf 1144026468625399884) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1581121) (lf 9371864833728054919240) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 936838893184614436) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 9445881521099197104318))) (node (node (node (lf 4630814725) (lf 3391821) (lf 4630814725) (lf 4630814725)) (node (lf 1351139265060642858) (lf 7527046293573482151976) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 1044949476249731208) (lf 950373881725190182) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132506789159081) (lf 1153022670682914852) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113810124955787) (lf 3539325) (lf 113810124955787) (lf 113810124955787)) (node (lf 837769598262853778) (lf 7379562415175108132908) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62127843418185) (lf 1062937482117349384) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946225) (lf 130853695766576) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12550660251) (lf 927841589735833654) (lf 12550660251) (lf 12550660251)) (node (lf 34638576115755) (lf 7600923351756606799930) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288969) (lf 101164599672846) (lf 6510288969) (lf 6510288969)) (node (lf 17114783975) (lf 17181474884) (lf 17114783975) (lf 17114783975))) (node (node (lf 1384489) (lf 6862945487022662680606) (lf 1384489) (lf 1384489)) (node (lf 141300197630113) (lf 8855392030659290234956) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892547) (lf 1071950180540858410) (lf 1892547) (lf 1892547)) (lf 3178761))) (node (node (node (lf 2617368583) (lf 3424599) (lf 2617368583) (lf 2617368583)) (node (lf 11879637135) (lf 7527109343968265453608) (lf 11879637135) (lf 11879637135)) (node (lf 12249052440094493458500) (lf 140752455073840) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15772246187) (lf 93469628776486) (lf 15772246187) (lf 15772246187))) (node (node (lf 3422724115) (lf 864780749256523806) (lf 3422724115) (lf 3422724115)) (node (lf 1387172460663029780) (lf 8855355984270085161004) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 132505178579145) (lf 93467615510536) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074449) (lf 8781695110963702595632) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 86441664369572064459407374) (lf 954865386523361338) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 8855364999165921312826) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 828750302298963988) (lf 1728715) (lf 1728715)) (node (lf 140753999036600) (lf 1153035866567475262) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 57727112224777) (lf 8264916051025648255006) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115941660810297348) (lf 1004399483054063624) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 1044936279357980728) (lf 7315693605) (lf 7315693605)) (lf 3490079))) (node (node (node (lf 13490004103) (lf 3178857) (lf 13490004103) (lf 13490004103)) (node (lf 1071961176731369638) (lf 9371846801737359360040) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1695823) (lf 15571083368) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152652) (lf 129753513033766) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3691241495) (lf 819747494782369827) (lf 3691241495) (lf 3691241495)) (node (lf 93696104730989123407757334) (lf 7822257256844736544822) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762089264516544363790356) (lf 104462731952136) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818464107210014896) (lf 8707800049377184710706) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 303139) (lf 1008913531800387648) (lf 303139) (lf 303139)) (node (lf 106115691372703) (lf 8265060184905422045248) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832804045) (lf 104463537258516) (lf 14832804045) (lf 14832804045)) (node (lf 208915397509212) (lf 1153055658985029712) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 97318121808009) (lf 8855274911780210950174) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893181639) (lf 14966489108) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 1044949473497514064) (lf 7047274535) (lf 7047274535)) (lf 3309867)))) (node (node (node (node (lf 1597575) (lf 3506497) (lf 1597575) (lf 1597575)) (node (lf 12550774955) (lf 8265069173412979130398) (lf 12550774955) (lf 12550774955)) (node (lf 110514274869385) (lf 14966620196) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145191) (lf 7010555471708161441828) (lf 16175145191) (lf 16175145191))) (node (node (lf 1417355) (lf 3539313) (lf 1417355) (lf 1417355)) (node (lf 16174686377) (lf 7822239236948668891180) (lf 16174686377) (lf 16174686377)) (node (lf 1712209) (lf 78074452492296) (lf 1712209) (lf 1712209)) (node (lf 132507192058063) (lf 9002812845468741419056) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 101165808402580) (lf 954870334929666092) (lf 101165808402580) (lf 101165808402580)) (node (lf 35737953558569) (lf 7822347328837284118582) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728711) (lf 936836692953399310) (lf 1728711) (lf 1728711)) (node (lf 16443547861) (lf 1153055657374416952) (lf 16443547861) (lf 16443547861))) (node (node (lf 10847144912192706764834) (lf 1008922875703066708) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 175926223028280) (lf 9371873840927309676616) (lf 175926223028280) (lf 175926223028280)) (node (lf 1153045214564941984) (lf 140748495519780) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 17249067233))) (node (node (node (lf 13221568645) (lf 3359055) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 8855211866882985787432) (lf 130303739125925) (lf 130303739125925)) (node (lf 99740291179273090748661770) (lf 14966669354) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742795) (lf 127554355527716) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892706439) (lf 3441023) (lf 13892706439) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 8265006130714777223212) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7583965261) (lf 6789140484234552836104) (lf 7583965261) (lf 7583965261)) (node (lf 62129722695761) (lf 8560145030894435418160) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1319067) (lf 1008906383028650038) (lf 1319067) (lf 1319067)) (node (lf 105015911276699) (lf 9371810782835944980538) (lf 105015911276699) (lf 105015911276699)) (node (lf 1007691) (lf 114358739402766) (lf 1007691) (lf 1007691)) (node (lf 16577896681) (lf 134154378182736) (lf 16577896681) (lf 16577896681))) (node (node (lf 57727112241189) (lf 7600815249972386922526) (lf 57727112241189) (lf 57727112241189)) (node (lf 1153027620231053472) (lf 8265096221399022469198) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1925283) (lf 882802294725836848) (lf 1925283) (lf 1925283)) (lf 3211535))) (node (node (node (lf 13355786375) (lf 3440987) (lf 13355786375) (lf 13355786375)) (node (lf 16040468623) (lf 9371783751342576058408) (lf 16040468623) (lf 16040468623)) (node (lf 14027432139) (lf 14966784056) (lf 14027432139) (lf 14027432139)) (node (lf 7584194605) (lf 7674638259462424887334) (lf 7584194605) (lf 7584194605))) (node (node (lf 12013723795) (lf 918841536971112478) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 8855364991469339918380) (lf 31339772796967) (lf 31339772796967)) (node (lf 1080978823360118984) (lf 7231916385199915925512) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507191877809) (lf 1153051258790969392) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8191210140627843104918) (lf 1080971125435793466) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356211743) (lf 9371900854828492554298) (lf 35738356211743) (lf 35738356211743)) (node (lf 1663131) (lf 90169885884436) (lf 1663131) (lf 1663131)) (node (lf 1007731) (lf 8781713133058793504830) (lf 1007731) (lf 1007731))) (node (node (lf 57728185999369) (lf 7084369466302363254814) (lf 57728185999369) (lf 57728185999369)) (node (lf 125908377215173) (lf 1044951121154342920) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 12751994942) (lf 16443580645) (lf 16443580645)) (lf 3227941))) (node (node (node (lf 110512261111941) (lf 3342697) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071961176328683662) (lf 8855355982071061905448) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100949364644900102929465358) (lf 2097235) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1067481769849749676) (lf 8560226090190170095654) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1499287) (lf 864783498371137576) (lf 1499287) (lf 1499287)) (node (lf 135802102669491) (lf 7379562420672666271798) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653364932) (lf 129751499767816) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445818463007429755056) (lf 107764488110136) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1368227) (lf 1144021520621748288) (lf 1368227) (lf 1368227)) (node (lf 140200686117023) (lf 8265069192104676802624) (lf 140200686117023) (lf 140200686117023)) (node (lf 778319) (lf 129752305074196) (lf 778319) (lf 778319)) (lf 14093884496544902529118)) (node (node (lf 128104447385737) (lf 7600923336363444011038) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893165191) (lf 122607358967856) (lf 13893165191) (lf 13893165191)) (node (lf 16040927463) (lf 140751448309840) (lf 16040927463) (lf 16040927463)) (lf 3178801))))) (node (node (node (node (node (lf 90119) (lf 3522869) (lf 90119) (lf 90119)) (node (lf 6789194545579406164104) (lf 7527172388865490616350) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 40136939708425) (lf 122608298491966) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 140753864228980) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885902347) (lf 3342701) (lf 2885902347) (lf 2885902347)) (node (lf 62126769446957) (lf 8265096200508301541416) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912858300559) (lf 950373883738456132) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574799) (lf 101166478721066) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12282159239) (lf 1080971124227833896) (lf 12282159239) (lf 12282159239)) (node (lf 135801968418983) (lf 8855301946572114755638) (lf 135801968418983) (lf 135801968418983)) (node (lf 729159) (lf 1153035862943596552) (lf 729159) (lf 729159)) (node (lf 16846332147) (lf 134152767569976) (lf 16846332147) (lf 16846332147))) (node (node (lf 24741763391493) (lf 1144024267454660680) (lf 24741763391493) (lf 24741763391493)) (node (lf 17114325179) (lf 9371900858127027437632) (lf 17114325179) (lf 17114325179)) (node (lf 2089183) (lf 1153055654958497812) (lf 2089183) (lf 2089183)) (lf 141304358985975))) (node (node (node (lf 1597587) (lf 3227973) (lf 1597587) (lf 1597587)) (node (lf 15772115115) (lf 8855446048566051340318) (lf 15772115115) (lf 15772115115)) (node (lf 114912455598217) (lf 1044957720103157796) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608430249) (lf 1153018272636338212) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112161729888388) (lf 3219847) (lf 112161729888388) (lf 112161729888388)) (node (lf 1080969475564863656) (lf 7379535393577343860780) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 53331750412361) (lf 738678308946083848) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718443) (lf 8707691961886615994416) (lf 17114718443) (lf 17114718443))) (node (node (lf 3959676955) (lf 1144021519279570988) (lf 3959676955) (lf 3959676955)) (node (lf 12416639145) (lf 8855392018564662329398) (lf 12416639145) (lf 12416639145)) (node (lf 1826967) (lf 90169483231246) (lf 1826967) (lf 1826967)) (node (lf 8523800631) (lf 134153170223166) (lf 8523800631) (lf 8523800631))) (node (node (lf 11342766215) (lf 1080987068958376032) (lf 11342766215) (lf 11342766215)) (node (lf 141300197744825) (lf 9371954905720602493000) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892581) (lf 936839992696242214) (lf 1892581) (lf 1892581)) (lf 1157564758318907584))) (node (node (node (lf 13221666949) (lf 3391829) (lf 13221666949) (lf 13221666949)) (node (lf 15906218149) (lf 7527091329569755938856) (lf 15906218149) (lf 15906218149)) (node (lf 13893197963) (lf 14966718512) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 1153025969217847332) (lf 16846266603) (lf 16846266603))) (node (node (lf 5436219407) (lf 878294296917508126) (lf 5436219407) (lf 5436219407)) (node (lf 7852154917) (lf 7822320301741961707564) (lf 7852154917) (lf 7852154917)) (node (lf 114912858317001) (lf 1153011673687425032) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312605488242360368) (lf 8707746005082144538672) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1810581) (lf 1144021519950659638) (lf 1810581) (lf 1810581)) (node (lf 138001260109995) (lf 9371846811632964010042) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810643) (lf 8781505941087655018510) (lf 1810643) (lf 1810643)) (node (lf 17248985321) (lf 17181769832) (lf 17248985321) (lf 17248985321))) (node (node (lf 57728185999399) (lf 6715389548831227346974) (lf 57728185999399) (lf 57728185999399)) (node (lf 614467) (lf 8855446078252865290324) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 1098975076840013872) (lf 1876069) (lf 1876069)) (lf 3457297))) (node (node (node (lf 13356032135) (lf 3440993) (lf 13356032135) (lf 13356032135)) (node (lf 16040583339) (lf 8265006128515753967656) (lf 16040583339) (lf 16040583339)) (node (lf 14027432133) (lf 1071979319209607224) (lf 14027432133) (lf 14027432133)) (node (lf 132507057873101) (lf 7674674288259443916838) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1220755) (lf 1008913529518686238) (lf 1220755) (lf 1220755)) (node (lf 65424767508519) (lf 8855446056262632734764) (lf 65424767508519) (lf 65424767508519)) (node (lf 1745107) (lf 97865662087176) (lf 1745107) (lf 1745107)) (node (lf 141303419347121) (lf 104465550524466) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12953329823) (lf 918839888039215168) (lf 12953329823) (lf 12953329823)) (node (lf 69823216705567) (lf 7600959383852160712768) (lf 69823216705567) (lf 69823216705567)) (node (lf 794717) (lf 8707655917696434176020) (lf 794717) (lf 794717)) (node (lf 17114816747) (lf 1153035866970128452) (lf 17114816747) (lf 17114816747))) (node (node (lf 101716705222823) (lf 8855256897381701435422) (lf 101716705222823) (lf 101716705222823)) (node (lf 8412670172896167502018) (lf 122606285078542) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 15973220462) (lf 15906676901) (lf 15906676901)) (lf 3211559)))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1138821) (lf 1138821)) (node (lf 8560118009301034123400) (lf 8855337962174994251806) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729796874249) (lf 134155385176180) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 7674593222366639472676) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1400971) (lf 3285391) (lf 1400971) (lf 1400971)) (node (lf 7583703081) (lf 9371954888128416448552) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 1099000918584492112) (lf 113813078204559) (lf 113813078204559)) (node (lf 13503584177088541573198) (lf 127554758180906) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 12416458903) (lf 864785697394393132) (lf 12416458903) (lf 12416458903)) (node (lf 9076653869361651925142) (lf 8265042165009354391606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974931) (lf 747685508603494414) (lf 974931) (lf 974931)) (node (lf 16846315699) (lf 1153025970560024632) (lf 16846315699) (lf 16846315699))) (node (node (lf 774711505958748292) (lf 1008918477656555596) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 140200551833759) (lf 7600977402648716738632) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738600517712) (lf 801730904363253796) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 140204578889919))) (node (node (node (lf 4630585349) (lf 3424585) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416811) (lf 6862963506918730334248) (lf 59926672416811) (lf 59926672416811)) (node (lf 936859236700815496) (lf 1004403883113906214) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638241449) (lf 7674674287159932289060) (lf 15638241449) (lf 15638241449))) (node (node (lf 5301854223) (lf 3441021) (lf 5301854223) (lf 5301854223)) (node (lf 133603213631667) (lf 8264979109117012951084) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510223439) (lf 855771899257929736) (lf 6510223439) (lf 6510223439)) (node (lf 1974385) (lf 114361021104176) (lf 1974385) (lf 1974385))) (node (node (lf 1532059) (lf 878307492667850806) (lf 1532059) (lf 1532059)) (node (lf 1581241) (lf 9372026953419035902006) (lf 1581241) (lf 1581241)) (node (lf 1108007568218308758) (lf 6789194530728616263694) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2023607) (lf 129755526299716) (lf 2023607) (lf 2023607))) (node (node (lf 15503646887) (lf 1144046259834699888) (lf 15503646887) (lf 15503646887)) (node (lf 106115288670369) (lf 8855365009061525962828) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876131) (lf 140748629737510) (lf 1876131) (lf 1876131)) (lf 3252619))) (node (node (node (lf 1543577607) (lf 3539285) (lf 1543577607) (lf 1543577607)) (node (lf 11879669903) (lf 8855256902879259574312) (lf 11879669903) (lf 11879669903)) (node (lf 59928820162629) (lf 1044957720908464176) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 8781695104366632828964) (lf 16040943819) (lf 16040943819))) (node (node (lf 1225023082331226120) (lf 878301993499017246) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 7852204053) (lf 7600977387255553949740) (lf 7852204053) (lf 7852204053)) (node (lf 132505178595529) (lf 8560036922513145774088) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107217) (lf 9002947953457562779696) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10551960982613777399830) (lf 900827140340645946) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1126004372998013082) (lf 8855355991966666555450) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1827019) (lf 1153052356020912142) (lf 1827019) (lf 1827019)) (node (lf 140753999134952) (lf 17181818990) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 57727649128485) (lf 7527046288075924013086) (lf 57727649128485) (lf 57727649128485)) (node (lf 1613893) (lf 950349690455752712) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1044932980823097394) (lf 7047258149) (lf 7047258149)) (lf 3359007))) (node (node (node (lf 4899282953) (lf 3539297) (lf 4899282953) (lf 4899282953)) (node (lf 16040386703) (lf 7822320299542938452008) (lf 16040386703) (lf 16040386703)) (node (lf 15906480325) (lf 14161674320) (lf 15906480325) (lf 15906480325)) (node (lf 132507057823917) (lf 107763280150566) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14295408773) (lf 1144021518340046878) (lf 14295408773) (lf 14295408773)) (node (lf 93694038668630720082395158) (lf 7379535399074901999670) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 8560117987306438590472) (lf 1744981) (lf 1744981)) (node (lf 132506789224625) (lf 134152364916786) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1581217) (lf 954868685058244672) (lf 1581217) (lf 1581217)) (node (lf 106115691405471) (lf 9371846814931498893376) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305045) (lf 1153019371074240532) (lf 15101305045) (lf 15101305045)) (node (lf 1144052310303654074) (lf 8781713142954398154832) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 128105521160359) (lf 7527109338470707314718) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412670172895966150788) (lf 116009215361044) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041038983332) (lf 1062953976402378814) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162411)))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (node (lf 10994736881380184383522) (lf 8855355976573503766558) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 99135754527527676485861384) (lf 1004399484933111844) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282128667113555558440) (lf 93469494558756) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624270987) (lf 3457393) (lf 13624270987) (lf 13624270987)) (node (lf 12953460909) (lf 7379517379178834346028) (lf 12953460909) (lf 12953460909)) (node (lf 8781650092566125297806) (lf 140753327874156) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192090831) (lf 17181261866) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12416360585) (lf 900827139401121836) (lf 12416360585) (lf 12416360585)) (node (lf 1515577) (lf 8265060179407863906358) (lf 1515577) (lf 1515577)) (node (lf 581655) (lf 10738581518) (lf 581655) (lf 581655)) (node (lf 7852679253) (lf 9002947957855609290808) (lf 7852679253) (lf 7852679253))) (node (node (lf 1026915284114751620) (lf 954876383787122766) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356228145) (lf 7822347338732888768584) (lf 35738356228145) (lf 35738356228145)) (node (lf 141302345375905) (lf 1044925284241702948) (lf 141302345375905) (lf 141302345375905)) (lf 9445881518900173848766))) (node (node (node (lf 1122437) (lf 3457357) (lf 1122437) (lf 1122437)) (node (lf 97318390292645) (lf 7600833269868454576168) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 1044957720237375526) (lf 1663051) (lf 1663051)) (node (lf 15638012073) (lf 104464611000356) (lf 15638012073) (lf 15638012073))) (node (node (lf 13892706443) (lf 3359103) (lf 13892706443) (lf 13892706443)) (node (lf 1089973376620322978) (lf 7527136367765052981292) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5436448841) (lf 140748226887688) (lf 5436448841) (lf 5436448841)) (node (lf 62129856913489) (lf 134152230699056) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12550627475) (lf 927848737836482614) (lf 12550627475) (lf 12550627475)) (node (lf 11585104751532957909018) (lf 7822284280641524072506) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 761931) (lf 7010591488410552565774) (lf 761931) (lf 761931)) (node (lf 17114783927) (lf 127557308317776) (lf 17114783927) (lf 17114783927))) (node (node (lf 26940786663461) (lf 7084306415907579953182) (lf 26940786663461) (lf 26940786663461)) (node (lf 869299194036617376) (lf 9371900864724097204300) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892515) (lf 828759099197292592) (lf 1892515) (lf 1892515)) (lf 3211529))) (node (node (node (lf 4765048839) (lf 3473751) (lf 4765048839) (lf 4765048839)) (node (lf 16040468647) (lf 7600896320263237877800) (lf 16040468647) (lf 16040468647)) (node (lf 12249124497688531386436) (lf 14161428530) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9224444023324234301610) (lf 6789194543922755797030) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 878307491057238046) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460662915092) (lf 9371864818334892130348) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 132506252353741) (lf 6789194527430081380360) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074417) (lf 1153049059767681072) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88521357582479) (lf 954870335869190202) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356244535) (lf 9371873833230728282170) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056403) (lf 10738630676) (lf 2056403) (lf 2056403)) (node (lf 140753864818872) (lf 8707908142365311565886) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 31339370061833) (lf 8855211861385427648542) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681115943859833552900) (lf 1004403881100640264) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 1062950677867495480) (lf 7852564549) (lf 7852564549)) (lf 3522847))) (node (node (node (lf 110512261111943) (lf 3211625) (lf 110512261111943) (lf 110512261111943)) (node (lf 1071953479747289230) (lf 7600977385056530694184) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 61028331806735) (lf 15839420524) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080994218402152620) (lf 130853024677926) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1237139) (lf 819747495654899752) (lf 1237139) (lf 1237139)) (node (lf 105015777091763) (lf 8264979114614571089974) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974726248130400632852) (lf 107761266884616) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8892402629997261095088) (lf 8781587025672157134898) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 319523) (lf 1080969474624847936) (lf 319523) (lf 319523)) (node (lf 140200686117047) (lf 8855355995265201438784) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810645) (lf 107762072190996) (lf 1810645) (lf 1810645)) (node (lf 208915397443676) (lf 8781713156148537688168) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 128104984289445) (lf 9371783745845017919518) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503794375) (lf 1004417076045676564) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 1062963872007028816) (lf 7449927719) (lf 7449927719)) (lf 3326251)))) (node (node (node (node (lf 1204363) (lf 3522881) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 8855364983772758523934) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 950363985986175012) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404873) (lf 7674638258362913259556) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1679499) (lf 3391859) (lf 1679499) (lf 1679499)) (node (lf 16174817457) (lf 8264961094718503436332) (lf 16174817457) (lf 16174817457)) (node (lf 44535523156041) (lf 6051198663690790535176) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194343) (lf 101166881374256) (lf 16175194343) (lf 16175194343))) (node (node (lf 101165137297544) (lf 1008900885470511148) (lf 101165137297544) (lf 101165137297544)) (node (lf 4362543145) (lf 8265069186607118663734) (lf 4362543145) (lf 4362543145)) (node (lf 2023635) (lf 1044923084010487822) (lf 2023635) (lf 2023635)) (node (lf 134706416615636) (lf 107764890763326) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10847144904496058220550) (lf 1008922877850550356) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 175926223028272) (lf 8265096218100487585864) (lf 175926223028272) (lf 175926223028272)) (node (lf 9445746397716005126304) (lf 792724804620124198) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 17249067201))) (node (node (node (lf 1220741) (lf 3408207) (lf 1220741) (lf 1220741)) (node (lf 15906218155) (lf 9371720700947792756776) (lf 15906218155) (lf 15906218155)) (node (lf 13893214411) (lf 950357389721616432) (lf 13893214411) (lf 13893214411)) (node (lf 7315742763) (lf 129753378816036) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892837519) (lf 3473791) (lf 13892837519) (lf 13892837519)) (node (lf 3825623077) (lf 8855301941074556616748) (lf 3825623077) (lf 3825623077)) (node (lf 62128917192777) (lf 90169080578056) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695729) (lf 8707718983484380266544) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1269909) (lf 1008913531129298998) (lf 1269909) (lf 1269909)) (node (lf 138001528610995) (lf 7600959380553625829434) (lf 138001528610995) (lf 138001528610995)) (node (lf 614427) (lf 127552879132686) (lf 614427) (lf 614427)) (node (lf 16577896633) (lf 17181573200) (lf 16577896633) (lf 16577896633))) (node (node (lf 31339370061863) (lf 7822176178857304195102) (lf 31339370061863) (lf 31339370061863)) (node (lf 9445602264933327044768) (lf 8855392031758801862734) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1990851) (lf 936845490254381104) (lf 1990851) (lf 1990851)) (lf 3244303))) (node (node (node (lf 10134610055) (lf 3490139) (lf 10134610055) (lf 10134610055)) (node (lf 12819194023) (lf 7379562412976084877352) (lf 12819194023) (lf 12819194023)) (node (lf 130305886871749) (lf 950363987328352312) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 8560081975002093977638) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7748434236364146507923) (lf 927848736225869854) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796951) (lf 9371873825534146887724) (lf 31339772796951) (lf 31339772796951)) (node (lf 1080987069898670284) (lf 7674638242969750470664) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 141303419347177) (lf 1153052358302613552) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 8191210140627843104910) (lf 1144016570873266234) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823350956087) (lf 8855446063959214129210) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056347) (lf 1153011674492731412) (lf 2056347) (lf 2056347)) (node (lf 1007675) (lf 1153051259730493502) (lf 1007675) (lf 1007675))) (node (node (lf 97318121824421) (lf 7379517371482252951582) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111478853765) (lf 1044957718224109576) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 13154648132) (lf 15638241477) (lf 15638241477)) (lf 3260709))) (node (node (node (lf 13490266249) (lf 3178861) (lf 13490266249) (lf 13490266249)) (node (lf 1450033) (lf 9371864816135868874792) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929432590) (lf 2097363) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080994217999302828) (lf 8707908129171172032550) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10671546515) (lf 878307491728326696) (lf 10671546515) (lf 10671546515)) (node (lf 105015777091751) (lf 7527136373262611120182) (lf 105015777091751) (lf 105015777091751)) (node (lf 990909030104334484) (lf 130851011411976) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1990771) (lf 114361557975096) (lf 1990771) (lf 1990771))) (node (node (lf 1400995) (lf 918844288233209928) (lf 1400995) (lf 1400995)) (node (lf 12819325111) (lf 8855365002464456196160) (lf 12819325111) (lf 12819325111)) (node (lf 1040479) (lf 134150351650836) (lf 1040479) (lf 1040479)) (lf 14093884496544902398014)) (node (node (lf 101716705222793) (lf 7822284265248361283614) (lf 101716705222793) (lf 101716705222793)) (node (lf 15503777927) (lf 122607895838776) (lf 15503777927) (lf 15503777927)) (node (lf 16577798375) (lf 1062977066146562152) (lf 16577798375) (lf 16577798375)) (lf 3244337))))) (node (node (node (node (node (lf 155659) (lf 3359031) (lf 155659) (lf 155659)) (node (lf 8560118009301034123428) (lf 7600959365160463040542) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729796874309) (lf 116012436684880) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 6494001601647080685604) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033517067) (lf 3162479) (lf 5033517067) (lf 5033517067)) (node (lf 7583703085) (lf 8855392010868080934952) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967751) (lf 1044951125986181200) (lf 131405666967751) (lf 131405666967751)) (node (lf 110621361578709332567834702) (lf 104465013653546) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10805764245) (lf 819749701120606252) (lf 10805764245) (lf 10805764245)) (node (lf 135802505322663) (lf 9371810780636921724982) (lf 135802505322663) (lf 135802505322663)) (node (lf 974937) (lf 8707908112678497615880) (lf 974937) (lf 974937)) (node (lf 16443662515) (lf 17181376568) (lf 16443662515) (lf 16443662515))) (node (node (lf 6778363941) (lf 1144024269602144328) (lf 6778363941) (lf 6778363941)) (node (lf 140200551866527) (lf 8855446067257749012544) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826975) (lf 747687708834709540) (lf 1826975) (lf 1826975)) (lf 141304358985967))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913990596238000266) (lf 9371954882630858309662) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595131529) (lf 140752454975524) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145189) (lf 97867541135396) (lf 16175145189) (lf 16175145189))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 7527109346167288709164) (lf 1466419) (lf 1466419)) (node (lf 62127843434569) (lf 747685508200841224) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718439) (lf 1153022671488221232) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302683) (lf 837769597188259894) (lf 1302683) (lf 1302683)) (node (lf 1515703) (lf 9371900852629469298742) (lf 1515703) (lf 1515703)) (node (lf 2023623) (lf 91268994875406) (lf 2023623) (lf 2023623)) (node (lf 2023667) (lf 17181425726) (lf 2023667) (lf 2023667))) (node (node (lf 15503532199) (lf 1144037461594194016) (lf 15503532199) (lf 15503532199)) (node (lf 106115691323553) (lf 9372026963314640552008) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925349) (lf 1044926383753330726) (lf 1925349) (lf 1925349)) (lf 3162371))) (node (node (node (lf 13221798021) (lf 3424597) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693907620) (lf 7600878305864728363048) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8634004080183119200394) (lf 950367285326413872) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726091) (lf 8560226089090658467876) (lf 15906726091) (lf 15906726091))) (node (node (lf 5436219401) (lf 774708756708950046) (lf 5436219401) (lf 5436219401)) (node (lf 7852154901) (lf 8265042159511796252716) (lf 7852154901) (lf 7852154901)) (node (lf 123709085573325) (lf 6494001586253917896712) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312604388730732592) (lf 8560226095687728234544) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 120957017735316) (lf 864793393975787578) (lf 120957017735316) (lf 120957017735316)) (node (lf 855786745484361882) (lf 7600977394952135344186) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810635) (lf 8707800029585975410702) (lf 1810635) (lf 1810635)) (node (lf 17248985273) (lf 130857722298476) (lf 17248985273) (lf 17248985273))) (node (node (lf 57727112241161) (lf 6862963501421172195358) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 9371954912317672259668) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 140749300826160) (lf 7315726437) (lf 7315726437)) (lf 3490065))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040419471) (lf 8855301938875533361192) (lf 16040419471) (lf 16040419471)) (node (lf 14832771277) (lf 14966833214) (lf 14832771277) (lf 14832771277)) (node (lf 132507057873069) (lf 8560118003799113007142) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14295408787) (lf 1080953531370700830) (lf 14295408787) (lf 14295408787)) (node (lf 34638307680295) (lf 9371954890327439704108) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728707) (lf 9002812823478508863496) (lf 1728707) (lf 1728707)) (node (lf 132507057660081) (lf 107764085456946) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15100813471) (lf 918841539252813888) (lf 15100813471) (lf 15100813471)) (node (lf 69823216672799) (lf 7822320312737077985344) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241820749) (lf 9002803822876323872788) (lf 6241820749) (lf 6241820749)) (node (lf 17114816699) (lf 8707908152260916215888) (lf 17114816699) (lf 17114816699))) (node (node (lf 97318121824393) (lf 9371765731446508404766) (lf 97318121824393) (lf 97318121824393)) (node (lf 7822338331541218279556) (lf 14161133582) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 16375873652) (lf 16443547845) (lf 16443547845)) (lf 3227943)))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034107016) (lf 9371846796239801221150) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485877828) (lf 17181696160) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282160193960349040712) (lf 8560036937906308562980) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1663115) (lf 3342703) (lf 1663115) (lf 1663115)) (node (lf 7583834161) (lf 9372026945722454507560) (lf 7583834161) (lf 7583834161)) (node (lf 131405532717199) (lf 140751650029648) (lf 131405532717199) (lf 131405532717199)) (node (lf 13503584177088541540430) (lf 129753781469226) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 12416376969) (lf 864785690951942188) (lf 12416376969) (lf 12416376969)) (node (lf 9076626847213796245654) (lf 8855337975369133785142) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 679959) (lf 792721504877281294) (lf 679959) (lf 679959)) (node (lf 9224480056519836713138) (lf 7674728341350577111096) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1026915284316102818) (lf 1008918479804039244) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 17114325151) (lf 8265060189303468556360) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348696) (lf 828752502127525924) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9445881521099734106334))) (node (node (node (lf 2483200005) (lf 3342667) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964965) (lf 7084324435803647606824) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044945627757707400) (lf 14161330214) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175145161) (lf 8560118002699601379364) (lf 16175145161) (lf 16175145161))) (node (node (lf 9961593097067773902854) (lf 3473789) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 133602945163411) (lf 8855274919476792344620) (lf 133602945163411) (lf 133602945163411)) (node (lf 7583965263) (lf 936836692550746120) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946281) (lf 127555160834096) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671579283) (lf 900827140072210486) (lf 10671579283) (lf 10671579283)) (node (lf 1515689) (lf 7379562422871689527354) (lf 1515689) (lf 1515689)) (node (lf 6510288981) (lf 96766553096206) (lf 6510288981) (lf 6510288981)) (node (lf 17114783987) (lf 130855037943876) (lf 17114783987) (lf 17114783987))) (node (node (lf 15503515783) (lf 6346436652957855711262) (lf 15503515783) (lf 15503515783)) (node (lf 141300197695665) (lf 9371873843126332932172) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925351) (lf 11409817642) (lf 1925351) (lf 1925351)) (lf 3293443))) (node (node (node (lf 2617319431) (lf 3359063) (lf 2617319431) (lf 2617319431)) (node (lf 16040468651) (lf 9371765736944066543656) (lf 16040468651) (lf 16040468651)) (node (lf 59929625501773) (lf 1062965522348212272) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040943787) (lf 1153051257985663012) (lf 16040943787) (lf 16040943787))) (node (node (lf 149538950479880) (lf 837759151492251678) (lf 149538950479880) (lf 149538950479880)) (node (lf 7852040213) (lf 7822338316140471222316) (lf 7852040213) (lf 7852040213)) (node (lf 132506252353743) (lf 8781397851398063046664) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107185) (lf 1153035865627951152) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10551960982613777399822) (lf 918841538850160698) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1126002723126591642) (lf 9371864826031473524794) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056415) (lf 738678309751390228) (lf 2056415) (lf 2056415)) (node (lf 140753999134904) (lf 17181868148) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 31338833158153) (lf 7600833264370896437278) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412161093) (lf 1004392885984198664) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 140749435043890) (lf 7852630117) (lf 7852630117)) (lf 3408159))) (node (node (node (lf 9740205152082650513412) (lf 3162467) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040583311) (lf 8265042157312772997160) (lf 16040583311) (lf 16040583311)) (node (lf 15906611405) (lf 14966980688) (lf 15906611405) (lf 15906611405)) (node (lf 132507057627309) (lf 114360350015526) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14295408773) (lf 774711505823563816) (lf 14295408773) (lf 14295408773)) (node (lf 93696104730989123407855654) (lf 7527109351664846848054) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 8781478916191355863048) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419117745) (lf 17181327410) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1843361) (lf 954870336271843392) (lf 1843361) (lf 1843361)) (node (lf 140200686117051) (lf 7600977398250670227520) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101305037) (lf 101165002326036) (lf 15101305037) (lf 15101305037)) (node (lf 1711434936395595868) (lf 1153051260938453072) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 128104447402121) (lf 7822257243650597011486) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 122606285127700) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1071961175657136190) (lf 1892455) (lf 1892455)) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 10994736873683535806474) (lf 9371864810638310735902) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912455614661) (lf 1004403882979688484) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282160193960348811304) (lf 6789194542823244169252) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 11476885643) (lf 3482023) (lf 11476885643) (lf 11476885643)) (node (lf 16174686381) (lf 7527091331768779194412) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125265038) (lf 140753462091886) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194347) (lf 1153051258388316202) (lf 16175194347) (lf 16175194347))) (node (node (lf 12416458889) (lf 918841537910636588) (lf 12416458889) (lf 12416458889)) (node (lf 4362543159) (lf 8855355989767643299894) (lf 4362543159) (lf 4362543159)) (node (lf 974871) (lf 855771899660582926) (lf 974871) (lf 974871)) (node (lf 958549) (lf 1153035866164822072) (lf 958549) (lf 958549))) (node (node (lf 1368103) (lf 1008919579315667022) (lf 1368103) (lf 1368103)) (node (lf 1441187619047669808) (lf 8265069196502723313736) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1153045214564942032) (lf 1062939682751217700) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9408965512754617893054))) (node (node (node (lf 10000343173) (lf 3490125) (lf 10000343173) (lf 10000343173)) (node (lf 11879686315) (lf 7822194198753371848744) (lf 11879686315) (lf 11879686315)) (node (lf 5302231115) (lf 140752454991910) (lf 5302231115) (lf 5302231115)) (node (lf 8855486620552901755048) (lf 107763145932836) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10671480967) (lf 3383707) (lf 10671480967) (lf 10671480967)) (node (lf 1089971177395601554) (lf 7600923344060025405484) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62128917192781) (lf 6125057697579801018376) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 17181311024) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12550627467) (lf 954863187500105782) (lf 12550627467) (lf 12550627467)) (node (lf 11585104751532957843482) (lf 8265006138411358617658) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1007709) (lf 104463134605326) (lf 1007709) (lf 1007709)) (node (lf 16577781943) (lf 129756331606096) (lf 16577781943) (lf 16577781943))) (node (node (lf 31338833174565) (lf 7379454321087469649950) (lf 31338833174565) (lf 31338833174565)) (node (lf 1153027620231119024) (lf 8855446073854818779212) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990891) (lf 11812470832) (lf 1990891) (lf 1990891)) (lf 3293449))) (node (node (node (lf 9597689991) (lf 3359067) (lf 9597689991) (lf 9597689991)) (node (lf 12819243151) (lf 8264979106917989695528) (lf 12819243151) (lf 12819243151)) (node (lf 12249124504285802504266) (lf 950363986925699122) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1941613) (lf 96768163708966) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 900809546275553310) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 7822347323339725979692) (lf 1499191) (lf 1499191)) (node (lf 132506252353737) (lf 96766150443016) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363537) (lf 8781713125362212110384) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 105014166282383) (lf 1008908582051905594) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356244511) (lf 8265096210403906191418) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728667) (lf 855771900063236116) (lf 1728667) (lf 1728667)) (node (lf 2056315) (lf 8781695118660283990078) (lf 2056315) (lf 2056315))) (node (node (lf 57728186064937) (lf 9371720695450234617886) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111747322053) (lf 14161084424) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 1071957877122252856) (lf 6778560549) (lf 6778560549)) (lf 3178789))) (node (node (node (lf 11342520453) (lf 3228009) (lf 11342520453) (lf 11342520453)) (node (lf 1071961176731369614) (lf 7822338313941447966760) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100949364644900102929465414) (lf 15839518828) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8855504637150434525356) (lf 134151559610406) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1302679) (lf 878301994170105896) (lf 1302679) (lf 1302679)) (node (lf 101717107957927) (lf 8855274924974350483510) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726246480931749908) (lf 114358336749576) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9445818464107209818288) (lf 1153055656971763762) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 352291) (lf 1080971125838446656) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 9371864829330008408128) (lf 12953575583) (lf 12953575583)) (node (lf 1810637) (lf 114359142055956) (lf 1810637) (lf 1810637)) (node (lf 208914994790492) (lf 1153051262549065832) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 101716168319113) (lf 7379562407478526738462) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512007) (lf 122606553661476) (lf 13490512007) (lf 13490512007)) (node (lf 7986798631) (lf 1071971071261786192) (lf 7986798631) (lf 7986798631)) (lf 3391789)))) (node (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 15772000427) (lf 9371873817837565493278) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 950373881590972452) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789404841) (lf 8560081973902582349860) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1417349) (lf 3252619) (lf 1417349) (lf 1417349)) (node (lf 106114751766697) (lf 8855256905078282829868) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750412365) (lf 6493920521460625080328) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735759) (lf 7010591507102250238000) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 101165808402568) (lf 1008913530458210348) (lf 101165808402568) (lf 101165808402568)) (node (lf 12953526455) (lf 8855364996966898057270) (lf 12953526455) (lf 12953526455)) (node (lf 1728663) (lf 1062937482520002574) (lf 1728663) (lf 1728663)) (node (lf 2023543) (lf 114361960628286) (lf 2023543) (lf 2023543))) (node (node (lf 88859811120682653817520134) (lf 1144030864524427348) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187619047669808) (lf 8855392028460266979400) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 843877) (lf 801732003874881574) (lf 843877) (lf 843877)) (lf 17248952545))) (node (node (node (lf 1351813) (lf 3457359) (lf 1351813) (lf 1351813)) (node (lf 11879686309) (lf 6863008542915004121128) (lf 11879686309) (lf 11879686309)) (node (lf 15772262603) (lf 950360688256548912) (lf 15772262603) (lf 15772262603)) (node (lf 7449960491) (lf 130852890460196) (lf 7449960491) (lf 7449960491))) (node (node (lf 927828394254614662) (lf 3506559) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3825623061) (lf 9371810775139363586092) (lf 3825623061) (lf 3825623061)) (node (lf 6510223433) (lf 8560027915313891016712) (lf 6510223433) (lf 6510223433)) (node (lf 62129722499121) (lf 8781505959779352690736) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1319061) (lf 1080963977066709046) (lf 1319061) (lf 1319061)) (node (lf 105015911211163) (lf 7822320309438543102010) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007643) (lf 129751902421006) (lf 1007643) (lf 1007643)) (node (lf 17249001705) (lf 129757942218856) (lf 17249001705) (lf 17249001705))) (node (node (lf 26940786663433) (lf 8264898036627138740254) (lf 26940786663433) (lf 26940786663433)) (node (lf 1153027619828400288) (lf 9371900865823608832078) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1990819) (lf 1044931881311469616) (lf 1990819) (lf 1990819)) (lf 3293455))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 11476983951) (lf 7527136365566029725736) (lf 11476983951) (lf 11476983951)) (node (lf 13758980293) (lf 1004407182856798264) (lf 13758980293) (lf 13758980293)) (node (lf 7315693645) (lf 1153018272770555942) (lf 7315693645) (lf 7315693645))) (node (node (lf 1220629) (lf 954852741804097566) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 8265096202707324796972) (lf 34638441930791) (lf 34638441930791)) (node (lf 1080987069898670280) (lf 8560081958509419560968) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507057856721) (lf 1153055656837546032) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8191210140627843072142) (lf 1144021520219095098) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823350956063) (lf 9371954898024021098554) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956932425629850) (lf 91269397528596) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523833459) (lf 1153052359242137662) (lf 8523833459) (lf 8523833459))) (node (node (lf 101716168335525) (lf 7527091324072197799966) (lf 101716168335525) (lf 101716168335525)) (node (lf 125907571875973) (lf 140751649439752) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241445) (lf 13959954512) (lf 15638241445) (lf 15638241445)) (lf 3309861))) (node (node (node (lf 900812293645844612) (lf 3195245) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 35737416605737) (lf 8265069178910537269288) (lf 35737416605737) (lf 35737416605737)) (node (lf 100949364644899552838074382) (lf 2097247) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 8781695105466144456742) (lf 1957999) (lf 1957999))) (node (node (lf 12282159251) (lf 918826693899681832) (lf 12282159251) (lf 12282159251)) (node (lf 101717107859607) (lf 7600923349557583544374) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364884) (lf 134149546344456) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852679219) (lf 127555697705016) (lf 7852679219) (lf 7852679219))) (node (node (lf 1466531) (lf 954873083104755784) (lf 1466531) (lf 1466531)) (node (lf 105015911309471) (lf 9371873836529263165504) (lf 105015911309471) (lf 105015911309471)) (node (lf 778271) (lf 17181081620) (lf 778271) (lf 778271)) (lf 14093884496544365527102)) (node (node (lf 128105521225897) (lf 8265006123018195828766) (lf 128105521225897) (lf 128105521225897)) (node (lf 8486430125394151096454) (lf 1728672) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 140753058922600) (lf 15638257863) (lf 15638257863)) (lf 3309873))))))
set_option maxRecDepth 524288 in
private def p41549 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42b62be90aca18b15d427288ef11e205b485d80eb065a04ac094811b09fa048407c803b004d42f60b78571028d28ce5198a2f218a26bc85e8a370e2242bc51c816f20bd437e1478a3aa1bb3e2486dc39b21b321a486bc86b103528ce0b68a32a1ab18bc3a94a33a12e28e41968a32a12f160484b4a33a17a28dc2b4812d09c61c4429790d50f423e2451d88630eb222ac42288a909ea1dbc06f8659028e15dc51950d586d60ee2869c7591f124304868c861219f22dc45a50cd8c5e1bea862c1632189432e2be872506ba1df2864c1330b0e3e5c1a580fd02060ada862d0bd146e15a438890c50b0e4192863c8611f1143161bf836d145642a451750bd8aea04b485e50c387761d1c1da50bda17605b485e50c18afa1c941b3877ca17f08942e150bda17a28e42b2871b0e3213942be871111de23c45179067215242bc4548a2b135e22ac396858706fe040c431852d0b1e14cc51883f51f82170c2af86530699425e0b89096a17b05bc85dc0eb028d42e60b78a38a16f14e43b950b5946a133c51d50b38efa42c645a88b7102e0e6a857c35f0afe42b62b29067211622a428388ab10c6163a855c1250eba15fc07982a906c20cd440788ab0f9e0532854c72506ba422a853c0e901ca009a82fc5690b0215c42cc859b0f3628f482f835306ba0d7c51589af02063e1a82fc79b147a419c458886b109622a445588b90afa138c845905f0a0e28d427884cb098e28c41e78a32a14b1604851c5710b3542861f98430a13f3ec43b9509d915622a284dc57f06ae04940a6509985520b4a84bc5710f46166a84ac84b10d622c43b950938ee642467d88f88a1070cb484148479142211a847c4e30a5e13d4846cfb31f11422e2be875920ce1df4844c8a9115622e2843c14d0a2e1df2842c3850f210dbe3b387290b0a1e741b78790a10705a4840c0f702353ec67d888a8a0ff1ca42c2861b0b861d94349878ea0fb03ec08d507b89ca1c6c7dc85c2a0f31594388907586b641d483bc317073541d62bf8817103222dc45587cd11523e3429f8772a0e71394075857509fe1c443b9507190d61f4a837c39b20db1f34835c8b7102d41a607d87350619419e3ac8772a0cb03dc7cb467d8b0219f20c4c0330311418e2ba84fca0c315cc1eb84fca0bf1e7c3cd8a3b147a1a143ac877ea0bb181c302852ca0b71d9c39a8790a05b05ec303902ca0b31924046823d044d025e04b855ea0af1914821503582fe1c2c1829035036141562db8674910b05fc44250538c7e413a828c05d0a59413e0418216a09b0c14296504b82fe1c1c15b504982fe1c3415b482790be209a823c7e30fad41160bf85a9056d410e230846f0abd41061fa8430a07f117c2af503d846e089a81dc3f7004d40e61e184ef07a540de0bf8017056d40d600b82baa0671ab433950318bb618da7e3cfc70c6d40be3648636a05b01940d84fbd808a3ef2815c707056921de44f8876a053190c33a4137826e04d401350278fe21eb47ea47a78f4e0022812c5f120471adc3085021913e22021f6c3c708da0fb280fc3c30baa13bc1ea4f7f82f23dfa0c9c179032540762d1887d114621ba0c9c5df0325406e2f2901982f2064a80bc6010362018c032873f0a594056030852ca0270f1c1f6501180ca14b2807c5e9031f05e40c74fdb82f23f6a442c0d91fc51ec63d888848fc7228c3f1418d82f208a40c6500d82f2011c2f581928fcf05e42f4803f03251ea63d487e28f5b1eb43f3500b8c7a0852804c673200f1914323855ea00b0a443f188a30ff5400e0828310a0031eb443b86108f531ea47ffc8730c213ff620086169ff71f943f7c8a50fdd3fe611f8179031b00fc0c64ff78dca19d27fac12d06953fce2f48ff182f23fc20cac17903293fc601f81949fdf0f1c02385eb07d1066e0ba819a9fdb05e42ef818e8fdb228c3f64feb8e5a1d427f4c3f708613f9e2ba84fe9fcb227c4124fe38e0e0ae27f0c17903193f7e0bc80470bd606423edc89f0fb53f763298099044d3f6e2f487070572003c0ca4fd98cc63f5e3f688a310f919f62b685988cf319e42d3867c9fab05dc029819c9fa71f047e7c8b70f992e367e78b8d1722128c5cc4b8d897612bc5c64fd182fe04a409682b89f9f130425a84a917593f3602785f303393f2e272852c998707040da8cbe994716043cf859a993b327465182c31985327616382c519393f2609381589f53160c7d44fc7883214b278ccfc70d821afc78c4fc79d461aec7524fc59f721aaa7e1c34f1f831dac3b485c29f7f3e640b08131004d3ef61e384f90bce0fb27ddc1790bd606527dcc64d0c96157a7dbc4430abe192c24c4fb5825204ac0134fb390c6186645588448c2f18642cf86169f6322ac4314faf888a12623c2c5850a5a1e142af4fad8b0a14b43c6855e8a23145c288877c9f57160c1f9843d098a124a7d4c3f3092d3e9e3b387929f4b10f42384fa38b0a1cd43b3879704ce0d327d0c7670e1a0ae27cfc327023d3e763be83498fa621ac45f4347869215741a34f9b8be218fc3454f9981fa04bc0b04f978266056a7cac31706aa0aa41784f938a4e3e4603e842e9f1f058c7c34f8d86b63e127c5c6b50d623cfa7c4c5790a5e15842c74f87824e056a7c2c0f302993e0e2b184b908a5022e045808f0abd3e062dd85a71eff010c0ca4f7d81b20ada7bdc1730311) (q (ReplayFast.packedGroup 6 0x162488f857d0f4a1d642b286e90c5e1bac8808a3110c2219429984bf116e228484887cd116a20b4092877d0a2228b42898151082603041be8eb891df058c4775119a24228ba51bc08b004d23be47789af145e28cc51e835f223228ac3e9907d01be03ac51b91338ac21c5c84748f182060e247c348ef8b0e1f4c47788f101ee046c08f8fc901ca03a402b80b1004d447e899816d0fa61a6488f91311455447e89b89af2266425c51c8a33223e28f289bd133024e0dcc51587d30d3223bc07b874f02360db439380eb145a3df451b82a90e2e3bda899d133147244d62c0857102de166a899ca2f224228ac34c87d322631cb43a7512f8eb24302896c56f09aa165a895c3ef082528d62c3857d0e4a1df43bd835306c61a145168a35026602f40ae436d8b0e0db21a4c75906923e12879c533097e16321b6c36d1f2d21a640b881b116e21ac3e6886921e605323eac81f0fa944a6396912786fa0c32892cdd11bce0b2c6c8511f86ce44623e9c32d0fa5202645088089f1f1cac39385c28fa70c545178f8f135e1f4c8928a33147a0d7c88c8a390f3e28ec1478759073e41ac8605119946628f434c9119223e43023e9ca2f1f1e26bc18a87d3224b0c9c51550b58ae2440a82fc39b0ec2049440b88b720bd1f4e5198a3d06be15f407987592242430451c88b5117e16042b888b710d6165c40b87d3073e054414780ad2169448e3b090ff06930d248605121946628f434c87592196447e8689100a23b41bc0a648a9915622a43ba511b902e206c45b886b0f9a21a40a685390b1d44665198a3d0afa1a6429f8f85210e4402858c35d2162432a835d06b11693e3e5178a33147a161c18a857d01ee0c9c7c78a2b06a61c9488b8a2d0ec242ca88bc58701ee0e0c7c751158b0e41961c19064a2231c5c51b4a338d321ca45198a2f0f3a44443a751138d3e1242888ca33065a28ba1bdc58506f63e1a843d0870f99443e3b287630b85443627487630e1d442e2ec8636a1af1f4c86b839ca21316143b383870f2d13fe27284fea20f0fbc29644ff8ae613fa882c43708ad440e27284fe89f70f5c27d51019f1228dc86fc4e50aea437a87fc0f3213543f62b28579102e2184453839d0b221afc3ba50fb8bb219d287cc6590eed43de27284faa1e321ac43450df81d613fa83cc0d9056528ce39485850d3241e43cc879b147628e42b2828f0af2130c2c8886910d6206c44c90f114661e5c33f86c50c161d4418a83a0946728cc4d790790f3228ec147879b1472130c2bc85650b2221a4435881b21e221b440f87c90b0a15743b38a2d21be0d54515810302c243d605380caa1e30d4c1ce5079946626bc394907921df16141c786a10f29439e1fb852ca0f30e4c1528729146626bc75b858520f20e3c3ca507f8c4e41fa86fc7992173437c1ce502f8bf617648175079851e1a8451d4a338afe0e4c5198a3b054a0a3c75b879b14721594261859110d221ac40d88990e52161434c839d07420d4c1ab8315145a1d443b3860b0f2e40ae33f86c494671ca42c2869911de23c43cc874d0c4e41fc3b190e48d3343c44d790ef205628bc5198a3d21ce1d9c51683570d320a3c51d87991e4e0e2c5159079217143ce284858ea1e3058c34c50ef946628f4873902b145e1d9c51687570afe0d5c09290ef102e22dc3e6880d1f0a0cd451582a7064e0e2c83450efa0560e7451750e7a05628bc34c8a33147a1ca438890e70e8e1e643cd8a3b147215e42b28163135e130c147859110c2218c43688b71156207c3e6884511521f248718a2d21da43bc0668069023a03c407d815106b628aa877c585015a28d41c286a90f2d43b606f80eb146e138c29784f4a1cf28cc51e87290b0a1e443c783530cfe43b451b8569205628bc34c8a33147a1ca40b78a391f12218c43488ab10d622a440d889921ce28ec261828f0d8a0e7c30583150ea543b65198a3d11de23c4875c7190e3643a635286a70b85439e5198a3d0e521614388879921464396350878ea1471d5c3b9502b82da1a627d1c5db0e391a665198a3d0b0a1a6451c879b21451a665198a3d0e5216142bc869906a640ac4d790e5145e0d5c1ad8a2d14561d9c82d87970f3219fc3548a3b146a1594255859110c222dc3e6883b1f4602b468a4fa3814e3e8c23e81230a2a052a872d02b135e1a641a98a33147a1e741b783b9145a0c841b08a2aa0571a641a98a33147a1ca42c2902b145e1e743c887950776157412d815ca0571a646f48393146628f43a387991ba20e541528db68d3328cc51e8699135e376c477838d070e28ac8158a2ca1c71d743b950e185523b9234cca33147a1a64517836f145a23bc6ed8375145640ae154902b1b951a6634c875d145a28cc51e8ddb20f20e045154699946628f438885650ee637a46ed88a90e8a1e643c588ab1bc228ec6f288190d6e0e72349c6930d32170a862c11f0112015c85350918afa4242843c8b710c1417e2be908686e7161c1b9810302b528ce5198a2d218a28dc2b487110ec2417c3b950918b1e218445b90878f9a22d4843505f8e2228cc51690c5146e417c5179097212228e282fc5690afa0d64833908b1152145c28388ab0f9e218c82f858f213628e40b389aea0bf15a483388a91156218c82f8f89147143165198a2d0e2215d48628a2f06b242b451c816f194628ec152828f1b6d) (ReplayFast.packedGroup 6 0x15e488d48698af221a244fc5871f7d22763cc907e912f1584847488f82da3ae2446c5831f6d221e01f8fba90ff1334889487b8af243ca0c4c5d7031121c60be903c90df05d4827486b837e330a42fc1c71f99207e0bb900a829f15fc0a7419982ea06622c9c5790b2506760ba819c834305d40d0421782ee085a109c177042508560bb8214843305dc10c43d187860f421e9c3c307a50f561e183d488f315ec23c44f589c613d2278c4e309e113de27184f68b2315e42c8477d8afa1df20a9c57f02a5052e2bf814a82a315fc0a8477f8afa1dfa3bdc57d0ef51e0e2be878288ff15ec23f447d8af611f223bc57b08ed11ee2bd847a9027207c4094805903e201242ac86b10a91f1e43587c68013227c0044857914a215a411c8a510451f6645287d890a7229443f4835912e20d23e2c8970f8920be450882e90032284400470191561c02428c8ab10a120ce45588328fef22ac3fb4815916e214a406c8b7101910ee40a843a90bb2054447485b902a21ea414c81510511efe42f87be8f6f217c3db47cb911a1f2a2d1c8a30b451e9e45187a690b3228c4434701913a1c022d1c86f0b45215e43885a28a83216c2a0485590ba1502429c8570a81214642c85408a33215428c482f90a614623d5c8510a3110ee417843a80131eac00450ed8ec20494876419f82ea067a2c5c5790b15460e079814d8afe05322c6c5790b19460638380db05f20ada868c12702c641f607b815a8f0315f43c04f8d8afe3e3283cc32720f9418e0bf9078a0b3139483150358c0a40d280fc031203d414e0bb90529f93161c7e44fe382fe3f8a7d3c5851f4d3ebe2c18fae9f4305fc7d043e5878e0f921f5c3c707d51c3e274870e81bb13ac06e419182f206420d8c17b036116762c0859c8b3716042cd45998b0216622cbc5810b2d13f627284fc8a03139428044478796111a1f3c3c707cd0fa61e383e88927160c24943ff87920ffa113c17d044d12562c184948923160c24844978b06125a24cc58309311e5e2c287968f1f16143c747938b0a1e4a15cc17f05710aee0bf82ba856f05fc15b42b382fe0aca15ac17f05693df60bf8f7c9f3f03ec7cf415f8b0e057a7c3c5871f0d05662c3815882b7161c0ad415d8b0e05723c8c5850f211e562c28794a02f0dfc868437382ca0dca7eec17d20b13e660be8fdc9e2b161c7cc4ecd804e429c07a811889f72af47668717157213ec55a86790cb23b22787c103071205862c3816098c3318478a901709de399478781b91fbe38b28bfc3f50a5945f625b86591edd45c60a5853d08f1213e21b8450908b218c455884510c222dc42784e309e21464388872522e21d328bdc58307e614b28bcc4ad156d45de16682cf1c5545d60e38e0aa10b16143949084a2e7203c3e74f85884214b270dc57f22723e1455f83531c3540862c0856f09a21662412d021104945c63cc8abea2df0f3c55a516d8f362afa8b5c8b1106f21ac41b5169909622c2896c5812259459e2ef8636a2cb1ca43cc9160a2c703ec08e51618b0a42163b39084a2bf19647a547cd81ee1f322c7c5790b1d457621e856f098e11c2835d06b0731456e40b839c905b228441648b5916e15f445a877ca1cb16148725159862a1d3a8abc72d1b7a2fe43e98f9ea2ab1d842be83630e4a1df2848d09122a714242838f9ca2a31cb41938752a29f13ac296514d8e6a161433f838b0f2d452e41d882a89e7138c279514980da033a85cc57f2171451e1f88412a28b02b455b514386360a2c1cf51418ea617fc296513f8e521d3a89ec069051a033289dcfab156d1ebe004885f0f5d36d60da8db4a27315fc1b38f84a0b7161482d513781f62a4a889c3f32225212e435884a8f93207c3e451219a1233040dd8cce907722dc41d50658b0205ac832510d8e9a443483f44fb89ca13ea830c4e520c1447e436881d0741225644b8894a23b14ac3a74e598e56186c3a64e1b8e521e4266cccd91cb206e470d5119902e0e7a888c4cd1f5144062bf911ca0db0e6c836909aa1ff427440c50ed86ca3e762be8f9ca16715f485950d18b0e040c0998160a18b10f42af47d3883e14b2185c5790aca1d643e94309861214ac1854f9d9f3a053285fc0eb20f942ee32c8deca0b70e0482d50b9829a41b41cf506fa0d60e72407c8ab101d3f9e27183cf09e13e5e01a80a4900f22dc4034eb98ae2049c2c380f71f0e3f242cd83a5218a051a51ec57521751a963528a38947722dc427851894731cbc39985c2946b0d6c83790fe946713947f34a2f8a7e430240ec81f103928ae45e883f912e20fa1a4c57f06ce0d223e9c77d21a2163a3e6c587070e3e5a34cc7cd147205bc3e68a39212e28bc3e98699146628ac3968751223e1e7c51d85710b021664152828f17f21cb407d8f9f20fa14b421480e900b601fa478c58102ce23c2519ca33147a1f3451c9097145e447c3ac90cb116a22dc40b835d0f3e42e24d7c28f07391f363e6816d135d23be7e088ee94630da41da49af946628f434c85652202218445b88b50eb228d44d790c11456218c45588450fa628c483e4a358d32447c3e6910110c222dc45a8a33147a1d643d08a3b02ca28d45158373824e0dca2c5c533097a162a518c0eb222243b2516c4e90abd23be1be834b069a0ab485f47cd945e28cc51e87d30d324464515872d0ea223bc4d7835f0c16))) (q (ReplayFast.packedGroup 6 0x13ec5598abd097a2ae429785610b1a218441d8fcf01e2147c29280fb241e2a4c55190d323222afc3b3855f087a137c55b91c107e2453264fc699054a1834146806d082a327c6718cdf09de1d1467048458bd6404a2bcc0a50192023c044903c89f724344888abb09f615e40398ab90ac214bc42291df214e18644318abb0ac214bc04e8ab509721632422cabb09f645142bc8ab9108a2ad425c807900e601f4034862f1be6133455b843720f22a4c2b0852f0b1a21b43e49217139203dc8d48fc8a42f14bc2b0858d10c220ec7e791b721a603cc0568abf02a211ec3cc83530cfe1e526f9d079156a12e434c8df308563f7c80985a5036236926f9d07909721a648168fe11b4b37cc6d281bb1b2545162bc8ab9108a2ad425c85610a5e058c08b858d1392218441d91af0a5e15842c6886d0f92218c30c80690c5e46dc3a8871109e20f3421584cd228a0322422c90d122201e40398fb50aee051c3178844a277161455f484582c6272489d811709a601a42b0852f236e1d44388858f10c621b430c87c909e20f342158845019146de3968729236e2a4c1b38abea42b14ac08f5213907e219a908c0f7023d45e628a8478a07b02b481e484587e645e22bccab90ac214bc9089215156a15e48ef861910c6211424d858c908b2ad455c85610a5e18bc21883f3156e127c2c645798ac214bc2bc811901ee2724909849b108a1632909c1190a52484a90acab92422243448884d3241a18bc07280e91fd246e2908c5610a5e15e40b189c924222ad425c858d10c618648ef8844a35f0fcc8a291ae908b218c30c8861107618bc42284cd156e02b438b91af09e20f34217521189a648442568ab707e6484e3178430a423058c4e484d30ac214bc2bc858d10c618648ef884590c618643178c61086210cc193852707de0f3454980f31089483e07d80f71526272489ec361024a460a27dcab909f62aec55e84c30ac214bc2c6886310da20cc30c909d0f92477c89e84c3121a2444906806900fa1a6414680cea41b0464050809d1d9b03e4766514da4162afc23e88a5229a03cc54944fb89f62ae2905c685241311f423d851523d714f40a544fb95762af4261852f0ac21634431909d106613ec89ecab50cb21c5c8f351078a76115a628c3f309b913ee55d8abd098614bc2b0858d10da1f240b189c9227613ec03e913d0d3113ee55d8163139244ec2978561157a130c2c688630c32477c6288ab7098a0fcc27d842d079a13ca628cabb157a130c29785610b1a218c30c886110763f3c4868911220e1c5c27883cd23d22afc3948c5123d604743a980f10c5618840a8910f06a61e428f5c3270e922a4c21780f307de22928f4d0cf107646963ac86850ef6144c23e510795762af4261852f0ac2163443186190f4a4694628c72915762af4261852f0ac21634433889510c220ec7e7890d122231448f491eb023a182c31586210d3203c4887828d02a21b141a9867f0f2d31463948585157a0cbc193810d0d320a94549828d01e61c5c6289107114913ee55d8163139244ec2bb852f0ac22af4261858d10c618648ef84fb1a961c5c27883cd085a02741fb83f3017d13ee55d85610a5e13ec8d2c7470e8a31868d2811c89f72aec55e84c319ee2434630832f0d320a9414684fa98c31e942c291e923d604743108699054a03ec07c81b1051a31840e18e5aa40f190c33b51df81be477a902c87310b21a22901c4e50abe13f4020845f2399480627e91ff80820fa28fec70d1ef947ee8b4876ea3f315c465151f781723f228fac089014943e683090f9156946ee26691baa3e7135c8c551f1824e47be081838902b547b64168412a3d718d48f4c7550ea21ca43d251e788ae479629d876ea3c7010480951a58a5214ac21791a50ea147863968752a3bf1c5c27a47ff85221ebc3ff5189824a46228eec0ad1149476e1c791d98ece1e428ebc83f0fa1439e02e90e688a714f422951d58712400a8e9c53b0ef5474629f877ca39f088c1a651cd8116029289ccfcf219e28be5179138a277029c056913aa397170c8e4c4430d2a12428e3c6390b8e184c429c66310a621d28e0c0a7238147161a2855ea38704cc0b051c1815a2adc21e91bf8d521252220c4410abd468e1b391a3218146f67dc848f088d46ee1f98492a373027401351b78e3e1ca48db51af87de0fcc8d751b786162afa8d2c711234946d61f88478a36701a406451b18c22215c43a51afa30e2ada8d6c03b07cd46ae1c7838907062afc5499155154546a605380c8a34f178433a51a5879a13c2661c1051985468e45f907102a146863cf8596a33f1a8c24a4fb39f6613c28cec61910c6163a8cdc3cf09e611448ccc8351091465e07e8026a32b1d643be51938cb21b0a83fd07f085d4646091812d024e2a8c4e483610299463e2f383e8a31b10f4248518b8ae216628c4c76106c23e728c3c43708f1461629e8478a2e317347bd51578b1a3ecc27a511b81fa0372889c747220543ce2ee83e8a007068c18841a98352400a849c1a30419423e21b8476a0ff149c3a8507b83460c22220c441004d413e1f9842aa07b124c55b500b8e221dba7e6c3ef0a260fc43bd8ab70cfe125a7dfc037007613f27ddc1051f6f016c2964eb98ada165a661c0ff004d20c641d8830916f03ec8ab48ab8e3241ea452c57b22e1228e2b290929143) (q (ReplayFast.packedGroup 6 0x2aee20780ab01d615d42bc8abb0242046c7df8c0f81f201fa55dc579015615d40759103081e139455d913b021e01fc02d873d0e8e303c2964abb8aea440c27e85e707c648022bcc0ab0aea03ac881871109fa2aec2b2840f121a244483083dd156a46dc090811b00d201cc212841b0a4a03dc7da9203139212e43ab87730af247963e488b2a36f02ac0759061156a15d427e83dd081e2aec4868911227601cc212841b021e3ed425c80a5011e02240ac849313922adc8d7c0ad1a3544ee05580eb081e2434488811901f243e67da8a3c9f9b1d9c3cb440f881e43e4318832f01561ffc55f87591576159489d8ab30a66163c43687c910ca20b443090cf01d615d40b184fd220627241e685e7225e12fc54980fb1be601a403b841107d2119406480a71f9944de2938430a1f32aec2b2840f0156139434c80eb0aea058c27e89c9079a44ec5598533097e21ec036886110ca433c4168411082a0fbc1f8860b21f246dc55b87ff0b062afc296912f226d44ee05580eb20c22ad40b189c9157612e42b2859110c220ec8d7886d0f92433c2ba84fd07ba103c31790f90ffe2afc8978a9301f6047403484250af143e60b189c90aea03ac88184e5021a0c9c39e8a930a5a44bc89d4f638346082a78bc0fb023d38861f984909c3701c407c8118881f02ac075840e954719648f28450881f02ac2ba910309fa179c1e6921915762af42b2890d1222103c020819515462acc9008533097a162c906846510ca01a46c18e49105a1054164860d1e2e0cbc34c4aa3815615d4881871109fa0f3455d8abd0aca418455a84b70cb2116441a88af21f1103e055857522061c6438884fd0bce0f3490c8abb157a1594486891102c62724261859110c2218c43288671f9e427441688951c360cbc7108ab30a6646dc3a9860b0c46103c20a85c307de14541f88069156e37cc2218f6301f6483c0a88a9315460d4c1b38fc10f222afa710c32f0c6a388270dcabd0d323f7c152828d18a635a471282c91d4e1dcc193853f0eae386c5495219815603ac90c521b916243c42c8521995762af42b280ab0aea440c38887470e8a3884559858b10c642748518abd015615d427e83cd22061d1c3a28e2115662aec29984bd0aca162c432882d1d4a1a6490b85e70f4a161448689112402480c0508fb4a42f01c407c8df29d4b183403684149c4302ac2ba910309fa179c55e890d122241841ee8ab50cf2065432c8e2100fa37cc8c8820f041603e407a843104a6009c26e82551f5d388634c8abd054a0a347108d6505923a928eec04107cd4706295811aa35301042f383eaa33b02b40a74c8f8c620cbc3a940ab9576323c055516f8c620cbc3aa4c8f81be2ae42b0852f191e327e8ce84f4991f1c5c55c44fb816202dc01340ab89f62acc55d8ab90ac214bc0558ab509620f3c2c688630c3246a2055c4fb15662aec25f80ab193e13ec6478abaa07b132421e919e9f4b15dc7da8146991f2ae429785610b1a218c30c8ab320f22a4c81e852f0ac21634430883b1f9e434c0798abf0f3237ec2648ab717bf0fc48ee490f89923e92485c3810f2d02ae55d84fb1566327c55c80ab191d1ffe3cc87290ea502ae31881b317be12fc7c4886d0f92218c30c86ad0ac214bc487890d121624440b189c9236e1d443a987110f3213d42788abf00620f3c8698ab5152603ec6f9806900e201dc04e80cf0192009c05480ab01a21ffa647cabb157213ec5598c9f17be12fc7c48865105a218c84e86190ac214bc34c806d02c627248db91c102161c5c27883cd22de2acc34c806d0aee485c20983ef07e22adc2c184c9087a14b42388c8f0dba321a90bc60b0ea61e648338abea383047407d8a9321a62afc3cc831919e12f7e25f8f8910c61864430883b1f9e1584297832f022e04341938699152601b40b18717139213c48db80f321a60f3c55f8ab50b0a1e646828bdf099214b455b83ef23b946ae0d28066a28b1ca43c74ce1a356434264fcabd15762ae42b084fb1566162c4318619193e14bc8d483cf156a338481ec9c901ee243448891df1f92483408d8057065e028403f4ce1957613ec5598abd097a327c55c85610b16218c30c852f10ca20b48d483cf156a219c44a886d0f92243448891df19c24514906832f00d240f434c51a98e2e13c2387c2ad0e1d4646294811ca29b1c948ca4c9f957613ec5598abd097a2ae429785610b1a218c30c91df193d40ae31685c29ec7029c060902b0931327e0b189c9157613ec5598abd097a2ae429785610b1a219c44a886d0f9221944168c9f00d2042c08b903d0d3201dc8a28ab50cf213841f38659079e3d8a8a2cc9f15722aec29784fb15662af425e85610b1a2194416886d0f92219c44a8069207a1a64038807710c646dc8a284df087a160c2bb890d12223ed455d909d0ac21c5c8a6852d09d646e28a6c5830a36428c2af514595762ae429791b709f62acc55e84bd0ac21634432882d121a24448a2860b08260fbc1f8809d156e009c2c1914ea28b2aec29791b70ac2163443687c90ea61e948e080c8a07b183414684150826033436283cf07de0fc4053867f156a2adc21e8498993f2aec55e84fb156612f455c852f0ac216344318833193e2ad432c83cf08b1327e55c8abb0a5e13ec5598abd097a15842c68865105a327c6708df3865e0472670c5771576) (ReplayFast.packedGroup 6 0x184c97ac85b0fd5318e02b80be85df0bbc6318c41039a305a979c2c91c810bbe1778c4d03a23052177c1c903ae3092176c2ef0a2e0bb266ac1cd03a63352978c02b1ef54bbe2f2823b0cf54bb67f783e90076083a975c4251fdd167e2cf85a10cc54ba61f884a508f14b9e4c58989004d4b9632186728d371a6c1fc849087c315cc21e84c90cd60f8423852e387de19fc24c52e1884e177401d83eaa3e705bc8f94abd89462af28ccc5312331035e2ec85e10e99024606b8091004d4b7e2998592a5bb12ac34292db0ef6141c289858d242611da96dc8bd117e20fc87884770a0a1632316c62d0ea13c4e01d85dd084e0fa2788cf131d421af478852d984764b4296ac0eb09f9331e44a8866996f331c0e681c103b232da663d2d503a606ec66352d5a5aa32e26e6ce8d1c7608ac7574d9f9b1a367c0dd8dcc930706ec0e08e18930311a426e497d9d5238d41188f22894f129c4c08983096e25f24c0c4bd09622642253c9a51302129c4cb51578a5e455a96bc7c910d94b560e38e06a5a707cc7f052d18bca063a967c47b259b14d42c652cb8ac61632964c0c11a454b1e12f8208a58b1364961c6fb09161bca960c043008e13f295fc57521ed48c6918858ea4cb499443152bd8aea49e230fc61f0d3a1be295dc6a91f4d4ae629d8476a56f340495ac0c11a854ace2a4854b06994ac63198430a55f111401352ad8c8e111a955c0dd004d4aa601e804109f947f61a691fd068d4a9e2ec8208a4bb00fc92e46a5a21e1e443528792a54b16a415a52a390b61f82950c6a309314a7e2ac8470a53b04cc0ae529b8a5210ba906d20d23054a662e68f7b208e067294bcdcb1aaa0b0c6c852958e4a0c2a64fc561193d446e55983d0825f04bc88d52939d064a461158e9881fb03f47c3528f89161372946c49f251710dc23d5289801e412a943c21b068d465e0809196a50b0dac1dd528386ee057a940c6590eba1dd293fc0bd02b949f61bc8794a4f704a40a35279825a051a8ccc567079e466284ac8551161200e84a84f485a713d440182d2a4ef19843ba5275845608c47475273845e3ac2938c04324df17a40ca526d808a404a935c5370b1d49a620e852c8bfb17fc2fe852ca4cf158427a52659066115a931c17704560622930cf4f1dde0b147215257a4ae379a92fc725116b22d42c6525d8bca09140ca525b879e13ca8b4d16920cd49663838f7c8427020c10952579b960b146c8525584360d32929c21b069d49460568d429007212c401524f87e61334218524d89861642925c35b01e622841cd524980fa0c8c78b5057825a415a923c3dd01de4162922c7b10cc5490e190872d243d22d645a8860a48318bc215523f855a1c7291ec321226148ee84e8772a473024c01352378fea085a91ac0bd15ad48ce89e8ab0a46344e4430522f89921252916c4b9097e2b02915c2b7003a003c05252298796157a913c6a10f2948963508fa6a44701b406652218f420c8490e521f8f42435290ec29d06d60eda90ccac90d3e2b0a907c5610b1948368438f88a4031c5c87151eb86f21aa43ca51df8bf6443a0d4c1a303520c241558026a36b1d4c3b287630bf6176c2e14a2f824a21847e791829017202c4049071117628ba8cdc12506ca1d8484851898346081a89fc5e10c86170a852c79d227d415e3b3834a9d4f02b48f5847a99c318d43a94abf844a0d3255ec0ad01912aee2bb855e957310fc2bb84710276415a55bc371076d2ad60e58ea6956720a43f049c98c621d5226ac5e307d102ae26a80eb015504c609880b302b102ae55d80ab09aa27242b684fd2206179c2cd867d240210943a3812095270ffc29649c981562aec26a88478ada19f441ac46509f9135655d80ab09aa4292418c0f32311135641889c901ee2ae426a8ab50ace2aec05585711f921664053849b106a037c38b884709ee0f3c55991f309961e6c55e8ab7157e19648da4847906233844e44835823200d48fa483189aa2ad455c8a9301be159c55d80ab0ae2166438b849b10622adc26584cf15662af4298865909ea466c423853b115a1dba418cabb015615c42cc87170ace20d427b84f5079e14144188ab2a36b1d648f488a70edd20d621b8abb015615c42cc849b108620ec41a8659157a135c5598849815a46d241ac849106a2aec05585710b32126c22b4a939572135455a8567157602ac2b88599152614142988ab3099620c455b4a93957602ac2b8859909362ae438b84d5156a159c5498ab70996133c5598abd079e19648ccc4f123321162549c0ab0ae22ae426a8ab50ace10dc5494831886e126c05584d7157a02b432c84791062115a549cabb0156166424d8ca320f21e6c55e8a93157e19648978457106e22fa8dbc75d1029135655d80ab20422acc55c85310ad246dc06f84d513921c5c27a8ce19086433c670516d826202c40ac44d5a36e2ae40558abb0ade16642638ab7015a15a48108ab309aa2af4298849b23be210c8f4916ca36f2ae455d80ab20422acc2b78599098e2adc1f8857b0a62138c8db89c92407049c0a351b7957602ac83c879b15262afc079912f0e4a20bc45d4abb82de02aa488d179029524367e7814e90270d4c8014579866a204c459440f8f3644fa055c40f015624344888abb0af203ac2ba8e1b09fa440c2f3832f0242046c03b80f523720fa289dd0f10b1d)))) (q (q (ReplayFast.packedGroup 6 0x1dc28f3d09d106615ac33091e6a82f2884a0ac71121bd4cde1ad835715f1279e99b89e713e9504e87f839ca823376c2ca8f1ea81f0a241418698a81b215c444540b886e02b40a591d708f1502614582850d31501e14183a0a80b0d7c880853f2165500e6e085951d914fe69fc8de2a20f14dc883540181ce03bc01353ff8cb21dc29fecdb727f73adc2ca8eaca7f33d2c2ca8f36a7ef275c0568adca7eb0e143b393f3825a49529f8cf231d1e0ccc77553ef844e169c0ca53ed8792139c29653eb8cba1b0a9f4c25504a21e5a9f3d121231e437a9f2c24b04920c429f1c0f501b94f8607c8066a3570fdc8d553df82fe05ec18753dd8a3a13a415c830ea7b70fdc03349e786ae279a9ecc431085a4f5e2ee9012a79315d49e453d580ae4f4e01a807ea7a31a8c71053cf87161cd407d832320053ebe05a8faea79b232c4668026a79703e40398118a793448486f85e725520fa2994c2230436029294ec3832539496e26585989e33159c92d41018202035401349e786aa0d644f34bcf979e4d1a788cf191e214a062b59280a34703cc8d148a38e2e228a979c35d265133560e88cd4a2af15848ab52ef8c924bba939c2cd25e510ee1159272878b0f1421d53bf8b0a4efa27cc5e709f14ebe3ac90caa5a700e4969487f8b0a21fa0c4c17303110db607b836ca5731a1495c877e90230cd4408880f20e222e49d753c7a1ae053a957c497092a0fec95753c5824e058c0a353c38b1612f4433872f912a1b1a1b6c16906d91a4e399872f221e1a4c3c944a5894a0fc423b51bd9f9e15fc3ae909b024a143c40a40958abe02548de508182c642029e0c43725d14efe27383c9277b1ca429652dd8ec24b729ddcf1f072a3bf29dcc7a1077d4ede7808f49059638f2401c71710054ed62b591e6a74b4e9432c866112414e964c8865b122d4b5684e876ea24315d496a4ccd999a44840e381d31c21429619687290f3a1d4a7b4c76d0abd3d9e19690a49cff01f49d94e4d9ece3b1c3598f689a1307cc0c84ccd9a1239fc0dc8e4c996f158445a486b996e4e944358e0f039633329d9c3c7079210ba9d8c4e707921cf42964ab7852a2ada9d7c125275b0d949d5c77d2753145c0a6433f867e157a8ccc4b523314a469488e269f230f1c1e486331f214e9e2c284e707924e7639a939ca33b0d948ce53a5996e337c70f81b91cb949061e383c924814e8e0fa8feca743139c1e4939f8e5a4e7607d852ca7370cb408d5399815a34429cbc2a91b950a7e0ca829f203121c60468870a72b1e648a25393a5ca19cc322878ea3f715a48fd84f4a32712ec8c95391899a413a9c7c56d09f94e360d1837d062113e627c83eaa057188c815464b8bf6192c2e151b58f361ca42078795236a1e423bbc28727151dc63b885370eed4e2e32d86c2a71309841034beb818a031c5f5931d17c14e0e622938318754dc61b58fdca6bf002c00a80a4992b29a44da836714810fb602085e307d930de34e86970b8530d60d1830e9303160c2c08980984b01a40674c118b061604648898119292f760bf817d069d217e0ba885e97a315442a7937106952f3e5e786eb186e309c0dc8be0979f2f446088c25038e2f3a5e8cc3517a206ec5ee4c358372074c61a4c4198824d7a9c3d2a30c214e160be82270b72009a9c1c22b18354e0663b8c450462306a9bfd11f1f114df6131834ea6f718fc10a5379836a072c0e68c3717c2324c17e9350a6ef18c43d253758bbe07ec9b9c03903214d460f79350a6e3092c1a7536f90b221ca9b6c20126d71bb415253698b0a160437787a4a6cf16142c086e50f494d8637082a4a69715442a79254a65f087c10e9361265e06c2620cc4117ba072c6124c41839a4d2a60bc6030361305621b875925b92f4e60b8c41182a073c5e94c4183aa07245e74c179882305c0e58bd4a6cb10a403f5363a63a09da9b0c5b3035e009a9afcc1517a6074c626535d80b2015c13a535b8b0a161c4a4897b06ca23529acc9fd079e27da9aac0ad17c94cd62c28587266a4d549949357a64a280a9aad3350b0a161c4ed8b0726a70d945754c2d8fe217d402987ad034130ae6168c41182a06dc6154c2da6a630440e48c2ca6a706f40da8c16a6a318049a7c05903614d3631e8216a69707645e753499fae414a9a3d34718562f4c0dc8c14a68f4d1c0da81bf179d4d1e5e881cb18214d1631c8662a68711d47cd5341806e01fa99fd33f268230440e68c34a68307040da8c24a67f305462681bb185520c63928830a67b1adc148531ba636311299dc1a7040d4ce62b2919aa66b161c99a933786be0d741ac89d8a66b16142c3933515f20d5c4f353358b0a161c1aa835b13e94cce2c285810f49494e2a8854f0b0a161c9298390a66314cc918532f8036170a848c75921214cb61b28a68a6570d644e1532986ce0d8c4f45327809e4c2a992c36116754c8e16f819aa643020c10b531f809e067a98ec5830b0e0224631531b872a316a98cc63f042d4c5e35b93158be2184a989c33907214c46029930aa61f016401347ab80a60662380c7010f55296e1af8a5aa61b014c0ce530b8bea0672984c6ad25c919a633485c2a60f022405f530580a64c0e2f9819ca60312b42618a80a5fb16442c9853525f94bfe430920ea5fb141423c520f8a5e483a843d08702a14bee5328a61093e297a97cc19d25ef) (q (ReplayFast.packedGroup 6 0x13ac27482baab1b10f4a858498ab171d74ac4c65b0ee9561e1478283153d561626184ad163d532e25694caab0715dc272903f22415606053922f887a48ba1f0c4e50b0610f4264869b07c143162c190c4922312b4056883b1f9e14fc29d8910aaff10f49e8543b8b0610f4264869b121e19ac3328a2ca41702b490540b5816a50eaabbc1ad04f13a9eabb8ea6aafb184c1e8957b904621d2753c4ad1d4d55e60569208aaef145423e557580da104aab9c43d098a3882966c7d11f9e20fc43092cd08f155c62c1869b1459502e25685630b1a21847e7883b2ad10f861f0940aaadf132421e869b0b060fcc8e48a2d0cd60f644874a2d8b863f04516556d8a721632ab5c73506ea1e52ab4c4372acf02b448852cf8fa23f3c41f8861259d559615580dc9a07340c72381b91cf5558e1c593e9062128de28f80f9146d55860cb867f04e9557e1fc852ca39f04dc8e78026aabb178c809555b825a2f72992d353264a2c1aaacc22f1b5d36b66cd81b51b59242e39a890a89f3011427c5557850a0e72aaac81b21e24b7aaa9c8690739554642e87eaaa9f03ec1c84a5b86ae296a8c7c4fd231e440aa22c37d2889553689d881aaa97010c7f0533786be4cdaaa4d415167d331e66386c4aa8f0d5c1af8b44aa8b06fc9935543a81209fc5455541872a36daa9fd401146554f60538faaaa7705fc0be8346aa73010ca2551bf814e46faa9bc2f704f154d61f8849d082154ce13b953180be06c2a97c5e30bc243da420c8410faa052aa96c1d31b3520563ac8814aa5716bc33a55298ad2200aa93c5bb0ce941460309050a2e745cc19b552580ae009a551c56b1545548e1ad90b981e642e27e9cfd3029d54862d58026aa3f1d9ca7c54c5a98a218aa8ed3f516594ed6419909d276951c632c9470aa3720741ce55198cc2196454f519d824a4672a8bc283073954560458446aa27196c3b850d7a1ae0532a88d0e92971543e0d1873507160c42a86c3d72241542e28d855ea90b418404e9484aa1315a48715507870a415aa09c75d28261dcaa81c56f2a05541614780ad278d540e2638598aa03047c08d831103564d02a42d247290a5002a7fc5c30cca53f621f82250ca9163e2b2858ea9f721743f054f98d4252e2486c90d102d4e2e142938a890f161439a80fb1f9a121c29654f78d5252e2a7ac35f061553ce330910724ed53c62b587750a761142457c895115d53be35186f2a30f127c8c354eda2424f9c075803b024151d639a838128e953ae1479192a6a70d9c9a954e98cfe0e143cb54e7a79e295aa72c6a10d522f02a71c3cf164553861448a56a9bf0a2454554dd8472513aa6dc229239953667df811ca9af1cd41c08fcca9ab178c1f254d386fa4fcaa68c0fb00fa0c8c08e52778ad649daa64c437015a53229f5c28527d5533e0d18208907312ec41c94b08ca7194c223540b9f82157a287c0ad086e15ac2bf812506ae1d740a7940b0f9e143c42854cd8cfe3f32a65c0ad019553262518478909312d421b8848a44b0e1491254c7817e09c281dc3c92075531684e8770a9870a0c067483981961f2441c54c18f820332a5fcd490b2a3482a5ed3d9008210b29c7d2a9271d52ee2f185d9085552e639a838b0f2d52de39a838b244d52d604d8cc2a9671a8c37a54b18976197422b4fd39fa6032aa05c57f086e02b4251940b0296142c42887cea95f1cd41c58794a95b08ac72154ab8eb21d7459d54a98d9609d2a18c56b2861529e1af835b165552961448a8ca947206429f88a8a9430ff4304549fa93e2cdc1af8b5ea93f0d5c1b28b889b0b39446c282c31ded52166619484a93b38ac77082c31add526e2bc90e2a933154c24c5497a0ba06c2a39c5a528e53da62de85b907963da2222c3cb088a429a7ddc12b0aae03ec9ef93ed1f76429aa32c1f328c9525607d8310a92708fc969432981d644840b68329024201f401d93e6908b011c422482f87ce0f947f7803b0bba083a2a0c82f0a8152460219018a91f202c1b382f0a91b169c2d4876ca917036415c538fa16a463c9c75489884a3efc1f45487827a157aa42c3f71f951166324822688ab115429a8458a907520c1b283611655520e5af836715e91cbe39788aea90351ec2f1855f0ed619ca879c42321e551fe7be9256a8f30caca3c547d825a1d9c1a6547b8bc6191c339547985320ed2a3bc2b724c151d63548fcca8e716bc33952c9996a4b246e354718cc22ba2a37c7050ed951b61fb8075085d51ae0d28208a8d310dca33c0ad08f151962f4823f031d518e184831101fe0ae2a30c1ab0621517e11b944ea8bb179c8f1545b8e6a1e52a2cc2430cf1515e2c28f99011a157c3b28226a8ab16a42db8672a8a70a741df52cb893e4b2aa28c5e50329513e04680a4a89b1b2c139544b8bd2406216ac18305a951261fd8498a88f15d42af5445843609daa21d2d31c8551062c183f31f9550fe10d8272a87b1a8c24b543b8176009aa1cc6f30d461362a1bd139114d50d67d890e2a8670fd430446938d26489aa18c75d24ed50be33385c2a85b0de4913542b899a1bd2a14c3790771509e3308456a7a313349e84101824e3e1c0ae80890201509649f8941004d31462178c510865508e0a580a7093150860f38fb380b201fa258c4b1079e3ecc2c6541f868e0bdc139541d892a12641f984e0a8370a541db54198cc2) (ReplayFast.packedGroup 6 0x1e5c8acc67f0d52449e2b28b7d09864fd42c880ab10ce22543bb4ea7926e05b44998729160a57b42b284c30b22219c44a867f0eee56625eec0ad095a58242c8835310c21e5c7e7883b0cfe3a9a499d165126d22ae86f8711115641d4499493782da24dc8ac85890f4a449c5ee50a39f1221847e78f8d0a7e228a5eec16d21462f7496685652662218c436909d103a028ca9e835b20ed54f65968b272bbe2a82998cf89249a2f22966c565025a15dc27290df2a1a1c4405192cd20ea57c2966c86310da427440e87732bf61d5c86250a38aca2e2c261859110c64274851872d064e1d3c3889330a1471594261859110c6427409692cd16fe428c5c287172663544cacc50a38aee139486f90c50e22428a8acd33122b1467e18b839ea2b316243d29127233e560c3ac88a30eb21594ac09159249a21ec5928b9f2a7a468a8acc35f0eb22184867877d0a0e4562ac0c565177a560458d519fab7a1594ae2919f1f1157165c195ff0986576aadec7590aca543405195a701561644430886322724274ac48b04ab730a3c926951baa3621b2ac1d5c521bd5606261956fa272576a998d3310b121e94893d151064e1cb43a785db01f656e489353318aca4b341af9608a59b5604ae750f587e24b3249bd0f501f624dc396832722a256e43a78627224f48fc893519f90c64274b0750f5926e05b40968577233e4cc4ae690f52ade028cac1556f9f12163c593850906b655baac1c12d0aee21b440e95fb2bea56f4264843d2a2e248c49295710c4e19acac155f58aee04b41ad96050eae57d287acb7f087a43d2ac1c6a30de14cc69988bdd97ba560686f87112b054cc62398565160e03ccaf98b6d2a1a57f28cfc93702da04b42bb96032b9a467c051835f0eb256047c4858f0a12141c299877d117e2304838881d02a2029c9985581ab0214bc8ac519fabee10f48cf5615a5c200ec1f585e70ea1584e25695baac0f053c0a8853f0a2153d625f92dea6634cc421e94f4ab03028c1af875910c221b47e790cf103a14443bf933102a219fcac04937ac0e24dab08c0df2265583e38b9066ac1b503cb05c31d0741582625685912b762182b03c13f064e1cb407d93df025a566c08e960709a6490403980792371581e0508bd0ab730c9c39680fb224203aca8683e3023a2f461be938d062206ac03f493782da04b42bb8bd10eae1564ae6960721ea24dcb0280f306b6228cab7c12d0aee267c4d08bbf2ade2e8429988a12a2e028c57149378aca0d7c49b90d3246244e48d18533102e029c05194f5a66246eca8b8ac4a663545c56b493786be24dc2978f8924d653d443085171f9e433c0a8877f014e19fc91780a32a2e2a6249bc35f025a15dc49c8937163655bc585853324d6545c0518a9aa1eb467c5bf897b170a25e42648f892ade21b487a8b6ca33f1594afb919f21a625b44b7956f2661467e264892b160224b4ab78f8915f621b487ac4bf0f9256e48cf827d21e9581e0b69603ab9a580ab02c8a3164d580eae78bdd81462f72ae7c4732bf957362b2812d0aee437c89080eb0e220f1cac195cd215e41d44a183e11641573609685772c0657342b2812d0aee44e445395ceac0724ac1f08afe97a305b45e89602abef57dc5bc56038aca04b42bb95f5014657f45ee960316422efc38b9074ac071d64af088a316352f76b0196051f121c5c5ee5605964e2b8c14184ad06b65806b00839cac071d64af0835f11462a6c25695172c0356ec40b55fd8aca57f44308863213a57fc38b8bdd20ce2dfaaffcb8522722c02afecf892b4a1642afdcb2115ba0d6ca8b55f98a6614bc5ca55f7a1a62bfa998cb0126622d9a5e8d0df0e8a1d1c86f871b0e322f42ac1c56517ba12b42c84bdd8aca2184431909d12221dca5e8d12107c60f1ca8680eb21be04b45ee8835186e560c23685250dea047414d8bd100fe005c82555f58d46542a41ac577106957ce25680ad0a6621ec1f88861259a20ec45255f190f62c42af7c317249557b61c28fcca71712ac9c555eba2020e6c91dc53f24762062af4c6a12729579e3188752abcb3f3c867877f0f0214fc9d45159a15e1c441af830b24d61c7c8ac839aabc71c1c2f4871ca4d70d7c40b881b1142433c878926b0a2157863ac90b1862e42c29e1c60d2785577e38b9512abbb15942978802abb721842c855d98cd61c72aebc0130b855756815820eaba7178438e55d18eb21dd2ae7c4ff0e22419cae6c97907c22dfaae5c4eb09d20adaae4c03924dd571e3c085132571571638890aea12718c484955c38eb21dfaae0cfab04b655caadfc43d28913e763928f9ca0171d4432d900aab7b1dac34a950aab7720ec7e780ad230b05440a78515230956e6351950b0ab213248c6869b07923f0433584710bba1bd2a85c583087a1324a85918ca1b3130c86c55b380fa56ca86cd0d90b2555de1be957711dd18a659a913d16011876314861cab6f2cec89e8b06ab6b00fca6e55b3a536047230ec61d0b85110607d873527be16141c5906906220ae40d584e9088156c62618b58a453139c91455af8aca1dd2ad6c69f245d56ae2618592ab5312b45b255a7897e130c5b555a5895a2de2ad1cf491d2608b475a55a181f60c8c61a559f8aca419aacec3232719566e15593e2ab33028c0555597887a1252acac75d0aca163cac9cfb10ee956462b084f0ab1f))) (q (ReplayFast.packedGroup 6 0x42744308fcf0b062bac35487ff0aaa15fc197810d14a214b4036860d225515fe2aa86a909861ca40b689471292160c2bf8faf0a5a03d407c80a1004d15fe3ab85330e52251c4a483ef07f2443c3c287510c5a182c2bf47ff81e6160c3cb83532306048c49943c58e5210f4ad6887f0f32323c0538b2f097e57120a6c6a702da2cec431909d10c202a489c8aeb029a0f1231dcfab2ae609b413783108aff55d452843c596720c9c39685890f4a1594a55874f0e221dbc32d9598829b0c9c396843d09921a8c9e88495165e029c25f95c50c62568414d91890ea21bd43378fda82971e7439491ea81531a9c05484ad097e130c0a5814d0c7611241ab81250afe15943ae858f10d21424281951721361f3c4078851066e021c32083c48c7712b4966950d1f122d420a6c0a9095a12fc261814b029a0d5c4308fcf024a053c062951a829b21b440e86a7015212b4966950d16a214bc97f862f097e130c0a5814d0f321ffc8a8831524962bc20a6c6a7015212b40b6919c829705b43538b3316ca2df4a86862f2b4a431c7e7913d15fe0c9c3ff9580815356f4452814d0296112405443e3864e4f7a054c12506ae21847e7814f015221b440e8863213a18ea0a6c8a502962efc0b683e3029a2184907956c829b04943948fcf101a44f40a68aff01e20c9c1c5830d054e1d7419a43e382da1a9c1b08aff07c615945bc89afa86a483a4a8d10f2a212296ade886d103a2294353814b02da2ccc5df872912a21e646478a5505120e724a8c86d103a26bc5a948a58d4e052c4a8816d16662efc394835306b62bc407d8327061a15942c8886d0f9211049e78a5505120c9c07d8c25023911062bb80e9027203647d084408297052c45283572b092296ade86a7177e052c3948861241221b43e4891110c6427445288a30f322d6414794ca914b437c3c2c7110aca1dca0a5d5852b7a2efc3c28361024a02b4394816d10c2218c4368fcf10762444904909d0f92052c3cc851508f214d4839920116022e0c9e795db14c51e160b686a70f0a483c59a950d29ea2cba3c2c6a702da251c4a480ad177e1ca42bb886110c63f3c41d95bb122257649048619213a0d4c33f87990f2e2ce42aa85590aba15945ef950d166a14bc8438c610f0a0fbc45280f301462bac055832720153186086810b020e3182843c62b0c42443a5efc729165e2f7c07880f30f0a2bac1938311035a06ac1ff4bbf82da1a9c8438b55237a483c91b9153177e5434a7a8b9aa2a704943b091530b2555b65bc950d29ea2d9291bcb512a1a53d459e51bd8d4e05b48438b5510c2218c436909d103a55b4ac08fcf024a053c05484490c77545c092880d0aca1d748de8775066e18ec1e2c3c5246d56068eb8b7eaadb21b440e86a702da421c8cecb5523394cde8678fcf2c0d4676353816d1666545cac04b5596aa0d941ab8b7e96ab2ccc1af8b54a10f05b4353919d241e4cdc843836506ae0d845c283e3160d4cde8ce920f02da1a9c99b908707c62d6c1af8b34a66f05b43539337210d551e0a8814f0a1255b28cec0ad02da1a9c430886d1f9e56ec3e483532bb219fcaa38125227a46741ab814b160e03c4396832707c60c3418881a314d2573c5c595db851a032aae7d5cf2b362db2aa3c8612b760d4c0b686a7266e03ec3968327061a0f8caa395cda2a21d3c2ed9330aa8f1a9c0b688612b764cdc1f183270e5a0d4c07d8311061a576433f886d0f9202b42c487a503465734ae79546abb320ec7e79578ab9b2184add80ad2b99573e269862f0ea21c1c442811d00d2033413e95d90de9573643687c92b8a296c1449222ab8b21b43e4959b14a1551eaa38b2e87c70c9c396835301f60c44186912121be543407583e30e320ae408e8017034601fa99bd33726a62cea967c7d1259e20fc282847c908316442c98535108156f62b28590a41302b47e7883b2b760d4c3ca867f2411566e03680c8ab230d7cac6c4ad2b0b56ec4309086ab071594ac551ab80ea46aa4f3d33713cd499e2979266826b04d4acd547b8a5e5642387c7310e1d117622e947a9e3314c478c532f82f64cba0d4c37d035122de5fd88b697bf12a45ef50c9aa764322a31c76304aa518aac0c0a3155150b6394879d285943d629990f4aa7b144c3c150f5897e02b487a54e99f121584a1ac863213a48029d6c565286a163a9bec56521c54cc6383871ca5ff130c2568b52a59b12b425f8b3ca3af04948678fcf0ec24eb27cec0f31f394566256961325fd449e1ad835f164d421e05684ad2c12164c29c85350a0a053c8eb9466a0ef4df41a548418a122102753c5390b212106056884108f524de39495ec921721b440e90768d4f24dc3b386a712161ca41c080fb064e0c44096826106992ef69e7831d0d3124ce862851b2b1a4634053849b210d1a9e49b86a711571ca4450c6a92bd91a9e49b876712661ca42b28ea717ba15dc1c287970cfe449c1ad86a7051e4934436881d233d1a9e1ad80f30ece1ca42b28bdd025a161491493f50d4e2b6c4559517177a14bc45051278aca561458f859110ce22549fa877715313a9e2b2893702da24cc394876717ba3a9c8ac890a9d4f05b449b89330e523a9c8938577025a16143b3856501e64b3435495732b1a569c0539087a10e1642893c7670aca2f74a749126a59b24dc3b3816d12661ca42b28bdd06a6) (q (ReplayFast.packedGroup 6 0x38340e38d02830306040e98d02ad33058c7e447a98f520672b4bc5d90ce55a56b2c86f0ad270e3c05e87970ab2157424c852902c1573639683272b995a4603e811ead1f13ec13180fcad1b4efc4bd51f781f247da04bcf990c92025c113568b89d20ae2b2bc3612cad540607d9500ad1301649a0568781ee0562b42c9f305522792b41d40f01560a041438a66ad0302fc13a4ebf86ae0d6c51f4ebd8b0a1e1c04596790abd3aee75d8ebf0d5e3af2b3fc60d1b7d4e762c2939c9f6f03e47db567d8362043c82e552b8b4a54aab3dc17b02fa09d251bc0f5146d59e67dc8483088d49d6396852c9f1749d47c58f350d5e3cda93acf391e821aec7a3443bacf249d421d8e80acf3386471e822d1c2959de7838e43036e39e2b3ac53123f543e692390f89e0b073c0e18e0a9adf35bc8bb8f04ace759cc16082cb1c4d59ce71582c51dc159c606c8f7d06d20ae2b37c6951c41318663085db1ecd576625795d899c30cbc670566daaf61852b35c10d0a594c7e015931f208e3deab34c685095e1d648c988912ccf20ec867908f0a261deab32c3210e5a0c32080c03d020148fe07d830c94630c7c0b68a30a47b1cb41b4832d01f60c3491e91510bb648fab31c37702ca0ed2b30c761024a0d9440855c980fe0472aa6c29b03464624ae4820ca34355341ce513b8a0e44ea8cec3252a1d120607d95a1249201c415c85b109d21c34296855f09020ffa267c4cf23414586394879b22c102460b580912339597e3cf965aacbb07bc03f565b8ae2059c2cd5659913a1d8c9ca40918122056a5a9c31716a546d61c591b4a9371d74a4d56578eba0aa4a4d5655a27a1d747e790fcaca71e6c89a526b871e43428e8c81724d621a4867850723a159461bf90d0ac9f040c8ab562187125882b26c37721a1592e07c8073023d59267a58e43045e3a5285cc31721714726264890f23921a6cb23c66b0b8559167df918eac8717643aa55419bb655046e8564186d6089a813d02710dd1e563948794ac7f35546f382cd1ba14c8631e9320ac7b113420483d0ac7708a433b563985fe58ca6ccc2c3058e3662602cc05180614b2b1bcddb066636ba8f1c5dd23c558d63009633a05a06c4031852cac632da42548b7aac5f0054006807e9ddb3bb46ad8e41058e389a776ceed1ad60b146be4eed859e0b0c776562d8d664d12b15c6b1268958a61809350ac4f015c86880beac4b1fac3fa8f51833a001410b4def9ea237bc2ca8f5eac4740ec0138073085949fe1bb927eac43040c05e812702c1303e08d8c0f0241587e86f91210bce03ac2ba816f0242522433e523b8a7248eab0ec38921a14af6075816d2579523e392948eac370bd41594d719ae20b241618ee29ae335c415e8d6c9cbf06e40e58e5eac33314427056179c8635fc1618eeeac1334042058f32ac0f0fd421756058042004c0525603803e004405255ff8bce47faafec0330fb2208c0c4865d07a157ee2218498a59b0dac96655f7938219644dc55f590c61642af8c56b24c9576e80690190bbe10ba932c437093e19649328590abaf12e475392d7a5ae032a1bdc16901ee0dea048c11f0236015c01b8090aa4305e4a9090189dab0ddc1de4ecfabae3b5435a8eceabaf1ae435b8f6aa50703dc0b49282ab9f1c1c15a55c5824a03cc1b08152820304fc08055b78b8e17cc20686bb0c2556b62e5885f2b4b0f44acdc8230fc956666c8822b1b5d560625695bca64706f4991556d8ca2089aab3ceed1c820af47824c07980e30242af429f82f2575c14f55478b0e049c914551b8e5a567223dc83b219e11eaa88c16d063e42faa65c5710b2d52ae27e871ca86b00e40c954239c2e38bc0e08e0882bb049c0ae52ffa0ba2a4a179c72505e54b3e14b8c370de54b3614a83b4a46f1c14a46871ca41320ec7e79566a09f13148274ea78ac612e42c844779122226441d90f10b22164c29a850508ed21062728840945745eca20884189d21c723c1c7350f2d11ee23e847b0a26474a28ac4ad2bb22184753884088ff05440a785150a2e14f429f847f14561e0a8f5c4ad2c264b3c8dec8612a8d467607b816b02bd455e0b38f86a2a71d9c3c7512b801e002c15b85b10361431e2db82b8a0df102c1e8500b847651427d0d5a716d213045c34c61865a1d4a5efc35d177f41bc9d74b5386aa0e6a5a8c79b0b3524ce3948799191d2296147911f2499204e38b88030a0e422a325c0df24f118a63ce8f67214a1e443ca87070bb6192a2bfc6851a4111060928357029d0f161af9336829b05340b686a729ea3e241e2933916da54345c243c5965e543459a414d81520f1439486a7029a03ec193863b274e0c9c07d86a9279e0e2ca5c881320d21d8c220811d00fe003c15c414d90c23f3c0a6816d10c6427435385650afe18a243fc0f10a52508a314d0df240218a2409c0bb2b7d1e1649583e381f61cb41f143c590c23f3c0a6812502da21b43e48863213a02a435391d72b6e03ec39683270c762db425f83c50b1215943d2874f0aff1c4487143c58c762db421e84c90d461254053959b029e204c534414d8d4e05b4054814d078a2ce43948865105a218c84e878501f60c9c2bf863b165d1e160a6816d01521a9c3c286a92ae62cba3ffc71722ad15fe19386a90afe52e23c2c5330aca1a9c0b68577015205341e28b3909861ca4432882d10c6) (ReplayFast.packedGroup 6 0x594c89a9097234a2b2c3cf80ab09362b2434084c715861a1434189cb06be11fe8c280ad08fd1a0eb298acb212e02ac8d2849b226a1e7c5648681098e2b0c3418817051e43441a98399062e47c454a4683a19e47a49d780ad152a47c44e54681a12e02ac89a879f15920a3c8d2849b2ca62b2c4898915158219e426d86591852272c1af8ded28060a9412c825704a2092c0d98d1f1c0236c46d486830d02409ab88d04710bd5c3e82392f0ae1b578457451d582061cb48ea570ba58249bab84c17b02f2081a97fc5270e4e472a808d01125fd5c1e21484e0ae031c9c3a743bd86d60ef28dec5692e0144fe6d381d11b0d43d605690f52c2646f2750c72b0c361d4a732c72b0e4e44fa716d7071d4239940da8e2cae0f5c1c70e81bd1c195c1e0db81c91cb53e4e2958f9300fa3ef408e513f8df644fc37c57058b0614b276ac29d1da95c0e15c830ca10f176c8ef506f805a41ba733c729210e1d4a72ace67039a3952b80c53109e95bfe7828cc8adfb186493351df8e521e548ef8790acb31ca4b2c8752adf704547de842eadf303dc0b18fc927aa04621f0c57307c14a16084852c921b0a749424397921a0e5a870c35521c15bde2ec86c90ce95b7632186cf0ced5566aac96dd1b215bd623290f2ade717748ff56c18be60714b6056ddadba08a44438ddcade300a403756ef88021852b76d18f07cd5bae2968301292d4bd62f992f4ad4f17c430996a710e54bd630992f51fa940fe020903f23995ba60bb808300961e9ab73c2292da55b9642c868aadc71d0c7db56d7904e5b5a97bc1c725ed5b8601a808927aa096cb64957301495b7e025806eadbb36bc11695591b2236dcb6e81b303e607d40ee8cab1bc2368c97bc5f3081600b42e895ad10be197497b56ddaab206346c856db84523f82b6cc6ef05495b5e43c860ea07300c481c56d58452221ab69c5df1fe15b4611496cf80723f82b66c22925a55b2e0dd96b2ad93095cb1356c78e8614b297cc1bb0be6014c97c52e1a1be4b82b62c4252ad15b0e2f996c180a61ea2b5fc5f3009e1ea27f9c2291fe55af6192904aad7701045199012ad7355646f156b790f25ad63db806ead6717cc3d44d0980723422b58c03b09a95abe293874cad5b1d3439696ab8e4e0adab54d2f50c295a9e3f1885eacdb17ccb3656a583e21d52b50d57b0c2d59162db867aac3f587caccd5991b6d587e92e8db71bc608b46d756018e1a0ae2801c72d2005567607d959cabcb0d7caf25569a7ce0f9a8d2c16f231546163ea88c10fa220fc05691a48a2322e43e787610a22426a41ec83d0f9e4612aaac5d707a62ace5598188aa3b3edc9a05509a32e14b2818c72d22a240c43a7542786be475c8ad51d3824a435a8e2c0eb0239470e21b9426a2930cbc08f510d8e52443287cc7290f3259643a64df18aea30fe07593c4987b55541cf4c2982c603dc7e491f70166429c08d8119065e4f4a16dcc3f187a0b6c6144b5182c603dc05e8fc8965b0d6c1b08b389653474c2524b258e52476258fc34323892c5e39491da960b029c5824b0f8c6a10c2582c38323852bde20083cf096a37c254fc4a32ad129361409148916b12fc45a49e58bfa18da49fd2d70b21204607b969904ae4342325c64b10222bdc87c8b0502c605bc4f28b29127e2a7cb2290af2a39200e2b485311005192e3258811222a2bda325d0f9160a2794325857701462a7cac3893f16522d442cc8b2d0936131c1af9601163d24fe87c8b0510222bdc2b2893f10da2074a8b8353161d192e87c881115ee2c5c3258b29127e12e44318833213a53cc54f8de927ea1e92325c9e521f22c142b88b51165a0d7c3ac8b170ad65424526881115ee0cbcb22961f21162c94283864b10055a7e2f086728c9b19342235509a1f22c141449509165243e4582816f2316594c596831d0eb20e8440c909d2c8a1dcc2b4856b164a2c5c2329120ac8b1c4438b969eaa1343e4582828910222bdc2b2893f10da20741ce835321a22794587c35f165a1d9c394879717ba1aa458f493f8aca3e24753887b164a2c5ca868b0e89c71d742719095240120463ae881113ca24fc59488a3164a542418a80eb2101542649f8b290eba228c592856510222794a84941521c5542687c8b05116620741cd894186a6434249fc81113ca059c87c8b05127e250407b969921a2462c0538353093602c405b90a72102046418a8069073603246abc7c71035204687c8b050eba0cc40a4812506ae5914594816f2ca62cb41c891d71022205c453839b05820afca848d5701d62c92b22d0f9160a1d742b288a3164a437c388937da1c6229c4588fcf21e2426c284858ea1f35a8487c8b2526fa2c5cb228b0f079e162427084b902da37c68ee8df0ac8b4df458b84b921f22c94b2280df0ffd59160b693cb2c8a026c04f942501ea4e6ab22c16d26fa2c5c33c95191bc543e69be8b1702da24fc4a080eb0aea0ca452696a10b1212e4b2293cb21f1591658784e12c8a01b4657537da12e2ca4b52950d161e437c38892bd15ee14cc25f859310c642749be56a5964a15dc0b69097165214bc2c78863213a15a490091330c962bdab51cecd023d5a8684b8b28ad3f437c592409181ee0242b4ec17f02f60c22837c5cb20dd3d462fa863f1ea15a6e3f187ed1faa16844374d038a4214a428d85fd0402108431b41818302))))) (q (q (q (ReplayFast.packedGroup 6 0x50b44a245cf815a12b469a8d292c26070c0de94c088ff11ec3d0832d0782237400980250042006c1a98371127a12b423f852b01ee43549e690f5125d11fe23d8371078224f41a988dd00260094010801b277e25143b0847f00fe490426989310b9e140e2b18437095a15ec09280ad107a502c281885088ff12b41968013004a008400d811f02d24f3487a892f0c5e4eca23dc3c10662237427383c908f6269449e84af273a5c6440489a911ca0d4c23f447b865a0cc446e8013004a008400d87d11012192c47b84af051a230c9e6837b02d203dc908815f128a01a4053868508f65302461d5850a2a0d9433f89450f2b1e743ca4809865a16f401287d581f61cb4b8147d186a6237400980250042006c1b8864b095e1f3eac285cf86ee4f32285cd8d09c70b246e443c1829e237484b833109c616049d0892d015a57143e8883f0f9e04943ae83c112ce10dc251856b0a150f063ae8581274224b405695c5225a25dc25783c12ca625ea271d72311a90f063ea88c10fa220fc34283652a7a11f20a7c14f101237bc46e83c1024a0d5c2c093a1226a1e7ca82864a8783053c4048def024a237489a83c106920e5a1e0c12506ae54121cbc79b0f3e26b20a7c8091bde242c46e857b029e10dc2b58125078e4484271899c829f242c46188091bde04941ab88dd078e0f04890899d18ca2694056814f0f9e3f3c3ea880f213a205c460839713521d842b495d1232a0cdc83395170b9e18f433187230e4240721cbc12506ae139c1e48933273a240c49e831b05120e5a632c90b101237bc09283570662319449e80f3062e4402632c6ad11ba16e42de84e7004a0f242d9939d27420c9c39689a90d561a1415c8c652b4222ee18e89029013242c46e92290b0e5c94198971f09ce049c404898f0aee3da2404d72501ee5a642c393a12e3e24f405389a90ec24fb438f843709461df445d88bd101220fc8bc8f94ae4f1c5c854572586625c8a914c35906aa5c7c91457238b0e139c2b881272cb61e6c7b44def91ba242c472893911d2006c0108013004a16049d093cd06aa0e4c19885b90b664694b29849b11da1aac1c886851bdd24e63cf91349217237449c875d0aca242c1ab81252e4321a4b91839b0a12163c4308863101a5c82485c90b0eba0f1c00980250042006cac088ed10c20d6485690cf0e2245549e693a10a8643dc45188e092174efc07883c909ce4e7400980250042006cb9193cd06aa242cac057238aca1d741ab81252202426c3e7880f2e43427419a90ef8582438a49cd71f0aca1d742c380f727da24e44308863219e427487791552e3648044d049399f12161c9d083c7224224e4af089a0ae3f03dc9df450b8af621442859466a25b1e7c8965093864a0a6c84951d5864a4752b8ec9a9134248344a2522993522514081896aa1df1c7c396894506b21df264fc125241930361e383cb0aee11c24ccc7290f3243ba4cbc79b2cb526562c08571025a48a24b5c72d193d24d6096839091bb237449a899513323034af0896a91bb23744cb90a38b024e824cac8dd2ca6265a46ec3c722422654606896b09ce0f24b8e8999277e4e7407b893521462372b8ec3c722422654a1ac7591145327e2c093ec981b327c49a971b132a16f42d5871d0e2e4e840b68c0ca10707eca1a4c9f993e425c4cb4c9f993e2664b8d85bd0b561c747b34c9fae362654297871721a6327c46e80df21055ae6b5c8d90ae370f1c89057198e5a161c08193eca5af15542a7852c8d1f068c152468da5ae16322d0c68d0b421a3ab8bc35716c15c562b78596a85f19b4a17571390ba1fd2b87c5c9081640e2b7cc263076d55a611a8d08aa6b1194ab446918c7e1a428a5c547093126be2b289ae88f30fc41e784372a6a452c23c560ba1e256f2933c71724cd0b4e38b82d2abcf163c2839194a54b4a9480c55c7997a06fc7055563a22a2ac288cc28f06ba273c88c54b786b60d7c5505403836e3a8a8e7d55b239d4fde2af845b23994926396832515b548f63968631064a1d4a8f9c55b08e1399e1ba873506421e7473387908f9b058c3e651e98e620ab418651858f4248f284ac7291f993c5eb7c832f210137b6144960a9b630c7c78b480b8e6a558a179c0f310160bca68fc799296d30a63e080ce95b71e7caf34acd895e347a561d70f264d273e867883b0d0a12bcae34913acd22b6245bc07d22911a0634090212ca615c492d88b7212e02ac4e78ad515ba2ac42879653204215c448989d6939f1a0484b80ab116e15c492d91f320422b0c56689cf122627524e7c0ab0ae2496c8108913139e0a3cb344acd81562b4c56689cd051e1a1407b90d11f92095c1378dc29587469424d8ac315a6347c5664ac3a34a126c5618aaf0a1e2b6a561c28f1a3e509c55448b78ae2469424d925b23e6594c45b909715d22b6c56180ab06be56ec40b95e1073a192c924940e916f22dc564d097015522de56491a5093615c492d91f320420e4c1478c2924920a9445b4c29851e126c61491151a3e59a44e64d1f86be11fa614d5e115312b268d2849b0ae2496c8f99653226a408456a909701560a3c88a93f70cf21964a018d1f054a095c129832f249237b46d48dd505be2a82561d11513a92b0625086590eb257443429667114d2a5684a9280922703dc7e493c501d247d2341c0f72d3111fe342847e8d03) (q (ReplayFast.packedGroup 6 0x2374256814f0b7216cc185836f0d5612c405688db11d205a447644b18b5616e433984ad1a8e35249d2850311d226b44c887590962352c8d183b3288a192a281c6b3052a34c2185c5ab0b7219cc4a788d112b602b432c8d4685c303c40a788dd05c20c2c4a7895b02d25c7c4af430b85c2162426e88dd095a0c2c6ef43bd8f4a37ea185c16506160b842b288dd12ce49944bb430b85c2162426e88dd095a0e4cac0886310ce20cc84e8895061653cc1de87a51e790ef6394910927ea19fca7589208617264414f872922124fd433f8777122d0a7e4c887a5053e264a170d64d11ba053c17087cf0aca12b42d9801b0b222184431883b219e20ccb8c830b125a259c4bd914d23861d64b338353015619fc10d829704ee09cc05381b1278218c473f8962861723740a7964d05c2159425687cf0b22218441d971910c620cc867850323861f3c46e84ad0b66006c07b8b0527824a2c33f8383077a4ebc484830b125d140e4c993af12610ef62d9801b124a261c185c21b052e3e440d8827285c32524ac08861219e0b84b8c892885c34ebc4cc895e85bb1e842d9801b243a488419581b082d3158c60a40f182d203c4353816905c203c42e788dd11da0b74474868502da2374256858911d211dc1e388d5051e448436286c311c2182c32b920f181a21b426f87c9184a4eca16ec90b11b2004c012802100360b749e6872d27420c9c07d951b17a205b446288d500da0c745ea42dd92162364299872502da0c2a078c2e111ba12b40b48013004a008400d80f1015a0b749e6851911b214cc2bd88e90aca163443090cf22ca23b428193af077a23522bdc5332b56218441d90cf0af6173c476457b8e4a214228cc8dd01e202b417080250026006c0108169095a0b749e685b90b66242c23f88e9118a06c414685cf11da1aac34284771b561b140e291191bae0cb446a430b91aa0d7418543bd853a1e841de4503862a0cb419788d5118a0d741448c3c85bb004c2d5872d27420c9c07d8f9f2a360df4a808bfd181210a44628c0b203207445fb40f18036008417080bf11ba05a45f293a101e2173c16e894517ca4e8425695851a4614541af8685125a1e8432542dd81e2006c01082e1017e2f949d088dd095a346c2c485b305ba137c23f81b11a1a56141b3835b05be25ec1968d1285bb348c25687a12b0a0d9c1ad897a81e3006c01082e1017e2f949d083c71a32004c2de8025279a03c49df93ed0afe1464485850311b234742058c9900fe0cbc68982dd056e3442078c01b00420b8405f8be52742009400993cd02d203c42e785198036008405f8be311ba15ec47687250afe242c46c83f10a66146451d883f10c24ba429a887a8aff23b446e85b90b6623a4355857e85c3445c0b4c8dd029e0b844ad8169129a11fc25695bd10c216f42d980250042006c41e895f2e3e4e9c05f88d1057624a40d880ad2c2602a49cc82e71a1920f641d8fcf2416273c4a088d088fb1a14392877a82d3053c4ad88dd02d22184a7a416987e212b441d883d08fa4ba434281690a6a257c4a4896f118520f6867883b014e02b4468971f2e324a0c4af8929107a2522170c14f11ba242c4a68a95129223740a784ad078e008400d832d2c9a44840b680bf11a225549aa80ad21ea15849d08d132be60b844944a958aee242c4a68533095a5c6c4aa856112de2344b8f90d12a8e5c644af83530eae497c494496fab02218405695f3078a03c49df895e9217134c92048c3ae3e23420b4c67f0d0a05a44af48518d0a2ca241ec35d25711f562b984fc8f9f1ca43cc91da8b9f1d9c2c283cb09ce04b455d44b1894646ba253c75d0af610dc54a447b9d2a3adc1168f4a878314bc258429f91ba16e42d986ad0d0a1aac26e8f7084770de4a0d41698e521e7493e414f829e05b419681690f42514a0b4c14f02d211ec3ea832d066200942de82d7057608ec8418808847716e42d9814f078205a423d87d51ece1aac0b6832d066200942de82d7057616ac90887cf0552202414f88dd0036008405f80130b56065480c81e308fe09d426f823b181a129c2e78ead1dea1acc7794809ace6559a3eac3c7224216f42d5871c8fa31d14b0b47cf86c20d8c476447b803600840a7964d017e05b42dc90a50b6605a423d86ab065a0b5c19887cf076a0a5414c8227036209ea3e7c14f2c9a0f1c89083c111ba1f3c47288e1095a26ba3e7c14f06a642940b483c722420f0409282d710625c722e7c9a52b0a23a223dc3c722420cb42de85ab0f421c743aa414f82d20f040a788dd078e25cc256847b11aa03dcb4687610e4a0d8c890896f0a5e32da281c01300361d0c318862f00fe047a23dc973095a0d84ac241698782053c19888dd09ce0f24010801b02d225cc49680fb273a4e84b8c968d26b6235405f876126aa140c0a6896682d30f040b4837108f511fe03e8635276511ee1a988dd00260094010801b127a12b43e7416988f60cb41e088dd00260094010801b08fe24f425681690f4224cc7c887d1128a24bc9e6836521e905a646e83c108f611fc49e84ad065a004c2dc8025004216cc00d864b11864f341bd816901ee251435596910d0a137c6fb447f865a03ec801447b865a0cc42de802508f61e8423f87d10faa16cc00d88f70362173a3e8c1691da9173e1e0893d11ba004c0128021003602fc9e685cf06ca) (ReplayFast.packedGroup 6 0x352e197840f1a9357844eb4aaf851e2752240c16f065e103c24080eb2bc22aa657183170e2e3762240c68102b605ae06f8aa10eb203ac4018a9a82b70cbc07d872d0346567418780d91f3e1cb41978581090e15c424091a482b30cbc2078d4501ee05ac8ea914900e203dc08d9115024e05640ad826f016202f407890630d0a241c8534685862e35245548f03155e1a145584d49862e0aa47704d47817a03c405890a69a8b1e7c4e44d358ec20d641cd90b32276206a698cae115ae1a145714c23884a46b25edca4715060d9c4dd4bcd979a07340e58bda979b2f340ec8c229a5307049824d23840e214434c4d2189ca146caae94d5007610c268ec6cd25c917262f885c903ae408a68cc5f50335344e0eb933c8b3f209c44188790b3e184a688d57b0c2534362f487509a171b8c3394cb98076557265bc5cd037617cc3094c658da64a3a630c5d90dbe18da4c3c40b130d317e37184e0987b167c3084c25806a139c27580892a4930560dc8c0d8bea4c44605d5510d15302637784e097fb12fc2618b9097ef1394a234be58a623f9a5f1c4bb09862e3a246c5830a3612342af4bd59ade49cc6ad82cb1af92f462ca84e0965317d498f44d588021352582c63f264e3fec10b433f86820cfa55dc40711a12a562c989ad8aca564a4d2c3250569267620583d2932b1b84a2c49938db64a3a4c8c35f23a1263e2959638930f00b4ad6497b8bae57f2468c03311a1140e2b5850292e700ccaaa496f8ba258f24b3c72918c10f062b183c0927b13ac49e49298bae24a24b1c22d2641257e32196f692b7058c8fb4959888659ba2eac5d52071255611f93a2929f091496840998132194a4a6d67b2aed121e2a88fba87030e042434839850e20e24a4c37d283d2516079948e927b147c9ee49318ad24802497c56d271d24b61af9352925300cc1ea4921840e045c10446238e56188c3a9491789a61e84866491586ae474a485c16d063e0ed2474c28f21ae0e7428490d891c304942b2955291bb0a3ca91839f0a72206c878924c91b706b418848d98e8e437a387c7690e1d23562bb8575202523462eb911b0311230e7bb8e4f03a6342a45dc04108da10c426a48938ba63dea448c2c3058e394243dc87b112238740e08e46912306ec0da8ec690f739ec72d81cd1c19214643d8851284606f40e28e1e90f721ec72a81c903a2397243dce091c0e075c7074851836a06eca01483d8b4e21042af46c58b6e169c38e45b3831e3f842d3800d044d15fe2e992f08a07128c8e1407980f20462271c2c309c50e5e3549692861712ac23b938a829f3dac7b786af1ee1048e2738f6881e303c484b81230616053c46880f111ba16e449c83970b661aac47688e911aa1a14147966911b6028c47485b90b56232433a865b1e8d048e09185030d8a15fc1cb897a8d8b1de409180f1061623742dc80210b66006c2bf86c50f3e25dc3558685017e02b425794be8d8b44d4078457fa12e03c2281c12301e2053c84b8948824703c485180f1029e237400980250042006c0918929127250941cb8acd12890e5e8b080f0824703c40a783972ca6257c1ad858109ce4ebc45f90710ae23da40919182872f03c48b0835b01e257844ca8757078e44d48908397134215a438b83170ee622cc40e828f07310b762b4972681e303c40a7895905ba26a41c280f1029e256416e89a906de25cc39488dd164a3f343cc867f134a1d9c2c283cb09ce04b42e793f30abe263c48f8575094226749f58893213a1c5ca0c42dd81e20c2c472814f12b223742dc80210b66006c3bc850312e60b742bf89a50d561b1405680bf1a9a35141b3893d095e5764690889107661ddca22891e8d8b03c42818973029e0dac4ac457f81e2140c4b9814f12b21e8428cc32d24390b76078850312e6053c4ac830b11ba008400d867f0d0a26941b582dd053a02fc13c450381e20c2c472814f12b2140c1af872d06fa4e84ace83271176317a185c0f1029e0c2c88b89588a07578449e430b82ce4454b9142e1893e158c28385130b1a484c847416983ae074465c40f181e2053c46e802100360b8405f81690a060c2c33f85190a2a234228cc67f11ba12b428c87290f3247641a991eb11b64a2c90995808a3319fc46e84ad0a2a236c476875909610c2e185851911a223b42bdc7290f32454a28cc57b0aca12b4ac695bd10c620cc28c457b929e45944c9451986a6470c28c857b06b615fc4948d1f12bd15fe8b28925128a0a5ca22457b929202ac9fa897a8a330a74a16827712be086c492430b8aca140c256875906165614ade91a306a60d7c4308863107620cc28c88490af60a5c13b821b129a24a492189488a3314644a7457b9092470c48a8909248602aa28cc4ad2b0a0d7c498922112cd0c2e18588d08a0712b405688db11a245944768759096219fc185d605052e0c2a258c563086e4b6cb33877b10c2141c2c6430b8436004c01280210036511413b93cd06a6453445f90f12b010a7e43687c9019105a60b4858909ba006c01080bf11ba12b40a785b90b5619cc185829f0e521d9c2588d470a0623a44c8856317b9140e25685032b0a14541a994cc8a07196446d44b1895a02b446d88e911aa57b4147867f08ee464a14fc5ab0b7219cc2c484dd0036008405f88dd095a0a7c3d2917d1a9602b447441698b12137400d8021017e))) (q (ReplayFast.packedGroup 6 0x2e40488997142102e60488a111316262405c888f16e102e65da906516264ebc460881d06ba45d43cf8bb30ae216640488a1101ee02e48a188b714ed45d6048965b14210246048909716e143068bc8bb50f3649ac508505b82c637a25d4c0fb064e4f923cdc79b162611dc8328bb48f3711dcaf08bb488ef416c5d9809117621e6c589835b08ee59545a444778e5202445d8905b176611dcaf6479b81222ec482d8bb30f362d24a6b84778cfe1aa45d484ab08ee4e2c9fa8ace8f3702445d8905b17660d5c470828b0f35416e4998a77063a02445d885651c8e4302048c09112722eca3cdd3cf14ed02468bc8bb50f3645d41478b1320b602428bcd0652bc22c4a8bac35b2ca62ec48ba8bb3062e23728bac35b126629dc14488e1218345945a44091969202441ac9653176902461ce881713162624b298bb5064e475c0488a10a0cb41948ba8b48a0cb43045d8906514220d7c1be91a5226a126ca0850c18aca45e4508835f233626445a4872d073656748605179a2ea59445a4517586b245d45d885651cb6466c1448a1123aa29da8bac327131626240488a11284e0a3c1448bb3249229da860c31d14ed02e634184db1e2e02cc05c80e501d24b9a454c759218222a445c4ab3956624a28b9c2b71dd945868ba8cbca2af00fc0c9513f82fe05e47764f1b8376398a771cd011c86074c7a24e33a27e38e2714ce331dc638a41658ef69c9f03acb0b4e339c9e38cc1628f1aa2a7454c1619292a2a7358c1158d6099e3428c1394ab5956a38cc71281d519892ad655a8cf10392338a55ac1cf156944fe745822b1d5944ee74a94ad1d6d446e1e483cb092203c288cc1f91fd9444ea4189e313e20d8c5135109811a089a87ad3890de54366046964097cb159c5f250cda1461bca85dce2b1d0a08ac74e50b38dee17ec37d50a38d4603c461b4dc7855e0c4a6d6cdad1b8d423e1b882a72cc941c601c9450a0d702349c2469b887a1a6a6ddc03903c23f826b8d70b21ed35766b88dbb1ab941263968310a07304948b9913ca0470ad415985b7003a089a80ec12d0699374e6e9913f1b41374e80e8dd3036e365280ec1bb038a363a801c4c30d8d3f9e7fd90031fce4a24b1f50039ff659c492c85a9292244927c8cffb1f2244944428f949f233e447fdcdd11b960af416082bf1bce3644a9c8d549fcf58fca258f949f9b16b42df871c9f770d1c824834c951f29f432c8a8e8f57084c7fd87aa9f2b37446c882c91aa929ee26184b914f53e467b4963f1fc6003ca254f698086522c2d490189c5f3be471a8e2f05960b2479288851ae538be77c8e35057a3b9270fce2f039e075470f4e2f9d46072c7174f678aca4a0425b921a9deb0fa4280470b856a573c385874e9de71594ac44ee186ba497a76ac0f702c6046273fc29f241d39ee277876e9cbb1d9c1a84e5b873a205c40d8e55a19e43c4af34e518d621ae46e04e4f857a0b047284e47824a0d5c434839a9c3b1abc9a24d0f8d5e471a64ccd0f018a031c64c4d0f9952030c6874e0f8b9a074c7bd45738ae64312706c75923451a9607886a50d5538266798cd306663392703c5f3204d37beb1b8dca9baf3c9c6eb8eee9bb305ec0be82729baf0ccc74a4dc987c624ea6e2c0df024235c48418dbb9c660afc7144dab855236aa3d4c5f30b9a1ea26d5c2b51ddd131e2638cc89afb19645c34d6faa5e19ca6a6cd4d10111636ac9858c9a9b044c7764d4ba3da21926a4c00f00fd35161aa8f269a47171c31c92050c21131e2638e7095b71d448418bd4959b044c8894aaf84da39e2554c043032525ae2f292a6921317942f08bd4920f0c741448e9c8d0b203440b4681864e41a2263c1d31c1505ae275968a82b70c7474e415982b21c440ad816b01f60f8c396832712d602448da89d7098e0df455886850d020a3ca078adb15d11a162b48ae302de42fa263c16b064e03ec3968311034605bc263468186ae504a263c681080254020b5d65302d50d261aa941282d705640b58747226905ae0ad8aa102b21c4449c868515d2275c147835b01e60e7491d90d682b705bc483869902d6056c83c416b82b2469449c816f120e1a6419787790e221a140b584c717be2abc1a485392151131e3bc864b138a2b34a5b8a99098e19e485d8a9682d705bc340877907260e4448495e102d5242609690bc8d0b05bc340893902b203dc88a915721021a0cae7816b04de02f4342490792720e4c0d982a52d060564483816f226a1a043a289092cfe192a484c16f0d02100489a87470e8a41e47cf900f268206ac6914907872606ccb41831b06ba1cba0acc16f02b11cbe835914c82b3056434c868100da241ca07872f06360e4c2b8965312720a9466b8e9d022a4f146a4490782b2503c34c872f06360e4c1ad839f102e44e40b796531272437c1528ae30e2e3712397c1590e5e05bca0786990726241c49c82a4920f1a040368dc719521e7c3cd864b0c1a36fc0b5874b26ea2f52397c159281e16041c9872d064e1d3c3cf82a502de1a0483c8f9f17f21004a8e409187120242240c6590e5e4a02207d3a9232905660ac8481242e42d41978d4502de046c83c86812382048407a890712122a6cac384010ea2585403b82011b7646e41e78a9682b30cbc2078d4502b20a3cb864159890242d4197840f02b205bc554415982b2352c1ad913922b5) (q (ReplayFast.packedGroup 6 0x24cc14490ab149534361a9827d04ae092c128839d1a863a5473c881700a6020c31f85f51f9e1a2444588890f5a1fbc0d0913d04312d1e32a8b3721562c0a287c9ff1426143c45b9151247a18bc4df8a0b051212d475b86ed1e79143e4ff8729126626fc18e8f07064e43943b1850e916f499445b89fe958327fc1448323137d28d6259829d02da0cb41df4a1b838206d40df8f45274e390a45bc391264a3c9a3bfc2551cf1143e4f88dab13c512ce45b850f096644d49f58d0c8967143c63e8c81226a289c4ff89f1144a284ca0193c10eb22b049f58359114e286c7a58f27219e51cc1c8877f0efa03ec33f871f22a20c9c8bd852d2d2e40c450586490526068c259827509123cf2287d15f226a1de49e08229168e49445c38b5d0a1e0d5c3ae8bc129ca3c9c7a69145071616842ac864b11162224a0e8a3520721eb43f7826906363d4473c52518cb234366868f4a968f2dcc5a58bb7168e0a3c0928f2720d249428afd1351bd2527c793839101f64f041148c2d1d6e457c5c38bcb16ba497cb308323054e1cb461a515f851e2dcc95c915ea78319e49e08f4aa83713745d584af1e7949461c58b14968f0d4c1ab835b15de0a3ca2d8eb70d52096c9288b46a82715acae854118cb227e2a05d41128165c5c5c55409a8122ddc1ab8b4ea8232804514835913e5502e1af8365167130b61c8824b04b2095c12882d71d2a3d346a18e79185a414aa04c35f06ca2cc295cc67918fa320404d814302764024a4685d90abe3d1435b86c11e9a4ae479e5403a502284a9f6c2552ced4fae5128659142535f66be8b72a7cb1af49eec5c72d654f069e08ae50cb22b4282ac5a920a91db6328876ca6b34d644fc507b94ce41ec32553cdaab2378a9e0c65b0cc22eda9dfd52f0939384e0df8e12a7735b3c7f08043024135c62d4964491b7221c6b847378e6e236a9d9ce3d057a3baa9d4c65b0cc22dd27cec3671f390eb61d783ad1bd1472e26691cb28810a8e15193b8a74f420c68043a5874a0ea474e53a58c7e013c9ccc5f5033a5544344538f8cae08ca9c5c1a719e14e264c4847091c30d5c47044b1893e12c29c2c0412a692b062b58ac085e70d9c17952e58f324b921d5c3ab1bb54d6e2fa868aa573154c95c462982fe18a2243c115090d4abe88d92aea6ab1daca7e4ba98e5a2ea270ec5c71c3926762e5899ca6871ad49a1498f8a3e263a9a9c1c72b6d3bce1ba8ef286a31d9c1a84e0f8056383a4b7c02d12dd4d1602096f492b313344ac533d813619e257bc4ed15ed472621e91c8a38f471caea531f805e5ada97fc1c72d4d4be639592fea5cf1e64b2c52e5a2365a52886c799221928de2928a36a573151cb3c46298e5218a2953c5cd25f114461b28510a52705f4b474d0f8be2343a946d03b086130de7e08c3729fd4a2e82e8cf0a397149c39891ca8d2b0a5ca1f444388ea30320c0c18119ed088634a822108854a262c187372abd4a0e244852ca4fb582c40d4ef5a21e1e5a447c3c90796223a27fc4ff1de923761ad88dca36b086c8da52658722279c79350c18e321c6c86095ec872f1ca41cb525f851e537a92ac69f2729436e86d8ea6a427127c909928ca49343143b58fc11f1e557a921c4e52a5e4022920c7490df1484e9098590a47f124c07852298c361be2138c17b02fa09c224ed0070ce911e6298849d08f148861318f22a43b0c9c1f1872d14221c3c3a886270c361bac36e85c3044243b2894c32701f644a290dd42f259d48463958727285d482e1ae835f13c53e4e18e8a6e92cf149c31889671f25481618b831d149548061ae835915e947de3179390a3db14ac3a651eb8e5a48fa8edc08904e94766396959ca3ab04cc1c19254a3a70d54adc51d18bba18da8e3c17b02f208128e1d16909e946e61a991948ce31cb407d83272b9a0c32334c6710cd146d6a99943ea35f3c9c1ca8f06a35b178c21951a39e2a0ada8c1cd551bba13bc6f34351870e04cc1a851799dc61a6244ec32701e21e6439485850c5e1d2444e910d09d22a4c159517588b6119c2af5131822e37a2876d157048d2a4e00b80f5152543a63f38246a13f427c2c750c18d5203c487450b9a21e4512843ce9d1d520b7c72b4685862e1a12834c35b217119562c2915107c64e841c590871421110e2218654a0cb03e408f45798af24a02779c31f20d1343639480d727252ed6a0e84dc976712dcade4bb18ab2156c1a54b71886a507211dc79d04752d263aa87270e392c4ea1b9066961f3c041188e2a93171ad475743ab8756262a2c6c5650eba1632342c35505521a141cc4acf914a0e6c29c85370d0929de8eb88612b56142428390ec8d0b1a1419a4a11864e44c24d0c9a1279e50224d0cae104fe4f3c54349979342267c013498b87663aa249fc287127d2626332964692cf134c03e8b0e921b177c686488f893203c23cdd60b116111de394879681733adc1d88db6812302e4048964d142102463cd8b4908ee2ed4048933917611e6e447890d16e21e6c88a8a10921b223c23b8bb501222ec44868bb309860cb43ac95bd10c6427477992cd159d243644787a11219223e447816d16e1223e3cd9117142111de4478a1108ee2dc44b3836f1691259e4478a1108ee2dc44c589890f3a42944b391df06ea42ac58948b782da37a2447d0c106f62dc205cd0c116e102460488a1102ce) (ReplayFast.packedGroup 6 0x8c40e5857f080203046a187d70fda162463d8c7f09364d1479988d112e6158c225920f10c231947a685a11d2a4c6404291b7103d168611881cb0afe03046a187d70fc6038eaa2805184be39e2003cd01015e01342c48051000e50e42704007815e390c75b81cb1e9608c42bf805109361f5c42c87ed0fc6162463d8c7f2de63ccc00388d112e6158c225920f10c2138426c86ad0da611cc7a695451cf21a1c74a9319010a20542d04007ade63ccc0578e4300563adc0e58f4b046215fc02887e10f621f743e587d70fda174c2c4875f1d2a091c31e89631a86022405284e1007a1ab43698d7f0cc63d341e79319000e038a3afceb70462072c2bf87d70fc602bc2c484e10da63d34aa28e790d0f03046d5405184263ada026ce431a023d2c4c9822f1d2a01340dc8050809b3d2c7218993045e3a541278f4d04fa174c680802b0b12013420086871e7a517c01e80411afe3ccc3af8f45258621d498f88230096575c1e8475fa8be01047998401049e3d3437684dd08e618e412682491a8639e460a931112f61f92343c22f1d2a09340618d4280a3092473c404d9e96093c7a686390ba600ac0b9858918f631fc5608f3d28be138426c803d00821ab437684731afe3ccc7a283c324be102c2f8887310ea4c7c2d18859104601340288687059e0f4c390875f058614bc3804ac1849e2b0479992518082517a560cac11e9a3d2c358849b089a25bc5358b9110521bc43dc945f257200f46bf49939c86174c680858924a23cf498a857f24ca1f5c3f093450082216442d8f4528be3a54990840125863d344c98d432d361dfa990cf3d0b12138426c86ad0db611cc7cd8f4ca62b390c6808c7d190206cc77181b9039e1bb473c8f0709ba1384300898f07e65b1a932cf331e7a174c680802b0b1206243ef87e10f6e216c92f84e10802499404f803d0d3235fc95c8f4525863d344c996df1a854b0e3579314a57307a473c804f2de149967998f3d0b1234042e981890fc2216c92f84e10802517c74a8973241e21b43e481890fae1fb413e92651cf2094c9908d42a4cb5a6c065525f8d5a1bb436d8f451e9a102c98a52519c863404640849b24a23ccc020925f03663b8c0dc81cf2de6106473c8f0727b218044c787431f95497e02085d31a0215fc3f087b1206312e4261945f2062198a928ce430ba63404204844d12de234441381b9110639e4b1582551e99402e01c900a9a1317941208d08a47b1b349475227932609546a18e79244b06ec900d69b0fae06228d6c2671e99459e1298d42a2bf08a4a285141880e0f42872c03900ae4b0c0fd807ea07317ec0fd9166a06318f474a4dab84be350a630c25b1a8530b61148678955f3cf47a586fb089a2aba5a3c5e323fd2b0620684091e8a2abeb798f32943719ccb4b91ac91cb19dc324913a910f1d0cb1940afa26a02ba417caaf1e991cbe8068f328bf302246a145199e9a39e431c8c0c896707cc0fa8510866f221c79940af815e445c19b42f388021362057c33705e602ba02ac5f900aa0672179c12d19020bcc1be953b064e45449d08ea10c4e23ba179c5190e5e0bcc197916f191e3c1c4b393c9105e3ccc2598317162a538c58642f38e5e3adc28c88e5244a2b041798f071d42286c9028a64943706f40ea8e79269e3402179c31505e6299452580f30e4a5012179c28914360bcc5814ac1a94a2e22472c519244a1cbc75b8a1313fe289c14489bf0ad6239485489e315820df48d748e58e2245ba397c12d18fa3204912829d0e5e2394793953b128a03ec5d4872d064e45449d08b4691cb1ab4198825704b2092c1288d431e9a3a5473c80830c7e17d410c87f510ba02b4345472f853a0a6c912812d18fa320447288e313fe289c4df872f06fa03ec5d4872d064e45445a3c34d2282189c7e0472f84fa278c905831b0e5d1eee34f857a89672dcc5c083cf16d102be19b93c127ea02bc75b87bb0f7e30b42598f2723b22512259ceb70f7e06cc19b93c104363a54259847304520cc46308d4304de09a47a68e790c7e4dec2fa96250fe221743d6935b2a8a1ae45a34c619d6e1efc06280c1168d30b6512828f13fd1efe92f8b87051a29923ddc0af06d605b41dd4213818e3cf2057d3c127ea0a543dd8f27015e094c109894501f60c9c8244213a7d6090c7a540afa7821eec9f9855904363c9c14a8e9527ea12cc23982290662350ca0e8083042609543f98e790f7e014c0578945185a4f243384c2d81f631f464083f324e92516a538b8906ce2c0a3ddd3c1052a086c74a84b308e608a4096833104ae09641288d431e9a507473c8083042617d431f855900a61eec3f887f5204e0d3c05787ad10ba0a9c0d08691063225125a3cf3d1a0201f42704337a0b60cda51ac229014922de9b7860e8f7b099c37947bb8c7e1ef43dd87ad0fde4c2c10b81b30cab08a41524511ac123d12287d20116be0d5459544b389ba3cf42598bb709462f02259c4dd1e7a12eca0d4337896628d489a850f0caa22dca4f872d1422454407d8327247a3c9c317861b168e30b475b8d0d151a29e4537940f096a3cf46308a57024a14443b0880f066e08448764d0d864e0c747834c2d985a0a5c12582510dc23a541878f4b1fb608bc7214b478e222dcc59b8b8923ae229c2b590668cab19545a389330e521de435686a1244e3d346868eb729c2)))) (q (q (ReplayFast.packedGroup 6 0x1e0578007009a01440718d091c85038e0288243009a00d405282a11e8a0224a2f8e9501c60bec367945885f7173479e8d431e9a1ad423a863f1f36222c43b82fb03a22aba17dc5f1181a184c73c840103ce58ba150c6e12679038e028804d006a038a028d25d00a1025623982f280a301340288f3d1d6e00d404a80a501122ff204ac04d00a23cf47218eb7006a08a411e809b1d2a0a847a286c1039a146432185f908020bec79983c707da178c46a86771cf202543394677839a190204acc7d1902016404a8bfc8c8317342f98cb710e621d43f187d9033a00047bd409582f6180c7da942f2a7e1c1404a45f9839a5ac4799840705f514667a285cd1d6e073479e8f4d0df22054200931710e621d43f687d92632000c7bd42a1847a3a541148c7d19023c4c79982a11e9a1b2440a84210a3220542008f1305f63cca150cc7d19020a84200842105f614660e481b51e0e39e4b148439821e14b217dc4b911a10a8601a8217036606d403f80591cf1085e93187d70fc61fb47a890531cf2350c0f793d480a3390c75b80350b120144a278e9505423d34366867880a316240288f45039a126c32b8229047a3a541508f4d0d9a4a3c2708d43080210940418f3324c625cc46887d70ac2483c3f68863042e20cc3208456854301447a285cd039a0a842008425262e3ccc43a87d924c50a860288f450d6e073426c96b108e63ccc7cd94fb24c5014636f9706809b01341218051007e253c4aa85e5036607747a296dd1e9a038c79e86b51e9a39e401f94dd014a3a54044863f0523110c6a140e384861b9c99e80a480a3390c0718f450b9a3b8c0288f3d1a0201341218c7d19020a4421980410bc623548e686450cf50a462068589102a2d1c5f186cf1e663d342f8861310ea208c25c906e81c726540264051809a1b9ca2c404da4ba340475b82131a023adc7218589009a3d14028840101c6383c114913b2c06513cb02808d0c921164007803d025a35fcb0b82c9059e3c1c7a7904b0bc21c1c17b82fb0cee23bc851943281c717340e587e110b6030498b8d43247a3d32028ce430b9a340475b81cb09c21b347a68b471e66582498b887310ea1f8c3ec8189018244ec0718d42809b390c75b85d90dbe013411488e4809b4d1479985d70b121b7c27084010936072c32b92f112e623443eb8561241e1f8c3f68863018220cc6a18457247a10e47a693192a8a014474a4007815e001c02694931e9631f46408e43054206cc1488f4503a206ec7838e79021e016408a949705ee585a148c5891c860a4479e81b3006a517c74a822f0ba63c4c7998033089a146420083d1104e220c81845199e263ccc226803528be3a5431e881527aa1ab436a8d430cc64d247a64291836600d463e8c8105223d140e881bb1e0e39e408780590a311686180852c85433d2c01a945f1d2a08bc2c485f91e7a1f2c150807d0d320a5c53d42a19e8a3cf47a5803528be3a5431e922d102a0a8437893d504aa16846a145f9806a517c74a822f0ba618f41488f450bf210042128f33244e06247a687e110b64b0a2fcc2911e8a00d4a2f8e9509c21b6c7a685f10bf24f5403f8d4300b2409c73c45f9806a517c74a81e7054239e405290270bf10a463769706809b001c0578eb7009a0a448418f4503ae2abe8988f0693270f440188d7e8ebf043c28cc07f083e5baa148cf4b1d6e16241488f3d0d7e00d4a6e8e9508f618f428c84010ebe3d1437d85c70d0e29ec0f08e788ebf3cf47a58f1303f63ccc53d844d0dee12b43518a748a3316241488f3d102a1bec55781fb097e29aa148ceb7006a3d2c9758f330ba2537474a847b0a321004214875f1e8a350c35e896325ea1fc43f68e7910ee1fec6f493170522045c7a6826b235d14667a584e109b211cc8728d4329de1ab40fd897b0da6016428c404d9d6e001c721804d039207340da8f071e8a39e49a882f7022a585a4bdc03526c901367a58eb71c8608c400380af009a10044bd8f3d0d7e264c7998f130df62b0425c8ad295833d2c7218eb7009a100479e824715822ff60628d4295833adc1188f3d13263ccc7898f450972343c8d64993889a23424bdc401046210942148f331e8a062435e87e1105f216c30b404d9e963adc7218231009a3cf43e586fb102b12e45fe47cb9e263ccc22684bf11a101367a58eb71c8600d42c484e109b211cca7786ad04623c4c3698f331e9a062431c87d710b24d6c73c80592cb9001e003803f009a08fc3e587dd83663f823e5cd011e9625547a2823f007e517c0528e95011218f46a187cb0fba39e497b83368fbb08fc01f81dd1fc11f2e34c81dd0b43381c73c404d800e00fc68080af1d6e01340d981d903263d12026c03f009a08a4a27847a809b3adc6808589009a084c75b8d010b42100495a875f9e963d142e38eb70d7a00fc04480a504723a5431e86871cf209b47a686f3262e17c426e887308e65b92343c5f30c26216cb1245a19d6e340495a92c509c1013675b8d011e96084c75b8d01256a1624680804d083a10049a28f33005a00fc6328f4d0b4239e40f195da8b43013caa296b50fd1013695a85df007e138426c8c650d5a11cc7a68639009a39e40f19018809b5514aa8935a800f34047a580af1c86174c0268eb7039608c42bf87e110b6001c20080c11a8616847a286bd262e32dc41745a18426) (q (ReplayFast.packedGroup 6 0x25ea171c5d300ae4f544bd8401084e3cf4799962b006620941e8419d84a60b946a18f3d20a63f5cb1541378402390c2e98639089208dc34c824d0492350c73c96770bea038c79e86b12c5611d4b72887c81c70804196936a815f390c2e98f4d010a001c0718e95015e174c22482531a86414c3f887f50fb63f943d8857f2c56073c79e8f0708ca3ccc49487170e923d3a071c5d3010e02be73c81b91585021e1248084800300040ce408581c63cf409b8f45010e021405780071d6e1b04224846d129e3ccc0d981e10b96101c73c82058be6184c43988750fc6208c0ce800107a104de1028087826e038c79e80851d6e001c72180871e8a1b04171913b04c2099c2368e791a863ccc20392a685c7390c75b80871e8a07340718f3d010a001c2248300810f390c0428137010e085e114895e810f001c0578085026e038c0438e951d6e085c73c81b50d923cf4224846d1e66062446887d708025a6c8178d4304065c5413783b7235e3e8210bc6c90bf61764321817b03de40bc13682e2810f04dc04280af000e05f436485fb0bb2190c63e8c8108c211bc7ee823d067e099c35280871f56080c817413781c63cf404280af000e446c10b822920e208a47a68eb7089231f46408e43227611b479980330bae04dc7a281cd080e0f4417dd57b262d04de23784611fba0cfc324817d011a00d423685d905f609e402b8137208628b43b485ff21f64724b1342fb8bb205f402c935104be0bea10bc0e31e7a3adc7a686b9010a02bc0038217040a3d141dd8e950c7e11b44a78f330366078420385cb0d0e39e21ddc217010a402c057421781c63cf40428eb7000e112472182171e8a0734180c46d15763cca10bce4301c63cf475b821717f90bee01a8fdd026e253210bceb71e9a0214057800708920bec73c81b508da0c047998e9511a2100410b4301847a1a641318203010d0bee071911b015e31f464081ef26a205ec01a808927aa330c210927481c7038c042c3011e7a3d2c1ea8f450b8e3adc35e80070892021417d8e79038217cc1dd847b04ce2ff21ddc0c50b3d0bee7a58eb704da350c1308e9508f60bea042c3d500ab0c0437d8f3d1d6e3d2c7a286bd00aa02bc7a6911b0c720214114847b011a36ec73c81c10886350c28c826303ee045c1dd96828a333c1c01c81791d6e015cb7c8263004e3c9c8d782df0c9641ec15593ee810b3d2c7a6863906020f5479e8eb71e8a1af40578055000e11240428e1d10fa216428c8e7903824d6c2548d0e8a33015c7a680390892078403f84010bee1cba180c3d500aa02bc0038f4b1e8a171c75b86bd0892119c2328519060211ec13082671cf2350c2fcc1c12d850c0623385c71d6e1af422483011cf207042f985411d2a08e42fc81f70d3117e611c8265010d0c0601c817918fa320402c81e1182e09b4301807f01f6134c262841f273a09ac078852d1f8a3c9c44f8301026e502c55b80868a333ccc7a58f450b8e3adc35e80391e9a1bcc2fc8e790a3208a423d866303ee3f82331ceb71cf23d140e0803902f2198cb618d428cc73c1c0468eb718fa320402b82632df23c9c8d7897705be3ed4013864b20f64fdc155956c8a3307042f885c70d7a146470e45f980723d2c75b805903c201fc20096db0bef171c6878e1d03ae22047838fe5022a264a1eac055040b420c057419980ae01fa026c429009901567218eb703323d140e680551e963cf435f82310ba6001c22482051cf217cc1ea80c51e9a167e6a182671d2a150631e92452c4908167218eb703323d140e680551e963cf405782310a820984123869903d6031410280868a833adc7a281cd1e7a1afc11885d3000e11247a6962b0be21466800888083333d2c75b80551e7a1afc0038e430462174c22481991cf206d41ea8f4d018a350c1338e950c7a198c43e88810fda1f6c9a6800311250f560da82310ba658ac43e88810fc61f6c9858001112506667a58eb700aa3cf435f8e430462174c0578007089207bc0cc826d04c2350c74a82fb8c7a3f644b14199815e3adc02a8007010a02249ea82692ae6589a042cbfd1e7901567a58eb71c8608c42e980af000e11242328f33006601547a286bd039a224c3f087b110b630f202ace4300663d2c75b82310ba631ec63f860b05ca39e40da889311a22acc3eb87e10a621f8c3f687b12c5a3d340cc8e95048e1a649a68055040600140428f068333126c0348c7b18fe099c6a18053261a01540cc85f7082620ac51d82e904ca3c9a172c05903de25ea109d6a120dd02be05782131d6d0b8e7d5826b0d49084e680821301c711a400340af9e96038c75b80af045211ec68082131a02001c22484651e660b8c7a682611cf2261cb698f4485c73ccc2e88d01000e1124b698f4503b20a86b04906f2af64b0a057cd011d6e02bc109420584de350a057cf4b01c6340475b80070892119479985d1015e5b4c7a286bd03b258242cf906e810f3adc8d783b7015502162e887d70fbe1f8c3f6882703324d3440f83d505ca0b8c04280870ad21d742a040e39a02001c0718eb708d2084a071c00708923adc7a58e430ba608c4680802b0396224c3f087b12c5a3d3405792b51c863adc1188d0103961a6401588930fae1fb43f1826704da3a5473c82050c7a013c1958215033202ac1378d44815f028c0034051a686459a026c6d32071) (ReplayFast.packedGroup 6 0xcc4ae743a7874e5ae2449c13f2d71222644488931dfe06dc71d49939c7e08bc748497792ee3cac2068cf492ef101c2048cf892c712d425c8a6e91cb239479f495f822a1d4a4a6ccbd19f608bc669492f925e389c15f8d5a925f0af41648d6a9127224c444488391063cda494ce871c6a08bc7914893838a06ec71544c79126131a440c8811ce5239671d822f1d19224e44981bb038e32f2468cd25045e34aa44fc5cd03a64e1c70748939c7633e40dc8e70911339c470581d11cc5221e21784d891073a2c1178e389103382c43ec22f1ca521be09d8fb90e0120ae0dc8cd6904f030c6974825821614b23efc7190e9d1f7631a84de8f970d8c1b389f28ebf1d7c023960700721d7a3d8cb5513f51dfe2c395088ebf512c72c475ba32e3f22397d33518cd1c4e8cb81608e03050ca8a8080810f021c67b80c519350fa61f48d148ddb04fc49746d399860c3a352c03f01463f82331c0bf0b3e4052309c51d0aaa1e3a301c51d010117fe73b8e6d09de357a2fbcfb700fd167e02e80be8b3b031c6ef451998f231a42778bf089671fb47a84439a00a55121f4c0c119550f561ea8cf903aa3bfa1eac1d903ae33a21ddc601110d0cde1188f3e85d7016401a875e85d30ba465e81d91c750ba60e681cb19f10b8eae381cb036a3322150c4730802136a148cd910462378a120c5d700660f44abd8cb6834317c42fa8e70826f045c6f140e385ee412a057c40107d1021e06380c11a7502162fa8c0b264d02060a1813b0abd01460be8fc12ad9002677582c31af5001e04280510012020468482411a024e8c7a28007038e1dfa003c085001202040038d091a0211242368955129e3ccc7a281dd0966172c837966d1cf10206028808500121b3c63e8c811c8602049f680871a02095473c81bb1e8a176468187430871021e72181b90efd02060048051010a001c0578e9504aa39e4721824304b6350c4af8f450be6021cacd8fd48013014404280071e9600247a280811c8600fc11f87dd0102390c1278e950c7a11240718d0104aa39e42f9823f03e63f7c79994651e9e095473c824f1d2a5b8412c8d4301063f543f287ef1046086480f83311bae3da46bf40e38102390c11f844904aa39e409b80e31e7904de2248465130e3cca071d35310ea208c83783368103095473c81bb04aa39e42f9824f1d2a08bc31e902718c100260288085000e02040048e78815f02141278050801317ec36a8f4b08922554721824f1d2a18f411780e303664fb40dc8d0104b6350c029808310de1fc400480af1e650026019800881c72554721824f1d2a08bc2fd86d504b6350cb4d87d70afe06246808f33040202be21391d08103014412a808480a302140038f4d010201446848d01015e3d140718e79038e17c4680844908d211b479e8f332c121ad42e58d1120dd038e042808100a207744a740af810a02040288241274501460408f4d000e390c0578f4500a239e4234846d010e3cf479988270d6a101c43c8cb6810f1734224846908da3cf47998033228101467a680af1e8a390c2e68081010a001c22480871d2a11a42368f3d1e6600cc20383d11042216402840af9c8602bc0408f4d010a001c22486e10bb2068473c80e308d211b42378f3d1e6608d46808d030402463409b93612cee5b8413d8d43074e11d42ce819c846b175c01981b9009e1024ad2930a834317643708c7d1902094c6a184691e7a030c6808d03273e4d420ceca81030b130c53f4137854a5b841d1827a81c7021404086e1015e192487d40099fca05cc1e189290012038408a8d7e815f0204121808481033d3404280071e96020411480af01c63a54117944281c708a49698f4b1c86174c12682491a8639e402980e31e8a1abcb6540e39c8608a41248e790bea09346a1805304963c9c2e98639089231ec63f8137030a59dc0718f3d0d6211d4345888b11121eb47f281a105d20bac173819d1e661d24970419d82e60f0c49483d110ae14c438984030eb61c0209bc0530ba618e4224930b0fca04dc799829108ca1ac479e4137904617d40b98234815f02041148f4d1e96021400384491a0204dc01f89551e8a171c357819d0fba02ba0cec9551e8a3f7c23281dd1e7a39e420692fe826f34040408f4d1e9618e404280070892390c2e9822f1d2a04dc73c81b9033a3d1435780af0523119412682911e7906767a685f503723d2c040822f1d2a18e4003819d1a864c443f282a11e66119479e86b108850a864118f4b0ba605cc31c8449046b0f0c494885709da1c5437e8fa31e9d06761268084826f3d2c0408e43045e021c74a40af9a020a8479940819e9a3d2c31c8085000e11240578f450be21abc70e887d11021fb442c8fe5026e067468082351d2a414c98c868b1a86020423996c8846b07ccab482350bd217ac7a78f33203e552c6bf419d826e3d3400384491c3a22047f2887d0fc641bc799819d10be39e20cec08503ba08fc7ef41379e9a001c2248e1d10fa1fb43f180851c8604dc74a90531a86094c73c81bb1ea104de00384491c3a22043ed8e431c1e340443e87e302fa021c73c81bb11264c440c4802f1a863ccc0468d7f00ae0f1c85340af815e255404240af9e963d340428007015e34041008e430ba618e42248c7d190204dc74a819d1cf217d41718d4320a6409c3fa96770f6258ac79e8301adc6))) (q (q (ReplayFast.packedGroup 6 0x425c952823b0af20ca459587590afa278c196816d01460a8c9668b150c96444c57a856b024a41c445388b11f9e433c4e795c3232a2c7433f85170a1a054c42a80a716e10ca62bc88bf065a0ca47f3864a86530cb42618329119623340b680a3259a27644d788ed13c10ca626187590aca0cb453b95bd10c64274961816d01462bbc7c8865906521dbc38b8af2917f15e411d832d02da028c9668b1915f23e4425c89af06522c9a2bcd2a5065a3f9c45f823b065a15e40518b61144a284c0b692cd222640548a64b61865a4ae48b3883122822d2a2bcc8bf04760cb45138bcb02da4b34051911316be15e45dc48ed947a384ca7648bf865a3f9c95288ed25862d840b688be9547384c51e48bf865a0a541da8353229a22fc87888b9213a159460780a3198e427441990df22421c441e690e31545303e0518cc7241e2884838809091db0cb47f392c316c208ecb26832d11d623b451489f502da027c26189af144628f407583291c26303a5b0c32d16c23f9e0b682a296c34b0c14a823b01461594196816d076a0d4c7f38b612336434cad8956e96c32d849064fe7865a05b41da83291fcd48368558b5a96c3159464f920d1f122d845a7853f10c6196438b92d48af31d7415481250af14b0e19692b982da4b32952c32d052a598a194c0a30651486e35d8eaea0cb20248318bd496932d243a94fe980ea3fa245ac07120c91f7e3ef871b24351c963928533116908ee196823a93cb3e144f24d2d815a34b293dc5630ac20242709c0eb248e384a8b3ca2516ba397e4188bca954727cc55189ec9c274f2c7da4d95a0c649ec1594cc78972331a6b5cddf0d823782671cd6b254932968b392b9194a07646ca4cc5998a338c72f8e1299a3572c05f8663002e5aaa662cce3198a06d46684ce399c6397c71252bba29a1c5cb7e88b8994f070465352b9a2ce07340e58cb0a56b38d41618ee4a28319648a052ab856e20223cdc79b20e136364428fe31a92047215fcd8d057e363a911c6430d55352600b8d48998f130c50a441389860a34036860d198e4b8c209516f851a488a670d2d70f2d0e961d28f06927f130c49f496799c2259c8b752a38e22037c56d811ca4ef12fcad45265895a2df2931c74b10d53e1639f8f84998f162c25e860d198d3b2e3578ecaa2ff1cac8bf4ef5899a10ca2b9c4e50ae50b4e29782d28f3712dc3cd43ad834e098477a40b9875a02e241cc4a1107110e60df843885d707ac1754641837619021ddc1ed077500ee01d96c48cef08ac33b525f8452550a691c5f11a45308ea448c228ed7171c96142218ed6088255bc1e7156d381e3938e06a3d70c9c8f547df8e4e1f7a4c7c525131d2d1e2368b46a493160c924489d8c362272732c73b1cc92a4e2758a929a471abc6915245813a4cf257bc44915ed259e1978966a427158c9094b2983722ca227dc0bd01e213ea55fc76b157d0eae6e883ab05be368a76cc35f1db126461af89909d43598415395a1281d30de750874f0eaa1c9c3138c36a47f12b45b7523d84ae09bc37a4e55914e39544584ed9873a264640b89911f9e433c29c853727553b1619a850905824eb26b2cd651d8a13bc76c522d82fe05f41a88946a13f159484f5227871a43427d8cea71f623a9c25c8863106653ca904c283234147ce25f84b916c5474686f8b56894f15ac25351cb8d42376241cc287015a10dc06588390f8214e490451c98d5252ba8e1c1fd0ea5468e1c292baa02f405c8d1516985ba192a298c56b079e14c438b916909e1456e39680fb064e0c3a805d00b22b546de8ec864aa1cb279c87251b1967220c432546d3a7be4c3c36947c78f8e033a8d7c72d2b4146b632d86611429355e6ab80cea31b106c7e55173854e59828b5c0ad13b5459e6548dbf03a6362a8b1c9b5265a29428a0c56b115143fe4868ff0a1cb24b49ab8b06a1af13949df492d925a4bcc4ed50d58cb60a14aab90d70a72528a844c32722c541ee419909d29e141c632c9412a07305bc7cf50158cb2405445c5031a11224c2817c8a71261405684e9412902715a4409500b895e56ea72ec3851cb9115e2b38456a00b0f6c8e55001a86245ac28148138eb2204a7ecd27721fe545a7ebc56b21513ee62b491c29c3b003c01e91728dff1bfc8d8497792ee38727cbc09b1f6a04fc95545a18b4a3e5a17fc2ff0b413da602c9151036216947508e5910823da27d5cd111f1e43527d1c46909c13e5e2d7867a9ed30164b3e499d805a26727a8c4a309722dea782c0f51be53b8e1648efc9d2308f46954e8781b60aca73bc94513fd387679a8cf708163ca2703c7190e9924d609389349b570f241e5923e8f53014c3d44d6b801e0aca6a2c485013134ae0468f969a231784b214d0fa60212fcae08a70905702748538fa485c720ac1718e569a0712e452f4c7f89762ee21eac3d51d5e3a740ed8cd685d30ba470c8cd703a63aba413c087104e335a63dc1e3085200e47d94c65ae264d0a630cd3f045a34aa429c5c726a618f44294827904e3ab21f4c3e91b6d084e2058212987b15fc9519352982b10042704c0b8072512a5fec04f27b92f8e3a1810f1f0a17da561c54b23e520ae171882b1c312b0626f95bf09c12aee2bb90c4956f00d47d94ab39d0a3c041178e2a955f13045f14a8195025bfc7314a81950206e47828e2a950332f40db8ce89477) (ReplayFast.packedGroup 6 0x159439485850d32503c18e83a1114a206c8788ea729ea560427688e109e25434553951f15a513c6552921929ad13b646388c9139a52144e5444186f62ef40ac8f8910da20741d093cf281d0dee285815913ae2a6c431886d1066186484e881d08822b542b1837b02da02ac27680370a5e1c2c27883cf15961c5c44b80df2bde2a84a68960d0d3104d607d8327026a0df408e8035239d13c60ac852f0a1613cc27882cd24963bec1938aa08e17056401b852f0a162b542b183cd108a13cc2789177059a0c9c9258aa089db05642b1912121be0f3438887730a763e0a1bdc50b13ae110456a837b159613b49e4803689db13b41e791dd1bb90dee28589d71536110456a8863213a20cc491892502b22a8c01b837b22661c2c2858a9b10c642744928923154600dc4988ab1025a051c2a485470c3205642978ad50ac61c5c27883cd155647d4a2791bb069a2b741a99158955701e401a8529253610b43748de894ef4f2c53b4441953621847e78159155600dc2b08aad0a160564353814d01522ac41ab84412b72029c81e8ae8955b056455580370aee2a6c4308fcf2c22142c83c8147154204b49194aab8aee142c0ac90df01d654343888acb0a664eb4558812d0d4e051a54dc50b02b23e2475394f5006e2b54a868aca93a7491c83091f48e1705642b2850b15d251c425b8455220e39ea285c50b065a274c01b857511b62a6c0758f948a1702ac385850a953b26441af839a8a17274c01b8575153a236c07590df15361c6483c89c52bc202ac95e832d138e0ad4154850b1aa12a6e54e8aab13a600dc0ac90df0e221d6454d909f116214cc87889cb1d4e54344e64aab8e1605b4055470b82b215944e9803706be39543854a9d93a637c401b4a9b82b215944e980370e171c2c86f48ef86fa1cdc47749d3a86a056248fc5612b710deeb08815986f60564564491381fa13ec0ae415982b20dea3c1c74922f1113e9318cc486f70dec935891286f7274c48f8a9d089e2ab41bd80ab06ae0494489838b279e503c9e380a7015a2b648e486a90f06156424a96d91d51247e2278aad06f602ac1ab80f3062e41b2489cae7089e2ab44898a9d06f602ac3b090b09227247c48991f113a5247e489816313a5244e573837b0156113c556872d1d42509a1bdc16d089e2ab448989d31be20dcc1bd8037153a2b9c48ed03122a9244e2278aad1226037c0758037123a247c3ae856912621c5ca948803114e141c56390cf14622a747338ae706ca4652518c1252cad244e1968aad20f2046c54e8e87055220c457390a50f3a37146b6444f889e244c54e836d13a64af401b836f14622b9a53bc0a1105528c689789d1917242744d0c5692c1d244e227816d025a247448f8a3106d203ec13e829d05322b9431d81ab049251f41a3834d25662b9c182855524f23e7c0749341105645ec4898ad08c7703ec18f9048889f02ac2278a9d13a25784573444f934218ec56880ab01f61cb419389d1271a0df45738699281e0c741cf8f0d1d3e206415286e50dde1bac84e8f0b1e121d44227870a8c7729dc56c89d115ce268405595e1153a03ec396837d064e476431d83110d32503c563831d00da3a7c55b8cea94ef274457389a10156445c4e980ad2bc229dc54e91d9281d29de1ce9337102d27464d080ab222e274c394916511422b9456c828f2015268688b89d301560d4c1af835b15ce2a743b3872929ae03ec19391d91142202c1888699281e2b64136831d1a59246e1c295ed049e51f248cc3b505323e42385c71120cd14d693e83a085e349ec8cd414b8aca391a01bc03715be056401b8ac915bd00de01b89d10d06434407b8163014e0d4c0a580ab05e22b1429a8ad7095a1c2c1cd839d062a5a44a07470b902e206c41d90f125f914d601b8b5113a10bc601b89d10d0648d40a580ab29ea218441d84bf0a6600dc4e88683014e4344974853b0a6a0bc45718ee107122a6a178c03724d627420a5c0372c9a274201bc14b15c600dc54d82f110622aaa178c14b15c600dc54d82f1015605b42b2832d06ce246c48c92952ade14cc562964b097202442bb9279007a20aa178c14b15c600dcaf08a9a806f052c57185890aca00dc055899106be395405583270e5a419c1cd8711063a28443a893770d3100de19380fb05e21cb40a5891b230a05b46d8939b06d228c4570803701ca0c440f3825500b2473c2aa92d72a0245ec20f84c31a6237da178c14b15c64ce4555414b85e202ac3ce870b153655ac33f851502962b5a385c2f101560dbc55582a905ae1e74196816d0e16373a178c9a1153615941ad80f31236246418b924b073644042838817103214fc403909d05e21dcc1538711221a237457049a194ee2aac4708d1f134129dea6b867f0d52145456b441384fa104c42a49cf895e12a45b548ed8d6a1ac47258e7d0372341a466c6af0d623daa465cecf1dba3de43608f70917f22fc7638ed10d623b4a45fc8bf0d761ad476b48bf9d963b2242ace4d0d721afc7ba44138d6e1b047b64291814e104a05cc3b1052202e240acb0f1d3903b607694d88afb15943ac8e550edd15e678c8b4a8a6f18342c584bd1a95145e80692c1289643da286c5371f390a8e40a82a2865322d485342a3955e2e8c25a8bb6852b15d404f813f231d08ee04f94b482a7054c14a83711215025604a868a82a7)) (q (ReplayFast.packedGroup 6 0x16e42e0870b102209f41d1817902fe44d40b783e30e3e1d0c09685ce8e872efc493471f86620e447728e351c5e0b143a38f2485270a4c01b470b8b7205f401183e30e16049c38f895d07063eea38fc167128605fc9cb470b92860e8c4bc817f0e1625741c890e08e1705e40bf812d02de173e51e8fcd24ad17062dc83a302fa05fc1a983470b8225e44ae90e106ae250cb2788ea8b8305f40bf85b906a60d1c1d185c1128e0d8c1b2892b11e2234a2e0c17d02fe0d4c1a3835f06ba0d6446788f1124d16e61d18971134e57846e444ed862e3722273c4ed134e0e8c4b884e7062a05f40bc817f048e195c2dc898d282622cc40e839b06a60d641a389568b7305e40be82470b7616b4051867502f205f412385b90cde587c01b45b9827e139c2d5c17902fe166eb0b87471dd913b6273817d02f215c412384ed027e44fc2df85bb0b5a1c74a55874708da2d1c75c84d70ce513b62b8859a89cf05f40bc84e7048e16e485d80370b7616b42b880a30ce6328c0bc817f09d9166e2dd85ad0b3216ac2cd45b989ce05e40be824702fe20242de813f0b7116f60bc817f125d139e1d185bf02f216b40bf84e71c523574075871c89cf05f40bc817b09ce1e9442886dd048d16e62dd85ad226a3f3433e85ab88d2342a123c247087600da276c13f2939139e0bc817b12021e941d2c631040d0e8e0a9803702fa05fc1d185bb02f216b41d284e709da16ac6eb8e27045e3fdc9f843a582a600dc0be8179227605f40bc8153006e10ec2d685bb0f4219d21d1c153006e16ec0be81790b5a0e9421d86750f420e8a1d2c3a90747054c01b817d02f205fc7218eef1d2a44ec15e822b07460e92273c4e702fa05fc1a38153006e05e40bd829911f2060c71a8e0b05ce249c18f969c89cf05f40bf834702a600dc0bc8e831c4e139c0c1829911f116ae276817d02fe0d1c0bc83331c5e0ebc79344ed82fa05e40bf8e831c2a0af474283af1bad139e0bc817f2521133e04d803688ff03e439c87471f6e047a220d3f3006d0f262b8816724050f1e2a4929e8247004c0be923881e3333c73481cf1c2100962b884ce804315a438b815880374fd401b401381e2160c9d085bd004a0adc010844108fe03c41e480a3006e15dc2e083c72242004c2dc85bd0b56006c09685cf032a1c7433a84e7028e048c1278259068d048e21d82610245139e01080a3088203c400d847f0aee173c1e4888f0b5616f41e391210e3a04b42e0814709ce093412b834689cf16e42d586750026065401b843b04be048e40480f10b064e8418a832f065a045409187a51989006e01080a30026006c012906b08fe00dc2dc85ab0cea004c0ca96b888ff03c401083c72242160c9d0813f0146004c2d581950b7a009415b85ab07971c7477643c982de540a010c3c7224216f42d5871d0041048e4818905118a23dc46e88fc81931c5c1e040218b7a03c42c193a1004a0adc27383c90b560084064832f02125244296874124c1032601080f10b0604fc2de93a1004a0adc3b840218b7a03c42c193a1004a0adc2e084ed111e029c88d849b0042004c05283c722420f2c273801b1dda548423f832f2c7e05bc0a1813b010213843ab89330c621d44091852b0e3e4a1c08e835300d203243e087c5219e219c3be850b1351170600980250b8213ec34144ed8042004c07886a30b064e842de802500360adc2768dab0e160cbca9087431dda03c42c183c70e8e4ec43a49135021e58623a1c0f10b060f1c27383c90212045429687410e8644d4b0c470b89da36ac2de80f10b064e8401282b70d46008400980a5078e44842dc85ab00361c2c10d92870e3a19cc12c82472a4211fc270816f0ee3372c6e882c11bcd1c2e07886a9078e44842c185bd0b561c2c2b8816f02461c7409e963e8e17008400980a501e21aa40a9858327420e4487284ed1b561a8c270847f0042009400d80132a4238ba276c5bd01e2160c9d08025056e1aa43518021002602940a983c7224216e42d5825b091609bc13391a50f4a1c7433987711c5213b4872870a8ee3004c012802100360cbca9082468e1716f407885832742009415b80130042006c404952108fe0a8c78f450ba4f61642276c239068d110607884c90d46446a1bdc43f200e11c20acc35b2bd502ae06f9266806f142c0ac80ab024e15941bd8163153628f44318037213a1c5c871956286f749ac05542a9862e2372055c0ab08820dec0ac84ed138a0c5c15489c70e1600dc2b09165114a2752154c0ab09da11044e2831706f61ca42c2815906aa0aa456790dd21b6275401b89cd12661e64272857511b6437ca8680a10bee1e0c78344ed815611041bd815909da1c2c01b852f0ee257bc548477182b20dec22080ab09da1c2c01b8f8910c6427429785610e521d9c5ee87910aee1c5caf7877115322a5c92a95188f230dec0ac8441015613b438580372c220dec3b3812d02b211043948585028e1a9c3c891cd001e541c15b85b711421c023c8d5cb2a0d1c2e2c284e50aea4484385812d0ece40fa385c0eb21be15d446d8a912b9e585c94b8317159a5272276c15909da00dc34cd0df0e2213c62b2937c89db0d5c0ac85610a5e327c48f91a10c9624cca0740ab86f602ac3ce816d065a50a2220c37b0e521104055836f06ea1e54190879d0f22518c1db444186f6110401b93cf02b2) (ReplayFast.packedGroup 6 0xc9c3968f9f1456592c20f92d7112d28ae8ec83270e5a5402423d0df224203ac4b688472bfd204e8b489d520f2037c40949d7863a060c14182291c2e552cb67811c93ab1de41c9816f0f49274618b91b6939b23dc3a849cb82c627ca4e3cc39188608ac60c49c5879243924d4ce6b19e63c7479092f71e45269e01e813d208647324cfd5591b2d12ce3f184b293370514a4349999e6e38e41188eac932f378c6c882311b6d04d639687950621004e00981349313004c53b48ef802623ba194c013065125b60098aa28477004c11d47df80261f7a05ac013016925460098950875b004c1d64943802630da369c0130da524ee00990049257004c7cb492780263eaa415c0131055014600980508eff004c3bf475b80261d6a389c0130e25249600990b89247004c9c4490580264842334c0130cd1240e009921c91fb004c92448f98026262247bc0131f1d1a4e009869291e3004c73248eb802650ba471c01325f1237e00991de91bb004c97348db80265a8a46cc01321d5234e0099196919f004c94948c9802654fa463c01321f12316009910c9187004c51b48978026473a448c013259d18a60098628911f004cb11461d8026187243dc013287521a600991c6909b004c5164805802655c21f0c01307c1040600981008fff004c76647c1802650023cac01319851e46009902a8353004c0d4478580263e923c1c013214d1d0e0098a388e3f004c88745cf80263ed22e1c0131f8116fe0098fc28b7b004c2e140278026009a2d5cffb224a49647ca458b8b5a549a29bc53703a23c6a29bce0b038a38aa19bce3b066e3aba280c15321b113fe62096328437086c01b44ed8c96196457e43a7848e054c1d3803689c7100431b42bf89da138c15f44ed9aa2354c15e8d4e897b178499843cb8a3a148c82143a3813a02841c6c013232e3e1a1a8c5230e9d0c4e2db90590e390b5682c918d231d02960b580a5239a0074b004291983e30842af40a3825e028c25184ad176d04be25784bb09862eaa051cbc109722eb200fc12f09f5004600883a3003e1e1418983510746007c16a80a300221e14189856502f205fc14888d3071a35743cc8b1312f10e361d1801f05aa028c00883130b7e05e42d6817f01be03ac4b6871d0a5e38a43cc8fb912f10a468689081245a0d4c06f80eb12f24aec4b640a380220e8c00f8785062625d41a889470522234c26180a321010d4616a85651462438c46988b12102212c06f80eb24ce25b216ac7110b9d0a461d1801f062625d43c28565025a130cab784ed12f1028e06f8350802316ac06f8291003e0e8c18980a301d6259400885ad12da404c29787170782499c4b0861923ee218c96589688147037c00f83a3065e23ec18a831301d625b438b9267109a201405182d5006d0a4600f83a306260a4406f80eb226625b21a8c0eb0ffe25b2148c3130746007c4ba838d065e16ec00885ad06a20a441e5874b0e9216f438b896d20c214044b2867321e645f21e5c3a30626007c197838d06a20a444ba88fb0b7605e42d683cb20c22594339865911b2230a1e5c5bf02f216b40bf83ca852325d413e88fb0aca16240bc817b0b6a16b44b086370a6612f42c593c3030221944368659105a1f244b284df22de10f4148435186260e8c00f832f0022006427f807f022e043c4ba832f11f605e40bd817f09860d443a0874b1b3e36946cc8bef083e2fb429644ff821e0c4c2c483a3003e25d419785bf0b7616b43a3873d0e3a13fc515906109ba2594339917c89ff004400c807e871b007c1d1832f11f60c4c2b285bf02f205ec2d6838d12ea113c034810f09fe1cf43a4871d267e3f2c1f7871f12c214cc29b471f883e130c43d44ff82f605e419788fb089e04544ba84ff0b9f1c5c86f896c89ff0cbc47d817902fe0a3474d8e230586359a1c6c01f07460cbc47d831302f200440bd85ad02fe173c3a587490c5e1c7c4bc8cc50eb204541c684ff12d91c7e00f83a30b9e18bc3a4832f062a1e14189871f01be03ac4b6871724ce2134402909922ca251a38fc01f074600442d684ff12da1c5c4b088fb02f200440bf801900fe01b464e8ce68b9f0e8c00f817b02f20cbc47d886b022a16aa1d2c32f074916f60bc817f1b090e3638b95dd11223bda00fc5cf003e0c4c2df81790b5a05fc1c685bd02c603ac38e9256871b037c0bc817f071a44cc07589528b7b16f446745cf82f205fc2cd85ce8b7b1d7406f80eb2bba237a00fc313003e54ec1a9817d02f21c7a00fd55b0eae1524385953b06a6007c47588a3187e267a00fc01f114616f4075899e8e3f39542b295d11cb6195c13e82468b83028c01b45098aca43541428509234116e62b288a4803f15940118011003e00641cd90dd103221a44cb909d0a7e41ca276c17d02fe3972273d5b90c950e360a583152ce613c21a8c17902fe366c6e782c51c090c4e2dc84e70b820e344718313051e26644d143138b7205fc0be84e70b820e34471835112ae0c4c49d83550eba13b434283990a72206484e893121c650544cd438d82fa05fc1c68957025a39721c6d0ab1b910c4e39a817b02fe0e3408183128e171d9caad45cf82f205fc3c145c1874625c42dcd65309cf0e8c2e784e70b72170438588110e861c7a3c1c5bd29391d0e09683a302de1e1451e914d13a225b238fc8d3128e20c43c245cf89ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa5614a80368fbf1f7c01b4a0184524ee20a9c153006d168611485a093e708a48fa49d7845243fa4e8c2292a55272e11490d6925724ac01b49c184524d7a4d5c2291a55268e1149372923308a482a405184520142110c221006d24168da80368d2b1a5401b4903920a00da334c669006d1276114849c91d7475401b48e7920600da46cd0ed006d22f68748036916708a488c48ad845236ea455c2292045025e1148096912308a487d483f84525a0a22cc22908b116ce11485b2907b23ac01b468f84521a3a415c2292a95204e11493f6901f08a4903480784525b82401c22926d52006114903e8f9708a4807472584523fc2340c2292c8119ee114954c8cf308a4ab64675912200da337c2292c0519b6114926e8ccf08a48d3463b8452513a31bc22928ad18a611493ee8ae708a49ba450584524db2280c2291fd913de929803689eb4cbc01b44cba69600da225c22925a10ee61149270874708a4915439384523f7a1bcc2291f310dd61148fda86e708a47c04245848a00da0cac229032908e611c8036847f08fc01b4243848600da11ec23d006d027e04f8036846f08dc01b421f843e00da10ec21d006d063e114818e832308a40c8436f8cce00da14bc297006d0db6337803686d308a433d42278452089a0c5c18b006d0d9e336803686cb08a433a431f82a20086010913482a30d9c32581512a222f1438b8569063e2d741b98a2506d22f2c1b2812501f6423ca4d436982a20d9c32583750c523bca18fc15106ce192c1b4831f02da0e4c1dc436782a20de41b68a2502a20de41b5836f17960d9c1c98f2686df05441b7837996ba0de41d184f486f305441bb83791cbe28921d1c15102a600dc4d1812702ca49fc1d18bc120022eda202c5e10b79100e2028403019d0546265864b02a200dc2258bcb27ea2d7427a844b24d62f2a27ad0ab1449132e2258bcb02a200dc265844b179613d49358a2489eb112c5e5838b0eba2e1c1ab8125279e1a0454582a7063a0cd440788190f7e0e62265d3f516b9129627d875a88971de41e4c7a5000d0a96a69803682a30544152961d14490a965c382a517960d7c22581510792497c19384a506fa1e9478644a5a84e2d721e4c151064603ec1528bcb0e5a47641e48c3488970a945e58151170e0c5418e8a8b0e5a587407d959d186a28941e4d17316b90a961148151170e03ec9e7832715160a944eb415182a228945c390d10d0609fc12b82831d6d05460a88bc10c9603cc5c3835b05060f245ae839d102e44e44558bca87930a0c48a41518c9603cc5c3835b050602b40a88fcf102e467a1d3c37d28c1026e1c98021170e09fc3d285650e52004404d83c90c960b545c1852f0e2e4eb41d342d5864e03ec08e90790e521614272857521be03b416a8fb70e3602a42e792890e3e15ca1e4c56521560e9e59c876717ba22845be409b81be03ac8998b8280430e4c008827f0ae246940b79653108e126c0108b8b17061c5c2b4809b0c9646c41b3914d115204b445c88bd028e186441f80df09ee13d48de850516d640842658b7516fa112ca33409baca62e2c3ac816f108e2e0c8d2907901be15a438b849b2a521dcc4018505114e2dac41d902109962dd4a348b7c804305bc42385810042192c396903920f22ffc7db878305a2026c04680370cf24f32010d653062e03ccaf0802117910e4e1c9832d02da47040a990ff1f290e4e0b6832d0f3a054c07480eb00220e4c1d4836b06e20e9c7bf8fe1121a523445a851d0a461e0c0a2808a874f054c8329237074e4154ae943a782a600dc1d39381027a05142808f9910790e4e0b68393065a24621c9c01102da0cb40a98037076a51e49dc83930c7606ac5d482d10cf25ae21c9c12d02da03a4072947902a60cb49dc83b5002247f4a2f822305a2236c07c964b00b60afc1a588090e724b5a15fd04b056e16a42d887270c6e1d4213fc27f21a20ddc13f82bf24d61e92176ca2d0d050afe515827f84fe280415f909714490b4e01a85ce85a3028441542bf84fe28043ce827f140215940b68a290eb20cb415f857705a2288495e90bf2a1a27cc3258a0d06c61c92168c75902da1c5caee959f01be229c83c9279219e192c3e5914c857f16240b68153006e239c50a8cc7235a19e479b941309c222c44b690f1241e288213fc39304fe594c0b18a25057e272c16882d31bda2702169d653144a0b449e78b530c950b462b288191036427487890e31f12505a15fd653144a1ca445093f5143a00dcac0886d103a501c18e89d1138109fe1c996530e5249ac4738a2505a6192c1e4827f242e0cbc08d812101ea01dc03e8027141a14cc25f92df10c221b441d881d16a627ccaf688a127ea088c33f8a1d006e5564252853b152909fe1c9926b1382594c16983c9144a239c394827f144215d486f851711b21d1c38c95ed056a0afa13fc64b06361c5c13f89f32d0a0d5449888a7115a22cc4038801103a0bb416881b5073109fe45093f5143a00dc13f911f2b010f26b298a2501be03ac1e442d3aca628942b2838b279e41e434089c101be03ac153831d05a628821e4d13314410e4e4098393145226ac34187a5079228b607480e509f5204e1c987790f4a204c515c683079202c405b89d580221e0a409c9d511ce211c51091a50ae21de41c9881306a6502c1ae812d0c96051c01e80fb01ca) (q (ReplayFast.packedGroup 6 0xf0c018899d2dd22082627c5c70be615025c1cb830d7a1b046444b8398921aec6274217842e265627288452daa17024acc1e30a01177e2678026877f0efc144828d17050efe531828f150d085e28d821712aa08fcb66842e842f00fc28d8217085e18d4aed4217842e0efc0bc803f09d6133c0398026877f56d44ac421782f213ac2e0803f031a1c942ef946d042d0c865ea80d910110c4e1898153053a30b2189c313027e00f40a9863b2c3d0c4e1df8649062649740a989d306d21784776815306420e8a2d5c2f7269d0efe92e8153077e0c4c1d8913a877f0c4c0a9832b129e5662189c313077e010c2d592ef26e22fba2d5c3bf062649742d543bfa4ba0c4c5ea813f1bd10c4e2f08153185a0da43228313027e00f40a287a118fa536c1df8523132a1d4a106cb8b04190c4e2f0815306d2191461689d30e3a21041898575255247fc90f852329b50be629682f91d0d28e68af8a3883b706bc304416983b605a21d4c7a107510ebe02181530276587a1d4c3a90b56010c0a986670c8a271c9c183af045230b423689190bc252aa64ec6c10d6a3aca3d1c3af093916ae0218153138e4e0c1d485ab0f462fbe5f783b48f47054c5ea8809028a08a438696708b570ec41d9c0432c3e054a19dc33d0676410a1d7c46f18590eae05082168753010c1234217813a009a090c01105a1010e14e81210f46085c127824d00860e4e24d80a31f520a8a021c29d07260eac3258043075e0ea410b808d014204d21d5c3af0766010c1d4827d0755085e14e829902421e8c1c98c9d00860ea41d983af02a655642d58caf19d62a04403821704f532be6738152993b05446878cce8727054c32d87a30242010c14c829d07660ebc0a98caf095e130c260839314de570453f439382a60ebc1d982990086048424d85ab193a0e4c3a2912519d70a642258152993b010c14c83b3075e054c64e8ce78896374a1c9cdd3072634242194caf999e30b42d5cdd51b5216ac65781b70ae6365a667ca7b02a212ec53c4cc787f602ec2494cc38c920d92090c3b302420a740a98ddf196711a46164c9d85320a740a989d12215048664e81208b5716ac6ea4caf9baa36a40e18cb28b5736a40e28dfc8243010c14c83a907660ebc090808d0b563e5401e8134993f19e42af4bf58a3e146c2758bf4956f304ca2f48d188521cfc2fb419191a234fa090c3b30241010e1d980430492054c64e96b882435ae40a94043875e0ecc021964b02f60a74168945880870ecc1d7815305322adc090804302f60a749228783035616aa021c5e50086064264ec299183d32661a58870991b30b4b5c4c5d8c921a0200ec01d001e28d262bd6db031e003c8224c4d88de49e2609c035007a04825e2cbc51825312e2f0846d15c9213e3ca914f004d127e24f884e987f18bca154c1d8e36437a548c099255a091a4acc9c724ba307249dc147007a18ea32fc6590c72197ca06868a85ab03ac16a473184362a4230ec95909ca51049448731127618749c84c3783824f9251bc6b5146d2ab63268aac852b170414a4135ad3a04d24e6c01113990c4e2d3831298431304752475f807e38721d3c6210ebd041608283a6983f06340a944f782a613da5e5c70d17952e2e0bd8b8a84430dbc11046818d02054a156c37d2a76170c1a58abf055a16f25f1c17f0e0e16f2437c14310dd150611685408d0f0704343489d80222272495c09f1255080e1018be291e31ce44784c0f852e068c6078cf1107a062c1234a9b9536475cb3088a721dd10ee2d681790b760da421d484782de211a60ecc39188608b463a4c0f8b62169414d938a97eb019c0134bef827e2f525f6c12d1f752a461be969d074e2a441a34bcb868a1db25e4cc19178b31d41188c42978330e463a822f18312ef664c8dbd1a3603046574bbb9f5235249574bb799f6335c1188cbc975b17641b44093812605f409187951b8d2e8e31f808304312e2e044805f004d2e1e6258c4d0abd19360fb96d08907120c3264b7598ae317415e8c1c96e354e4605811c96c31ca48604b5d865e1d42081c1031d0d2d4e38f87969673214408a886a9627072466f4b0f812212e42518bba8d271e643494ae99c4a35a41678ede95bb387c56e81d31c2d2b9e07487831f6e236a572c70729552b8e1678d5895c330845fa82cf19192ac6558827695bf3d8472282c51de12b760ec8e1e95b343947b08e45059e360256bce491ee60b3c6c14ad586ce4a2c41e4acf95a62b3c7d04ad3897212ec0a84acf959e2b44ab984c316e92b465639264959f05445b99573158d2b2e3a195ec9593130c25f8a0c958f130c2578b7a82bb0934125815c958b04941ab875d0aca5c82555c16b1fc60ae4555874e95630bf413a4aaf8dca1b848a84aad807224340ca440f902e20647e790cf213a42dc2074aab8ea216a44f24aa7a00e178c1b44aa58d42231a551c7110e2e4742550c64906d12a6e1ab905e91bb1a8446e4a9981ba009a54bc64f044d2a562f2836495230aac01348bf844e04cc38948558bca2852209c8bf08261af442a4a8b91ee3f2a53bc6090b7928e6b6a8470946f172c20385f12af928c6a97836894530f34512d08d28f528867c487172989269e8318885142108a611489a6943b08a48844a15845240a24e9c2291ae1162e114858a847708a44e940a58452029201bc23b006d) (ReplayFast.packedGroup 6 0x264c2f882d304a609440d681ab032224a48f584750e0e20447e886cf06624074477855925ae171424a83ff0802183c43987ed10b22e8c34586391d1d1b3e6c691110f622d5418e89ba85a70a5c08986d90dca2864377888313261bac3cc84430e5a0c9c3a8871101f6250c14d915b062222241a9825706fa06446c68475222229fc8568a828227044c55782d282270b4c3678113088616b42f088c694d70bd417b827a85a70b4c50ccba9052e093c22187990f25224e0a1900720861c02438ca6f097229aa403cb6f015a27e2221c811088514d641596d10231110e22184458536063414b4443888a044c2d485a5052e0a6c22186cf0bc219ac4e081b10ebe18ec4f9827a8887044c43885e70bb6110c14b829b0d5a1d1c7218183112632047b488070a69224eb2482490b2121c62218943088a044c2d485a5052e0a7414d887112522a2444990e5025a15247768147022e189c2f688e51f760e8c232801707b2220c0d884c7129a359c2068d69148521c62218943088a044c2d685a7052e0a7414d824d049221c4046812d14320104402863b207a15dc54081171a9a2fd45e58801179e359c6338bdb18dd2a0609681130b5251fc0a34a198c4e17b2221c1130b52110c378c3212555110e14b84430dde59243778249049a044c2ed86ad111214d472144438226179c2ed8943088a16b42d385a5052e0a7414d86ad15020f1c544824f049a092443886f1207a2adc39c8a19002e003c2bb878508e21534549840108862b2c7908e6b1a6e4a9c71a4443822617142214acb9112359c9028d690d4e26c255bd259027a0d2a544c929203a4392540c01d143200f409e863b23fa43944944a19a09624ba221c2491dfa222422149438f3e532c3779134916f050c409487d9a7a349c64d92f71a71111608985a9052e111437285e10bca19ac00e9476888b0a5c14d818d04ae094412583530226171414b86ad032222dc47296490dde220c22281832d8621f245bc6eb2c91206e1c2812d157e2b2a402c46524a116467a58f451e6639e497b8d008a6b350c7a287a91cf10b4eb2482968227044c14d8297031e0b4c4028187030624e4408829b04fa164429a89be8b230a6c13e83a1102e206c87888b72272164245bd5bd149516467e7829b04fa41a41ad913d0a7256ec2c88a7f151a1eec52b4805853a0a6c4088113052e201445b8183148226d42b290ab2ade29448b28a68916f0a5c14d818f0226061a402c29d053624e40898297031e29940c181879c721bbc7214113853a0a6c14b818f0d5a126c089881112722a040c381831c86111436c86e50dd638fc71e8e3b0c72171c73b85f1095a12fc45b868a830f0a7414d8a65095a12fc6818a612afe2972089c2970536063c0c3849b00220a744088a81156e04b44028e43190237a408b81131a0235fcb0b80c3059e350c7a7824d04ae02240a193312c922afc66883e11461201614e82970536063c0c3849b05a6250c408801115022adc096827d0742206c8788f89102e433c25684b90db21b943a390df01224d542bb8a89224e286421e880495130a5c14d8445030629248a68a88956f43941c88f271bb61b943a38d4d115624a2540c0111501250e14d8297031e126c1698011102224e44a18a818d4257a42bd88c725ca1d8c3cc95cf1c9e574a4a1c2970536250c5138a8d16560d6c0c1844492870a5c14d827d24160e6440b90cf088a060c8a68a4a888b0a5c14e8e431c6a1b6437286eb0496095c1c88e3f1c7638540c8833126865c4c5d14187852e0a6c0c782d3088a0a5c7158183030e110c55986e51e0d110e356824f049a09247818d331cc6014c22196b30c723bfc3708f00888b3bf43778f0685a70a5c14e829b062a0b4c0c789430496094412b8259088a220c3779648888b063c4c9819100220c5424d847515022adc91784952222270422293c917aa4cc44974a81862a0c745408319006a2eec57f499393263d1a55bca61062e291a4a1c29b052e063c55b8ae512860c540508bed027a03ac64c494395ca093c55b829b052e063c008831505a641949aa89430dd6273264cd2590e3a16dc3828c9897db2f5449793312096418400b80db2b912b9618a82d305360a7414b8ab7031e592437586d91252004446e881121ca4d540968347203a23dc4e68fbb23fa2f8c2a780db1ada047255bc011062a0a6c14e88dd052e063c1698ab7125200744088bed21c92ade008831505360a5c0c789c1156e517c0468783028601045ea8ae5125d35b65e08fb722fe4f4a169c0110dc21b9414b8d110ea635b45a4852b0a461914332864717ee47144e082d29adb23dc3a94a1f86ba0d6c50f84ad144d2f6e5ed8d69095a292a6b4c35d06b6270a6b3ca65029a26d26aec4b9019e1f144338ea69ab349dcb184d039a0629926a9c01111ee1d326a8c2a723d505868b081d303763322081c161202e040a4c3cf3f130e3cb243ec87d1ce51e4e046824b0f263e9c33c4d4f8656307a6a5d16b15fd24be497949c9a6308048e14d2d86ae41b2695c0f901ea476c0134d0f9d56335c75789871cad34263278643048d315662a8c1905862fc2683c65b0b8133c602b802699d7155c7db85ce8c3b03ec30e93e699cf437c38890ac89e71cb419380fb0ac214bc7c488630c3251ec95184f2995f322411f851d13ad32260f88ff88063))) (q (ReplayFast.packedGroup 6 0x81c428819d158e12ac90241a98b82010c2bb80a10cda1d1c49787071fa2051c052874503520f1c23295b309bd0f1e2e080430e0e3f4405287390e8a1d1c050866d013a15dc00887a50b0a084c2de85e708e20f1c2a993e904163edc01380db2a1e246c15a42138b0a1d9421f8bf70d890416008802720961cb408241a9827e2f543838043014a06a47f182b501b6543c01087a4835304fc5ea87390022050c09d88a10426027405081a92b96412c06d87a511fa179c8ae4213827e2f54383959d0745004e252813f125e2f54383824727022f1424383450102084c21e89c100260e8a151d61918a20a8c4cc4213894a3adc2529381178a04fc4978247090e0d14040808d1522117c755844917aa1d1419b84ed176e084c0b48adc89db04fc4978487068a02040468a910276028419c8bd50e7224bc0088fb7004e036cab2864b210e1ce47db84ed292d129609f892f17aa1c1c0088143027609f45e4824727020234243816d06720d14112883f12fa21a43c88207231200d44d5826104be192c82588b7218a1c4c06d8999094a1ce4276c07d2021129659294cb143e2b3a243c08d06f219e4040447f9e8e08c471f4319aa0e18da16dc2f703be315a0b7c4dd02dd0afe08990cc82df028c6fd40a582261952032c17902fa091a010c0a50ae205bc65191a5063204b485e81090042133c111847e80430c640329653234a029419391350e8228ac09690bd01ca15c40b780e9094a042416d80110d161d2c6518021108e16043c182bf08fe170427686ce88ff0cbc29a8cb30caa091a15fc10901be0cbc125821b04ba14d432d93db16720afa032d653014a0c9c89a8741145604b485e80e50ae205bc07484a502120cbc0088ca30b02019218cca2b014a0c9cb2990e507220c6400a812b08fd0c6605283271456594c1c890e5002244d43a0868b065e15c40b78ca3090e03e43ff82d10631121e008816f014a44d43a0868b02321e0c07483271456594c1c890e50ae2328c01091a50a0e17042438c048a0f0cbc14386551d510b6e0529653064e0b6c49a90bd021203a40b78391226a1d0419785711946004401091a50b0213b428387830c1e170410d86cf890e0d3cae5852c8c1f0a1440986551885141e05290bd021205bc197857119461604267808d011614d432a89c689db0294b298327126a42f4084816f226a1d1c3a0874b065e15c465191a525ae0d0427684cf013a14d432a8c2d048d13b607280e900221e0c81d83fd090e4e142e186a508d217b2252c0110b02022405a8cd10cc6155483b42db814a004489a87410d161d2c193832f2ca615c40b78ca30042469416d84a5028e0464044855d025a03e4461859f21ca0b4404f848b185a0a1432a8eba894b0b6c89a80a50e8200442c080e901ca02d42529051260d129616d80a5064e05bcb2985550aae572c83b90e518050b6e89a80a50e820c9c19780110ae205bc65196530b020b6c85e8109094a01968fe82230f0601942aa95cb1fe9129605282db217a04240b791350e820c9c19785711946594c2c090e508fe300c032c52d07f601941fe8fc504f609e432a823688ff42f408480e501d205bc19780110ae2328c1688027099e023429a8c2d12510b6e0528011226a1d043458327065e594c2b8816f194604b487282db05a2173c18cc03f013e30b432a897c85b705bc07c813d02310296b298011108e05bc60986cf01be1cc408f860f00e201cc23f80a5057e039400a84a500d20b6c4fb8b6716da1c5c2b4875923f61dbc4548507114e2bec867872d2372540216dc57102de328c010828d234a126c30686c70f8e226215fca6914c629743ac87172ce9029623f816f0e62047c30780710ae2328c01080a50cb619642e08a5e814b11fc3d8816f0e62047c307805900e601c460986cf01ca15c46518021226a160414688890b82029415f84ed05b63edc39f865916c6183418c8ea2911305bc2b88ca30cb6008223fc7b102de183c398811f00e2469423f89c1140211a44cb447f82de1ec4aa08c130d9e0394008860f002a1294398811f00e601c4034813d2ca615c46518021226a469424d85810b82029415f839126520d3c9ae85550cfe11fc404925d1bc60a3c74e831d2bee2a3caf28c288f634694008860f002a05bc398811f00e64e1460986cf01ca129402b805b00e204f42b88ca3226a594c2c08655048608dc11f85c1014a136c15f87b11f6e11fc446873f0bda23da3d8c5530aaa12641a7825921ca2dd2307c16f18261b3c07280110ae20b4401384cf194630b4046961f0c1e5ae2398c16f18261b3c00885711946160428f852b01f22b9c16884cf011a275c64646cf802205bc2b88147023603e42e7468b82de15c42c08115006a33ac0a34487802e0fec81d84da88eb1d0490a40a582de41e407283270e5a40e407d8475002215c46518581014a133c398832915561b4a052c16f207241e439684870ae211d46518581127630b455682470caa1a3c8ec80a522b5183e4eb96cd242917161c889c5125112564e78b7d09822d9223ac0fb064e03a408d444d816a51240134445a1be44844b695fe8887051c95485ce8227111408942d39a7e113469c429d816a4aba14dc38528f90a5e01f89f28227044c375879908861cb41938751052e1b9450c8ab307c603ec47286ef11061b6414e829b0d5a) (q (ReplayFast.packedGroup 6 0x4ecc0088d7b01b204fc45a802680db01a469f8e3d19f600ac025817301863cdc6f1813f1af6079411b8e8f0106414c3f887f30fb63f947078f3f268a3cb41e185d703121ebc03680e107a507965638de3027e35ec71e80a503ca07fc3fc41e59c7a34fc67d8ac70186378c0528233027e35ec22b81e50ff30b2478044579c7a3a3c0d98d3f0cfe39cc10593110fca0b0c4e287ef1dd63d245d18a6b147508ce0d9813f1af6050c09d8f3704fa31d463b8211100a121c1198f2d0ff2092441b8e7326220b0c16487e51dd63c04411834503fe157c79f8987086a115c4ce4acb814a2b1e0218f4a806313bc0184aa5a62239ca54bc501047125f63a58f0092c73d244e28921827e35ea478c5db17c522fe0ec81cb1e7e140471e48a99fde211489b8fca90d31ba47a546678e2e3cea2dad383138e08a21dcc5b5077221a461686672706271c2308645133521c627489c702fa19242de45b58b6a0ee4434913a8b6b0ee44349383138e22a42da887091531914323899a90e30ee443489c7270617841b4846113361c143d0c0110b7916d637185b50b4223c404e87a090d305f432485e114320da4234846108de21a40468a1d027a04fc47887a1180221323d0c5b10f4221be3e095d290d321a434e922890d304fc046805107651e860d781708d27147443445eda56e3ada1d8c0812b310d2e4b18871097e29e21a1c7a522750cb66308d2e858f00fc7f996db2dce3d0c16381f11dfe378409f82cd1af10b1eb7382c71e6a00fc7578ff31e860cb409f8de0865b5b6c6bc82cd1dfe07dc0638cf8858f5b9c92e8f3f1d5e08b4746808d007e18a47f98f4318e231cc51a8577025a204c3b38bcb1dd2378409f82c71af10aee2ed805117c60d2a113c3b1032906a6113811305761bec3d082270226091c19682bb0dea1a8c37d879f0f32023454b869d13321a4c09f8eed17960d0c123826512fa023454b82611a12099c5e4938100ca050c4378801014217b445f82ad1242045c43581a88d27044c4cb432d82262b1c5ea42f5865a0cbc052422782262b1c5ea832f1dda0aec17a801d2d5a1e841238a810bda01945ea808d044e1a4c4be89ab146a4afc1b886cf1daa44ac43588a9192a0d6c1af8a4e85eb3bb41238bc9270201942648aa51796194c4cb42bb82262b2a113c2f506720aec2db822695bb121c4cb4acb8c62140456586eb0e962ba4568ce4304623d2a565c6310a022b1e09f89968dd718c4008850117aa2b1c39f86eb2702091c5e4808d027e2b9a563ca110c621404b8086f0956f4aa4461473195ba1cc2557c035011233c2555cc6520a5057e133826502bd2a4e22d8482951f00fc046862893173ab44c58eb2951316b42dd867300c92a0e6ba8d5f1af24bdc6bd4a8188ca010431d4653811a04ec04091750ca51f4638387d094ef425c0104a5d93560822515c631169217a44e44a1f899e1f042214a198bc2330a4ebc1f52d49273e1c894c6937716142af47d38fa617da485c1cb036a332a21dc17d08751a061bc8c9e876b0cfc64f43b398022ffc4cd43a9811a204c36b86790f490486038812086e71ba426f431386261afc90d43139e6a1af475642a39d623cfc35b8f46832b010c0a983b305460c4c4cb803f011a353c1da86810b4e0652151c3b30086054c15183b91216265a151c3b300860dcc151925d24ad0dce0468373076a054c4cb832b10550dce0a98c5d0d020dcc4cb43139fba313418942a3a4ba02e20b8c6dd0d96528447c40b9817226ec0a1813f02e2312c1894171937604fc05c8043002605c20cec19d260212bc0a8417182a6010c5e489bb028604ec9c083a9090e0d144008171017226ac02181530e8a1e8415149bb8086054c05c83a9132e010c485d37121850ebe7ee8345208502e605c83af06260ea49b88fdd068a242c821816d1801242e021890b2b950ebe0a983af012f15742a885570a960d0c04b437193763d2205cc15301720dc233cc7670cf127161678e3c937739041188eb486e3010c123837106722fba1b8c043048e02340a98bc927020de450e86790b6e0ad41b88081076925b638c8a328c6f3aec31b86bd0d663d5a31bc6371ea9250e01c915e926b217c2f996a892371c7c23b49178b064a0a454c717137922666fc8ae31b2522360738a32911318f434348698a3613a453b48479ea22dca3ffc09f07191f1e5688ac702a11ec606f8f168f3b1c44367473199da335465d46cf864e3faa345c7ff023119560fe80a48c6f1adc7ad460fa65626ca286d56f0a72143229ac1b919dd141e37581ff0ca913b62ee8fc6894b005400b90c7044d0ffe07b954e878f0bd49894213849e11da009c7071fa217042bb8c4b1fe62f249c08247028e121c1a2880109fa004c2d2933080271c1c7e885c10aee312c7f993810e722f243a38147048e121c04e80a1020a036c29682ab002e1d141a291751332431419c897d07fe004c48b912d0dea57a413382611e2a081c42881a997b6359a009c7071fa217042bb8ff318961d1419b874717924e041238147090e0d148ba81a92ca60f1c00941a98aee1c1c7e88c4b0b823fcc05081470e8a1d1c04e81a9048e4e04009833704261e745e583c7179245d21e3c413170643147e242139fe64e0412387071fa21ce43a287470f4a084c50e810505561d9caf688a109d645d413089991e22) (ReplayFast.packedGroup 6 0xec09f8a331af6403453184ef1e5907460cc8cfb01fa3ac40608d3f1bc609a4791800900be05e463a8c7705060e54780810d292e0bdc4954199833205960b681951e9504860a9803902f2022414b81212ae6318c1bb8165071904869ea816d0241066600480fd007619fc0e88e8f03d639cc2fa819903f63cfc1518203270a3cb42e581e709663ffa0f3c00902f203f40e881e7155e00e407a867f03d6022402b8c7518ee0a5c2e7802101ca119c4098f4b278a318c48b827309921e343d2420381fa19fc004819903f60a8c79f81eb1ce6079c75881d11d1e18fc01d8401084a080a0ccc1eb1ce6079c02b80fd1d620744747863f001200e401d867f033225ec20084251e7e0a8c101cf2d0b9608143438449052d07ae004817901fa07440f38aaf00ae00e4758803b18ea31dc0f08fb305d603d420f8f01292e14b413483051e460d1c9f8839514a1079e07e81d11d1e002401c8eb1007634fc04195611ce607847d98c7b0802109479f8f2d0b964c5c43987ed115a4c620e8c0090472002401c80fd1d6215cc79f85f103a207dc0f08f011ce6079c69f81eb1e92172443987e3264648820f5c009007219b20f3c0091a521fac42d85c90cda3d220e8d6d1001106e60f98aca81fb00ec00481b903e607d40ee8cfb1e7e39cc0d080fd264e1fac42d81d11e5a172c17241d1adaa00220dccac70026002207ec23f001100ee00480fd036600ea07ec1b300123ac407e8cfb03b222fc79f823911b103f600481b301fa063411c40fd83723c040d9810f1d6203f433f8c7518ee074479f81c11ce60164558949683a306e47808009007e31d463b82028373002401f8eb101fa06cc33f8c7518ee075c0ea81bd1e7e33ec7398a9726a23ecc13b80fb08420c1c29640fd801203f467d81b3037200ec75841b9836607648ab8f3e81fb00240d9803b1d6202240bc8aaf01fa04dc79f40fd836600e407a805700fe31d463b81d703823c047398269022e525c07e82ff07e6318a09bd157001100ee5638013814a08fa004ce3d001204dc009803b19f6015c0d98c7518ee25ec79f81bb03a2079c739403b839606e416c401398ee31d4004813703d6091c6f1801319f60194557837304c63c8c1808e730bea3ac471e85c100763cb40c487d70fc64c8c08b8f0086e700d409f813b090e22dc1a293e280270c047398de3001207ac12381371c7a31d463b8013027e35ec1618eeb07a6121405e8373090d12161238c7518ee4c1c24284a581020d1424343d3817612941b9c3450ca50c0600481eb055b097c123401383d63ac409b8e3d2a8a411c009420b89364fe20f5ce3d03d633ec09b800902e6094c12682571ce63a3c2fa93270c7e02243f287d9002608cc79683c30bae215c37e8011158e0c049db80a51e02082c9d982c90bb635ec01e8f7d110a3f443ca873705590c0671e81eb19f600241298e73264e1f943ec8137002608cc3f5885b0bea3d2c79680430a0e3cfc2e682e588161852119c46503df01044f941eb801207bc5638137001238f463a8c77022a07f432a8d7b005e094c1268e731d1e12cc18087d722e23cfa09bc1eb19f604dc11942d99d62094c7394233801207ac67d81ef9e0238f49d982c9002235ec06c8aae83d701b47588f370012093471e800904a639cc0dc802b1d1e079699387e90f6e18fc027806f09521304042406d818e3cda004cd3f00da3ac400480c119f5004e70781891e7e4d1479640099c7a01b4758801300b239cc0da804926161f943ec81e500121ab401a8247011a01cc9c28f2d0bae062451a8467225a243c7a583732d663cfa009c1e5001201b469f867f10d23cfc37985f100ca00d42e78eb11c7a0734123808d004e1e0c6bd93e3005e07ac8b881a9002628d20f5cc7518ee1f5c3f1930d1ce60b240f3c2eb1e01079669f806d03ca3ac2004c06d1d6234fc00481e5818a3cda004c03500da3ac471e867f0936079c0d9800903de01640f58f3f05463c042e681e50b8200ec79681890fc2216c98b840104650796123808d00ca31d463b8a350b9e15dc12e81a322ea1a04791864b068a0b64775400983ce06cc01a806d048e023469f8e3d0cfe31d463b8e7300a64c2c3f287d905ca28d42bb845b04f20ed419f81e5027a04a4b0d800885cb126c0c48f2d08ca1094119d3f909c1079e01a806d1d6234fc71e81e71ce6014c0da930b0fca1f6411981891e5a10949c242339c7a01b47588e73036a34fc029930b0fca208c123808d00ca19fc63a8c77146a20fc54084490aee116c79682790066175c1da83d10b9e100484b8ac083cf00d40368247011a019463a8c7700b23ecc013841f01ea49d4a4b406d9a7e38f463a8c7700da33ec01a8233046e3a3c82987f10fb61eb41e98f3703ce1ea473982e528420bac79f84251e02173479681d100663dea0f3c1b303ce2a923d4cc7518ee4c4422bc1b703763c041808f3e87a701b467d8233046e3a3c69f90530fea21749a18f3f0fe21eb401a8e3d18ea31dc7a583d326a2508407d8f8487a734fc7399311036e25f2119c67f00da33ec5638d3f1c7a029411981b303ce08047c58e730f523cfa119c06d19f634fc71e81730a0a029432a8f3f0366079c78085cd0be239cc98887e50fde07944d5801d1d1e00ec31f8ba31e5a0cc41e188570dfa0ae49d941e59e0200d471e809d0592)))) (q (q (ReplayFast.packedGroup 6 0x159447988f5053226c4848958d132214f452395170b82291475384b910c2218c86795e5078a20cc351877d014e1c8c39091110cbe290c9e48451079e292214cc7cf2cbe293c5258df1286a2922113c04314820d7c8b28a4e81c303ec07a82b681a703846b140318f96098441582db1d6a3a0474c8d6301a600c210aca190c5a330a0f5c5850c261e3c8038742832b03a407284cf016a51243c141218e5216140cc89248173048410540438086001c05c8195044e07aa105cad11d6d00ce0198a36840b31f4640855e83d704fc497416d82da0022021c043183d078e4a793cc82db3d143578f4c808705b41b5804282db05b414c832b076d05b60b6819482a707acad1404382a6001c0218227032a078c92e813f0e4a3fcc2d38a1d0407568c0f681eb859a07ac00441e3844e010c0a980b903c607ee1238bc927022b720f6c0091ac208b46b141eb9d0a08b474e41e78cb600220f1c92f077220220efc27f165a192a0e8c13307060d320dcd16314b6183a0dac469048d067e95a8d7283370bf4181892e83033334476818083330ff429680630c1105967718e38826f47ac128915a800317cc3ed87ad000245c2090d13b1fba065c0b28121190204dc748863b198a00f40cc85e11dda0ce41a2819b0d9a09e46a28c7d010237a20cdd13b0c76010479e843312720d2a0ccd13b0c9204dc1b44197a276192409b8bac82cb44ec12f8137135617b2090d13b026e059436f8a5d026e44ec324812103460da42d483a282cb04dc89d808d0c9204840b2861f032e098437c81ed11e22f520cbd13b026e2a844d5896a82cb00f451a413786da44ec7ee8461190211bc09b866b0cca05f42348164826f0db489d8c8118fa04dc04bc097075d059630f812d109904de2258121a4c20ee4b0b406d93063abc0da8e3a809b1614301879680771e0c9f14029864e5252009c6d7251d0026090802900263ac40368d3f018233ec0048f47026e013479f803b1e961b5c0b28281050e20fc0f08e731a521fac42d81971ffa13820cbc13700263ac40368d3f018233ec0b280091e8e00a47a586d7107e07847398287009a3cfc2328f2d0b9617e209bc0131d6201b469f80c119f600d46f1803b1e9600a40b280091e8e31d463b8247011a048451a857702760ea2090c0091e8e00a46f1803b1e961b5c0b28c750b8204ec0a18ebd0f4901b60048f47007600a47a586d7251e122c0b280131d621704143828302a22df428a827e8077082c014c1650042004c7588f3702ca00a4143828f098612ec2e08b72805300247a380131d623cdc0628d3f018e33ec6f1826f022e3c040098eb11e6e378c7a580c51a7e05940048f4718ea31dc791839500521b4479f81d70d46356413684011ce60b7c2f9819b105e1faa014c7c7091e02043c387a480272b1c0368e7300123d1c1278e8f1bc600ec67d804f00263c040e18199014a065c0fa803f1e7e04842f989f31a7e04fc7ea8d7b0fd200a43db806f0802102c09b41979bc6004c0cb8f0083333c0411f81979c7a0b2449040139bc6004c0cb874912c5065e01d8cfb002638f46f1806d1ce63cfc07e80a50242007409f8d7b059e3d2416196bd1dd5048601d8cfb00da39cc0048f470892096c69f89870186119479b40fdae22383a009c1f1002500ee0048f4700763d2c6f1806d1ce603f411f80091e8e093c747825b04b234fc79181210e8e258a090ce3d1e0206dc16f87ab276e0b249d98331110a35ea07ec0fd1e6e00247a3806d1ce6029412c865504b606cc0f982011e463c0469f8e3d1e7e0b7c02985cd0be6067c3f5885b0242130430a41938252009a090cf3f0b9a39ccb608f0081fb01a46f1806d1ce609f40048f470936096c07e8595019e34fc05285050f8a1f240f98f3f10ce226c71e86c3254e4b7c0a840fd847e38f40048f47049e3a3c63a8c7704b634fc07e8121270a3cb422b9200824310a42128f3f244a3cb207ece3d036607f4b4d8f010fae4edc16481891af63cb421284f880db002412a8f4680771b647a54009801201b401d80fd03ba2b2a01dce73007603f6758806d01fa3cdc004867f018a031c1418d3f19f615cc09086f5234a2b3a01dc19319f603f479b803b018634fc6f1813f049a35ec747802903c9064e03681b9001104de7f78f2c80db002411f8eb104723a3c31f80fd1e6e1ae401d867f00da33ec09b8f3f0dea17c40c981e11ce612ccb12887310ba3e6c2548616832717048d28cce826f00240fd813680db002411f8eb100da03f600480fd1d62066467d80c11a7e064c0cb8e7303be078c1348f011e7e3c8c1ca81d10472344c74787fd0ff618fc43b87ed0b9208547a4833127e2068cae741d18012064c0cb8e7303c63cfc0cc8cfb01fa3ac40608d3f00760a5c11984491e5a41bc2e5840b05f5065e0cc8cfb01fa3ac40608d3f0012065c14b823308925b9c4c3419781fa3ac40cc8cfb032e064c004803f1bc605e433f823903a210e415181f91a56079a0e8c19919f603f475880c11a7e378c0e881572a8a1f943f7800904723a3c9bd83310c7e064c0b2803b051e4e94042877908e60e4404481570b3e0c8c0f3c13f0239074607e81970cfe002411c82728327066467d80fd1d62378c0e88e732a8a1f944118009124200fc0c9900d0fce3cfc796970f1e910746004803f28963d240e88de302ca) (q (ReplayFast.packedGroup 6 0x437c88b83ed02ca06643c180270b3613ac06d81db0c0e41742158ae100fe31041a541db833209d430483f9260d06661fe81da82cb003410d8113048e04143a386cb1292048c86f83ed06de004448183670dba1b8c267809f025a17043cf82e5107a170cae582b1004e0a74447935d15220b641a58165027e2b843804165854605146034123865e0416089821b048e0dbc0088903001a1b2c1b386dd0dc6133c04f812d0b821e7c3a881232676010c123812d0022210409185b12ba615d40cc81050556036c06c918f22fe45ec1778bf3044e059497d831718b50666096892f069e1f042a7819882472f8c2df41159afe0b3c7a7410d8b9a409443988750fda1f6498c800322e103a617b90370361024e0ab827280cf010c87283911e4239ac78e8cf30b965afa006c10d001a063400681130171003600880671206024c091874d022a493c1b7892706ce0db4086811301ae1ab48a880e91daa09bc806901b25b20e9c217800b001a0afc816968084df1d34420961717c646042f7917f1926309c44f8be081d31d3400896fb01ca03a4267903a8247024c033836706de0044481836d022a043408980d7024609bc34e86a30d9a428ca659151057e0b641a58f3c857f010c5f1801120364b64a9c800b001a0b9476a8c17139d09be03383670022048c420809312060db408681130df209bc38387050fce010c3a99151004216c4b0b8c81250a58cc11e8145027a09d424684d884df019c1b381230e3a2d1c89041238022019c48180930e9904667998d0108123cf2049c0930e92019c36f80110c3620f4364862f06de0db408a810d0226035c4a792610e1a0c9c27494cb0022048c48282b1013e133c013829d01f2111c08c899b18a62fac648411982322b5c7218ae90e024de41a5412380864984a6582b3134e005c76a8ad71c862ba40d890e50722242c1a54093822618bc03386df06da532c08a810d1e7a455c55a834a80cf044c0868011022a019c45e821d0126087c30d86270b7a22f40088749152e027c3e8813f11b5024e0218113021a019c45e821d0436087c18081150022035c37986a304ce0994130809302460afc341867121ca573c2e0823909b2067c94d93db0f05048e00885e708ca19d4703945c8127035ca3788bd002216048fc809f17ea194a033c0430042024c08986f30d460c0408a810d01ae010c09191ed2d5e0044137821b043a099c132826100ce170426c842f201a28443c18ad884df091c80686a5110d048e341826f21a1024e1808011021a044c31786270c36236410f821b043a23dc2de84e9060e0c2404980bd05fd024e0218113021a236410e80110c4e087c47b861b0b7a13a406b830104360c1c184825f04c618bc17f8583017612248ab809f0246024c19090e505f22b7a184c5812cb6009433143078086035c3418a1121ca0e44793430580860f1ca9b4301821a044c06b86fb0dee18bc3138301008623641328267043a086c008809f0b8247fc95f82fb0ce2439479343018086044c37b810d0df623641328267043a086c00882610d2e42cc06b874911e20c2479390e5013e0bea08ac04300220434089811506021bec37b862f0c4e236434b90a30436099447b84e9006a17048ff85f7224219c43974301821a29dc08a83011422396418291310ea90c1608980110c5e189c46c9083043e086c83288f70b7a17044bd810f09d2136402d97048603043453b8115022622f410d80350b820c0431786270e76136442085830bed0c060218113021a302c0468a7701ae004437991510f7a1a8c13295cf0d06136487280730f06067a15fce07257e1c6c15f41158022240c08a86df0ea604541b3801106da0c0441e8e592ba615d461191208603045436686df06ce0dbc00889030226381c4af810f1aa608f401a84cf097a4d740904115822a0c04364915086030dbc0088903021a044c37c862f0c36420c41e8327142203ec47887d12d120c3a08ac10d0226045437c862f26a208f49ea8274822b0d9c0088903021a1b24851874d1c0e12f46058301022a045c94b430192be24ba086c32f02190bee09387128243173c54c410d824218c4089810d05f6081e1038261048d0bee090869d00222724318810d05f61f7c51542ff8b82136217dc9c90c62044c7f990f5048d0436089810c824318c408986f3065e04363118d110c6200444b38c8f16921c9c89088f925d9035e49982ff02261e64394801101ae231c3a688c50d3e189c36482fb11bd035e68f82ff022600443cc87290b0a1d24350857b272a184c37986f92b9e15242ae876301ae574c0909121147a03ac41a8aa7021a24aa17fc01111b90bee44e8339048e063446c42e5825a16fa16dc043108e12e491f42d989d216c427f886a85470044345429986be26441cf42278086089c0108a4a844f0a8c4d882db05b2089c14c42d985b20b6e0218a41054626c475f829885b3010c16c8a41054626c400d8a4f06be0a6216cc0430c96290415189b1050a196c2848ed900120d4c75f8a4f185a0a6c84a86a7049e36da151c94105330a6452782a30c961e646f481631362563416c8a47234628fa16cc04314821d74451869914910a8e0218a410aca56e214cc04314821594151829909cd0a8e0218a411caa159451f8d3521c6466c18a8711136242040b190630ee10a6602187591482) (ReplayFast.packedGroup 6 0xc2e0218195066a0b7e0108284805300a4b299227050a15949268863213a0b7c4f5875d1ece1dd46838a0485bf00a40ca922728ea0b7a014d6530e6a065414283350646535c33f819500362284185802886470a144a585650986493416a8861167e3f3c41d8323068b1d5c451433586ae04943ae814b21fa3f3c4068ec521350cae3b38bdd114200a2191d4b929ee19fcabc802885f303cc1ad90d48583010c01082c10086008417c43098b8211a40f342f980860c243bc87a505f237a2184c11300220be41849079064e1cb407d80e51f2218c47f58fe318690c260ca82f90ef20c24197830f21a2279c6ed430f80860ffc1c88fc922da02dc3c193d31da90c26021954107fe0e4408d8a2d1f910be60b1830f06120b0414282f9286a2822184c309032a24e40b3828f14190c3e53b8285058206541af85651caa567ca1a919b2a910c2653b830905830b040ca430982c6010c0ca8021050a3b64021819500420a144f5835905f22824297856123410be6021819513d60d640108ce7050906560218a77050a0be42ba8b67032a1ec489942f9832a058c0218a77050a0654093814701be44cc6f88b66832b065417c830f0f76010c53b8285032a0be418491f32b7a218c4198b630052140c00d430f80860be40ca8a77050a2dacad395bd10ce225418785c10eee19fc49b430f85f2065400d804314ee0a145b18ea710c620cc2b184e116d60be44fb8839296200a449f8435237d0be602189f716da29dc14282f92b4e143457d8b6b032a04b42b287592b7a1e94431837d213a2afc1878b6309c219648be876f2d2e1e72187c5c10d4e196c6fd84691c050be617c83098086065409689f714ee0a143538577028e037c8998a3d16cd0be60218b6d0eb229dc4fb828523e6143457d804314ee0a148f98b6305f24f245b342f994ee0a147538863213a044c2b281950e2e1dbc8f391d911ce195c10d88bc832b010c4fb8a77050a2cbc0ca933916d9065606b804314ee0a144fb8b2f024a25845b595a72b7a21844318fcf1076427489e958315f606540148a9f0b822d8a0cad4f70d52156443f919d032a0c9c2e0811d27aa5072160c285286a0b046f8965105f10b06021812d0ef20a141609121279228f423286a711ae0c243d28ac91e790b0616082f9abc22c2a160c04314120d7c4bf8779050a0c3c07d83270f4a0be485695cd05823bba187c011050a0c9c07d96510e5a1d6445182f9063a0c24857871121be1d443188a6c861304b450482df07c24f2217cc12d05f22a7462c8575183a4f2447e82de85f31d644518a9d14110a9e341895b278a02cc3c1428580862da41538b41050a0be488b8a0a850b010c5b482a7168216143b3801b070a0a6caf4905704260544142865b1886002404b8c2c860315dc8628028854f010c5b4875d0602282c0928357054e2e9406b8151051e0e748348817161a0c1e406838b1aa20cd2180c043054e2e945b480d702a20a3c02182a7174a2da41808b0d01ae05441aa875d233e1a1440c8539213a562c94085c1171d0c06153922717490a9e0218b69060e282c8919661161a0a9c8d78300860f1d846f88b9d205e010c5b490cf21965874586430180860c9c07d872d16d20d645378289063a31641cc8c5b0a5a205c8eb8a0b0d06058c840806126823e7a17fc09f0bbd0be65d295e1161a0c9c1af837d23b23e4c77c42df80860b7c0108a0a85bf010c17c858907920b7c4ee856505f216140148a0d0956162439684df114a56e4636831506a6525407d901085f3159416f89dd00525604431909d01ae283c08982f913d6438c1ac8e5b0e220a243678631136d0be607d83270e5a4e3448389b685bf29dc50580290b121594ac08861219e4ebc507872901ae283426f82df23a627aa16fd58110c2433c9d78a0f095a15943b3828f114a56e475682df27d239ba16cc661001100a6021802900422e5a014c029140e37c4afc858f00860be416c8b3d0052281c5b28861219e594458493af00362e6a17cc0432bf22d942b28029140e250490442d98eba00a450388a31be22e52014c02905b22cf2014c2f900522e6a17cc04316ca0d7c4c882f92a2e170217cd3c9286a2e5216cc0430aca2d948cd88e11736035c1478b98805345945cc802900861d9c5b2829b04360e1410982851d5100a602187290ece2d941a9835b28fa11dc584826100510afe28f8bc9049a46aa159c08b011a085c5e042ab8c1a1304aba426f985a002208cc6dd0dbe04620edcead19ae1024755419980da395c0e68e0a82cb3bb43a3892e82471c343828eec81c31b8c6594067943a091a007c4cf00221e0c070800f0b3624ba007c105024625b439384e90b52044c1d284cf0b8200343cf86ad0e0e0acc06d8751001e404c03382a31b2a150c2a38d490fa64f44200816523062c3a0b2cf351c7219047374135897239fa033c10502461c9c08983a501ae1ab408b816305b2019a091c6cf22b60abc7f140e18226133c0088783074a04142e0800d01ae1ab40708247013e087c3b685cf004e13ac01d80f5056a41e419386cf026a36341328401187e1c046398c1b0c8230c2070c0110d96240c091883d056a038430483270d9e0fd46c6412380221e0c8ad859b00221bc4437892e820b1704006879f0226004410d8247013e133c37186dd0d96240c08287470246))) (q (q (ReplayFast.packedGroup 6 0x704731465f828e1e0c04684cf014a091a32ad0210cfa52f20ccc40b1d5501b603681991ce1194e2ec931d13ca004407a8aae8c5b0294121462788d251ca311c1190615187e6c881cd1bc1186e6ef8ddd080e37820cacead1d5e101c75541198232065230bc635085e4a6c1fb81208c2b184c00781468c2704ac01f812d0c51183e35986af1d5d183667e8f2f08163d02301ccc91cda102c73845f986ce3d4a2fbc43312ee00822f7d0831552047203ac075004117b61b380068bbf535c130829a8b970fcc01044438aea03ac70d84428b9306a41b645c5a2f600822dfd10124760e6a2d9c5c12011166e07981588b1f05ec005801500be1c4a1a1c1132965010e021834283bf010c0ef43a980860ea21e3c043078d141e02185068af7010c73b4571808632521dfc043077d15be02185c4892b010c24a455d8086201a2a5c0431a0515260218d4a8a7b010c6b34511808620fa284c0431259141602190e48373010c0dc45038086504227fc0431af913e602187be89cf010c4a244bd80865022255c04326b1129e02193a88943010c347448f8086200a246c043293d122e02193328913010c9b4448580864d9a22bc0432669114602189748897010c4b444478086299221cc04311f510d60218970814b010c052442980862c1a210c04316ed0ffe0218a5e87fb010c5b743f9808627e21f0c04315f90f4e0218b728793010c4b243c580862de21dec04316fd0ee60218a60876f010c59943b3808627ea1d7c04315fd0e9e0218b7a874b010c5c243a380862cd21cfc04316010e660218b80872b010c5334391808626d21c6c04314c50e1e0218a68870b010c528437f80862baa1bbc04316610dce0218b3686d7010c4a3436780861e921a7c04312f10d2e02189fe8673010c4ed4335808627f2195c04313d10c960218a028647010c1c8432180862e22187c04316750c160218b02844b2f8c06e41a988da044cb6a81a9025a07ea111c46d00c9065e36e819683535b54111846d08ca06a42f3811303521c140328247011a0144851861b0de9088e021846d08ca0104111851b09d613944ca8bc9178205f404681a9014a009c8d480752561088e236845f08d6157cb6a8113270107460a39297025204b47f1415d8aea287a081c7171bcd02de2ba814524ba4a5c25e80799bce36441678d54801f15dc00780790086003c2ba8571016e1b147f996b9049e2874089824b212a1e946f440b7828a58fc00780b70226010cb5c824f0ae215246f487a5049611da05bc1f1031901e661686e51bd1003e2bb85752c3e02dc4e9925d00f2574c92b9125001e3f7205bd61f2b6a265a03cd61f0aee15d42a5854913a64974ae992571fba0ce40819257011a44944e98c2d146a1d7ca7c83050d9637a2007d61f0446089400785770aea15c42a485470a8a150c12f8079185a49741b484bd001a1b8c2ec874107662264748866327a23294104834a80f30a5c4cb400f8aee1524007929d070623ac0e888cf2192057401f89d3132d003e8f8800f00f21d1c6f4400f808647c42bb85710a960044197907d2d0e49ac18780bd001e137405183bc80f315dc03c961f279a02c60898c2c80f322ac92b832f0b65003e31780110d0603dc868911523e202c413480b70f06003c03c8ce3003d0c2e21980208603036c06a816485f31ce43a088f70bd60c8216fc07d00410b6681080208583129c2508c6a855310f4142ce21004109be2b78598832b14443718976805317943394021858200a40108a0d128206540148021141a09bcb2982850552192c18b8df121ba2e7a154c26f004200a49138a0c804309bc0108029032a0b045a182a9050a238416c864b01f646741448a7085b30b04014819505520a140108b43062e052a160c0d704dd0aa6b29826f80860b7c160826f032a00845a2875d09e2228c38890df174109be1608a0f058200845a28df129d22e82010c021055229dc0968285058214bc5d08df1279228f43538a0e80430aa41608021222e283a010c26f032a29dc1548285004204b416095ef1622044c1be8abf05b21a9c1418db685b329dc1548021050a0b045c98661001228845d0857514610aa606b826f94ee0a14014826f141a0b643538bff05510b660108029172230b416c42a9805209bc50682c1174e1ca4096876714ee0a140108fb10aca2e445ee830084df00a416087cd174d0086021802100360654142826f0582283c2e093c9174214bc45195ef0eae0a94588426f80520b040ca90d106a60e1c1bf8ba71622597c14283171be243745d04029832a00a418b826f2ca60a142dc81948517133c548402980520a2c4ee926b04dd0a2e137828b2ca60a12145c195055209bc0149653050a0654147856511c22bb4394832a84df010c16f82c109860654147826f00522c4414582a9141d0a2e1608df10d0617045d0927b014e14bc346426f80860b04356865b001209bc507828b0f4a416a145cc2d0aee059c659859884df0654160802905f22c42014c6ad058200a41918b930cb209bc02186ad005229dc3d282c106162d140968985032a0cd41458a73064a0df41528abf23c21da43c84335808600a41608323172629dc1428bb310ce225425b86590d5a1e94363860b22a10c8e02186ad005229dc3d2828505820c2c5a28de90d4e0c8a185c02905820c2c191d61d141d) (ReplayFast.packedGroup 6 0x17ac37a81c51fde2114218928d0a520fdc09480e701ba232438390a2838b17dc92e80090d5a11240d48239037607147578e571d5a214c74041c5818e39bc79a8c4f1d1506ee66b8cc919f2313c669419d8226209c104806d0dea099c123416188ee0d9a017c06d0012170404f802f02c2072c03680090126027c2e0802f02c206740e381c1038a335c08b8670833b17cc2e393030fd6216cb7785c72d662f441894161a8be08fc70a8d91033a058408b8536833b18f42f99303204e1f9469287ef04ae096c40f8e351c7e1abc9cc8359072900be0dd800102321fc4001802f269a062411b819d039730dc6db419d823200bc09f8c371ac506266d7813f1ac104662f981bb2531024e0368093023202942888501178904660498bff027e2fc4272809f0b824f5c3a28c790a320efc6218955059e3062049c06d01261d2c3a2873f0231055e05285111b6d04660088c012c7e04f40a28ae7002a133c500865e812704fc8ab874b0e8a2f52043c0c31a6501b60c4813b027e050c03686dd0bb2122c04387a30bb21b742d940878dba18b42728c4307da0efc3a2851880db18b44a7806d010e16042c18c1b188a31cc61d81cd047a144414186e3088e0ee42568c6e810f01b40c4813b0c5a021c53b80930232055c2e0809d0a22310c740904302e319e41b341578c5a253c7488e8b1d023a3470a81cd199d04662348fa3083e3a4461c819c812729dc043806d031218b40e582a10c5a209c2fb808908da010451a8ccf047a3a2a043c0870d961b8c03681890c5a253c08c8623104e11b402088bb13e6348429483f307ee08f49838e150c4e024a043c189027e18b44a780350022021c08b807f1f664f544978bd50e0e52a4748873902e1021e3718157027e253c08b810b125e021c5ea41578a3613941f6842a810f17840a1813b200e45fc5f1406d810e18b44a7822500da08440ab93d514ee52a47d1822b010e00d40ab807f00b629dc5a380210c5a253c112806d03123e8c0ca851109f2170453d8c6d0339055e04380690c5a253c112806d0422062409f815709361b8c2ca8425083e260482c819d188630bc63489c7183213e41df92011cfd0676412872906cd055e316894f044a01b40c481430276055c115819d07e652ec215846d08390676316894f044a01b40ab8211080a17047198a77033910160ab840114ee101220ecd2120111016316894f044a01b411581890276028c7568c6d1e6a38e473788930cee0d9c35b87871e7108ae2c08583033a31ba0abc401044a18b44a786ad02ae306c6228c730cee30c20abc0870312050c09f813b129e055c21593910a360fd444990070246045c008840517a9055e0438189028604ec2368d211972178c20d9007021600445454087844a08440c48143027618b408c841d0456021c2fb8431214211b469085e30a420fdc983900702ae5134339422b8dc62604115441d831218b44a78225188a310c7578e191cae050c09d90070232100411588270bee02242368041146a286c35686408457050c09d84690dc6165420e8c50844b08440c48143027618b44a78225188a310c70c9007045604643138529253610c423685e31a15189e0c48119028604ec803817b0c4e0fdc217852d0bc623da313c1890c5a525c0bd813f023a0bdc8a9892a8457253c3168e19031204fc6b1811705923a72112c17b04220624112803500b23ecc085822b0dc6107c288898105fe24ac275904d292d08ae10882250312045c09f894f0456173677e84399c720b246bb422b8312084411280590216058c01a8fb3028604fc09d894f018a173421c846d0b820274827822b017e349221cc05914ee00d47d9862d129e10e421583f3205a028c98386cb033609da21ccd210871173698e8be88873106c2f18cb902f6401c545422582f606240a1813f0276046421c849b018e021c2fb8bd717b2022402f8041044910e60c481190c5a050c09f813b129e0a840bd80871c6617dc6378c6d0112017c04f822591760fb42f19007004e14a41fa822514650a860a1813b08d21b8c4c082a1083b490c1f642a188d21b8c2ca9618823300845a381190bee11a45e841898c5a253c6db8d9103120fa40e58cab0b3a00ac23486e30a2208f46d7841d1bc217348b887d70fc21f8c42c885b10be368c1368de50d6e4c5c1508f9a883b18b46db8189195616743718511013e11a40e583e9129e36448798ddd0872100420e897318022ffc3a2873f23060044873852d01aa0bfa21cc6e30c4e442a0c4c62d1b6e30045ff8035031210e468a80c511a2377a21cc6dd0ca506264a78d910c5a36dc6f0861f0c8610040c4817b02fa10e46d18daf051e19da321c68f0042186c53b846918bd06263478ddd129e36446f085cd0c5a36dc30f84010d3e17044b981890fc2216c98b8de50c861b2c358969f23051ac63658c0117fe04f40a286b11d7a51cc1b3925b1f891ac66ef8599199d1a7e01a862d0a22078c371808d1d222624072888e8d1f37844a78d910c5a36dc2368b4719723a4420084251b5e35ac33b8da302f611120f1c1e32b311a3609f80990d1712940b246858f2a58d20e7c1cf0d7e1ac475941cf9d5a1acc79c41cb929e0ba43a581cb0d0a335c0e78e188d0b07540e48cbc839733a471581cb1d3919d65db8337081638da0e2c1d7038a395a338ceff1d3a)) (q (ReplayFast.packedGroup 6 0x3aac0048eaf0b8e335c14b826d08923acc001906f0be25b5a018c02f1d0205dc66b80e11d5600b41e1801d012a25640cc80211d5e00fc032832d0096020c018844920de20843d380d1013a40ec2174031805e3a04196808319ae012c1f4817701c23aac00e809512b23abc4e0813f01a601bc0d983d5031e00c42d28ab1036101be0178cd700960384755802d003a02544ac819900dd034e66b8eab005a0f0c75787b30f6a1e9c41180d313390386b6a801c805f007404a8959010a00bc119846515020cb406080e081fb0074621899501f9038e00e8c452dce5b54017409581c600740ce81db2daa3abc72b8009012a4bdc75541dbadce00720cec009012a007404280c1065a08cc07ed6e7005d038e00e8085150256d422496e7005e343a00ec08500122edc1238a81003a0a1c1408231018200bc4cb8d2504ce11fc31c825f1c16013c9cc877915a21ba42ca8366803b091c07e819d1ac6038c00e419d827e05ce12f83e881c7386416781ee803b002412380fd04c23acc31c808515023aac1e18e190ba62edc0158173011a066419b82e90be21dac43988750b46208c4ce83d10e2a11241b8801d146a00f46b182c305923a64071881481fb02141238a8101fa00840cc808d27022f24032819d027e00f409e814507d224ec409868104ce4d543b48eb70dd21e44049419d9c32358c16482cf102a1d241b840fd976e395c02782e3001238642e98085048e2a04755808d080203f451a803d1ac64c7c0ed865d196e3abc0ce85d503df0dc470c82c90e9220520cece19005606720edc02b03970f440cec8290f7201ba07ec085048e02349c08bc909a6116c26880fd1d6d021641381db045604fc0e58009028604ec11d819d17924e045db824703f6031c1338d631c32073c759825f0c720b8c72b8085094608d475582cf03de0f6440083710ed21c72115ccab018e36da112c54d1471072e01081cb03b726640ced6d50339072e00481db045a0a040e58827018e12a45eb8bd9176e03846698cab04ce33f412f82630c72332467985f526b6222c3d68d1926460b9c6748ce51166129422f85f683b7072c4138ead03b612fc0f781a9063d072e14384c11d590676b7385f681fb05c40408996812b335c1168cd2805f17dc04a802f17ae2f6407e846708d2116c0048bb7045a00fc669819d025a0cfc53b81c7800e0ea484a8366833b0234309868081fb30b4070c009176e08b4ada8cd2812b0a0c2fb809501c233d4896802509ae597c4e08021260e0fa464d86ed0aba12ac1e780ad0789038614082830bee02545eb8bd91a020004371817b00122edc116803f19a618ec046845b04be09741f482fb027e04ec45b84a50cf24f8c29e9217004d025614085f70182001c00086e3001208c4116809501c20a5c15640e189a6097c0dd8020812b34e469e832d1a4a102cada84d3004100be00380c1050e0a0c2fb851108a200bcb0c846908b600241188095065a34941f48be917ce34e469e808d007e04fc252840b0c2e008204ac5f7000e14440179619014217dc14182872c32114428880950042137c0e380b5027e3c1204ac4c528da4c1c0a4827e805f17dc2ca83e9038e00842688297258e587a009ceb71a0202e406082971a850016002823f000232bc01f80e10026093c24493cd0b2a04ec45b878706cd004e002823f01c2002416396d50d5e33f473a92f71e5d001624d8001000a00bc11c82450012000c0098eaf1cae3a042f9863d204e34bc2e093fd251d004e0008005005e091400480030d7a33e40608de11a7a16542e08012805f0014104806d0012091c001802f0d7a33e413380c11a7900be66b8eaf1cae013c0174005850e0014104806d0012091c32e8a811a1d00161438005007e0a1c4f982330892343a002c3e90b2a0014b6a9618800b11242328d0e8007183c75986bd1e8100060ce86e30dde000c1238005027e00042e0845b27022f243454001833a1bbc00186e3000a091c004800127020cdc5db8bc915021a3477a80210cea102c1188eaa8003067437786d70dc6000c002859500121ab407e8cc919f232f467e85f30c720004320888b012903f600480fd1d5e39c47a08e3b2a8a411c2bf40fd81fa39d470581a1113d03f65fe8008800b265c6c88da3195603f46f04003833a000c896859509ae00847f781c680070674001800508ca134c01081c7995637842058ddc800b067437780030dc6002436b86ad2b6a071c20081cb1b462ff46f04003833a1bbc001846509a60084002819999ae06647574005833a1b5c001846509a6008430184c908b6119c01f86ef0dc601943568005044a2f5c5ec8cd30472023409f8283094a04ec18c83b504f2007c2cf8df30a790896004806b037608e49ee82c683773a342058e88800b067423284d30042180c36b860d0342112437180090dde1ab4108854103762ff42e88f2a8007067437180090dae1bbc35695b5038e10040e580031cae39d47388e530ed608b409f887310f2357c3f687b7269a0014b78400380063abc75985c725fd000e112863d000508965fe8e8c8007013c11681c51e822c1425980030f6601ba0e2c22d0389072e66b8cc919f2334c2e3822d1111071e0108fef09b2180c30684730c7206840428cd719a64d6c42e822d2c4907162e38686833b044c2fb8827008202240ce925d02f2) (ReplayFast.packedGroup 6 0x3b1a007d0510f8100160098031001e255464480530bd241fc53b800f010a014c2f48013006225542fb8005005e002400e80a503ba06cc01f81790042138426f860d0c0601ac22484730c72013c0268c0d01b202d464d406b8062004c0078955014a07740178009058e00140d9860300d64f72029c725001d0016017801d0026003c01889550bee02940ee81b3000a05b2027c02f00120074009800f0062255405281dd036633d467e8cf919fe32842e881a10d5e407cabd8610809b00bc004801d0026003c0188955014a07740d98cf519fa332467c8cff19ca0f0c2e881a10c721abc0ba86fe809729dc5da402f802600c40078955005d00760188013001e25542fb86db003a1794234880e803b004c018800f12aa096412d824f014a07740d9800910fa007467a8cd3199233e41e185d102ee18f404180530be64c143f287ef1046215c10c86fd066238241ba948b19fe328480f865d27b90076007801d0e4900b60478a92803b004c127800f0062255405281dd04b6002443e93cd009609644d48c890b5217a4163804d009e0074016404f9df64bdc731404d9d124bdc729401d81060072016c00f002600c44aa80a5058e07740d987e50f6a217c30196f1027e357a00ec0090c7a0b1c3f7882304320cc4199801d1e623b9ca4582cd1505007697b899d1cc2522c2ff400f8026003c12a801d0026003c12786d5005a2534052825b0322030c44193cd009a1654b24404d8bda1aa43ee402d8bb2285200ec013001e00c42fb86db196600c4009800f049e00244a688e511024bdc71b822f1d11003e007801304920072007c00f003a004c016824b011a001c53b817104260d9a016c013006202940d9804d00021642007c01d011a05f400980a503fe003c65e8ce905920b2c15e8ca119fe339401e85db24b2221409e879511dd003e009801d0062044c05281ff001e38ac6c8813f1ab604fc0279272801f02940ff81e9049a00b4043808d1ba230045ff8f95224a0af401e8dcb146a003c442845b163d021e05281ff027e2f54027c92f0e0e176c09f8143295500b6071813f005a002432485d92c7611242e680c31a4a013c6a0402d8cae00b421c80c31a4a3504169804f9a7208d4693402d810e3bf200ec031002600b404a804d003a33f479780890bae00ac0528c2d036607a422484691cea3ce40278409039502260188095005f0134017401d812a01340168031003a00bc5ec8bd7009a004c0528c2d03fe11bc67488910c8a08a41648ca0803b0254026802d0062004c00e85f7011202940ff81e9185a112416480c681130254018801d0bee1764016804d0026034405281e901a6022401885f7009a004c6168449046a001c4488485185e2ae46d1408998de31b469d8d77011200f451a846f027a1272069c0a70186038c09f8d7681a335d409f8ddc803b0254234801c812b00b40188013001225344c9822f1d123a5405281b301a2064402580951d1a06ec3b5931f03110256004822f01290346004822f04a6220497b88e5012b141c55982cb0e8a3a4a016ce3f006238dc0168095002632f40688883091e07a444081b3009e4c2c3f287e90f6e208c06984011c86267c00980311c6e04fc6ad85951812112480f87451c81034eb788d5b027e4f32068c00912de030c4108d250fc6094c052888103664c9a04ac0311c6e00b400485d11c2a32f400985f711ca126c20585f10d5e029497f81b31c161dac43987ed10b2061c31f84a104a609443258689032224a41b18ba2805b00c471b8cbd00260134016802f996617da016c02d005e38e2016c02d0186349412980a503660252063cefd1df63c0c11a8e62809b00c400986e70dc217da018c03100260104063811308d6117cb6a80e1009a004453b809d027e04ec0698249049a2fd4040852505ea0472026ca77009a0084b6a80c708ca004c0898031000e059c44184c1097e0542026c0130226001c068804d01fa059e046817081fb013406880130226001cb6a80a5036600c400485ed0c6a1de43c388e51a46264a026c04d01c3004c063846501c2093465580e39bbe030c68a40e180624f32026c031018e117cb6a80d108d6004c08980070276034c127824b009a0d9a069cbc1137617b2068d6d5018e119422f846b0026010405280310b02462c06882b3010213ac5e082bf02fa009a068c0c708ca462c00983d92daa010405280312ca618d421890411fd214a4008809d02ce04fc2e1928d00a204842b782af134a3d8a063d6d5008228d404789f30c76004c05281b3006200244a6819101864f344418143027e43ccb7688e50802171c08980c70b2a2ed412a89351101031e020863b00625922058c0091f16093c44186bb11c9025670a81e51c1502160898012806311b400ec0b10027007401883ed09ca2d1c2368041185a10ec042801311761b7431985010171004e00e803108da004a042c5e311aa14841fb85cf154d01be2178020806300c42fb801d0bb201bc00e80c7012a311462180851b6d031e00e8bd717b202146554095818e16746378c6d010b04ec3d1406f803a1b7475b8f3d018e3402018c01d08d2004c659801c805f11a436f8c2c80271b8c009401d810a007401f80e301fa02544ac802f01c20664010806f07d200c4ada8143090e04ec26984d104ba071a037c02f003a02544ac80e10332))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4436388af0edd08c65af823113e237c45ab80f702c6255c1198843065e452484088b505be037c1688578846743441a990cf0712453457a423184622d7c3ac848d06e60a0ca8b8bdf081e2bd4388872d16ba2844318836684630cbc1b98b5f2bc22bd4149803901360d9c1478eb6845f04540e1422b8b96125a007c4e5001d08a62e58020844b256c4ea40fd80424f5c0dd409b81fa026a058c0b1018d084e125821284330cbc19442178aa233aa018c17d0061071635e81c4807704a401d402380460be20e9c1d31879025e04b823c83df093c3c941eb8a8608920f4c70b103507962b1849e83bf26ac11b40878082021a03fc40100fd077620084de83b710041f241cb88020faa0e3c40107cd00862188020838710ac01041bb885a00820d0c3dd0041067626680208333108c0104191884a00820c7c3d70041062620d8020830f10640104177882e00820bac633004105c6317802080f701ec010416f8c4a00820b4c3db0041057e1ec802082b30f7c01041578c4200820a8c62b0041052e213802080e701cc010411987ee008208ac3f5004104361f182d4803b05ec00e409b8136001a07ed65314ee17b2078c0891a09038e28d949881c318d401040d381e2034c66081c31c61034e0db853481a31344010409b81360d9c0a880d104fe004418b864b01f60c74394831505aa543c1c58a87062214bc38b85df275a2962068c15104fe0d9c07080d30022054406886a70b820b440ab8071000903861b3815104fe052c19383e302a2374406882d50d4e02a45ac834529ed034e13f864b03be03cc696856521ba0564a0a8b5881a300440a880d101a602440a590df16c22d32069c0d1002205442b18ad31d4e391c436881d07360d6c325832705aa316477e8b5907021372068c7290b0a05442b08f891c8e21b440e940701a22b4c0a8852f2bde192c19380fb09e6316429683cd079e3bf40109269083e5862068c01b1699031e189800881871614399852c816f15cc28d8217184a124c01080b70506125463640b78aae15546238c49080e2e1a04ac3790d02265423840138866008404a80b70026337205bc407081a336a04ac43300423b1c66f84091d85023e231955c81133dac2058f64810f1194809408392aa220a03ec1f3000901ae7928e35058a3b92030c21f0055012e0758a3d052a133c17f807d0076036c08e40398c62044c07d86cf0e5a424c8c48c350cf600e403e95e30b824f9a021c1151c8500ae2dd8d0900560224123864501064d7417f84eb0c8e010c02585af0b6e20f4334806b0b0e16042c2898108ae4c741c983230bf100ae04185bb0b5e16dc1238669107a169c015813d028a018404384eb011e161c804408794ee00ac09f81450b7616bc2db8247010619a409e809f099e20f432286471a12113405184dd180d01862db802b027e16ec2d78247010619a441e86471a1229dc5da8bbc805700ac1238049828602da015c2470096010c3228647010e00ac2c080812b1e3152015c087010616ec2d785b7048e19a441e804b008619143238d090b4e00ac13b8bb5072604ec148809f048e058c4618323023a16140f580810e9630e46458c49179a0434643402b848e191c32280870276020c04f84cf0b7616bc2db8669107a012c0218d090b4e058c461811d011e0bfc2268b8b0092018405184dd04e60a4467b832300563eb40f58c330e960464643408f802e13ac98385832011021e041809f099e16ec2d785b7048e19a441e86471a12051c2ab85510252049c226808f010e13741b387290cc62ef2047c083013e012c0218d09012a2e2c0478272812b012c0218d0904ee023eb2983228107091c32286470b5e169c0414089806a02169ae85ce8097012c12380b70109021e04f844d02dd02162d785bb0b6e012c2d382e500863df493c404b825a012c14d82470b6e16ec2d786570286014c41e80850b02160c1b380a3182102162d785bb048e191c32285a705ca010cae5808080a7091c32286470b5e169c43893830abd012e12386450b5e169c2bb85c108da06d42da814710e24e0c55c4043848e16dc2d785a70b76254432286470096021402985770b8221c49c1804301021662029c247010a34242dd8c2d099e027c029827504ee06ac18182ff0b9e00ea029c5bb010a091c616809f0c8a191c684805326ba309498e85cf010202dc8034053810a169c1238c2d009616dc2d785bb12a20b5c32286471a12014c043801709d602042c38583260d021e09d8143013e0bfc14e8b8b00c2021c5c680a327b2160492140878276050c32b8cf70522021c2c083671821021e09d81430102490c6198c8b07da2ca42eb8c8480a702141238c2d013e012c2dd86450c8e34248f8805305fe0a740308ddf171a19540514053802e13ac09493070b06014a042c2470c8a191c2d785a706de020e43893830761012e123804b06de1b8c89d404b848e11a46848981010a012c13a80830176136c39690e6810726042dd8cb30c8a191c040809f0b9e014a025c2471966027c4c084690c8e3424041804a810b16ec1238cb3013e133c23486471a1213ac2268a7709b9020e2dd86450c8e06ac5c585cf09d601ae0408053816e157a027c73102d2387c5898cbe809b37d46fb86b31b7900c6469815e805f0d541b083908007000c004401d84ba0eb2009cec10816) (q (ReplayFast.packedGroup 6 0x5cc6ce81c91b0d05ce0de81b71b1504d60df81b3152d00ae0df802b0366455a015cdb7037e04d40b981d5177a4d4401582f705fa0632015c1bf0c0204d40d9802b038207320eac1bf026a06cc30082692a62063401582f7038323c48924173837e04d412386df051a026a09ac281043604d40d98f90826b05cc0d981bf0c0205ec02c85ab026906fe6db861f03aa07040df81b3047207320eac1b3105618540f141c1838236da0dfc1b303aa36dc01f90190b4a08bc07481bf03b2329a074c5a90b4a03a20dfcda7037e32c2117cdb703aa06cc2d581c19b4607046f041d583aa36da07ac0f505fd075e2098216839b06340e682fd1ff507566e881d71bc107360c682691a2a06340f184f71b6e073465581d503b237445ff83bb1bc107369a88de103ae07346e8935104d6078c1178bff1bca0bac5558dde845f362461c8db3129e0bac35b82178dea026a0c6cdef068e002a09ac035011a04d20adc8c1103a450a0a6c06d1bd105263e0896c821b05c404d40d782ae08ba068c0d10b2d01de39a8585109d00763a1801c8097016403f400b801629dc1184015a25a026a005c14d0016052408b80770b12043412c8069002a0a5c00880d715e6437c89085751f7e1c44ae790af125e2be428b96d50e5201c410b804a81af162408682591f1250d4451886115f21d5c48880d715e2026c354891f06a611da0a4c0770b12043412c801103a22bcc01a8103286a573c57c8bff18024a5c3948fb71fe6133c09ac03b004d01de2c4810d04b2037c07582a2802b00442c4810d04b205243418df10466029c09a8af2801758740a6872d064e03ec034807702b6002c00a801700b201cc369853329ea12fc432882d127a3f8c15c8fb70d9e16a42d885830c16420c2719147022630ac52a415b829a01dc034810d02b609f40528d5d0b82294c4f6831d05322d3c06b85b90135056e0088077058600d403f872d064e03ec034810d031a17040ad823f16e22b6a0adc327021a35740ad8a52847f0a3c14482b3013626cc529958d097229540ce85cc831b0a0c0c6823f03f50b0e07281110f060bfc04680a52c3d01de193801100d2043403882df00ee53d425f85cf10da1f2416182c50096170419380fb021a02444f6919d007212f448f809a858b01a4a6142c3a9ea219441684bf05860c9c07d80111f62012c8ce803916b61e6c04d42c38a660f041e78711082a182c367427f9f6e14b403f8188829b053413f8f9f027e422213fc589021a09642b18ea710c6427413f8af321be1c449ff90670136035c57c427f9d4e218c84e827f0e2e035c9ff809a846727641198aee84ff16240868259286a44cc57c80df21110536086814d01be03ac09f827e854744cc579414d8b120434002825921121704577410d821a00140a685c106ed05367538867112a12e42b1844905460b0c0a6810d06560b141978327070a0dfc286830f0b0a035c394809b0cb20a349e186c70c160b1c1d191210aea30747e58acd02ee4e4c8be42c79d4e218c84e88610ac61c5c512876f079a244403785cb076d0b16151810d238a0474b0883a285470434002836b01f303d407c82fe829b0434002814d01be027c26782a2829b05341b5844522660e8a0a6c10d000a1702086c2c306560dac162811702220b1c89085751f7e30740868377184602bc25c85cd05be145a086c5751f7e437c27281110216053404e8585021a1ca4ae78fb702410b1e1d187171f12218c84e82c505860cac1638377029a035c04d95130b810b1e51283cd1f1221b43e482c300d20cac25c83c105be0e140678abd051a0edc11dc09b02e208ea162c36b03a20b141d141d18886437c07585750a2e0742162c36b1f121c5c899886d01be1f24162837705a217040398071097e29341c242c5806a3e2443687c910c601a4161832b06d612e41e08abd1cfe4ed403983b7014e19642e785cb0136051c351914a85870dac3418df1014e0e8c7c4886d0f9208cc1bb84b9236637c41d18f8910c6186493380df1da908ce0b182330d050afe35685ec8567250414782890136035c0dc8505065e00e2157c5cb092e0ab6351809a8543172ca1e429b86da026a14bc32b04b2276213fca77046244cc53b82591f3e2bca12cc2591be209fa14ac5c1015d09fe12c85750462437c388827f062e159485488a513ea0a4606b809a84ff0d6c13f80d7013656e429c88e884ff0b5c1918f271bb62b3418b8ef884b30c5c118856504b2254c45290dd26fe026c1a9835d04fa472c4ae42598462159412288a5013609644f78a9d01ae2d6a12cc2d70462437406b8504848b058c34190d106a6437486d8091046717041688057000908c61b9823104662bd418b827f16ae15a4122825884ff0dcc1198af5062e37c486f89f10e220d6c07985be846708c411994e684b7044c04d4233846208cc12cd26b13e108ce1b9828904662bd418d95230a7209161b98aa30b3508ce118895701ae026c3948373051206cc07d832707161cdc186815b014a202c3b1871f291624242e080090cb22d2a118c37316be08c452b828904662bd42878bbe846708cc089825884672d7c3ac83730462295c1448367046609142e08b4a84b308c41b98a5705120c9c0ad4245814a3ada11fc06d1d6d08ee0ce82358b96070a119c56b064e1cb404d836715a619648a8874f0c16) (ReplayFast.packedGroup 6 0x11940e28113028f13740a38006838b11940e28246839335a42b841c58bc634720a3c6a906cd01160df8191008a066401684c6821302f423284dc808b071408481bf032205dc128824904aa094c089817b008a06cc2e084dd0b0612642a385590ab60d340a3800b0082230c08e966b206a1d046eb41c582120954129811301c6170426e4109805a06fc0c8819905d101160df8199032200b4022811305d101162e0813f037e06640c8802d008a37fca968cb4808b03ac26e85831f7a03940df8199032211d43a88109008a06fc0bb852d0aa6133c2e0836709ba49b435485ad089906fe0c681bf21bd07062f181b6837f179c0dbc041052906362e08041038d05be0b78078828b06dc4c586c10d723d0209ec8cb0135011e6488c530d72325a016c5eb008e40340bc85c1108a02bc07582df005901ae3a881870a59018e172800a807b063406a85250a3e05f4080813d007a0514046899b0d021e540138651022608e403182790d4251bc282806a831b063404c8bb106f217020c6c0d502fa06345d8837902261a8c13c806305fd063629492a082ff0d942e08672820306fc09f810102fe06320dfc17d020106f617986e900dd06de4c58f350d6e3ce20b3c73902cd00fe01f830a82eb026c56984c31319059e3a08808822b1c3c36781510f4103d68c8806e81e314a4085802081a3073c00440cf8036002a041c3bd22aa0eba03ec21b001501762f289a2805b485c07a8df2804b012409f80a500ba00943728c2d12320d9c23687d50e52574c002820116b9009601280a5005a01f431880e10106130404d407d814a01f401680b104b500b602e8049004a0294377848901360d9c0029493040200244728bc10d5e264c3c3802d010101760248143027604fc2ca879f0136160402e87451fe602c448c89cb2ba50226100800480bb0bd4052807d17a901260a1813b027e0094052801100920174b2485a10086585c2f08be30c8a191c1024049814a00940248089014a1cac698800480930124b248d1103fa0012044c143027604fc01280890aaa153c3929649093a048c47c40898142050c09d813f004a029404494931a620f2cb244089918637ca03cc115004100fe26080f08063010444b4025800a09f4108824f0226026c0528201004a01a40a1803f03be034426080cf0f861fdc9c7816c804b00fc0ef80a503fa08040128113013604fc2ca85cd098202c42368031042900fe052808d027e044c0be800503be00d4100813b02160b7c0388121004e13ac01f836702ce084a01fc1130136130412781ef17962aec0ee8c911ee2233404b8f6e804b0294046813f049609341248113049e05f465781f303ea07c401f8a35027600942a78559094a46449f193e10755017639280498bd2275a012c08d007e28d404d801908b6117c1bc830b098233dc53b909506ce022200cc0810a4a047200bc09f0b82462c01280490032005a024c011004a012402e82ff03ee37a43a38078816b14a40e1407980f2036492b405d8b82027c8c58025002e133c5de805d02ea0c2c01085cb02ba02fc1f6923d122501762e0918b009237a46ef809b15a6130c25783d317560a3c2e5874b061636fc45d86bb1b81005e6ef8017023201d45de802102ea026c26184af15a602d45d540258092462c04f85c1005637a46ef8025036e2fec5fc805d14f212b453a80fd002e06f405a8bbc837b462c53c84ad14ea130c0de809a81fb172c04f85c101f901760128bf917f6377c01585c1231606dc024809f1bd212e42518a7f0b96017407ec15d01fa043c3a0852c80bb462c0158ddf0972128c53f8ad30b820094024809f1bd21d2c02e81bd80ae0a82024c04901c201248c585c10056377c0de8a79098604320decddf02e22b4a0dbc901097223fa024c049004a36da02ec119002e36fc5fd8ddf177a0c2c6548b8b00ba22ec6ce88a91b82074c6c54049813e012400b8075041a2ef2024c0492e1217040db815d108906de16f830a809301246c841738b820574a2e4049813e5c2410780750b9e0bfc024823d040e075a024c2470092051c6e880d9057a372a0a6c59906cd03162368246809b04647db80208063149c0e1402580560094018804d2b32265c6ef8649097e0314661836908920a0c0b940c5804a01344cb80310bb2178c30d404d80561704018804d018a0a3c04d814d127229e20a6c031096a377a062c44707fe19f457b838c809b00c425f8dde806300ac06285c1029a00c404d8ddf2316013425684b914ea05c41a1404d94f2128c0b8834314fd00c6012814d048e00ac062809f099e17048c5828f009a086c2a5826704ca00c468d8deb072202b40dc86a907710316012802b231656644cb82871bbe0a0c0be8fdd0136152c223812d035211bc256887b077100964a78009005603146ef86bf096a12fc254809b02e60a0c2e08a79004a29d20b9c3ff225a111a062c0c522ae3782062c173129e182c0eb81b703c6099c6ef80c51a2906de11c8dae82e7253c30581d702e6377c6d180c504da34520b9c63d038904d65578057007500ae0df81b3026a078c01588d8809b01347288dc30d7e3802015c1b3129e00ac0df874b037900ae0b9802b0392368209ac135037e06dc0e0874b039305cc6da8d8e838304d40dec02b1b5906de09a802b1b5a06fc09a817300561d2c6d041738056))) (q (ReplayFast.packedGroup 6 0x74a001c0031be2005a001c003002f003c00e80410b82404a001c0030036003c00e802d00c217040db8f130312075c11e801704ea042c008931d1515000e2ba84e50036003c00e802d00c217040db802f2d76005c09d801f03ae0194123818701f2000c131849727c202644958fad078d007e2ba800f0022000c6b78acd2481006e007801d003e010400d825d00624d74016806104ba03141238673008202bc0c4810909ca05ec26787c105fe0574b5d819b022e24bc5f180db018604141914031805a003c020801b04ba042400e80c5015e018401884cf005e5aec01b803d8c0201e201bc4e502f616f401b8be30e0606ac27b9632806f05ec3e082ff036203fc1818120806309a4007802d0082007412e80c5015e08ac08484e502f601840d181a7034a16f426788d50b9e1f0414596bb0e0a2f8c27b855e8037003c00e81b7003600be09f80168037003c00e81b7002e1704007801d2d76404c27281b7003600b4030802f17c6067a017c6070c0a180403c81d7047a4d8c412401fa1a200b4267858702f6003c00e806104d2097412380c5003201040db875b045604fc0188700803705ec007801d005a01841a9801b005e069c2de817b099e049c08085c100825aec3898707003d00be00d858706a605ec007801d005a018426781270202163c2e087ff005e002c01880370b7a06c427496210e0100de1a98605035a1e5c113835506c60e1a018c5c10b0e05ec2aa96bb00821c14469905d0b7900be01684cf0ffe17042c3800f003a018410d8441048e09dc33985550ed2055456a401b806206b40d38227005e006c005403186a605ec007801d005a01842de8023006e068c0d2850504360d1c2e182b1006100de1a981b90b861102011c74316a500762f185dd03ad006e00d81c8803313941f6400f94ee0002001c0f923890006065823d003206fc0c881990196000c12f826304ce011402a800f00020582007c00f005a006404385a908ca517402081bf0332032c001826700aa064412f820904c6086c10e821f02fa01140bb8555003a1dfc01184fa803b153c2aa801d006e49d200ec54f0aaa01540058227005e18dc04d819d0de202fc3a09050800700b400c80cb02fa06fc0cc81770322000c104826104ba00f400e80f919c1007606581bf032200b400c81990006087c104803d003a178c13080550e82083a00ec17d003900f606581bf03220664016801900060824130800f007a021c2f1836700a900f60df8191005a00640cc800328d6032c10e817d0082009c27580cb005a006423281bf033a02640c881990006082412e94cf001e086c10e817d20260bec2828c67291a02041f440038032119400780cb043608740be8045037e064402090130006137404c803d04c2099436b86a117ea0bec96481b9291a320c040403d81960064232800309ba003c0df80450082023c0cc819100aa048c01681bf0322032c00c80450436003c23280412026179c00184dd007a08740be827905f606e403b813f1dda03a45ea403d82fa231a001c019001e06fc020808f0332067404d8003037e06742c1800f00321194065821b0082404c10e817d0322098424186a917ea523401e40779b7232b40608d16807b02041b392c8803308dc065400f819608dc0df8191033200b400c8209031e003c26e809b008a032c10e821b02d206840a3800b02fa05dc11e803d04c602f405d8637037200bc03b8226807b00b40df8191033215d402280cb043a086c0b481a1031e051c0be800f09ba05dc24c855921be3ef411e8055156e1d1c08e4019837e063c00784dd0b0600b40c88199008a032c10f821d043605a40d0814709ca05f40bb825f0932151c2ac81d4801f06fc0c781a102d2032c022819902ee0644016819d043a086c0a380990226139410d821d043e05f4007801904be098c10481590b7a23dc3bf803c8033003c089823d00aa026410d821d043e05f40a485bd003223dc30440198aea0264272821d02fa06bc0ae87c1159a00620a4c11300aa05f4000825d05f600f4a358148807b139447b8797037225b4633899a801f044c11e8055001e00f4091c25d0001003e2a7821d043e05f412f816d02461c24007416d8b7a05663958608807b153c08984e50436087c0be8279007a16f407c905c807b153c09187090e1a00f47e5414782fa093c130826504ce120c10482fb028e1b5c35090a3259206e409d813f1906048c5fb40cb838a032a084c3ed048d032e0e68465008a126c1e681cf04fa0a4c0898159014e04240b680cb0f861f1441988670a1629e44df8a851fa6159c229416d88ca073c08984dd02b202ec0df81771f5e064427280110f8228cc07c89170e7a04720acc011037e05dc23281cf0226137424c85590a8e57ec2c18159010e2adc545415983b209ec0df817708ca073c08984dd093215642a380e30b06026c0cc85e302b205b41b38789118614b20ecc1bf02ee11940e7811309ba12642ac809b039a066412881d90bc605847ac8f5f0d5e3d720ecc1bf02ee11940e7811309ba12642ac854701c657ec2c1808703ab437c55b905d0a5a1c0c2de41d392da16f20e7c02d048e178c0308465039d07360168465039a018412385e3039f342c00341cd808a0d4c0e28465037e05dc149811309ba001c0b085ed0aaa006c1cb800b005e4e7411341c5805a) (q (ReplayFast.packedGroup 6 0x292029c5d9034e066c069815908de11b4260804100ba028403181b700a607ac0ef85730a3606ea0f7c0410b820a1c0f78eac83e317640e941ef8082026e0128dde808301042e040378d5a488a005c037001500be017809a82ff1ab40bf41ed8d5a305204ac331012906f60de809a822b045400540b78d5a02da0f4c9390135078e35684dc83c31a6c04d41618d5a05820bac6ad02e90536356814c807300e404d40938d5a024a033c33100cd06a60d4809a817302e404d41058016041404d400d801a026a0efc33b001500a6356802883bb0aec00541d98dd6026a0cbc19701350756894800a83a71ab466141cf86621a020e6c6ad1511072e35683be8393187404d41c783d2002a0e2cc0f013506fe356885483731ab454a41b7a03a002a0dac331143906c63568c2c835f0a9400541ad8136088400541ab8d5a28520d3c6ad0b150696a83800a834723bc00541a1a3d2002a0cfc8a10015067655f800a83371ab44e84199866214220c8c6ad1231063e35684fe830f2c5c0054185866212f20c0c6ad094d05ee491809a82ef002c34a809a82e31ab4921416da3b2002a0b5c09b11ce002a0b4d0a30135059e842800a82cb3eec00541598d5a22420abc33102d50556356900882a740f404d4149866211620a3c8e3013504f635696968267542c04d412d909a002a091c6ad28e5044e356845c8213002c3569480820f1ab4a2a41018d5a516207fc441001503a6265800a81b74acc00540d586623f72069c5c30015032e3b4800a818b199404d40c38d96026a060c6a1013502ee34b809a814718c404d40998d3a026a047c6ad0d55021e37b809a810319ac04d40798dc2026a03bc6dd013501ae1a6800a80bb04b400540598d5a0d9a02ac37d0015012e1c1800a808f0cc419140458b0a4ef2020c04108d2012c02281fb027e0014050866d151e193410140458082028404e804b08d2011431481fa808b11a49e6404194ee04b40208045000a2ab402a40458a3a0112020c055000a0284025846900ca1d9c02c804708f61b5c9ae83ab05a2039408b804080b3012c234809d000a01543b38bcb00ca04d435283410ece078402c82790dae003202cc09b06ce0a1c32d8eda80ab0014025846900ca116c23381b527022f2458f820b02ca059c09f8fb705a1013e01296b88097044c184809a808f0d9c23d40458a4645d2020c1ed0cda054a01eceb71e8a1b0479e4037870604cc1388712805f1bec02e80b880471d2cb8a401d8b0a14841b385c90385006e00780030226026c01e8007003a000c089801b04ae058200ec0030226026c01184c1030e003c2ac84910039008e001801b04ae00bc01b804108ee1d940088023036e055a020c00f0006044c04d803d84863e2a01bc0030226026c00785e30bba3e2a017c00302260d9c00fc00f1e79006e007801f003600b46ef8111022e173200dc041003600442e093d701f247143a490de803f29dc00181130136003c26084bb095e130c11585c11755006e001824314ee006c001811301360a4c007802d0302007c01784af030900be001800f0226026c020803711aa00bc0a78ddf0b8204fc80980210a522b3408e4037805e000c00d800f0226007c53b80410b4e16a42d685e702be028c6ef8237099e09ec5fa80210a52149c2908119125601ac3808a6b067a0ad2017c003001e044c04d84c11bbe04fc0db818d0bce28ca00fc041001e125c1159597099e0fec0e380af0b5a179c464401b8006094c00781130136006c260822b14ee00762e080a28037000c020811301360a4c00782430036012c0a58f8a8037000c121811301360a4c0078f8b0bba1804271800f000609440bd803d123617040018113008217b400d9013001e16642cb802d027e440c3a385cc80070104007801f000600740168045005e0bbc99f801100b2005c3a385c12026133c464402f801e007c0eb801d005a018401780371a42088c3494037801e00b4030801f000600bc4288037003a23dc3a082230df22a2201bc037000601140d9827e806f00b400f8003005e21440878044805f003c00f81d7008a007400181b3005a01840bd8059005e16c40d68037292e08f406286730df20c0417f402f801e007400181b3008a00b4030817b11ee011c2de84e9005e14b2023c5290a3609fa022c00f003a007c0eb8003036600b4030804f10d605ec1f6823d1176181c81685bd15621c644468b8a806f00b427584e509ea0422018c6f9013500be007801d005a01840bd85bd09d2000c0d985250a5603ecb19401f8b820104007801d000606cc01680611e26404c05784e502ae05c400f817b11ee16f438c802f01361d2c4c7804709d900be0bd81b3005a2f4c03584cf0d09007e020800f003a02bc0b8901309ca3c4c00f8003005a4d1c662844f0e7e1d140088e2d00d628cc06a829d0145007e020800f003a000c0d98581003e02bc0e5912d04de5c5427284e30e8a17f408390b4803f003c0168061003a00440ab85bd005e404c33e8719003d00be0c3802d00c2003c00e80030366004447b858102ae16f4274852d1272026c0a59653018a5c5410e821b0e961dfc342879501a638b419185050d72336200fc13f2169006e235856d2025005e37c813c8007003c00d800304e6005c11e81d6802f00b4030800f003a000c6ec85c123c606dc0078157005e) (ReplayFast.packedGroup 6 0x22e484e802d13420e62016c00b03d20a4419083d32242437c38888312832009e01681048047002c0f48015086a03ec19380232242437c2ba80eb183a47140768c23039202bc16d82df0fce1732011c1e9002a0d2c01181e907320a4419091d7205d008e00581e9073210d41e9801b8e2e017419380fb005e01543308737033a06848cc80092ba60452000c1e9224203ac000802d0b990056005801507f2006c14883250062002c75383f88037002c00a801b22420cd41fc84b9241e218c84e8931001600541fc84b90036448419a920f10c2433c067832500460d4c02a914d0671008e00580150036448419a83f900461c5c1e0823a8047002c07f875700fa0054067832507f2096c1d984b10cfe009c139401b80160fe425c856303d2008c00d83b30cfe030421b82e125b60c943bd87810eae1d841a980fe804f09dc02f84cf017d005601a8ea710c200cc01b807d019e096c00a91390076009c1de85152c2619fc1a9827304ee017c983403b819e3a9c430883b10920ef4011912101920e9200ac033006e004401780351d4e218441d801510920ebc011912101920e7a00ac00b006600dc008802f006a3a9c430883b00fa096c0f4810d001a009c2a483af0a2a584c00a91870cfe0d4c00783ef04ee05dc074801d037a015c07c82df292d00d60058033006e033c1e48421006a00be017816b0fce041201bc03700160a442b2919b084100de09280330ac63a9c8cd886110c63f3c41d909d153e0a441de8023224224c41d24033801600cc7d88291084100ce0198ea70063218c84e8759006100ce0058565233600cc01ac3e11c1a1434053855d093612fc157403380160174337825b01f605b41ff8281064e1cb40d1890d03063862018c6612b5d00be02a807d035e032c0e240278476008e0f482ad003500762aa855700d5005e00584d4802b218c41988611076484c8c3867f07de085c0e18657079a0792009c78b00b1002e2e0800b04b6004c01280170322069c052801500ea01ec0f981fd07561e1407380d92ba6202200bc00b0082029400a81f304b6008c05840158026002c12d802300820c2c0af8017002a092c12781d3011a009402882d902c2053c7a688cd0d6a3dda00ac01500260104011830b001611b4027401780260104005816f01490056020801300465b5418540138016010412d84c10135002e00b81a90046010400581950022010400b81a9004602742bb8015004e004c04080c5029201740198031003a035c0174033804e005c04e80130292017406280810022002c2bb80c30132314c017c4610259004e0138041002e06a4011800b002611240eb8261005e0cdc7558e190482395a013c041002e06a4011800b0026009c123802f804601040e185271559009e00b81a90046010400580131286005c00581a90046010422480b91b9a38cc0618eab00da386475981b30065002e00b801500820a0c005817902fa019421a80b91c66030c25f84ad0552112a005c0170352008c02085f705060a0400b8015006a002c16f84468017002c01b809d004d002e01b82830502010400b809d0046028401d802f077212b4029800b00ed014e0208017035202742bb8c6f00da2b0c4cc8009012a08b4745403b85be00d600b8281050600dc02081a9013a009c01d807929ea218486784bf006a01c46ef813b027e02a41d98f2900a60bec787838f010501c601d809d05020a0c01b802700e201e625f80410d0601de1c880a91bbd01c601d84bf002e53d4432882d00d214cc1f8841110da1f2402080350352027401b8027050615dc8d980ad1bbe04ec09f8c6d00a656541168e8b18de073a029c0411aee0274005912100e2042c08b83350242173427795e31e7500ee00b809d006e009c1418015074e12a401d84a90506005c00a8041015a377c0b1834a8077010469d402780ae009c05f40378082005c0d4809d0aee10f40f0817b0142054c66382ad026a173c3868132804f058c341805705a1005e00b80410046031a00bc287004601042368013002e016c0e18041050e008c2368194802f0104143802308da004c01a8037011a069c01384eb002e130463780970075005e23680230082070c2368023008202d4275803701aa0174324846f033614842e58097034a0374047813f029a005a01bc041050e008c2368013006a11bc0d3819b00a644ec0ca9383138e38cc6e68c9d00ee04642e580370f0e022c0c9904280ef008c02081c280a70104143802308da004c01a846108de069c0dc81bf03d602dc042837a804717040118053116601dc0ff80a480ef1d2c105402380a6008c14d807911660342011c5c100ee014c0f8802300b202240528086811307fc0fc913a8047014c020802280ef014c3a580d30bb201dc0d585c080ef034c2ec91450eca05fa029c5c1011201dc02985c1010f0a1c75b407780a6170414380411d5a014c26080e10125019e2c0858500b1014e02980410aee096c04380770b8206a4238843f2dce019a043c25b0082034c04380bb0b8206d423d40d384b60344b73829a80a717040698053029601dc3a281d882975b9c05c40d380a6096a068c1970535014e2e081ef09820104143805303e20234044800501a23a742b9814b0bf609943278e1915860774165837080a7014c06996e7048d034e05281f5009d014e02980898112)))) (q (q (ReplayFast.packedGroup 6 0x5e53b8073007603cc003874b0e8202dc07e80670022005a039c0f3000e29dc011874b0e82019c00880b100e203f4039801789ca15d495f8a3301de003c00b804d01fe0572039c0310aca57d40038a77065e03cc011874b0e8202c403880fd006215940338011106604041c680c50176000c08283cd01a607941e2400381aa03742e58073021e000c2964105846a44141e240b18062437c029920f135e218c84e80b1019d040638b8071006a483c9da8862802f005c00440d38012178c069809081ff01c40798a33027202b400440fd8186002201fc117007d03de09c8141014103d603893b481e71d1c003403f807e037606c80dc81e3178403640eb811a574a073c075284d02462f1809101020a1206fc729033d037606a800f0b9601ba05ac5cb01a9010653b8040815f03546ef406b86b202d403540138bb6068a000c0130001019e0338000807b00f4000400b801602ba06cc00b03da000206bc14500010356000800b03c5034e00581da807f00fc00040d1857e0002065c2ab000103261608000805300040058028818f000400581cc818b072c00040c3801606c400040c19842000205fd003000102ee9e180008173002c2818000816f002c0c78000816b002c0c240b38002002c0c040b1abbe0002056c001001605c2054d5b9000102969ff80008147120400040a18002002c0aa409d88fa000204dc00b027a000204cc8a50001025eaf88000812b544c00040938002002c091409182260002047c00b02120002046c00b020e0002045c00b02020002044d2dd0001021e8c98000810b45f400040818002002c984407ba49a000203cc28d000101de143800080eb0a3c00040718cb20002036c00b20660002035c00b142d0196005842080bf002c1fe405980162ee202bc00b13bd014e005809080a3002c1fc404f8016284a025c00b07c101060058b148077002c1e940398016263201bc00b079100d625b8000806712ec000403189860002017c4c1000100b600589b880470164000401b8d8e0002006c00d002b002c00081b103cd0036000800b0976130c53b83d3051e006c58a800d02c6284c0798015122a033a00dc0152ca6005400580010936130409786a929ee156414240158002002c2618a7718fe0164000800b025e130424d801501c20b7c11440158016000425d84c307a629e400a8b15275e0d740ad40158016000425d84c314f2002c00084bb098634341e9400d8002002c25d849b231600340488de9002a2ffc000800b0976130c1e9828f098204bc2e5800100160f4c02c939d0ad21c5c1a48b14802b000424d918b1bd2033c02c400d8016000424d867d02ea1112001c4eb05fd00060058015005a00043418057014e00340088df102c601a400d858703d200bc24d854b05b600ac1538023014a15140019080805f002c14f850a805b00043418011145a3b52011c16301ee04c4112401b800200440b1801b0d0500560008df1002203dc3418163001a091418a9081023e0394557400d800243441a98df102c607a41488011001a0e6419082ed20f20c148a688b9213a24c4025400d800200440f48df10d06058c0068015150a006e19788b51a8e420200ac001001a005400d832f064e0b74113401b800200443418a2d21010056005801105221a0c0538df101ee058c0f48bb9178e2a3419788b5229242043c1806905be02cc23c8bc2801b00040b1825b0055000e005809f00fe08ec07e884502e6010a000c0230016006c00a82910006285c25c8ea71f6221b440e8ded1386028c197800114461c5c8998a250782037c1e6802c80070054a1a95e10036096c0068003120e1d1c19390df13c1000e001832f064e089a001c00b001a096c3ac8015002200bc272912121be03ac60e896d088a1c4439c8169215a427c001931b0a6600140c48824805f278401c89bc805b0b7c07a401b802a00c4019801b06be56444c890ad2bc22a74a1a95171bda1c4418a802d044e2c6c08280a3035a062c4e6401b80160a4400880350a1621b440e8ded006e3ec400d802f164e449c18b90da8037002c14880350a1621b440e8ded006e2184008852f11461c5caf78911144a0f041e6823b00362c8201bc00b012229f4297816d2bde2c6201ac00b097212fc2568091175e08ec38b8a288067002c01882910022005489090df0aea30742228711255202bc08690af0066126c25c84ad01e22ebc2c185cb028e3f2a019c00b002a437c38890af0aca44841e682912b7a00cc43088631f9e20cc84e87730a7e14ec7c68f83163100ce60e805d01f60c9c0d14031802a1a6400a800b24f6391c18b82f1052213c438b8711005a2c9a013cf4f1afe0b34783402380461c44013802d81f61b3c19380a30bde2f5409f9124804f005438890df03d20a4438b8b232bc22f1a011c01503d2008c193802704b600e448389be804f0054013835f00461d642078ded2a2e002c1938011002a07a401c802f14f215ac54d402780460c9c14881e9002a096c01c89071519008e005829103d20054018802d0016008c14881e909ce578458a856b0eb22a6c7ec80268063002c5098a271fae278a011c00b052207a4011802d97722cac2b590748047002c14881e909ce4484af08b15164615ac83385312116229c11d85131076532458e401583d200541a582910642008c2738305229a) (q (ReplayFast.packedGroup 5 0x1de400b816314ee002c023819900463c9a005c00b14ee00343bc80fb0e5a008c8a88a11003a00c479e401d82a22102005c02701f60c9c00e8575224203b460e800a803b004c00e83cf14ee03640068779005e063453b80d91e51009e3bc8a77002e003406c8163000e011c0cc80231ea5005e00b801103a1005e00e8a770ef2001c0118017004e24741824027802601c450880eb0011005e0098033000e4ce400b920f0a5e2184867802701721632013c779000e049c34191ef017a020a00eca77000e0e6499c8017066a2d441e240178026158c21b8088800f004c03880070ef2017453b80110046000c01b802d1c0601f400b8093011a344407282b700c5001e53b801300ba1de40118163006e01c40038353003a1c4400180090046344401183510e9e1474013911d01ee0472013c111004d007600987590ad601c43b7857d114e0c1489c834a800f004c3bc8023001a058c02e8037000e01f40ce80e9003a036c01c808f00da026c01f8d108073004c0388779004600e401d8f5d001e15ec8908717066a14341cf403b80261de4038856b0eb21dbc7ae88b10af643c47534039802601c47b7403781f6015419381d5142245440ce873711e100c606c85c501a900be06180b300463dba010c021001e01ba016c0c30166380a009ca770026005406780d0802700c4009802f02c629dc0278565013202a4035835500ae4f3c016403180261d741ab812514ee01d456280e7073a41a402c8817060e0102017c02f14ee00540018017007207440298c0102062ffc6f48739099e2b9a016c31d005900be00a80311bbe003c89080530aca01ec4318619000602ac00bc01101f2046a009ca77007600c40098023002e1594ade8863213a025487180ce803f1d443aa87290045005e388871721be014a009c017007600c400987110e2e009c3aa805301de4afcb7a8f3c802700ec01880130a5e014c89095bd10c6427404a801e802700ec01885650b26218443190cf213a438c04a805d0026012c0178051030e01943ac914d013a0d4c02f807d017a3c540b2402fa46200ba009c05d002e00dc8a88a1101f6004a017c16700c9001e03880c300ee3b6c0128e02800700540038741000603cc95f80670e9628cc007888d09ca004409f82ff009a00bc6ef40038022001c00a807300ce29dc3a5800280e701cc0068dde80e7005c00a8007001a01cc2ca874b062a01d406e83a100d2355a039c0070e9601cc08b85f680e7005c0798315002a003c1e68075001a0e84333881900a601c483d4017800e019c00880f314ee1d2c3a08073002e0e6405880b701fa000e06c800281631c5c01d80331e75) (ReplayFast.packedGroup 4 0x1c5c3a88eb517ca038403c8446804300642c285750159005e3ae80168037030c0104005802600cc09d8ddf025204ac2ad8019018e594c00e80d50d5212642268aaf000a027a00bc0171d4d006653b80d0802f004c03889ac801f0054007800714ee033c190400f802e030c0678013002e195c2c48035000e0094013800f20b20e949078867112a0064011860b01c2006c03c83868047169c011905900062d2200cc589004603c40148042801f004c01380170186195c2c4803500ba001c1e6800f00320e949078863012220cc0f283bc8033030c00785e3003215d40118c910141009e00b80c30382004c2c48025000e41641d283cf00463cca012c0170186133c003834f0186090c09f802b04320e1a00bc0170b12009c06f80250025009e00980170b1200d40574025804601c470140218166002200bc021002e02cc03b80491db5005e00985890042009406a847301b200747538867112a001c0b3807d00e23a5c00b838700f2021c05f85f126f65c4c348401781c2005a012c08500250086009858900463a9c4318833006a00841e684550166033a010c13f0286162401184fd0042009c06780b300ee00946b2402780261ca404b819f078900860098ea710c600d438880f4803b036405a401785be0082005c01306c228bc7534007800e))) (q (q (ReplayFast.packedGroup 3 0x144088a77000e002c1a54007802629dc00380d5001e049400580c9074d002e0098017001d001e003801114ee1aa400580d90036133c00c802100460fec3c140238d5229dc00580d90036006401080050526008c02d809f00fd008e001811c804312442a980448017006c0058019802203e2005c5cb0d521ca400285c519c2095c071400794ee0014007800706420c9400584290e5a03ec09b801902ae171200cc01314ee001c1908ea710da1f24432882d0066001413e853301b200bc14983870196100c06040058026003c00b80130032000c007875d0ad601c400287292ca600243ba808d1162212c01083992ba6) (ReplayFast.packedGroup 2 0x35c01e8001001a4eea007c013000e01c400480150066090c7564007800a004c03880090936001c0408075001e182c05181c701a1003e0028013000601c4004800700da191c040801d01aa126405380750936005406e801f00d21c4406691e50149002e92e8060800f004c03880090bb21784001801e800b)) (q (ReplayFast.packedGroup 1 0x4038800880030014000801500ea000c12193fa8007001404580751b6d0006009807100120054007827d0002002c04d4001800a003c13e8003000e) (ReplayFast.packedGroup 0 0x980330026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41549 : (runProg 6 (evenMask 217) (s41549,get4 s41549 0) p41549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h30 h62 h64 h70 h76 h78 h87 h90 h94 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s41549 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1034,Z5273,Z1034,Z1034⟩,⟨Z1837,(R (R (R Z6260 u16 16) u30 30) u94 94),Z1837,Z1837⟩,⟨(R u113 Z2605 113),(R Z7392 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z194,Z3813,Z194,Z194⟩,⟨(R u8 Z1213 8),Z5399,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2023,(R (R (R Z6600 u30 30) u64 64) u94 94),Z2023,Z2023⟩,⟨Z2789,(R (R Z7569 u30 30) u94 94),Z2789,Z2789⟩⟩,⟨⟨(R u107 Z556 107),Z4294,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1395,Z5666,Z1395,Z1395⟩,⟨(R Z2205 u108 108),(R (R (R Z6855 u30 30) u64 64) u94 94),(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨Z2916,(R (R Z7737 u30 30) u94 94),Z2916,Z2916⟩⟩,⟨⟨Z883,Z4604,Z883,Z883⟩,⟨Z1611,Z5774,Z1611,Z1611⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7271 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,Z5299,Z1077,Z1077⟩,⟨Z1873,Z6328,Z1873,Z1873⟩,⟨(R u124 Z2662 124),Z7430,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3861,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1240,Z5453,Z1240,Z1240⟩,⟨Z2052,(R (R Z6755 u30 30) u94 94),Z2052,Z2052⟩,⟨(R u87 Z2822 87),Z7646,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4356,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R u124 Z1446 124),Z5692,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2235 107),(R Z7065 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3011 43),(R (R Z7771 u30 30) u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z962 u23 23),Z4692,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5806,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2495 49),(R Z7310 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3688,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1134,Z5353,Z1134,Z1134⟩,⟨(R u109 Z1925 109),Z6456,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2700 49),(R (R Z7459 u30 30) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3886,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u26 Z1311 26),Z5473,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u8 Z2068 8),Z6790,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2859,Z7667,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z710 78),Z4500,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1507,Z5720,Z1507,Z1507⟩,⟨(R u45 Z2312 45),(R (R Z7142 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3085 124),(R (R Z7788 u30 30) u94 94),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z996,Z5204,Z996,Z996⟩,⟨Z1678,Z5843,Z1678,Z1678⟩,⟨(R u113 Z2520 113),(R Z7339 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1187 87),Z5375,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u70 Z1979 70),Z6546,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u62 Z2754 62),(R (R Z7513 u30 30) u94 94),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u26 Z469 26),Z4232,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1366,Z5495,Z1366,Z1366⟩,⟨(R Z2101 u72 72),Z6827,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2879,(R (R Z7688 u30 30) u94 94),Z2879,Z2879⟩⟩,⟨⟨Z776,Z4554,Z776,Z776⟩,⟨Z1584,Z5749,Z1584,Z1584⟩,⟨(R u45 Z2330 45),(R (R Z7218 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3121 45),(R Z7817 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1018,Z5252,Z1018,Z1018⟩,⟨Z1774,(R Z6028 u64 64),Z1774,Z1774⟩,⟨(R u113 Z2553 113),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1038,Z5279,Z1038,Z1038⟩,⟨Z1850,(R Z6272 u16 16),Z1850,Z1850⟩,⟨Z2626,Z7401,Z2626,Z2626⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3820,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u8 Z1218 8),Z5407,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2029,Z6658,Z2029,Z2029⟩,⟨(R Z2809 u23 23),(R (R Z7598 u30 30) u94 94),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u76 Z594 76),Z4324,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1407,Z5673,Z1407,Z1407⟩,⟨(R u43 Z2214 43),Z6875,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2930 113),Z7742,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z906,Z4626,Z906,Z906⟩,⟨(R u87 Z1615 87),Z5782,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2435,(R Z7294 u16 16),Z2435,Z2435⟩,Z3244⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,Z5309,Z1095,Z1095⟩,⟨Z1882,Z6354,Z1882,Z1882⟩,⟨Z2666,(R Z7443 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u8 Z302 8),Z3874,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u26 Z1255 26),Z5457,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u8 Z2056 8),(R Z6767 u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u87 Z2833 87),(R (R Z7652 u30 30) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4472,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u76 Z1456 76),Z5698,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u107 Z2239 107),Z7087,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7776 u30 30) u94 94),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z970,Z4708,Z970,Z970⟩,⟨Z1660,Z5817,Z1660,Z1660⟩,⟨(R u113 Z2508 113),(R Z7316 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3318⟩⟩,⟨⟨⟨Z88,Z3712,Z88,Z88⟩,⟨(R u87 Z1175 87),Z5357,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1943,Z6470,Z1943,Z1943⟩,⟨(R u113 Z2714 113),(R Z7478 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z4196,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨(R u26 Z1321 26),Z5477,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2078,(R (R Z6797 u30 30) u94 94),Z2078,Z2078⟩,⟨Z2867,Z7674,Z2867,Z2867⟩⟩,⟨⟨Z724,Z4516,Z724,Z724⟩,⟨(R Z1514 u94 94),Z5726,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2316 109),Z7160,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3093 124),(R (R Z7792 u30 30) u94 94),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z1000,Z5212,Z1000,Z1000⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5859,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2524 49),(R Z7343 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3399⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨(R u87 Z1191 87),Z5381,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u70 Z1985 70),(R (R Z6574 u30 30) u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2770,Z7528,Z2770,Z2770⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z4240,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1377,Z5505,Z1377,Z1377⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6839 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2883,(R (R Z7700 u30 30) u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u76 Z809 76),Z4562,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1599,Z5756,Z1599,Z1599⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7237 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u109 Z3150 109),Z7834,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1022,Z5258,Z1022,Z1022⟩,⟨Z1780,(R (R Z6136 u30 30) u94 94),Z1780,Z1780⟩,⟨(R u113 Z2557 113),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1042,Z5286,Z1042,Z1042⟩,⟨Z1859,Z6296,Z1859,Z1859⟩,⟨(R Z2650 u60 60),Z7408,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z231 65),Z3826,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1223 u23 23),Z5443,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2043,(R Z6672 u64 64),Z2043,Z2043⟩,⟨(R Z2813 u23 23),(R (R Z7602 u30 30) u94 94),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u76 Z602 76),Z4332,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1411,Z5679,Z1411,Z1411⟩,⟨(R u43 Z2221 43),(R Z7057 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2946,Z7754,Z2946,Z2946⟩⟩,⟨⟨Z932,Z4636,Z932,Z932⟩,⟨Z1621,Z5792,Z1621,Z1621⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7298 u16 16) u30 30) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,Z5318,Z1108,Z1108⟩,⟨(R Z1888 u108 108),(R (R Z6368 u30 30) u94 94),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u124 Z2672 124),Z7450,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u87 Z340 87),Z3878,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1299,Z5463,Z1299,Z1299⟩,⟨Z2060,(R Z6774 u16 16),Z2060,Z2060⟩,⟨Z2843,(R (R Z7656 u30 30) u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u109 Z659 109),Z4484,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1466,Z5709,Z1466,Z1466⟩,⟨(R u43 Z2244 43),Z7112,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3041 107),(R (R Z7780 u30 30) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z986,Z5196,Z986,Z986⟩,⟨Z1670,Z5823,Z1670,Z1670⟩,⟨(R u113 Z2512 113),(R Z7328 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3718,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1179 87),Z5363,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1964,Z6486,Z1964,Z1964⟩,⟨(R u113 Z2725 113),(R Z7488 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z406,Z4212,Z406,Z406⟩,⟨(R (R u26 Z1329 26) u30 30),Z5483,(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨Z2086,(R Z6805 u64 64),Z2086,Z2086⟩,⟨Z2871,Z7678,Z2871,Z2871⟩⟩,⟨⟨(R Z749 u16 16),Z4528,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1518,Z5732,Z1518,Z1518⟩,⟨(R u109 Z2321 109),(R Z7177 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7805,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z1004,Z5216,Z1004,Z1004⟩,⟨Z1754,Z5976,Z1754,Z1754⟩,⟨(R u49 Z2528 49),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3767,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u87 Z1195 87),Z5386,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1990,(R (R Z6582 u30 30) u94 94),Z1990,Z1990⟩,⟨Z2779,(R (R Z7534 u30 30) u94 94),Z2779,Z2779⟩⟩,⟨⟨Z512,Z4256,Z512,Z512⟩,⟨Z1383,Z5656,Z1383,Z1383⟩,⟨Z2176,(R Z6847 u64 64),Z2176,Z2176⟩,⟨Z2887,(R Z7711 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u78 Z819 78),Z4570,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u87 Z1603 87),Z5762,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7256 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R (R u62 (R Z3180 u30 30) 62) u64 64),(R Z7841 u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩⟩,⟨⟨Z1026,Z5263,Z1026,Z1026⟩,⟨(R u43 Z1789 43),(R (R Z6198 u30 30) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),(R Z7377 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1068 u23 23),Z5292,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1866,(R (R Z6314 u30 30) u94 94),Z1866,Z1866⟩,⟨(R Z2654 u60 60),(R (R Z7425 u30 30) u94 94),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u65 Z239 65),Z3831,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1232 87),Z5447,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2048,(R Z6732 u16 16),Z2048,Z2048⟩,⟨Z2818,(R (R Z7634 u30 30) u94 94),Z2818,Z2818⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4346,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u26 Z1415 26),Z5686,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2225 43),(R Z7061 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z2975 124),Z7759,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z957 u23 23),Z4672,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5798,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R Z2483 u108 108),(R Z7305 u16 16),(R Z2483 u108 108),(R Z2483 u108 108)⟩,(R u124 Z3295 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3679,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u70 Z1127 70),Z5322,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u45 Z1899 45),(R (R Z6414 u30 30) u94 94),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2682 49),(R (R Z7455 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z344,Z3882,Z344,Z344⟩,⟨(R Z1305 u90 90),Z5467,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u8 Z2064 8),Z6781,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2850,Z7661,Z2850,Z2850⟩⟩,⟨⟨(R u78 Z698 78),Z4492,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1503,Z5713,Z1503,Z1503⟩,⟨(R u45 Z2301 45),(R (R Z7138 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3079 124),(R (R Z7784 u30 30) u94 94),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z992,Z5200,Z992,Z992⟩,⟨(R Z1674 u94 94),Z5831,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2516 113),(R Z7335 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1183 87),Z5369,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z1969 u6 6),(R (R Z6534 u30 30) u94 94),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u62 Z2748 62),Z7504,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u65 Z440 65),Z4220,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1361,Z5489,Z1361,Z1361⟩,⟨(R Z2097 u72 72),Z6821,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2875,Z7683,Z2875,Z2875⟩⟩,⟨⟨Z772,Z4536,Z772,Z772⟩,⟨Z1576,Z5739,Z1576,Z1576⟩,⟨(R u109 Z2325 109),(R Z7182 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7811 u64 64),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z1008,Z5247,Z1008,Z1008⟩,⟨Z1769,(R (R Z5996 u30 30) u94 94),Z1769,Z1769⟩,⟨(R u113 Z2549 113),(R Z7360 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3799,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u87 Z1199 87),Z5392,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2018,(R (R Z6594 u30 30) u94 94),Z2018,Z2018⟩,⟨(R Z2784 u126 126),(R (R (R Z7538 u30 30) u64 64) u94 94),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4270,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1389,Z5662,Z1389,Z1389⟩,⟨Z2201,(R (R Z6851 u30 30) u94 94),Z2201,Z2201⟩,⟨Z2891,(R (R Z7733 u30 30) u94 94),Z2891,Z2891⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4586,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1607 87),Z5768,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7260 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3211,(R Z7847 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z1030,Z5269,Z1030,Z1030⟩,⟨(R u107 Z1827 107),(R Z6246 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2591 49),(R Z7386 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3569,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1035,Z5276,Z1035,Z1035⟩,⟨Z1838,(R Z6262 u16 16),Z1838,Z1838⟩,⟨(R u113 Z2614 113),(R (R Z7394 u16 16) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3816,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u8 Z1215 8),Z5402,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2025,(R Z6628 u64 64),Z2025,Z2025⟩,⟨Z2792,(R (R Z7579 u30 30) u94 94),Z2792,Z2792⟩⟩,⟨⟨(R u107 Z557 107),Z4296,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1397,Z5667,Z1397,Z1397⟩,⟨(R u43 Z2210 43),Z6869,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u113 Z2921 113),(R (R Z7738 u30 30) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u26 Z894 26),Z4608,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u87 Z1612 87),Z5775,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7282 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1082 87),Z5302,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1875,Z6330,Z1875,Z1875⟩,⟨(R u124 Z2663 124),Z7432,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3866,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1242,Z5454,Z1242,Z1242⟩,⟨(R u8 Z2053 8),Z6762,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u87 Z2823 87),Z7647,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z618,Z4366,Z618,Z618⟩,⟨(R u76 Z1447 76),Z5693,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u107 Z2236 107),(R (R Z7067 u16 16) u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3016 43),(R (R Z7772 u30 30) u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u87 Z967 87),Z4694,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1656,Z5807,Z1656,Z1656⟩,⟨(R u49 Z2505 49),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3707,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u70 Z1137 70),Z5354,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u109 Z1930 109),(R (R Z6458 u30 30) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2708 113),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3954,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u26 Z1315 26),Z5474,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u8 Z2069 8),Z6791,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2864 u64 64),Z7668,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z4510,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1509,Z5721,Z1509,Z1509⟩,⟨(R u109 Z2313 109),(R (R (R Z7144 u30 30) u64 64) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3087 124),(R (R Z7789 u30 30) u94 94),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z997,Z5207,Z997,Z997⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5846,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),(R Z7340 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1188 87),Z5376,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1981,Z6552,Z1981,Z1981⟩,⟨Z2757,(R (R Z7522 u30 30) u94 94),Z2757,Z2757⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4234,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1368,Z5498,Z1368,Z1368⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6828 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2880,(R Z7696 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u78 (R u76 Z804 76) 78),Z4556,(R u78 (R u76 Z804 76) 78),(R u78 (R u76 Z804 76) 78)⟩,⟨Z1585,Z5753,Z1585,Z1585⟩,⟨(R u45 Z2331 45),(R (R Z7229 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3143 109),Z7819,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1019,Z5253,Z1019,Z1019⟩,⟨Z1775,(R Z6105 u16 16),Z1775,Z1775⟩,⟨(R u113 Z2554 113),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1039,Z5280,Z1039,Z1039⟩,⟨Z1853,(R Z6276 u16 16),Z1853,Z1853⟩,⟨Z2628,(R (R Z7402 u30 30) u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3821,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1219,Z5408,Z1219,Z1219⟩,⟨Z2032,Z6662,Z2032,Z2032⟩,⟨(R Z2810 u23 23),(R (R Z7599 u30 30) u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u76 Z596 76),Z4329,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1408,Z5674,Z1408,Z1408⟩,⟨(R u43 Z2216 43),(R Z6880 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2934 113),Z7744,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z922,Z4628,Z922,Z922⟩,⟨(R u87 Z1616 87),Z5785,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R Z2456 u64 64),(R Z7295 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3246⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3652,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1096,Z5315,Z1096,Z1096⟩,⟨(R Z1884 u108 108),Z6356,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u124 Z2668 124),(R (R Z7444 u30 30) u94 94),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u8 Z305 8),Z3875,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1292,Z5458,Z1292,Z1292⟩,⟨Z2057,(R (R (R Z6770 u16 16) u30 30) u94 94),Z2057,Z2057⟩,⟨Z2834,(R (R Z7653 u30 30) u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4474,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u124 Z1457 124),Z5701,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2240 107),(R (R Z7098 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7777 u30 30) u94 94),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u87 Z979 87),Z4718,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1661,Z5818,Z1661,Z1661⟩,⟨(R u113 Z2509 113),(R Z7317 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3713,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1176 87),Z5358,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1949,Z6474,Z1949,Z1949⟩,⟨(R u113 Z2718 113),Z7479,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z4206,(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨(R u26 Z1322 26),Z5480,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2080,Z6798,Z2080,Z2080⟩,⟨Z2868,Z7675,Z2868,Z2868⟩⟩,⟨⟨(R Z746 u16 16),Z4518,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1515 u94 94),Z5727,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2317 109),(R Z7162 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3096 124),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z1001,Z5213,Z1001,Z1001⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5865,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3763,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u87 Z1192 87),Z5382,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u70 Z1987 70),(R (R Z6577 u30 30) u94 94),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2772,(R (R Z7531 u30 30) u94 94),Z2772,Z2772⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z4250,(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨Z1378,Z5653,Z1378,Z1378⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6840,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2884,(R (R Z7701 u30 30) u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u76 Z810 76),Z4564,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u87 Z1600 87),Z5757,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7239 u30 30) u94 94),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u109 Z3151 109),(R Z7836 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1023,Z5259,Z1023,Z1023⟩,⟨Z1781,(R Z6168 u64 64),Z1781,Z1781⟩,⟨(R u113 Z2558 113),(R Z7371 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1063 u23 23),Z5287,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1862,Z6302,Z1862,Z1862⟩,⟨Z2651,(R Z7410 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z232 65),Z3827,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1228 87),Z5444,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2044,(R Z6688 u64 64),Z2044,Z2044⟩,⟨Z2815,(R (R Z7603 u30 30) u94 94),Z2815,Z2815⟩⟩,⟨⟨(R u76 Z603 76),Z4334,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1412,Z5681,Z1412,Z1412⟩,⟨(R u43 Z2222 43),(R Z7058 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u62 Z2952 62),Z7755,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z933 u90 90),Z4648,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1625,Z5795,Z1625,Z1625⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7301 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3261⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1119 u6 6) u30 30),Z5319,(R (R Z1119 u6 6) u30 30),(R (R Z1119 u6 6) u30 30)⟩,⟨(R Z1889 u108 108),Z6378,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2673,(R Z7452 u64 64),Z2673,Z2673⟩⟩,⟨⟨Z341,Z3879,Z341,Z341⟩,⟨(R Z1301 u90 90),Z5464,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2061,(R Z6775 u16 16),Z2061,Z2061⟩,⟨Z2844,(R (R Z7657 u30 30) u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u109 Z660 109),Z4486,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1477,Z5710,Z1477,Z1477⟩,⟨(R u43 Z2247 43),(R (R Z7128 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3042 107),(R (R (R Z7781 u30 30) u64 64) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z989,Z5197,Z989,Z989⟩,⟨Z1671,Z5824,Z1671,Z1671⟩,⟨(R u113 Z2513 113),(R Z7329 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1180 87),Z5365,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z1965 u6 6),(R Z6492 u64 64),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2726 113),(R (R Z7492 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4214,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u26 Z1330 26) u30 30),Z5484,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨Z2087,(R (R Z6809 u30 30) u94 94),Z2087,Z2087⟩,⟨Z2872,Z7679,Z2872,Z2872⟩⟩,⟨⟨Z750,Z4530,Z750,Z750⟩,⟨Z1572,Z5734,Z1572,Z1572⟩,⟨(R u109 Z2322 109),(R Z7178 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7807 u64 64),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z1005,Z5217,Z1005,Z1005⟩,⟨Z1755,Z5984,Z1755,Z1755⟩,⟨(R u49 Z2529 49),(R Z7357 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3793,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u87 Z1196 87),Z5389,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1996,(R (R Z6584 u30 30) u94 94),Z1996,Z1996⟩,⟨(R Z2781 u126 126),(R (R Z7535 u30 30) u94 94),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u43 Z531 43),Z4265,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1385,Z5657,Z1385,Z1385⟩,⟨Z2177,(R (R Z6848 u30 30) u94 94),Z2177,Z2177⟩,⟨Z2888,Z7719,Z2888,Z2888⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4572,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1604,Z5763,Z1604,Z1604⟩,⟨(R u109 Z2360 109),(R (R Z7257 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R u62 (R Z3181 u30 30) 62) u64 64),(R Z7842 u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩⟩,⟨⟨Z1027,Z5264,Z1027,Z1027⟩,⟨(R u107 Z1815 107),(R (R Z6200 u30 30) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),(R Z7383 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3618,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1070 87),Z5293,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1867,(R (R Z6316 u30 30) u94 94),Z1867,Z1867⟩,⟨(R u124 Z2659 124),Z7426,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3832,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1234 87),Z5448,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2049,(R (R Z6739 u30 30) u94 94),Z2049,Z2049⟩,⟨Z2819,Z7641,Z2819,Z2819⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4348,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1418,Z5687,Z1418,Z1418⟩,⟨(R u107 Z2232 107),(R Z7062 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z2986 124),(R Z7768 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z958 u23 23),Z4674,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5801,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2484 u108 108),(R (R Z7306 u16 16) u64 64),(R Z2484 u108 108),(R Z2484 u108 108)⟩,(R u124 Z3296 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,Z5323,Z1128,Z1128⟩,⟨Z1913,(R (R Z6416 u30 30) u94 94),Z1913,Z1913⟩,⟨(R u49 Z2687 49),(R (R Z7456 u30 30) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3883,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1306,Z5468,Z1306,Z1306⟩,⟨(R u8 Z2065 8),Z6783,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2852,Z7662,Z2852,Z2852⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z4494,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1504,Z5716,Z1504,Z1504⟩,⟨(R u45 Z2309 45),(R (R Z7139 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3080 124),(R (R Z7785 u30 30) u94 94),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z993,Z5201,Z993,Z993⟩,⟨(R Z1675 u94 94),Z5838,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2517 113),(R Z7336 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3737,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1184 87),Z5372,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u70 Z1973 70),(R (R Z6536 u30 30) u94 94),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u62 Z2749 62),Z7506,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u65 Z446 65),Z4224,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1362,Z5490,Z1362,Z1362⟩,⟨(R Z2098 u72 72),Z6822,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2876,(R Z7684 u64 64),Z2876,Z2876⟩⟩,⟨⟨Z773,Z4540,Z773,Z773⟩,⟨Z1578,Z5742,Z1578,Z1578⟩,⟨(R u109 Z2326 109),(R (R Z7193 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u62 (R u45 Z3111 45) 62),Z7812,(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨Z1009,Z5248,Z1009,Z1009⟩,⟨Z1771,Z6010,Z1771,Z1771⟩,⟨(R u113 Z2550 113),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3491⟩⟩,⟨⟨⟨Z183,Z3800,Z183,Z183⟩,⟨(R u87 Z1200 87),Z5393,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2020,(R (R (R Z6597 u30 30) u64 64) u94 94),Z2020,Z2020⟩,⟨(R Z2785 u126 126),Z7552,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4274,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1390,Z5663,Z1390,Z1390⟩,⟨(R Z2202 u108 108),(R (R Z6852 u30 30) u94 94),(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨Z2892,(R (R Z7734 u30 30) u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4588,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1608,Z5769,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7261 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z1031,Z5270,Z1031,Z1031⟩,⟨(R u107 Z1828 107),(R Z6248 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2602 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3570,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1036,Z5277,Z1036,Z1036⟩,⟨Z1841,(R Z6264 u16 16),Z1841,Z1841⟩,⟨(R u113 Z2616 113),(R (R Z7397 u16 16) u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3817,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1216,Z5403,Z1216,Z1216⟩,⟨Z2026,Z6630,Z2026,Z2026⟩,⟨Z2795,(R (R Z7588 u30 30) u94 94),Z2795,Z2795⟩⟩,⟨⟨(R u107 Z558 107),Z4300,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1401,Z5668,Z1401,Z1401⟩,⟨(R u43 Z2212 43),(R Z6873 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2924 113),(R (R Z7739 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z895,Z4618,Z895,Z895⟩,⟨(R u87 Z1613 87),Z5778,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7292 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3238⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1083 87),Z5303,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1876,Z6332,Z1876,Z1876⟩,⟨Z2664,(R Z7433 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3868,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R Z1253 u72 72),Z5455,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2054,(R Z6764 u16 16),Z2054,Z2054⟩,⟨(R u87 Z2828 87),Z7648,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u45 Z634 45),Z4368,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u124 Z1448 124),Z5694,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2237 107),(R (R Z7073 u30 30) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3018 43),(R (R Z7774 u30 30) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u87 Z968 87),Z4696,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1658,Z5810,Z1658,Z1658⟩,⟨(R u113 Z2506 113),(R Z7314 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3314 u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u70 Z1140 70),Z5355,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u109 Z1931 109),(R (R Z6460 u30 30) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2712 113),(R Z7467 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u8 Z363 8),Z4192,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u26 Z1316 26),Z5475,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2076,(R Z6792 u64 64),Z2076,Z2076⟩,⟨(R Z2865 u64 64),Z7669,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4512,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1510,Z5724,Z1510,Z1510⟩,⟨(R u109 Z2314 109),Z7149,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3089 124),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z998,Z5210,Z998,Z998⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5853,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2522,(R Z7341 u16 16),Z2522,Z2522⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1189 87),Z5377,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u70 Z1982 70),Z6560,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2763,Z7525,Z2763,Z2763⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z4236,(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨Z1369,Z5499,Z1369,Z1369⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6830 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2881,(R (R Z7697 u30 30) u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u78 Z806 78),Z4558,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1588,Z5754,Z1588,Z1588⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7234,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u109 Z3145 109),(R Z7822 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1020,Z5254,Z1020,Z1020⟩,⟨Z1778,(R Z6108 u16 16),Z1778,Z1778⟩,⟨(R u113 Z2555 113),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1040,Z5281,Z1040,Z1040⟩,⟨Z1856,(R Z6288 u16 16),Z1856,Z1856⟩,⟨Z2647,Z7405,Z2647,Z2647⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3823,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u8 Z1220 8),Z5411,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2035,Z6668,Z2035,Z2035⟩,⟨(R Z2811 u23 23),(R (R Z7600 u30 30) u94 94),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u76 Z597 76),Z4330,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1409,Z5675,Z1409,Z1409⟩,⟨(R u43 Z2217 43),(R Z7054 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2937 113),(R Z7747 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z930 u90 90),Z4630,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1617,Z5789,Z1617,Z1617⟩,⟨(R Z2457 u16 16),(R Z7296 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3250⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3654,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1099,Z5316,Z1099,Z1099⟩,⟨(R Z1885 u108 108),Z6364,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u124 Z2669 124),Z7447,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u8 Z309 8),Z3876,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1293,Z5459,Z1293,Z1293⟩,⟨(R u8 Z2058 8),(R Z6771 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2840,(R (R Z7654 u30 30) u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4476,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u124 (R u76 Z1458 76) 124),Z5704,(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R (R u107 Z2241 107) u108 108),Z7108,(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z7778 u30 30) u94 94),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u87 Z980 87),Z4720,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1668,Z5819,Z1668,Z1668⟩,⟨(R u113 Z2510 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3715,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u87 Z1177 87),Z5359,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1955,Z6476,Z1955,Z1955⟩,⟨(R u113 Z2719 113),Z7480,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4208,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u26 Z1323 26),Z5481,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2081,Z6801,Z2081,Z2081⟩,⟨Z2869,Z7676,Z2869,Z2869⟩⟩,⟨⟨(R Z747 u16 16),Z4520,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1516 u94 94),Z5728,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2319 109),(R Z7171 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z1002,Z5214,Z1002,Z1002⟩,⟨Z1731,Z5970,Z1731,Z1731⟩,⟨(R u49 Z2526 49),(R Z7348 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3764,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u87 Z1193 87),Z5384,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u70 Z1988 70),(R (R Z6578 u30 30) u94 94),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2773,(R (R Z7532 u30 30) u94 94),Z2773,Z2773⟩⟩,⟨⟨(R u76 Z500 76),Z4252,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1381,Z5654,Z1381,Z1381⟩,⟨Z2155,Z6843,Z2155,Z2155⟩,⟨Z2885,(R (R Z7703 u30 30) u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u78 (R u76 Z815 76) 78),Z4566,(R u78 (R u76 Z815 76) 78),(R u78 (R u76 Z815 76) 78)⟩,⟨Z1601,Z5760,Z1601,Z1601⟩,⟨(R u109 Z2356 109),(R Z7247 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3153 u126 126),Z7837,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1024,Z5260,Z1024,Z1024⟩,⟨Z1782,(R Z6170 u16 16),Z1782,Z1782⟩,⟨Z2574,(R Z7373 u16 16),Z2574,Z2574⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1064 u23 23),Z5288,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1863,Z6304,Z1863,Z1863⟩,⟨(R Z2652 u60 60),(R (R Z7414 u30 30) u94 94),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3829,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1229 87),Z5445,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2046,(R Z6700 u64 64),Z2046,Z2046⟩,⟨Z2816,(R (R (R Z7604 u30 30) u64 64) u94 94),Z2816,Z2816⟩⟩,⟨⟨(R u76 Z605 76),Z4336,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1413,Z5682,Z1413,Z1413⟩,⟨(R u43 Z2223 43),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u26 Z2956 26),Z7757,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R Z934 u90 90),Z4652,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1630,Z5796,Z1630,Z1630⟩,⟨Z2481,(R Z7302 u16 16),Z2481,Z2481⟩,Z3262⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3675,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1122,Z5320,Z1122,Z1122⟩,⟨Z1890,Z6384,Z1890,Z1890⟩,⟨(R u124 Z2674 124),(R (R Z7453 u30 30) u94 94),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u87 Z342 87),Z3880,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1302 u90 90),Z5465,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u8 Z2062 8),(R (R Z6778 u16 16) u64 64),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2846,(R (R Z7658 u30 30) u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u109 Z663 109),Z4488,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1489 u30 30),Z5711,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2299 45),Z7129,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3044 107),(R (R Z7782 u30 30) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z990,Z5198,Z990,Z990⟩,⟨(R Z1672 u94 94),Z5827,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2514 113),(R Z7333 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3721,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1181 87),Z5366,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z1966 u6 6),(R (R Z6498 u30 30) u94 94),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2731,Z7502,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z434 65),Z4216,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u26 Z1333 26) u30 30),Z5487,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨Z2089,Z6819,Z2089,Z2089⟩,⟨Z2873,(R Z7681 u64 64),Z2873,Z2873⟩⟩,⟨⟨Z755,Z4532,Z755,Z755⟩,⟨Z1573,Z5737,Z1573,Z1573⟩,⟨(R u109 Z2323 109),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7808,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z1006,Z5218,Z1006,Z1006⟩,⟨Z1756,Z5992,Z1756,Z1756⟩,⟨(R u49 Z2530 49),(R Z7358 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3467⟩⟩,⟨⟨⟨Z177,Z3794,Z177,Z177⟩,⟨(R u87 Z1197 87),Z5390,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2006,(R (R Z6586 u30 30) u94 94),Z2006,Z2006⟩,⟨(R Z2782 u126 126),(R (R Z7536 u30 30) u94 94),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4267,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1387,Z5658,Z1387,Z1387⟩,⟨Z2178,(R (R Z6849 u30 30) u94 94),Z2178,Z2178⟩,⟨Z2889,Z7720,Z2889,Z2889⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4574,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1605,Z5764,Z1605,Z1605⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7258 u30 30) u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),Z7843,(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩⟩,⟨⟨Z1028,Z5267,Z1028,Z1028⟩,⟨(R u107 Z1818 107),Z6212,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),(R Z7384 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3619,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1071 87),Z5294,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1869,Z6318,Z1869,Z1869⟩,⟨Z2660,Z7428,Z2660,Z2660⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3835,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u87 Z1236 87),Z5449,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2050,Z6749,Z2050,Z2050⟩,⟨(R u87 Z2820 87),(R (R Z7643 u30 30) u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4350,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u26 Z1424 26),Z5688,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2233 107),(R Z7063 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7769 u30 30) u94 94),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z959 u23 23),Z4676,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5802,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2485,(R Z7308 u16 16),Z2485,Z2485⟩,(R u124 Z3297 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3682,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1131 70),Z5326,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u109 Z1918 109),Z6450,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2688 49),(R (R Z7457 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3884,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u26 Z1309 26),Z5469,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2066,(R (R Z6784 u30 30) u94 94),Z2066,Z2066⟩,⟨Z2853,Z7663,Z2853,Z2853⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4496,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1505,Z5718,Z1505,Z1505⟩,⟨(R u45 Z2310 45),(R (R Z7140 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3082 124),(R (R (R Z7786 u30 30) u64 64) u94 94),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z994,Z5202,Z994,Z994⟩,⟨Z1676,Z5839,Z1676,Z1676⟩,⟨(R u113 Z2518 113),(R Z7337 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3739,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1185 87),Z5373,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1975,Z6538,Z1975,Z1975⟩,⟨Z2750,Z7507,Z2750,Z2750⟩⟩,⟨⟨Z455,Z4228,Z455,Z455⟩,⟨Z1363,Z5493,Z1363,Z1363⟩,⟨(R Z2099 u72 72),Z6823,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2877,(R Z7686 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z774,Z4550,Z774,Z774⟩,⟨Z1579,Z5743,Z1579,Z1579⟩,⟨(R u109 Z2327 109),(R Z7201 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7814 u64 64),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z1016,Z5249,Z1016,Z1016⟩,⟨Z1772,Z6012,Z1772,Z1772⟩,⟨(R u113 Z2551 113),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3810,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1201,Z5396,Z1201,Z1201⟩,⟨Z2021,(R (R (R Z6598 u30 30) u64 64) u94 94),Z2021,Z2021⟩,⟨(R Z2786 u126 126),Z7557,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u107 Z551 107),Z4276,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1391,Z5664,Z1391,Z1391⟩,⟨(R Z2203 u108 108),(R (R Z6853 u30 30) u94 94),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨Z2893,(R (R Z7735 u30 30) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4592,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1609 87),Z5770,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7263 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1032,Z5271,Z1032,Z1032⟩,⟨(R u107 Z1830 107),(R Z6256 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2603 113),(R Z7388 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1037,Z5278,Z1037,Z1037⟩,⟨Z1849,(R Z6270 u16 16),Z1849,Z1849⟩,⟨(R u113 Z2617 113),Z7399,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3818,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u8 Z1217 8),Z5404,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2028,Z6654,Z2028,Z2028⟩,⟨Z2808,(R (R Z7597 u30 30) u94 94),Z2808,Z2808⟩⟩,⟨⟨(R u76 Z592 76),Z4322,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1404,Z5671,Z1404,Z1404⟩,⟨(R u43 Z2213 43),Z6874,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2928 113),(R (R (R Z7740 u30 30) u64 64) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u26 Z901 26),Z4620,(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z1614,Z5779,Z1614,Z1614⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7293 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3239⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1093,Z5306,Z1093,Z1093⟩,⟨Z1879,(R Z6348 u64 64),Z1879,Z1879⟩,⟨(R u124 Z2665 124),(R (R Z7435 u30 30) u94 94),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z300,Z3873,Z300,Z300⟩,⟨Z1254,Z5456,Z1254,Z1254⟩,⟨Z2055,(R Z6765 u16 16),Z2055,Z2055⟩,⟨(R u87 Z2831 87),(R Z7651 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4470,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u124 (R u76 Z1449 76) 124),Z5697,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u107 Z2238 107),(R (R Z7086 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R (R Z7775 u30 30) u64 64) u94 94),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u87 Z969 87),Z4706,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1659,Z5813,Z1659,Z1659⟩,⟨(R u113 Z2507 113),(R Z7315 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1143 u94 94),Z5356,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1939,Z6466,Z1939,Z1939⟩,⟨(R u113 Z2713 113),Z7474,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z372 8),Z4194,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u26 Z1317 26),Z5476,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2077,Z6794,Z2077,Z2077⟩,⟨(R Z2866 u64 64),Z7673,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4514,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R Z1513 u94 94),Z5725,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2315 109),Z7159,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3091 124),(R (R Z7791 u30 30) u94 94),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z999,Z5211,Z999,Z999⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5856,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z7342 u16 16) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3397⟩⟩,⟨⟨⟨Z139,Z3761,Z139,Z139⟩,⟨(R u87 Z1190 87),Z5378,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u70 Z1984 70),(R (R Z6572 u30 30) u94 94),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2764,Z7526,Z2764,Z2764⟩⟩,⟨⟨(R u78 Z492 78),Z4238,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1371,Z5502,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6837,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2882,(R (R Z7698 u30 30) u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u78 Z807 78),Z4560,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1591,Z5755,Z1591,Z1591⟩,⟨(R u45 Z2334 45),Z7236,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3147 109),Z7833,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1021,Z5257,Z1021,Z1021⟩,⟨Z1779,(R (R Z6134 u30 30) u94 94),Z1779,Z1779⟩,⟨(R u113 Z2556 113),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1041,Z5284,Z1041,Z1041⟩,⟨Z1858,(R (R Z6292 u16 16) u64 64),Z1858,Z1858⟩,⟨(R Z2649 u60 60),Z7406,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3825,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u8 Z1221 8),Z5414,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2038,(R Z6670 u64 64),Z2038,Z2038⟩,⟨(R Z2812 u23 23),(R (R Z7601 u30 30) u94 94),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u76 Z599 76),Z4331,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1410,Z5676,Z1410,Z1410⟩,⟨(R u43 Z2218 43),(R Z7056 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2942,Z7748,Z2942,Z2942⟩⟩,⟨⟨(R Z931 u90 90),Z4632,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u87 Z1618 87),Z5791,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7297 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3258⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1102,Z5317,Z1102,Z1102⟩,⟨(R Z1887 u108 108),(R (R Z6366 u30 30) u94 94),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u124 Z2671 124),Z7448,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z326 u23 23),Z3877,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1296,Z5460,Z1296,Z1296⟩,⟨(R u8 Z2059 8),(R Z6773 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2841,(R (R Z7655 u30 30) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u109 Z657 109),Z4480,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u124 (R u76 Z1459 76) 124),Z5708,(R u124 (R u76 Z1459 76) 124),(R u124 (R u76 Z1459 76) 124)⟩,⟨(R u43 Z2243 43),(R (R Z7109 u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3037 107),(R (R Z7779 u30 30) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u87 Z981 87),Z5193,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1669,Z5822,Z1669,Z1669⟩,⟨(R u113 Z2511 113),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1178 87),Z5362,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1957,Z6478,Z1957,Z1957⟩,⟨(R u113 Z2720 113),(R Z7485 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z4210,(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨(R u26 Z1327 26),Z5482,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2083,Z6803,Z2083,Z2083⟩,⟨Z2870,(R Z7677 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R Z748 u16 16),Z4524,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1517 u94 94),Z5731,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2320 109),(R Z7173 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z1003,Z5215,Z1003,Z1003⟩,⟨Z1742,Z5972,Z1742,Z1742⟩,⟨(R u49 Z2527 49),(R (R Z7352 u16 16) u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3462⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3765,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u87 Z1194 87),Z5385,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u70 Z1989 70),(R (R Z6580 u30 30) u94 94),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2776,(R (R Z7533 u30 30) u94 94),Z2776,Z2776⟩⟩,⟨⟨(R u78 Z503 78),Z4254,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1382,Z5655,Z1382,Z1382⟩,⟨Z2175,Z6845,Z2175,Z2175⟩,⟨Z2886,(R (R (R Z7704 u30 30) u64 64) u94 94),Z2886,Z2886⟩⟩,⟨⟨(R u78 (R u76 Z816 76) 78),Z4568,(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,⟨Z1602,Z5761,Z1602,Z1602⟩,⟨(R u109 Z2357 109),(R (R Z7248 u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7839 u64 64),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨Z1025,Z5262,Z1025,Z1025⟩,⟨Z1784,(R Z6172 u16 16),Z1784,Z1784⟩,⟨Z2575,(R Z7374 u16 16),Z2575,Z2575⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1065 u23 23),Z5291,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1864,Z6312,Z1864,Z1864⟩,⟨(R Z2653 u60 60),Z7424,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u65 Z237 65),Z3830,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1231 87),Z5446,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2047,(R Z6708 u64 64),Z2047,Z2047⟩,⟨(R u87 Z2817 87),(R Z7629 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u76 Z608 76),Z4340,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u26 Z1414 26),Z5683,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2224 43),(R Z7060 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u62 (R u26 Z2965 26) 62),(R Z7758 u64 64),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨Z936,Z4656,Z936,Z936⟩,⟨(R (R Z1646 u16 16) u30 30),Z5797,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R Z2482 u108 108),(R Z7303 u16 16),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u70 Z1124 70),Z5321,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u45 Z1892 45),(R Z6400 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2677,(R (R Z7454 u30 30) u94 94),Z2677,Z2677⟩⟩,⟨⟨(R u87 Z343 87),Z3881,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1304 u90 90),Z5466,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2063,Z6779,Z2063,Z2063⟩,⟨Z2847,(R (R (R Z7659 u30 30) u64 64) u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u109 Z664 109),Z4490,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1490 u30 30),Z5712,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2300 45),(R (R Z7137 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3045 107),(R (R Z7783 u30 30) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z991,Z5199,Z991,Z991⟩,⟨(R Z1673 u94 94),Z5828,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2515 113),(R (R (R Z7334 u16 16) u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1182 87),Z5368,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z1967 u6 6),Z6502,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2734,(R (R Z7503 u30 30) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z437 65),Z4218,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1360,Z5488,Z1360,Z1360⟩,⟨Z2092,(R (R Z6820 u30 30) u94 94),Z2092,Z2092⟩,⟨Z2874,Z7682,Z2874,Z2874⟩⟩,⟨⟨Z758,Z4534,Z758,Z758⟩,⟨Z1575,Z5738,Z1575,Z1575⟩,⟨(R u109 Z2324 109),(R Z7180 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3105,Z7809,Z3105,Z3105⟩⟩,⟨⟨Z1007,Z5221,Z1007,Z1007⟩,⟨Z1768,(R (R Z5994 u30 30) u94 94),Z1768,Z1768⟩,⟨(R u49 Z2532 49),(R Z7359 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3795,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u87 Z1198 87),Z5391,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2017,(R (R Z6588 u30 30) u94 94),Z2017,Z2017⟩,⟨Z2783,(R (R Z7537 u30 30) u94 94),Z2783,Z2783⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4268,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1388,Z5659,Z1388,Z1388⟩,⟨Z2180,(R (R Z6850 u30 30) u94 94),Z2180,Z2180⟩,⟨Z2890,(R Z7732 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4576,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1606 87),Z5767,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7259 u30 30) u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),(R Z7845 u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩,⟨⟨Z1029,Z5268,Z1029,Z1029⟩,⟨(R u107 Z1819 107),(R Z6236 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2590 49),(R Z7385 u16 16),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1072 87),Z5297,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1870,Z6326,Z1870,Z1870⟩,⟨Z2661,Z7429,Z2661,Z2661⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3854,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1238,Z5450,Z1238,Z1238⟩,⟨Z2051,Z6752,Z2051,Z2051⟩,⟨Z2821,Z7644,Z2821,Z2821⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4352,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u76 Z1445 76),Z5689,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u107 Z2234 107),(R Z7064 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2999,(R (R Z7770 u30 30) u94 94),Z2999,Z2999⟩⟩,⟨⟨Z960,Z4690,Z960,Z960⟩,⟨(R (R Z1650 u16 16) u64 64),Z5803,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),(R Z7309 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3684,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1133 70),Z5352,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u109 Z1924 109),Z6454,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2694 49),(R (R Z7458 u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3885,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1310 26),Z5472,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u8 Z2067 8),Z6788,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2856,Z7664,Z2856,Z2856⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4498,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1506,Z5719,Z1506,Z1506⟩,⟨(R u45 Z2311 45),(R (R Z7141 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 Z3083 124),(R (R Z7787 u30 30) u94 94),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z995,Z5203,Z995,Z995⟩,⟨(R Z1677 u94 94),Z5842,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2519 113),(R Z7338 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1186 87),Z5374,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u70 Z1976 70),Z6540,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u62 Z2751 62),(R Z7511 u64 64),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z459,Z4230,Z459,Z459⟩,⟨Z1365,Z5494,Z1365,Z1365⟩,⟨(R Z2100 u72 72),Z6824,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2878,(R Z7687 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z775,Z4552,Z775,Z775⟩,⟨Z1582,Z5746,Z1582,Z1582⟩,⟨(R u109 Z2328 109),(R (R Z7206 u30 30) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3117 45),(R Z7816 u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z1017,Z5250,Z1017,Z1017⟩,⟨Z1773,(R Z6026 u64 64),Z1773,Z1773⟩,⟨(R u113 Z2552 113),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3495⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3811,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1212,Z5398,Z1212,Z1212⟩,⟨Z2022,(R (R (R Z6599 u30 30) u64 64) u94 94),Z2022,Z2022⟩,⟨Z2787,Z7558,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z554 107),Z4282,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1394,Z5665,Z1394,Z1394⟩,⟨(R Z2204 u108 108),(R (R Z6854 u30 30) u94 94),(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R u49 Z2902 49),(R (R Z7736 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4598,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1610,Z5773,Z1610,Z1610⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7264 u30 30) u64 64) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z1033,Z5272,Z1033,Z1033⟩,⟨Z1833,(R (R (R Z6258 u16 16) u30 30) u94 94),Z1833,Z1833⟩,⟨(R u113 Z2604 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41549 ok41549)
