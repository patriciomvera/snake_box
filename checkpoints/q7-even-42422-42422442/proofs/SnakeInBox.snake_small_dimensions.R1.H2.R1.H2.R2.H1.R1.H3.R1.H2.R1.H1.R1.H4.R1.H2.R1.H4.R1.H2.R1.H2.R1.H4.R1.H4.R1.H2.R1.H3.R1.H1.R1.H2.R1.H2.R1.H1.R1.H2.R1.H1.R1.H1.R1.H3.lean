import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s29010 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008913528579162128) (lf 57349) (lf 57349)) (node (lf 819747502366670982) (lf 756688305382555672) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 141300197744817) (lf 109958679560238) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108407095464) (lf 91270471270436) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 92919001391241) (lf 94568939651116) (lf 92919001391241) (lf 92919001391241)) (node (lf 59927477755949) (lf 1008889886931681304) (lf 59927477755949) (lf 59927477755949)) (node (lf 59928820162629) (lf 927843783457488954) (lf 59928820162629) (lf 59928820162629)) (node (lf 8121147495) (lf 130854501072956) (lf 8121147495) (lf 8121147495))) (node (node (lf 26939175837705) (lf 109964249989192) (lf 26939175837705) (lf 26939175837705)) (node (lf 106114751766697) (lf 927828392710619166) (lf 106114751766697) (lf 106114751766697)) (node (lf 729171) (lf 14161313828) (lf 729171) (lf 729171)) (node (lf 3408159) (lf 8707655929791062081578) (lf 3408159) (lf 3408159))) (node (node (lf 972878684850667668) (lf 7379472327789397770256) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 94905178124558541550665770) (lf 94565516558380) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12986944728738600517712) (lf 96766418878476) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473749) (lf 8707746011679214305340) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335443) (lf 83570400190488) (lf 1335443) (lf 1335443)) (node (lf 97318121824421) (lf 774702706844860440) (lf 97318121824421) (lf 97318121824421)) (node (lf 46734412161093) (lf 8264979114614571089974) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315742797) (lf 103365233573926) (lf 7315742797) (lf 7315742797))) (node (node (lf 13624254603) (lf 13087211566) (lf 13624254603) (lf 13624254603)) (node (lf 97318390243469) (lf 774706002426953758) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967751) (lf 105558754033728) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056427) (lf 17181573200) (lf 2056427) (lf 2056427))) (node (node (lf 114910844559501) (lf 13087146068) (lf 114910844559501) (lf 114910844559501)) (node (lf 1089973376620322978) (lf 774711502401011752) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1728663) (lf 1071984262045827155) (lf 1728663) (lf 1728663)) (node (lf 3359023) (lf 8781713122063677227050) (lf 3359023) (lf 3359023))) (node (node (lf 12550627467) (lf 7600878292670588829712) (lf 12550627467) (lf 12550627467)) (node (lf 4362575931) (lf 837764096744439852) (lf 4362575931) (lf 4362575931)) (node (lf 1892547) (lf 6494019602851450667020) (lf 1892547) (lf 1892547)) (node (lf 3514795) (lf 8781695128555888640080) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 927848736225869854) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160329) (lf 7084387477402337886232) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874309) (lf 927841584031563830) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856897103) (lf 17181261866) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 95117487743109) (lf 878307492936286266) (lf 95117487743109) (lf 95117487743109)) (node (lf 34637904994343) (lf 819741998700740638) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192783) (lf 109958679593032) (lf 62128917192783) (lf 62128917192783)) (node (lf 140754267586798) (lf 1098971778572959780) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 5704425477) (lf 684626313297985552) (lf 5704425477) (lf 5704425477)) (node (lf 11437512784544503480342) (lf 837761895305265192) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101272265) (lf 114358336749576) (lf 15101272265) (lf 15101272265)) (node (lf 3375425) (lf 8781713125362212110384) (lf 3375425) (lf 3375425))) (node (node (lf 10551960982613777399822) (lf 864770300809052176) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356244511) (lf 94565516804140) (lf 35738356244511) (lf 35738356244511)) (node (lf 15638241477) (lf 96766553096206) (lf 15638241477) (lf 15638241477)) (lf 3441009))) (node (node (node (lf 13356032135) (lf 927848736896958504) (lf 13356032135) (lf 13356032135)) (node (lf 1053944578863022218) (lf 7600959361861928157208) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107668906121) (lf 864793388137316410) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129454063665) (lf 16376021042) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 113810124972175) (lf 105564055699520) (lf 113810124972175) (lf 113810124972175)) (node (lf 62125695688749) (lf 864777995511398430) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085573265) (lf 7516880972) (lf 123709085573265) (lf 123709085573265)) (node (lf 3326217) (lf 1098982773689401380) (lf 3326217) (lf 3326217))) (node (node (lf 12282224791) (lf 711647914015047696) (lf 12282224791) (lf 12282224791)) (node (lf 101717107875993) (lf 92366493548584) (lf 101717107875993) (lf 101717107875993)) (node (lf 1663131) (lf 8707628889501600137224) (lf 1663131) (lf 1663131)) (node (lf 3490121) (lf 134153170780222) (lf 3490121) (lf 3490121))) (node (node (lf 1466531) (lf 1008885488885170192) (lf 1466531) (lf 1466531)) (node (lf 12819325087) (lf 100063611633710) (lf 12819325087) (lf 12819325087)) (node (lf 16040911015) (lf 1099005861957533710) (lf 16040911015) (lf 16040911015)) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 878288798956634136) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 756688307798474776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 141300197695665) (lf 7516815406) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315742763) (lf 12349374500) (lf 7315742763) (lf 7315742763))) (node (node (lf 6198790635083801870468) (lf 100066497314862) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926403915789) (lf 756691601904173086) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827885064449117683724) (lf 102262098264122) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2023667) (lf 127556100358206) (lf 2023667) (lf 2023667))) (node (node (lf 82209907429028706310520840) (lf 123156241842252) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 864788446778294416) (lf 1008893185466564638) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 680007) (lf 1507423) (lf 680007) (lf 680007)) (node (lf 3522847) (lf 8707664936990316838954) (lf 3522847) (lf 3522847))) (node (node (lf 1269787) (lf 774698308798349328) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 7379517379178834346028) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709823844560) (lf 107761535320076) (lf 123709823844560) (lf 123709823844560)) (node (lf 3424599) (lf 8707908141265799938108) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483101701) (lf 83570937061400) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289447) (lf 83567984361496) (lf 128104984289447) (lf 128104984289447)) (node (lf 109964384813188) (lf 864791189114060854) (lf 109964384813188) (lf 109964384813188)) (node (lf 62129722466349) (lf 129753513033766) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624500363) (lf 900819991971561526) (lf 13624500363) (lf 13624500363)) (node (lf 130304007577741) (lf 819741997224280094) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071971074416656582) (lf 927847081992372288) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 208915397443676) (lf 17181769832) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 936845489248256140) (lf 123156242038880) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 4094058533) (lf 92364614254632) (lf 4094058533) (lf 4094058533)) (node (lf 1108004269683425430) (lf 17181868115) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3506485) (lf 134152768061488) (lf 3506485) (lf 3506485))) (node (node (lf 14832607381) (lf 819734305072136208) (lf 14832607381) (lf 14832607381)) (node (lf 4362575917) (lf 864785692092792876) (lf 4362575917) (lf 4362575917)) (node (lf 1925283) (lf 8707655913298387664908) (lf 1925283) (lf 1925283)) (node (lf 3309923) (lf 140753864622160) (lf 3309923) (lf 3309923)))) (node (node (node (lf 7231862348606289805445) (lf 89620801781790) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 837753099212242968) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 100063611813942) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943823) (lf 104465416306736) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 927848738104918074) (lf 1171471) (lf 1171471)) (node (lf 61026049810471) (lf 819742001653530654) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843418185) (lf 927851481917931592) (lf 62127843418185) (lf 62127843418185)) (node (lf 137455464202430) (lf 8560081973902582349860) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 1237015) (lf 684626315713904656) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 7379562412976084877352) (lf 105015777091751) (lf 105015777091751)) (node (lf 1007709) (lf 16375676936) (lf 1007709) (lf 1007709)) (node (lf 3506497) (lf 134152768077874) (lf 3506497) (lf 3506497))) (node (node (lf 87421510402190) (lf 900799095949033488) (lf 87421510402190) (lf 87421510402190)) (node (lf 34638576148527) (lf 94565516869676) (lf 34638576148527) (lf 34638576148527)) (node (lf 15906676901) (lf 114358739402766) (lf 15906676901) (lf 15906676901)) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 94568939110444) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055131661) (lf 900803496411463704) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262138234951729288) (lf 864793390553235514) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13577312604388730732592) (lf 13154844740) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7600770206283894702214) (lf 105564055928896) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737416622097) (lf 7600959365160463040542) (lf 35737416622097) (lf 35737416622097)) (node (lf 123159329751184) (lf 8053981260) (lf 123159329751184) (lf 123159329751184)) (node (lf 3408145) (lf 140753864261668) (lf 3408145) (lf 3408145))) (node (node (lf 10330573011789929414664) (lf 7084306408210998558736) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105565532897432) (lf 92366493614120) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510321749) (lf 7231970428395444469768) (lf 6510321749) (lf 6510321749)) (node (lf 3457357) (lf 134154378739792) (lf 3457357) (lf 3457357))) (node (node (lf 95119098552453) (lf 6715326495137909162008) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356260913) (lf 102260219002926) (lf 35738356260913) (lf 35738356260913)) (node (lf 66528037642343) (lf 96766955749396) (lf 66528037642343) (lf 66528037642343)) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 837759151089598488) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 6862963498122637312024) (lf 57727112241189) (lf 57727112241189)) (node (lf 1153027620096901296) (lf 8053751854) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906726091) (lf 114360215797796) (lf 15906726091) (lf 15906726091))) (node (node (lf 7379454317793767399558) (lf 107215269134382) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103915728511147) (lf 756691604454309918) (lf 103915728511147) (lf 103915728511147)) (node (lf 61028331806735) (lf 102262635364410) (lf 61028331806735) (lf 61028331806735)) (node (lf 1693419988264484952) (lf 17181425726) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 79724190736521) (lf 13087211596) (lf 79724190736521) (lf 79724190736521)) (node (lf 105564995911824) (lf 6715389554328785485864) (lf 105564995911824) (lf 105564995911824)) (node (lf 581655) (lf 134154580000816) (lf 581655) (lf 581655)) (node (lf 3309861) (lf 7674692304856976687146) (lf 3309861) (lf 3309861))) (node (node (lf 1302683) (lf 79169937850384) (lf 1302683) (lf 1302683)) (node (lf 9224227824150620029098) (lf 819749697698054188) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106994141370981130044981282) (lf 130851279847436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391835) (lf 140753864458300) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630683653) (lf 107212987285534) (lf 4630683653) (lf 4630683653)) (node (lf 97318121808009) (lf 83570937151512) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630279) (lf 864791191529979958) (lf 1630279) (lf 1630279)) (node (lf 130307833233580) (lf 97867943788586) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 42334217707533) (lf 927848737836482614) (lf 42334217707533) (lf 42334217707533)) (node (lf 6936768500368374268044) (lf 86866519244830) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 1008911876090396736) (lf 1712209) (lf 1712209)) (node (lf 1711434935858593852) (lf 16376512622) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 10134659219) (lf 5829855753602429288464) (lf 10134659219) (lf 10134659219)) (node (lf 169328817618980) (lf 819747496258879528) (lf 169328817618980) (lf 169328817618980)) (node (lf 8120901717) (lf 6936615357632695353352) (lf 8120901717) (lf 8120901717)) (node (lf 3424567) (lf 1098981674983063600) (lf 3424567) (lf 3424567))) (node (node (lf 120958896783508) (lf 8264979093723850162192) (lf 120958896783508) (lf 120958896783508)) (node (lf 106115557187757) (lf 900814488574951468) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876069) (lf 8560136003903971360780) (lf 1876069) (lf 1876069)) (node (lf 3309929) (lf 140753864851564) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9597689991) (lf 774711505823563816) (lf 9597689991) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 7379562404179991855128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035271) (lf 927841586850152502) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129856946257) (lf 129754184122416) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 43433863553039) (lf 1008913531397734458) (lf 43433863553039) (lf 43433863553039)) (node (lf 34637770711055) (lf 7600896314765679738910) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418129) (lf 109959216529480) (lf 62127843418129) (lf 62127843418129)) (node (lf 3293443) (lf 6936777502612443775012) (lf 3293443) (lf 3293443))) (node (node (lf 3691241495) (lf 711647909048991760) (lf 3691241495) (lf 3691241495)) (node (lf 7010591510958326464662) (lf 8265006128515753967656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 614427) (lf 6493992579054663139336) (lf 614427) (lf 614427)) (node (lf 3195205) (lf 8707718984583891894322) (lf 3195205) (lf 3195205))) (node (node (lf 855771350710796430) (lf 79170474967056) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115691405495) (lf 94566053969964) (lf 106115691405495) (lf 106115691405495)) (node (lf 7449944167) (lf 6936741461720796839950) (lf 7449944167) (lf 7449944167)) (lf 3449251))) (node (node (node (lf 79791760605869319544422404) (lf 878307491996762156) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403964965) (lf 83570400526360) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302231115) (lf 900822185693216826) (lf 5302231115) (lf 5302231115)) (node (lf 16443654372) (lf 15973417070) (lf 16443654372) (lf 16443654372))) (node (node (lf 927828394254614662) (lf 109964249628744) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35737416605713) (lf 900806794946347038) (lf 35737416605713) (lf 35737416605713)) (node (lf 942163) (lf 1008919574282502222) (lf 942163) (lf 942163)) (node (lf 3358995) (lf 846777896155971622) (lf 3358995) (lf 3358995))) (node (node (lf 1261056275853246472) (lf 756683907872915472) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1531963) (lf 92367030714408) (lf 1531963) (lf 1531963)) (node (lf 761941) (lf 8781496930589865377800) (lf 761941) (lf 761941)) (node (lf 3440975) (lf 134156392005742) (lf 3440975) (lf 3440975))) (node (node (lf 8412490009117514285188) (lf 711652309108768792) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047702576) (lf 900825483422728238) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 62129453998121) (lf 104463537258516) (lf 62129453998121) (lf 62129453998121)) (lf 756683904920084496)))) (node (node (node (node (lf 1597575) (lf 107212584878104) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 7600833261072361553944) (lf 26940786647049) (lf 26940786647049)) (node (lf 1614019) (lf 7084387493895012302902) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 16375906340) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033287691) (lf 13086916654) (lf 5033287691) (lf 5033287691)) (node (lf 130303739125925) (lf 6715389548831227346974) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929432590) (lf 8265042170506912530496) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 206716307046488) (lf 127557308317776) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 114908697059465) (lf 113262784872526) (lf 114908697059465) (lf 114908697059465)) (node (lf 63225610002451) (lf 774711499985092648) (lf 63225610002451) (lf 63225610002451)) (node (lf 1777863) (lf 16376291512) (lf 1777863) (lf 1777863)) (node (lf 3162411) (lf 1153024870108856362) (lf 3162411) (lf 3162411))) (node (node (lf 10671579283) (lf 79172890640400) (lf 10671579283) (lf 10671579283)) (node (lf 9224227823600260169882) (lf 837764093791649836) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876163) (lf 6493992581253686394892) (lf 1876163) (lf 1876163)) (node (lf 3408225) (lf 1099008064604700740) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074084997) (lf 878304192522305566) (lf 11074084997) (lf 11074084997)) (node (lf 128104447385737) (lf 819738700702728216) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512007) (lf 900819986669961270) (lf 13490512007) (lf 13490512007)) (node (lf 15906668716) (lf 114360618450986) (lf 15906668716) (lf 15906668716))) (node (node (lf 9731940491) (lf 100066497790006) (lf 9731940491) (lf 9731940491)) (node (lf 8707709974640019669132) (lf 86869472034846) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523155985) (lf 105561170247744) (lf 44535523155985) (lf 44535523155985)) (node (lf 17249034431) (lf 6494019616045590200356) (lf 17249034431) (lf 17249034431))) (node (node (lf 1220629) (lf 6715299469142098378768) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 819747499211669544) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288921) (lf 97865662087176) (lf 6510288921) (lf 6510288921)) (node (lf 3440955) (lf 8781587024572645507120) (lf 3440955) (lf 3440955))) (node (node (lf 1302559) (lf 864770298393133072) (lf 1302559) (lf 1302559)) (node (lf 105565801365676) (lf 900814490990870572) (lf 105565801365676) (lf 105565801365676)) (node (lf 7315693605) (lf 140753864065036) (lf 7315693605) (lf 7315693605)) (lf 3162479))) (node (node (node (lf 10134610055) (lf 878307491728326696) (lf 10134610055) (lf 10134610055)) (node (lf 837764100167843978) (lf 8265006119719660945432) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107668906181) (lf 1008906379606097974) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129856716849) (lf 12349489202) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 87420906365067) (lf 900827140743299136) (lf 87420906365067) (lf 87420906365067)) (node (lf 91277957943850287122137102) (lf 837756400163045406) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62128917192721) (lf 113255335444556) (lf 62128917192721) (lf 62128917192721)) (node (lf 3514795) (lf 8707709969688055742500) (lf 3514795) (lf 3514795))) (node (node (lf 12282175639) (lf 711647911062257680) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651826838) (lf 900812290088566824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 6494001586253917896712) (lf 1810635) (lf 1810635)) (node (lf 3293511) (lf 140753864376370) (lf 3293511) (lf 3293511))) (node (node (lf 417827) (lf 927820695592353808) (lf 417827) (lf 417827)) (node (lf 12953575607) (lf 100060658843694) (lf 12953575607) (lf 12953575607)) (node (lf 16577798375) (lf 7231970431693979353102) (lf 16577798375) (lf 16577798375)) (lf 3187075))) (node (node (node (lf 92919001325703) (lf 94568939421740) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538393350181) (lf 927825094175735832) (lf 33538393350181) (lf 33538393350181)) (node (lf 1053955576127045770) (lf 102260219150394) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443654372) (lf 107764756545596) (lf 16443654372) (lf 16443654372))) (node (node (lf 44531361898509) (lf 109964249694280) (lf 44531361898509) (lf 44531361898509)) (node (lf 62126769446953) (lf 86868935409694) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728659) (lf 8053981268) (lf 1728659) (lf 1728659)) (node (lf 3473689) (lf 8781695105466144456742) (lf 3473689) (lf 3473689))) (node (node (lf 119309428007061) (lf 774698303832293392) (lf 119309428007061) (lf 119309428007061)) (node (lf 33539064487979) (lf 900814488306303020) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 6936615359831718608908) (lf 778319) (lf 778319)) (node (lf 3244369) (lf 1098982775300014140) (lf 3244369) (lf 3244369))) (node (node (lf 30239724216359) (lf 711652312061558808) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691421873) (lf 105560632983598) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108541542600) (lf 134152767832084) (lf 128108541542600) (lf 128108541542600)) (lf 878301992559493136))))) (node (node (node (node (node (lf 90117) (lf 107212048302096) (lf 90117) (lf 90117)) (node (lf 1035927981128999074) (lf 7600815246673852039192) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 106115557171377) (lf 109959216431150) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925227) (lf 93469494558756) (lf 1925227) (lf 1925227))) (node (node (lf 110511187435657) (lf 107213927350316) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926672416781) (lf 1008889887468552216) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551661581) (lf 927843785336537146) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121147447) (lf 16376102972) (lf 8121147447) (lf 8121147447))) (node (node (lf 44533509398541) (lf 113262784528460) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318390276241) (lf 1008893184392724510) (lf 97318390276241) (lf 97318390276241)) (node (lf 729159) (lf 14161362986) (lf 729159) (lf 729159)) (node (lf 3440927) (lf 1098975077510545450) (lf 3440927) (lf 3440927))) (node (node (lf 7969822186296669536392) (lf 774698305845559312) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 94905178124558541550665754) (lf 94566053429292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585320401457348696) (lf 12349177868) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3490133) (lf 8781532987974186729532) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597587) (lf 89620399128600) (lf 1597587) (lf 1597587)) (node (lf 101716168335525) (lf 837753097467314200) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926681079912863791333380) (lf 837769593765707830) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584194661) (lf 104464745218086) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476787339) (lf 837769597188259894) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577765) (lf 8264916051025648255006) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858267791) (lf 1008911876090331200) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056379) (lf 129757942218856) (lf 2056379) (lf 2056379))) (node (node (lf 114910844559497) (lf 10939727956) (lf 114910844559497) (lf 114910844559497)) (node (lf 1089971177395601554) (lf 774711502937882664) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2023623) (lf 134155988697171) (lf 2023623) (lf 2023623)) (node (lf 3211569) (lf 1099008062859870250) (lf 3211569) (lf 3211569))) (node (node (lf 12684845197) (lf 819734302656217104) (lf 12684845197) (lf 12684845197)) (node (lf 4094124077) (lf 7379562415175108132908) (lf 4094124077) (lf 4094124077)) (node (lf 1892515) (lf 6936741460621285212172) (lf 1892515) (lf 1892515)) (node (lf 3539297) (lf 8781713142954398154832) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11074183301) (lf 107212987596830) (lf 11074183301) (lf 11074183301)) (node (lf 6789194545579406164104) (lf 7379535382582227583000) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535120437257) (lf 100061195894838) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856700463) (lf 97868346441776) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 11611021453) (lf 900822190994817082) (lf 11611021453) (lf 11611021453)) (node (lf 61026184060943) (lf 819741999237611550) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750412305) (lf 109959216463944) (lf 53331750412305) (lf 53331750412305)) (node (lf 140754267586750) (lf 1153014974101405732) (lf 140754267586750) (lf 140754267586750))) (node (node (lf 10268876947) (lf 7600743184681767469072) (lf 10268876947) (lf 10268876947)) (node (lf 105015777091763) (lf 8264979106917989695528) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101272217) (lf 127552476479496) (lf 15101272217) (lf 15101272217)) (node (lf 3408193) (lf 1099008063262523440) (lf 3408193) (lf 3408193))) (node (node (lf 10551960982613777367054) (lf 864770301345923088) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356211759) (lf 94566053675052) (lf 35738356211759) (lf 35738356211759)) (node (lf 15638241445) (lf 97866064740366) (lf 15638241445) (lf 15638241445)) (lf 3457393))) (node (node (node (lf 1122313) (lf 1008913530189774888) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 900803493995544600) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 7600923351756606799930) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13577312605488510992464) (lf 17181327410) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 113810124955787) (lf 107215269298240) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737416622121) (lf 864777997390446622) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085524113) (lf 8053751884) (lf 123709085524113) (lf 123709085524113)) (node (lf 3244301) (lf 8707800041680603316260) (lf 3244301) (lf 3244301))) (node (node (lf 12282159239) (lf 6346436645261274316816) (lf 12282159239) (lf 12282159239)) (node (lf 106115288604825) (lf 927833887852838952) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056347) (lf 8560081958509419560968) (lf 2056347) (lf 2056347)) (node (lf 3375437) (lf 134153573433412) (lf 3375437) (lf 3375437))) (node (node (lf 1351717) (lf 79172891181072) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 864793387331960878) (lf 12819292319) (lf 12819292319)) (node (lf 16577781927) (lf 1099008060980822030) (lf 16577781927) (lf 16577781927)) (lf 3441021)))) (node (node (node (node (lf 1138821) (lf 878294296514854936) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 756688308335345688) (lf 1384489) (lf 1384489)) (node (lf 869299194305118384) (lf 113257751363630) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449960491) (lf 103365099356196) (lf 7449960491) (lf 7449960491))) (node (node (lf 7379382255801213173892) (lf 107214597963822) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477723149) (lf 6862945487022662680606) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344827939109294114947084) (lf 102262635135034) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2023655) (lf 129755123646526) (lf 2023655) (lf 2023655))) (node (node (lf 10035389090457605750796) (lf 123158389325900) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105564995944616) (lf 1008893186003435550) (lf 105564995944616) (lf 105564995944616)) (node (lf 974931) (lf 14161510460) (lf 974931) (lf 974931)) (node (lf 3178789) (lf 846777896424407082) (lf 3178789) (lf 3178789))) (node (node (lf 2080595987) (lf 819734300642885648) (lf 2080595987) (lf 2080595987)) (node (lf 105015911211163) (lf 819749695282135084) (lf 105015911211163) (lf 105015911211163)) (node (lf 140752589652184) (lf 114358605185036) (lf 140752589652184) (lf 140752589652184)) (node (lf 3473751) (lf 1099005865044541500) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4630585349) (lf 83570937323544) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335497) (lf 83568521232408) (lf 101716168335497) (lf 101716168335497)) (node (lf 1026930679425286276) (lf 7600923349557583544374) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315497005) (lf 130853024677926) (lf 7315497005) (lf 7315497005))) (node (node (lf 7453250302387237781643) (lf 900827140072210486) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 837756396002197534) (lf 103915460010125) (lf 103915460010125)) (node (lf 936862535504150670) (lf 8265069192104676802624) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 208915397443644) (lf 130857722298476) (lf 208915397443644) (lf 208915397443644))) (node (node (lf 936845489248256136) (lf 123158389522528) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 4094058517) (lf 1008898681950552104) (lf 4094058517) (lf 4094058517)) (node (lf 1777753) (lf 17181868243) (lf 1777753) (lf 1777753)) (node (lf 3522869) (lf 7674692308155511570480) (lf 3522869) (lf 3522869))) (node (node (lf 14832607373) (lf 7084387473004291375120) (lf 14832607373) (lf 14832607373)) (node (lf 532541) (lf 8265006130714777223212) (lf 532541) (lf 532541)) (node (lf 1990851) (lf 1098976175008923660) (lf 1990851) (lf 1990851)) (node (lf 3342691) (lf 8781713156148537688168) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1006706695) (lf 107212987826206) (lf 1006706695) (lf 1006706695)) (node (lf 32438747504683) (lf 8264979098121896673304) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135164195684672269221896) (lf 927841584434233398) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911055) (lf 107763951239216) (lf 16040911055) (lf 16040911055))) (node (node (lf 17043571204103) (lf 102265520816186) (lf 17043571204103) (lf 17043571204103)) (node (lf 34637770743823) (lf 7084387480700872769566) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535388905489) (lf 927851482454802504) (lf 44535388905489) (lf 44535388905489)) (node (lf 17248821441) (lf 8707655926492527198244) (lf 17248821441) (lf 17248821441))) (node (node (lf 2080579607) (lf 684626316250775568) (lf 2080579607) (lf 2080579607)) (node (lf 135802505339063) (lf 864783492532666408) (lf 135802505339063) (lf 135802505339063)) (node (lf 761883) (lf 17180983304) (lf 761883) (lf 761883)) (node (lf 3522881) (lf 8707709977384637136946) (lf 3522881) (lf 3522881))) (node (node (lf 104464276209814) (lf 8265042144118633463824) (lf 104464276209814) (lf 104464276209814)) (node (lf 34638576148511) (lf 94566053740588) (lf 34638576148511) (lf 34638576148511)) (node (lf 16443547845) (lf 130851414065166) (lf 16443547845) (lf 16443547845)) (lf 3375481))) (node (node (node (lf 40134926016521) (lf 107213926809644) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926672416811) (lf 927825091357147160) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769480) (lf 864793391090106426) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443662515) (lf 13960151120) (lf 16443662515) (lf 16443662515))) (node (node (lf 927820697673220230) (lf 107215269527616) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 62126769446959) (lf 900806792530427934) (lf 62126769446959) (lf 62126769446959)) (node (lf 1008921229322158224) (lf 1008919572671791182) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3440913) (lf 7010555472807673069606) (lf 3440913) (lf 3440913))) (node (node (lf 1261056275853262868) (lf 7379454313390888255504) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 101717040758936) (lf 92367030485032) (lf 101717040758936) (lf 101717040758936)) (node (lf 6510321741) (lf 7674692286165279014920) (lf 6510321741) (lf 6510321741)) (node (lf 3490125) (lf 134155989352552) (lf 3490125) (lf 3490125))) (node (node (lf 125905692598437) (lf 6862900447727854010392) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047702576) (lf 1008908577555300398) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 66528037642341) (lf 97866467393556) (lf 66528037642341) (lf 66528037642341)) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 878304192119652376) (lf 1138823) (lf 1138823)) (node (lf 26940786663433) (lf 7084324427007554584600) (lf 26940786663433) (lf 26940786663433)) (node (lf 565315) (lf 123152819290158) (lf 565315) (lf 565315)) (node (lf 15906726059) (lf 127554355527716) (lf 15906726059) (lf 15906726059))) (node (node (lf 7379454317793767399556) (lf 109964249595950) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318390292621) (lf 8264898036627138740254) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929465414) (lf 900825483691229248) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 206716307161192) (lf 114362363281476) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 97316511015053) (lf 113262784577614) (lf 97316511015053) (lf 97316511015053)) (node (lf 864788446778294416) (lf 6862963506918730334248) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 974871) (lf 134154580017202) (lf 974871) (lf 974871)) (node (lf 3162407) (lf 8707709972986590625834) (lf 3162407) (lf 3162407))) (node (node (lf 1269907) (lf 79170474721296) (lf 1269907) (lf 1269907)) (node (lf 9224227824150620029082) (lf 819749698234925100) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892581) (lf 16375709708) (lf 1892581) (lf 1892581)) (node (lf 3490139) (lf 8560226103384309628990) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630814725) (lf 819744752982736926) (lf 4630814725) (lf 4630814725)) (node (lf 128104984289445) (lf 6863008534118911098904) (lf 128104984289445) (lf 128104984289445)) (node (lf 5302198343) (lf 864791192066850870) (lf 5302198343) (lf 5302198343)) (node (lf 130307833233580) (lf 12349423658) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9887797121270329483274) (lf 107214598209590) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8707709976289488486564) (lf 86867056115742) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523156041) (lf 105560633147456) (lf 44535523156041) (lf 44535523156041)) (node (lf 208914457788476) (lf 2097396) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 12013707411) (lf 6198790635077291409424) (lf 12013707411) (lf 12013707411)) (node (lf 169328817618964) (lf 819747496795750440) (lf 169328817618964) (lf 169328817618964)) (node (lf 5973385241) (lf 90169080578056) (lf 5973385241) (lf 5973385241)) (node (lf 3506487) (lf 1153024870511509552) (lf 3506487) (lf 3506487))) (node (node (lf 120958896783500) (lf 837748703044780048) (lf 120958896783500) (lf 120958896783500)) (node (lf 12953559227) (lf 7600959372857044434988) (lf 12953559227) (lf 12953559227)) (node (lf 7315726437) (lf 8707709956493916209164) (lf 7315726437) (lf 7315726437)) (node (lf 3342697) (lf 140753864867950) (lf 3342697) (lf 3342697)))) (node (node (node (lf 10134560903) (lf 878296496611885096) (lf 10134560903) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 864774696439644184) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912455614601) (lf 1008906378532257846) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856946225) (lf 130853695766576) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 43432789794827) (lf 107214866874426) (lf 43432789794827) (lf 43432789794827)) (node (lf 61026049777679) (lf 837756397747126302) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192777) (lf 1008916275210747976) (lf 62128917192777) (lf 62128917192777)) (node (lf 3326211) (lf 1098976176619536420) (lf 3326211) (lf 3326211))) (node (node (lf 10268893331) (lf 6862900443329807499280) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651925158) (lf 864783494948585512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007643) (lf 6936714436824497684488) (lf 1007643) (lf 1007643)) (node (lf 3227973) (lf 1098982774628925490) (lf 3227973) (lf 3227973))) (node (node (lf 303139) (lf 1008885487811264528) (lf 303139) (lf 303139)) (node (lf 106115691405471) (lf 837769590141796398) (lf 106115691405471) (lf 106115691405471)) (node (lf 7047274535) (lf 6936768483318561112078) (lf 7047274535) (lf 7047274535)) (lf 3473785))) (node (node (node (lf 84122371432583) (lf 900814494413422636) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538124898317) (lf 83570937397272) (lf 33538124898317) (lf 33538124898317)) (node (lf 7181279307) (lf 8265042167208377647162) (lf 7181279307) (lf 7181279307)) (node (lf 16443654372) (lf 1999032) (lf 16443654372) (lf 16443654372))) (node (node (lf 1187857) (lf 927851485340483656) (lf 1187857) (lf 1187857)) (node (lf 62126769446957) (lf 927828389892030494) (lf 62126769446957) (lf 62126769446957)) (node (lf 679955) (lf 113257751642190) (lf 679955) (lf 679955)) (node (lf 3375385) (lf 7231970444888118886438) (lf 3375385) (lf 3375385))) (node (node (lf 101715094462613) (lf 8264898028930557345808) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638710399027) (lf 819749693805674540) (lf 34638710399027) (lf 34638710399027)) (node (lf 761933) (lf 1099005861554880520) (lf 761933) (lf 761933)) (node (lf 3457359) (lf 17181868216) (lf 3457359) (lf 3457359))) (node (node (lf 1026913085091496068) (lf 711652309645639704) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 175926223028272) (lf 105558217064494) (lf 175926223028272) (lf 175926223028272)) (node (lf 66527500509225) (lf 114359142055956) (lf 66527500509225) (lf 66527500509225)) (lf 756683906732064784)))) (node (node (node (node (lf 1204363) (lf 927848735823216664) (lf 1204363) (lf 1204363)) (node (lf 57727649128485) (lf 774702704428941336) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630403) (lf 7379535399074901999670) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 17181212708) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 123158389325870) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059277) (lf 6862963501421172195358) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300615) (lf 900825486107148352) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056315) (lf 129756331606096) (lf 2056315) (lf 2056315))) (node (node (lf 114910844559503) (lf 123156241842260) (lf 114910844559503) (lf 114910844559503)) (node (lf 102816619585683) (lf 7600833269868454576168) (lf 102816619585683) (lf 102816619585683)) (node (lf 2023641) (lf 134154580099132) (lf 2023641) (lf 2023641)) (node (lf 3326251) (lf 8707718980185845383210) (lf 3326251) (lf 3326251))) (node (node (lf 10671579275) (lf 6863008529720864587792) (lf 10671579275) (lf 10671579275)) (node (lf 1548349) (lf 837764094328520748) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 6936714439023520940044) (lf 1876131) (lf 1876131)) (node (lf 3440993) (lf 1153051260133146692) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221568645) (lf 878307491057238046) (lf 13221568645) (lf 13221568645)) (node (lf 101716705222793) (lf 8264961083723387158552) (lf 101716705222793) (lf 101716705222793)) (node (lf 1646665) (lf 8265042165009354391606) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 127554758180906) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743115) (lf 107214598438966) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488437388) (lf 6863008537417445982238) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750412361) (lf 927851479636213832) (lf 53331750412361) (lf 53331750412361)) (node (lf 17249001711) (lf 828755800930730020) (lf 17249001711) (lf 17249001711))) (node (node (lf 46730922074131) (lf 6862873421732043227152) (lf 46730922074131) (lf 46730922074131)) (node (lf 11437260579116744491030) (lf 7084387486198430908456) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120901705) (lf 12349145096) (lf 8120901705) (lf 8120901705)) (node (lf 3506491) (lf 8707908134668730171440) (lf 3506491) (lf 3506491))) (node (node (lf 34636696838159) (lf 7600923328666862616592) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564735) (lf 900814491527741484) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 90169483231246) (lf 6778560549) (lf 6778560549)) (lf 3342703))) (node (node (node (lf 11208351879) (lf 900812289282998307) (lf 11208351879) (lf 11208351879)) (node (lf 1053944578930204834) (lf 864774698855563288) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128107668971721) (lf 1008906380142968886) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129722695761) (lf 103366038880306) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 113809185431691) (lf 105564055633984) (lf 113809185431691) (lf 113809185431691)) (node (lf 1450033) (lf 7379562407478526738462) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 113257214492748) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3547567) (lf 8781496945983028166692) (lf 3547567) (lf 3547567))) (node (node (lf 10671546515) (lf 711647911599128592) (lf 10671546515) (lf 10671546515)) (node (lf 9076653868811560468630) (lf 8265042157312772997160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 6936723444023752441864) (lf 2056413) (lf 2056413)) (node (lf 3408201) (lf 855787295641944124) (lf 3408201) (lf 3408201))) (node (node (lf 1351843) (lf 1008885487811330064) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 100061195714606) (lf 12953575583) (lf 12953575583)) (node (lf 15638257863) (lf 8560136005003482988558) (lf 15638257863) (lf 15638257863)) (lf 3219847))) (node (node (node (lf 110511187370119) (lf 107213927120940) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941055082509) (lf 1008889885857841176) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 1008908577555447866) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007268) (lf 114361826410556) (lf 2007268) (lf 2007268))) (node (node (lf 26939175854089) (lf 1008916280780783688) (lf 26939175854089) (lf 26939175854089)) (node (lf 62125695639569) (lf 86869472280606) (lf 62125695639569) (lf 62125695639569)) (node (lf 12544200349672429731908) (lf 123153356292192) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3490073) (lf 1099008062591434790) (lf 3490073) (lf 3490073))) (node (node (lf 119309428007049) (lf 6715389541134645952528) (lf 119309428007049) (lf 119309428007049)) (node (lf 33539064487963) (lf 94563100639276) (lf 33539064487963) (lf 33539064487963)) (node (lf 778271) (lf 90169349013516) (lf 778271) (lf 778271)) (node (lf 3375445) (lf 1153025970828460092) (lf 3375445) (lf 3375445))) (node (node (lf 88859811084653856798556166) (lf 6346436649659320827928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 141300197744829) (lf 105561169854510) (lf 141300197744829) (lf 141300197744829)) (node (lf 128108541542568) (lf 1098981673104015380) (lf 128108541542568) (lf 128108541542568)) (lf 864780748316999696))))) (node (node (node (node (node (lf 90119) (lf 89619862323216) (lf 90119) (lf 90119)) (node (lf 1035920284480454790) (lf 756688305919426584) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 141300197728441) (lf 5637767214) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449976939) (lf 96768029491236) (lf 7449976939) (lf 7449976939))) (node (node (lf 110512261177481) (lf 94568939716652) (lf 110512261177481) (lf 110512261177481)) (node (lf 33538124849165) (lf 83570937692184) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947140) (lf 927843785873408058) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986896951) (lf 17181409340) (lf 7986896951) (lf 7986896951))) (node (node (lf 44533509398537) (lf 10939433036) (lf 44533509398537) (lf 44533509398537)) (node (lf 106114751766673) (lf 86868935475230) (lf 106114751766673) (lf 106114751766673)) (node (lf 974937) (lf 14161412144) (lf 974937) (lf 974937)) (node (lf 3473695) (lf 1153018273038991402) (lf 3473695) (lf 3473695))) (node (node (lf 972878684850667656) (lf 8264916043329066860560) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 94905178115550791936065562) (lf 6863008545114027376684) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1585320401457348688) (lf 103363488743436) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3539285) (lf 1098986073834946620) (lf 3539285) (lf 3539285)))) (node (node (node (lf 7158066364012550996100) (lf 83570400452632) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716705222823) (lf 864774695634190360) (lf 101716705222823) (lf 101716705222823)) (node (lf 97926681115941660810297348) (lf 837769594302578742) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584194637) (lf 114360350015526) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624270987) (lf 878304194132918326) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511117) (lf 774706004842872862) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405666967695) (lf 105560633081920) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846315707) (lf 130857453863016) (lf 16846315707) (lf 16846315707))) (node (node (lf 792713258540826760) (lf 13087211604) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1089973376418857106) (lf 819747494782418984) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1630359) (lf 134155989573736) (lf 1630359) (lf 1630359)) (node (lf 3391797) (lf 140753864310826) (lf 3391797) (lf 3391797))) (node (node (lf 12684796045) (lf 8264961079325340647440) (lf 12684796045) (lf 12684796045)) (node (lf 499771) (lf 864785691555921964) (lf 499771) (lf 499771)) (node (lf 1990891) (lf 8707628891700623392780) (lf 1990891) (lf 1990891)) (node (lf 3162467) (lf 1099008065410007120) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13221666949) (lf 1008895937332641822) (lf 13221666949) (lf 13221666949)) (node (lf 8560081976655523119240) (lf 837753098675372056) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729259970569) (lf 1008906378532192310) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503521126143666995246) (lf 12349472816) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11610988677) (lf 900827140340645946) (lf 11610988677) (lf 11610988677)) (node (lf 34637770743847) (lf 8264961087021922041886) (lf 34637770743847) (lf 34637770743847)) (node (lf 62127843434513) (lf 927851480038883400) (lf 62127843434513) (lf 62127843434513)) (node (lf 140754267521214) (lf 828759099465662500) (lf 140754267521214) (lf 140754267521214))) (node (node (lf 10268876933) (lf 684626313834856464) (lf 10268876933) (lf 10268876933)) (node (lf 101717107957927) (lf 837761897184313384) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564270233) (lf 129751499767816) (lf 14564270233) (lf 14564270233)) (node (lf 3440961) (lf 140753864359984) (lf 3440961) (lf 3440961))) (node (node (lf 86441664369572064459407374) (lf 900799095412162576) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356211743) (lf 8265069181109560524844) (lf 35738356211743) (lf 35738356211743)) (node (lf 16443613413) (lf 12349194254) (lf 16443613413) (lf 16443613413)) (lf 3482023))) (node (node (node (lf 13745036271621) (lf 107213658914856) (lf 13745036271621) (lf 13745036271621)) (node (lf 26941055131685) (lf 8265042148516679974936) (lf 26941055131685) (lf 26941055131685)) (node (lf 7969930299079227113608) (lf 864793388674187322) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13577312605488510795824) (lf 12617973820) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 113810124955783) (lf 1008911880586788928) (lf 113810124955783) (lf 113810124955783)) (node (lf 26941189333009) (lf 864777997927317534) (lf 26941189333009) (lf 26941189333009)) (node (lf 123159329751240) (lf 123152819290188) (lf 123159329751240) (lf 123159329751240)) (node (lf 3293453) (lf 8781713118765142343716) (lf 3293453) (lf 3293453))) (node (node (lf 1253401) (lf 6715371526736136437776) (lf 1253401) (lf 1253401)) (node (lf 864792845495894168) (lf 927833889731887144) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1126020867216195738) (lf 1044936277747367944) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 3391821) (lf 140750643200068) (lf 3391821) (lf 3391821))) (node (node (lf 3020234789) (lf 6198817661073102192664) (lf 3020234789) (lf 3020234789)) (node (lf 864796144299327646) (lf 900822184887795758) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15503777959) (lf 90169885884436) (lf 15503777959) (lf 15503777959)) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 774708756306296856) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 774702701878804504) (lf 26940786663461) (lf 26940786663461)) (node (lf 1153027620231151800) (lf 123151745450030) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040960235) (lf 104464611000356) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379454313395251101828) (lf 102265520603182) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 90673421238059478307602444) (lf 7379454321087469649950) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114897932) (lf 1008908578629353530) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023607) (lf 130854635290686) (lf 2023607) (lf 2023607))) (node (node (lf 10035389090457605750792) (lf 13087146060) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 97318323159184) (lf 86869472575518) (lf 97318323159184) (lf 97318323159184)) (node (lf 679959) (lf 1999059) (lf 679959) (lf 679959)) (node (lf 3195173) (lf 1062950678538584106) (lf 3195173) (lf 3195173))) (node (node (lf 2080595979) (lf 837748699420803088) (lf 2080595979) (lf 2080595979)) (node (lf 138001528610987) (lf 819749695819005996) (lf 138001528610987) (lf 138001528610987)) (node (lf 140752589652176) (lf 127552744914956) (lf 140752589652176) (lf 140752589652176)) (node (lf 3490135) (lf 8781713131959281877052) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483134469) (lf 107212585238552) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160359) (lf 1008889885857529880) (lf 128105521160359) (lf 128105521160359)) (node (lf 1026930679425286276) (lf 864791189650931766) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 110016382146554406048989228) (lf 16375922726) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1155085) (lf 100066497495094) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 864777994169073694) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071971074416623758) (lf 927847083871420480) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 208915397312572) (lf 16376496236) (lf 208915397312572) (lf 208915397312572))) (node (node (lf 936845489248239752) (lf 10939727984) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3422855189) (lf 92367030173736) (lf 3422855189) (lf 3422855189)) (node (lf 6510288981) (lf 76974940848136) (lf 6510288981) (lf 6510288981)) (node (lf 3359031) (lf 8560136023695180660784) (lf 3359031) (lf 3359031))) (node (node (lf 103364428988556) (lf 7379535378184181071888) (lf 103364428988556) (lf 103364428988556)) (node (lf 4362575917) (lf 864785693971841068) (lf 4362575917) (lf 4362575917)) (node (lf 1990819) (lf 7010609501709550452748) (lf 1990819) (lf 1990819)) (node (lf 3178857) (lf 1099008067020619880) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2617319431) (lf 89620801847326) (lf 2617319431) (lf 2617319431)) (node (lf 25841543503883) (lf 837753101091291160) (lf 25841543503883) (lf 25841543503883)) (node (lf 99135754527527676485877768) (lf 8265069186607118663734) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 131407344877774) (lf 114361021104176) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 25840603766799) (lf 107214866645050) (lf 25840603766799) (lf 25840603766799)) (node (lf 61027123585067) (lf 7379535385880762466334) (lf 61027123585067) (lf 61027123585067)) (node (lf 62128917192781) (lf 1008916274136907848) (lf 62128917192781) (lf 62128917192781)) (node (lf 17248813248) (lf 1098975077107892260) (lf 17248813248) (lf 17248813248))) (node (node (lf 3691192343) (lf 6198817656675055681552) (lf 3691192343) (lf 3691192343)) (node (lf 101717107859607) (lf 7600923341861002149928) (lf 101717107859607) (lf 101717107859607)) (node (lf 778267) (lf 6125057697579801018376) (lf 778267) (lf 778267)) (node (lf 3547567) (lf 1098981675117281330) (lf 3547567) (lf 3547567))) (node (node (lf 104464276209806) (lf 900799097828081680) (lf 104464276209806) (lf 104464276209806)) (node (lf 34638576082975) (lf 1008900882047959084) (lf 34638576082975) (lf 34638576082975)) (node (lf 16443547813) (lf 16375726094) (lf 16443547813) (lf 16443547813)) (lf 3408249))) (node (node (node (lf 40134926082057) (lf 878304193461829676) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538124898341) (lf 83568521478168) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443753096) (lf 900822185156345914) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577880243) (lf 15570763880) (lf 16577880243) (lf 16577880243))) (node (node (lf 927828394321764490) (lf 105564055994432) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 62125695688721) (lf 8265042151815214858270) (lf 62125695688721) (lf 62125695688721)) (node (lf 123159329702032) (lf 113257214541902) (lf 123159329702032) (lf 123159329702032)) (node (lf 3457297) (lf 8560081975002093977638) (lf 3457297) (lf 3457297))) (node (node (lf 10330573011789929414664) (lf 756683907336044560) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 864792845495894168) (lf 1008898683024703528) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 794717) (lf 8560136001704948105224) (lf 794717) (lf 794717)) (node (lf 3359055) (lf 140753059119208) (lf 3359055) (lf 3359055))) (node (node (lf 774711505958748292) (lf 7084261376612771282968) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1441187619047702576) (lf 102262098051118) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 66528037642313) (lf 12349243412) (lf 66528037642313) (lf 66528037642313)) (lf 878285499884830736)))) (node (node (node (node (lf 1204359) (lf 878307490654584856) (lf 1204359) (lf 1204359)) (node (lf 57727649128487) (lf 7379472332187444281368) (lf 57727649128487) (lf 57727649128487)) (node (lf 581699) (lf 123153356161070) (lf 581699) (lf 581699)) (node (lf 16846282987) (lf 129753378816036) (lf 16846282987) (lf 16846282987))) (node (node (lf 2885787659) (lf 13086851118) (lf 2885787659) (lf 2885787659)) (node (lf 130304007577771) (lf 756691606333358110) (lf 130304007577771) (lf 130304007577771)) (node (lf 100948774286038799349235726) (lf 7600959383852160712768) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 206716307161176) (lf 129755526299716) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 114908697059469) (lf 1008919579315667022) (lf 114908697059469) (lf 114908697059469)) (node (lf 1466419) (lf 7084324435803647606824) (lf 1466419) (lf 1466419)) (node (lf 103367511432038938879508502) (lf 116012436881488) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3211559) (lf 8781496949281563050026) (lf 3211559) (lf 3211559))) (node (node (lf 1269899) (lf 1008885487811018768) (lf 1269899) (lf 1269899)) (node (lf 9224227824150619963546) (lf 7084387488397454164012) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925349) (lf 17181016076) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 1099008064202047550) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 878301993499017246) (lf 9463472261) (lf 9463472261)) (node (lf 101716168319113) (lf 7379517368183718068248) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217785703672605851654) (lf 900819986133090358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906717868) (lf 103365502009386) (lf 15906717868) (lf 15906717868))) (node (node (lf 9887797121270128132100) (lf 1008906383028650038) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8707655931444491223180) (lf 1008893184392413214) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750412365) (lf 105561170018368) (lf 53331750412365) (lf 53331750412365)) (node (lf 17249034487) (lf 6494001601647080685604) (lf 17249034487) (lf 17249034487))) (node (node (lf 12013723795) (lf 6346364587667236257808) (lf 12013723795) (lf 12013723795)) (node (lf 169328817504276) (lf 8264961092519480180776) (lf 169328817504276) (lf 169328817504276)) (node (lf 6510288969) (lf 91268592222216) (lf 6510288969) (lf 6510288969)) (node (lf 3359035) (lf 8560226095687728234544) (lf 3359035) (lf 3359035))) (node (node (lf 990895282450497676) (lf 837748703581650960) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12685107373) (lf 900814489111822380) (lf 12685107373) (lf 12685107373)) (node (lf 7047258181) (lf 8781496932788888633356) (lf 7047258181) (lf 7047258181)) (lf 3195245))) (node (node (node (lf 11208302727) (lf 107213658374184) (lf 11208302727) (lf 11208302727)) (node (lf 102815948431499) (lf 7600923333064909127704) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107132035269) (lf 100063075008566) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129856913489) (lf 16376004656) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 43432789794823) (lf 107214866939962) (lf 43432789794823) (lf 43432789794823)) (node (lf 91276186993368266130636814) (lf 8264979101420431556638) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53331750363153) (lf 1008916275747618888) (lf 53331750363153) (lf 53331750363153)) (node (lf 3350935) (lf 1062950678135930916) (lf 3350935) (lf 3350935))) (node (node (lf 10671562903) (lf 7084261372214724771856) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361651925142) (lf 900812289551695912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608356753915930) (lf 8560027915313891016712) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3293509) (lf 8560226096787239862322) (lf 3293509) (lf 3293509))) (node (node (lf 319523) (lf 79172354015248) (lf 319523) (lf 319523)) (node (lf 12953575611) (lf 864791188308672558) (lf 12953575611) (lf 12953575611)) (node (lf 7449927719) (lf 1098976175143141390) (lf 7449927719) (lf 7449927719)) (lf 3506553))) (node (node (node (lf 92918464454791) (lf 94568939356204) (lf 92918464454791) (lf 92918464454791)) (node (lf 59927477723179) (lf 927825091759816728) (lf 59927477723179) (lf 59927477723179)) (node (lf 5167996939) (lf 900822187572265018) (lf 5167996939) (lf 5167996939)) (node (lf 2007282) (lf 2097336) (lf 2007282) (lf 2007282))) (node (node (lf 9346855575561) (lf 927851487487967304) (lf 9346855575561) (lf 9346855575561)) (node (lf 62125695672337) (lf 86867056361502) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728707) (lf 123152819290196) (lf 1728707) (lf 1728707)) (node (lf 3408153) (lf 1153024869840420902) (lf 3408153) (lf 3408153))) (node (node (lf 101715094462601) (lf 756683909751963664) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638710399019) (lf 837764092583591980) (lf 34638710399019) (lf 34638710399019)) (node (lf 1843421) (lf 1099008060578168840) (lf 1843421) (lf 1843421)) (node (lf 3490127) (lf 7231979464182001549372) (lf 3490127) (lf 3490127))) (node (node (lf 1026915284114751620) (lf 8264852997332330070040) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 175926223011888) (lf 105558753935406) (lf 175926223011888) (lf 175926223011888)) (node (lf 108807456308923179341512744) (lf 16375775252) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 89619861717008)))) (node (node (node (node (lf 1335435) (lf 1008895936929988632) (lf 1335435) (lf 1335435)) (node (lf 57727112224777) (lf 8264916047727113371672) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663171) (lf 837769591349788726) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 96768163708966) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 10939662382) (lf 10403029131) (lf 10403029131)) (node (lf 130303739125901) (lf 7084324430306089467934) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405666967755) (lf 900825486644019264) (lf 131405666967755) (lf 131405666967755)) (node (lf 1007675) (lf 130855843250256) (lf 1007675) (lf 1007675))) (node (node (lf 97316510998665) (lf 123158389325908) (lf 97316510998665) (lf 97316510998665)) (node (lf 133603213631667) (lf 774711500521963560) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777815) (lf 134154580164676) (lf 1777815) (lf 1777815)) (node (lf 3391789) (lf 8707800044979138199594) (lf 3391789) (lf 3391789))) (node (node (lf 12550660251) (lf 7084369458605781860368) (lf 12550660251) (lf 12550660251)) (node (lf 4362575931) (lf 8264979109117012951084) (lf 4362575931) (lf 4362575931)) (node (lf 1925351) (lf 8707601870102859120652) (lf 1925351) (lf 1925351)) (node (lf 3473761) (lf 140753864523844) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10000375941) (lf 900827138461597726) (lf 10000375941) (lf 10000375941)) (node (lf 128105521225897) (lf 819738702581776408) (lf 128105521225897) (lf 128105521225897)) (node (lf 44535120453701) (lf 900819988549009462) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856929871) (lf 129753781469226) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11610988683) (lf 107214598504502) (lf 11610988683) (lf 11610988683)) (node (lf 26941189349415) (lf 7084369466302363254814) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843434569) (lf 109956800544840) (lf 62127843434569) (lf 62127843434569)) (node (lf 17249001663) (lf 6936741473815424745508) (lf 17249001663) (lf 17249001663))) (node (node (lf 5704425491) (lf 7084234350616960499728) (lf 5704425491) (lf 5704425491)) (node (lf 11437512784544503578662) (lf 7379535391378320605224) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973286937) (lf 103363220307976) (lf 5973286937) (lf 5973286937)) (node (lf 3522875) (lf 8781695110963702595632) (lf 3522875) (lf 3522875))) (node (node (lf 10551960965571011592206) (lf 864770298930003984) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356244535) (lf 94563637755948) (lf 35738356244535) (lf 35738356244535)) (node (lf 15906709733) (lf 91268994875406) (lf 15906709733) (lf 15906709733)) (lf 3375473))) (node (node (node (lf 13355835527) (lf 900812289283219496) (lf 13355835527) (lf 13355835527)) (node (lf 1053936882281627786) (lf 864774699392434200) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119311039013001) (lf 100063612108854) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129722695729) (lf 104465550524466) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 87420906365063) (lf 107215269232704) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416622125) (lf 864777994974527518) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085573321) (lf 113257751363660) (lf 123709085573321) (lf 123709085573321)) (node (lf 3178761) (lf 1098981674177757220) (lf 3178761) (lf 3178761))) (node (node (lf 12282159251) (lf 8264852992934283558928) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719529) (lf 92364614500392) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810587) (lf 8560036922513145774088) (lf 1810587) (lf 1810587)) (node (lf 3424585) (lf 134153036562492) (lf 3424585) (lf 3424585))) (node (node (lf 1368227) (lf 79172354080784) (lf 1368227) (lf 1368227)) (node (lf 105015911309471) (lf 1008906378532012078) (lf 105015911309471) (lf 105015911309471)) (node (lf 15638257831) (lf 8781496933888400261134) (lf 15638257831) (lf 15638257831)) (lf 3375485))) (node (node (node (lf 110512261111943) (lf 1008900885470511148) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926672416805) (lf 83570400591896) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388921869) (lf 102262098198586) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 127555966140476) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898505) (lf 109962102440008) (lf 44531361898505) (lf 44531361898505)) (node (lf 62126769446929) (lf 927828390294700062) (lf 62126769446929) (lf 62126769446929)) (node (lf 102762089264516544363790356) (lf 950349690455752712) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3522841) (lf 828759099868315690) (lf 3522841) (lf 3522841))) (node (node (lf 828746454143238280) (lf 6862963493724590800912) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638576115755) (lf 94563637510188) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843297) (lf 91268860657676) (lf 1843297) (lf 1843297)) (node (lf 3391829) (lf 7674728343549600366652) (lf 3391829) (lf 3391829))) (node (node (lf 88859811120682653817520134) (lf 756688303369289752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691389105) (lf 109956263641134) (lf 106115691389105) (lf 106115691389105)) (node (lf 1049465172316979368) (lf 1099008061383475220) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 878307490117713936))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107212048367632) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 8264898033328603856920) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 141300197728433) (lf 123151745384494) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315742795) (lf 97867541135396) (lf 7315742795) (lf 7315742795))) (node (node (lf 110512261243017) (lf 107213927415852) (lf 110512261243017) (lf 110512261243017)) (node (lf 59927477723173) (lf 6346436652957855711262) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344237589254090412032012) (lf 1008908577555513402) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986798647) (lf 114361960628286) (lf 7986798647) (lf 7986798647))) (node (node (lf 10035389073414974177288) (lf 13086916684) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 106114751733905) (lf 86869472346142) (lf 106114751733905) (lf 106114751733905)) (node (lf 729111) (lf 1728696) (lf 729111) (lf 729111)) (node (lf 3490079) (lf 7010564482205951082538) (lf 3490079) (lf 3490079))) (node (node (lf 972878684850651272) (lf 774698308261478416) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105016045559987) (lf 7084369473998944649260) (lf 105016045559987) (lf 105016045559987)) (node (lf 1585320401457315920) (lf 104463000387596) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359063) (lf 8560226102284798001212) (lf 3359063) (lf 3359063)))) (node (node (node (lf 872488965) (lf 107212585173016) (lf 872488965) (lf 872488965)) (node (lf 97318121824393) (lf 900803493190025240) (lf 97318121824393) (lf 97318121824393)) (node (lf 125357748953282) (lf 7379562420672666271798) (lf 125357748953282) (lf 125357748953282)) (node (lf 7584194605) (lf 127554489745446) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476885643) (lf 878307492667850806) (lf 11476885643) (lf 11476885643)) (node (lf 130304812916909) (lf 774706005379743774) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405532717199) (lf 105561169952832) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250171) (lf 16376463464) (lf 16846250171) (lf 16846250171))) (node (node (lf 936828446616682632) (lf 123158389456992) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8929061901273685835922) (lf 92364077383720) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023575) (lf 134156258009196) (lf 2023575) (lf 2023575)) (node (lf 3424565) (lf 1062950678941237296) (lf 3424565) (lf 3424565))) (node (node (lf 14832279693) (lf 819734304535265296) (lf 14832279693) (lf 14832279693)) (node (lf 4094124077) (lf 7600923344060025405484) (lf 4094124077) (lf 4094124077)) (node (lf 1925315) (lf 6936768482219049484300) (lf 1925315) (lf 1925315)) (node (lf 3195235) (lf 1153051260938453072) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13221798021) (lf 1008913529518686238) (lf 13221798021) (lf 13221798021)) (node (lf 8560118009301034107016) (lf 7600896311467144855576) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729796874249) (lf 100063074943030) (lf 57729796874249) (lf 57729796874249)) (node (lf 110620845065368920025317422) (lf 103365904662576) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 774698310208405636) (lf 107214866579514) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 25841409253391) (lf 819742001116659742) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395977) (lf 8265069196502723313736) (lf 53331750395977) (lf 53331750395977)) (node (lf 140753999085758) (lf 6936768495413189017636) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 83572884127876) (lf 8264825971336519286800) (lf 83572884127876) (lf 83572884127876)) (node (lf 135802102669491) (lf 837761897721184296) (lf 135802102669491) (lf 135802102669491)) (node (lf 761931) (lf 130851011411976) (lf 761931) (lf 761931)) (node (lf 3473729) (lf 846777896961278002) (lf 3473729) (lf 3473729))) (node (node (lf 105014032031887) (lf 7600959357463881646096) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356146207) (lf 1008900880974118956) (lf 35738356146207) (lf 35738356146207)) (node (lf 15906676933) (lf 103363622961166) (lf 15906676933) (lf 15906676933)) (lf 3506545))) (node (node (node (lf 22541666230281) (lf 107213658980392) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538393350187) (lf 900803495874592792) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560226109437932765320) (lf 8265006138411358617658) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13577312605488242360368) (lf 12752191550) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 711647915559436422) (lf 1008913531800387648) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 62125695688745) (lf 900806791993557022) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912791167120) (lf 123153356161100) (lf 114912791167120) (lf 114912791167120)) (node (lf 3375377) (lf 1099008062457217060) (lf 3375377) (lf 3375377))) (node (node (lf 1261021641035644936) (lf 6862945479326081286160) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105565532897448) (lf 1008898681950863400) (lf 105565532897448) (lf 105565532897448)) (node (lf 1810525) (lf 140749837500424) (lf 1810525) (lf 1810525)) (node (lf 3440973) (lf 1062963873617641552) (lf 3440973) (lf 3440973))) (node (node (lf 88255274378863047984037892) (lf 6346391613663047041048) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 102259682132014) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 91269397528596) (lf 1908841) (lf 1908841)) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 107212584632344) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 6715389545532692463640) (lf 22542605918217) (lf 22542605918217)) (node (lf 1153027620231119024) (lf 7516880942) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16846266603) (lf 107763145932836) (lf 16846266603) (lf 16846266603))) (node (node (lf 7379454317793297612932) (lf 107214866432046) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318390292645) (lf 756691603917439006) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 1008908579166224442) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 16376119358) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035389090457605734408) (lf 10939727948) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105564995944592) (lf 774711497971826728) (lf 105564995944592) (lf 105564995944592)) (node (lf 974919) (lf 1044951123033391140) (lf 974919) (lf 974919)) (node (lf 3227941) (lf 7231970447087142141994) (lf 3227941) (lf 3227941))) (node (node (lf 3959676955) (lf 900799095143514128) (lf 3959676955) (lf 3959676955)) (node (lf 7010609527555859234970) (lf 8264961094718503436332) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 140752589619408) (lf 129751768203276) (lf 140752589619408) (lf 140752589619408)) (node (lf 3359067) (lf 1099008064067829820) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630618117) (lf 89620801241118) (lf 4630618117) (lf 4630618117)) (node (lf 101716705222821) (lf 83570400280600) (lf 101716705222821) (lf 101716705222821)) (node (lf 125357547602052) (lf 8265006136212335362102) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906717924) (lf 96768432144426) (lf 15906717924) (lf 15906717924))) (node (node (lf 42332338626565) (lf 107214598144054) (lf 42332338626565) (lf 42332338626565)) (node (lf 130304812884109) (lf 900806791724908574) (lf 130304812884109) (lf 130304812884109)) (node (lf 1071970524325265550) (lf 927847084408291392) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1711434935858593852) (lf 17181802604) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 82814444134824463330082835) (lf 13087211632) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4093943829) (lf 6863008542915004121128) (lf 4093943829) (lf 4093943829)) (node (lf 5973385289) (lf 78074452492296) (lf 5973385289) (lf 5973385289)) (node (lf 3408183) (lf 8707709976285125509168) (lf 3408183) (lf 3408183))) (node (node (lf 120956615032972) (lf 837748701165731856) (lf 120956615032972) (lf 120956615032972)) (node (lf 499757) (lf 864785694508711980) (lf 499757) (lf 499757)) (node (lf 8929278100447367282850) (lf 7231970430594467725324) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211625) (lf 140753864818792) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2617368583) (lf 107212987891742) (lf 2617368583) (lf 2617368583)) (node (lf 90068884532267570048622626) (lf 837753101628162072) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 99135754527527676485861384) (lf 927841586313281590) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129856946281) (lf 127555160834096) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 43432789811215) (lf 1008908582051905594) (lf 43432789811215) (lf 43432789811215)) (node (lf 61026049810447) (lf 837756397210255390) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750395921) (lf 109958679658568) (lf 53331750395921) (lf 53331750395921)) (node (lf 3162371) (lf 1153018272636338212) (lf 3162371) (lf 3162371))) (node (node (lf 2080563207) (lf 6346391609265000529936) (lf 2080563207) (lf 2080563207)) (node (lf 135802102669479) (lf 864783493069537320) (lf 135802102669479) (lf 135802102669479)) (node (lf 1007691) (lf 6272631650169745866760) (lf 1007691) (lf 1007691)) (node (lf 3178821) (lf 1153024870645727282) (lf 3178821) (lf 3178821))) (node (node (lf 104464276177038) (lf 927820693310636048) (lf 104464276177038) (lf 104464276177038)) (node (lf 34638307647519) (lf 1008900882584829996) (lf 34638307647519) (lf 34638307647519)) (node (lf 15369543845) (lf 6936723447322287325198) (lf 15369543845) (lf 15369543845)) (lf 3424633))) (node (node (node (lf 79791760605864921497911300) (lf 864785697394393132) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 1008889885857775640) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 7600959380553625829434) (lf 1663051) (lf 1663051)) (node (lf 16846315699) (lf 15839199340) (lf 16846315699) (lf 16846315699))) (node (node (lf 927828394321764486) (lf 107215269593152) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 62125695672361) (lf 900806794409476126) (lf 62125695672361) (lf 62125695672361)) (node (lf 696403) (lf 113257751412814) (lf 696403) (lf 696403)) (node (lf 3522833) (lf 1098976176753754150) (lf 3522833) (lf 3522833))) (node (node (lf 1261056275853262856) (lf 7600815242275805528080) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 105565532782744) (lf 1008898683561574440) (lf 105565532782744) (lf 105565532782744)) (node (lf 6241820749) (lf 8707709954294892953608) (lf 6241820749) (lf 6241820749)) (node (lf 3408207) (lf 134156257788012) (lf 3408207) (lf 3408207))) (node (node (lf 1026915284316102818) (lf 7379409281792660979736) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 175926223028284) (lf 102262634922030) (lf 175926223028284) (lf 175926223028284)) (node (lf 66528037642281) (lf 103364025614356) (lf 66528037642281) (lf 66528037642281)) (lf 878288798419763216)))) (node (node (node (node (lf 1335431) (lf 900827138058944536) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 774702703892070424) (lf 57727112241161) (lf 57727112241161)) (node (lf 614467) (lf 8053981230) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 130852890460196) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885804043) (lf 113262784528430) (lf 2885804043) (lf 2885804043)) (node (lf 95119232770189) (lf 756691606870229022) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465358) (lf 900825484228100160) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1693419988264484952) (lf 16376168516) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 97316511015049) (lf 113262784806990) (lf 97316511015049) (lf 97316511015049)) (node (lf 3959873587) (lf 7379472340983537303592) (lf 3959873587) (lf 3959873587)) (node (lf 1777875) (lf 16376070227) (lf 1777875) (lf 1777875)) (node (lf 3326247) (lf 1098981674580410410) (lf 3326247) (lf 3326247))) (node (node (lf 1532059) (lf 79172353769488) (lf 1532059) (lf 1532059)) (node (lf 9224218816401005428890) (lf 7379535393577343860780) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1990885) (lf 6272631652368769122316) (lf 1990885) (lf 1990885)) (node (lf 3375457) (lf 140753864474686) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000343173) (lf 837759151492251678) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160357) (lf 819738700165857304) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893181639) (lf 7600959378354602573878) (lf 13893181639) (lf 13893181639)) (node (lf 130307833233580) (lf 104465013653546) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9887797121270329483268) (lf 1008913531129298998) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8707709976289488486540) (lf 86868935163934) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843434573) (lf 1008911877164236864) (lf 62127843434573) (lf 62127843434573)) (node (lf 17249034479) (lf 8560036937906308562980) (lf 17249034479) (lf 17249034479))) (node (node (lf 7748434236364146507923) (lf 684626311284719632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 819747498674798632) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 96766150443016) (lf 8120967257) (lf 8120967257)) (node (lf 3391803) (lf 8707800048277673082928) (lf 3391803) (lf 3391803))) (node (node (lf 120958896734348) (lf 7379562399781945344016) (lf 120958896734348) (lf 120958896734348)) (node (lf 12953559213) (lf 8265042159511796252716) (lf 12953559213) (lf 12953559213)) (node (lf 7315693637) (lf 1099008060846604300) (lf 7315693637) (lf 7315693637)) (lf 3309933))) (node (node (node (lf 13355786375) (lf 878301994170105896) (lf 13355786375) (lf 13355786375)) (node (lf 129205167038635) (lf 864774696976515096) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455598217) (lf 100063611879478) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856913457) (lf 17181311024) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 43433863667727) (lf 900825489529700416) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957880799342247591950) (lf 837756399626174494) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62127843385361) (lf 109959216758856) (lf 62127843385361) (lf 62127843385361)) (node (lf 3482023) (lf 134152767963172) (lf 3482023) (lf 3482023))) (node (node (lf 10268893319) (lf 7379409277394614468624) (lf 10268893319) (lf 10268893319)) (node (lf 9076626847213796245654) (lf 7600959370658021179432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 8707601867903835865096) (lf 1810643) (lf 1810643)) (node (lf 3342661) (lf 1099008063396741170) (lf 3342661) (lf 3342661))) (node (node (lf 352291) (lf 79172890886160) (lf 352291) (lf 352291)) (node (lf 106115691372703) (lf 900819985864507438) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040927463) (lf 134152767782926) (lf 16040927463) (lf 16040927463)) (lf 3539321))) (node (node (node (lf 110510650499207) (lf 107213927055404) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403964941) (lf 927825093638864920) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893197963) (lf 900822188109135930) (lf 13893197963) (lf 13893197963)) (node (lf 16443654372) (lf 104466221613116) (lf 16443654372) (lf 16443654372))) (node (node (lf 26939175854093) (lf 109962102210632) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416572945) (lf 1008893184392658974) (lf 35737416572945) (lf 35737416572945)) (node (lf 1990867) (lf 123153356161108) (lf 1990867) (lf 1990867)) (node (lf 3424537) (lf 1153025969352065062) (lf 3424537) (lf 3424537))) (node (node (lf 101715094446217) (lf 756683910288834576) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638710399003) (lf 864785690750468140) (lf 34638710399003) (lf 34638710399003)) (node (lf 794719) (lf 78074720927756) (lf 794719) (lf 794719)) (node (lf 3539279) (lf 8707718990081450033212) (lf 3539279) (lf 3539279))) (node (node (lf 1368103) (lf 711652311524687896) (lf 1368103) (lf 1368103)) (node (lf 106115691421881) (lf 1008911876090232878) (lf 106115691421881) (lf 106115691421881)) (node (lf 108807751456828358694338600) (lf 1098975076034150420) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 107212047761424)))) (node (node (node (node (lf 1597579) (lf 1008913529116033048) (lf 1597579) (lf 1597579)) (node (lf 57727649128457) (lf 774702706307989528) (lf 57727649128457) (lf 57727649128457)) (node (lf 1613893) (lf 837769591886659638) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 12349390886) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 13087146030) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511141) (lf 7379472335485979164702) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858300559) (lf 927847081589702720) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056435) (lf 16376266832) (lf 2056435) (lf 2056435))) (node (node (lf 114908697043081) (lf 10939662420) (lf 114908697043081) (lf 114908697043081)) (node (lf 837769598262853778) (lf 8264916056523206393896) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 2023635) (lf 134154378010704) (lf 2023635) (lf 2023635)) (node (lf 3457325) (lf 8781695107665167712298) (lf 3457325) (lf 3457325))) (node (node (lf 12550627475) (lf 7379517363785671557136) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026797) (lf 837764096207568940) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990887) (lf 6936723446222775697420) (lf 1990887) (lf 1990887)) (node (lf 3490145) (lf 8707908152260916215888) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074117765) (lf 107212987531294) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289417) (lf 819738703118647320) (lf 128104984289417) (lf 128104984289417)) (node (lf 40136939708425) (lf 900819989085880374) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929839) (lf 16375955498) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9731940485) (lf 864793393975787578) (lf 9731940485) (lf 9731940485)) (node (lf 34637904994347) (lf 7379517371482252951582) (lf 34637904994347) (lf 34637904994347)) (node (lf 44535523123217) (lf 1008916274136842312) (lf 44535523123217) (lf 44535523123217)) (node (lf 17248936127) (lf 8707628904894762926116) (lf 17248936127) (lf 17248936127))) (node (node (lf 5704458261) (lf 7379382255796850196496) (lf 5704458261) (lf 5704458261)) (node (lf 11437512784544503578646) (lf 837761894768394280) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120901657) (lf 104462731952136) (lf 8120901657) (lf 8120901657)) (node (lf 3350935) (lf 1099005864239235120) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613777399830) (lf 8265006115321614434320) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356244527) (lf 1008900880974053420) (lf 35738356244527) (lf 35738356244527)) (node (lf 16443580645) (lf 93468018163726) (lf 16443580645) (lf 16443580645)) (lf 3408241))) (node (node (node (lf 11208417415) (lf 900827139132686376) (lf 11208417415) (lf 11208417415)) (node (lf 8633913990596238000266) (lf 900803493458673688) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035209) (lf 7379562422871689527354) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129722499121) (lf 114361155321906) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 113809185431687) (lf 927848738507571264) (lf 113809185431687) (lf 113809185431687)) (node (lf 26941189365777) (lf 7600923336363444011038) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912858284177) (lf 123151745450060) (lf 114912858284177) (lf 114912858284177)) (node (lf 3293449) (lf 1153024869706203172) (lf 3293449) (lf 3293449))) (node (node (lf 10671546503) (lf 711647913478176784) (lf 10671546503) (lf 10671546503)) (node (lf 106115288719513) (lf 1008898681950797864) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728667) (lf 6936741458422261956616) (lf 1728667) (lf 1728667)) (node (lf 3457353) (lf 140750106329148) (lf 3457353) (lf 3457353))) (node (node (lf 1400995) (lf 79172890951696) (lf 1400995) (lf 1400995)) (node (lf 12819325111) (lf 100063074762798) (lf 12819325111) (lf 12819325111)) (node (lf 16040911047) (lf 1098981672701362190) (lf 16040911047) (lf 16040911047)) (lf 3391869))) (node (node (node (lf 84122371432581) (lf 1008913530458210348) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538393350157) (lf 83570937462808) (lf 33538393350157) (lf 33538393350157)) (node (lf 59928551710789) (lf 102262635069498) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121147507) (lf 129754989428796) (lf 8121147507) (lf 8121147507))) (node (node (lf 44533509398543) (lf 109964249923656) (lf 44533509398543) (lf 44533509398543)) (node (lf 91882494649641645491191848) (lf 927828392173748254) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 12544200349672429731860) (lf 1044951121154342920) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3359007) (lf 6936768498711723900970) (lf 3359007) (lf 3359007))) (node (node (lf 972861642219094152) (lf 7084324422609508073488) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 94902964506261946789871642) (lf 1008900880973807660) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12986944728738600517712) (lf 93467883945996) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424597) (lf 8560172059089269456956) (lf 3424597) (lf 3424597))) (node (node (lf 127005875298439) (lf 6862945483724127797272) (lf 127005875298439) (lf 127005875298439)) (node (lf 141300197744825) (lf 1008916274136809518) (lf 141300197744825) (lf 141300197744825)) (node (lf 128108541313192) (lf 140753864130580) (lf 128108541313192) (lf 128108541313192)) (lf 107212048007184))))))
set_option maxRecDepth 524288 in
private def p29010 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43be17483f2a1d705547f680dd01b243aa3b9c7c50ee543b62ba8b2316221a0c7f98b170a7643b42c48b1d0a3a150c2778fed13f603840a68b1b0af210cc28a87870fd61f2c7e250ed964614ec25884e116422c6c58c85ed0af210cc23886970f961fac3b684930c862c3a875d07d06ce0602874c06902dd439e3418fc6a00f401c1ca50e59f92055486bc36d21ad3e262f686251f113f261f08fc8a1c714ec2f68696a1c302b408550df87a20ecc20543d783220f5a2bfc53509a615fa86ec50f0899436e29390d987a63f22856c7410e921fac3d086ff0f3e42b40df50d7961e2c54590830b05d63912841d08302961e8c0df87098e9a1c2286ac3dd1f911cc63e88730a1a705ac868c79b219f1f4437b50cd8c4a3ec2865c2fd1641413682681bea11b42341f750c98fc21f7c35750c3a186431e3a087490fd61e8437f879f037e152c2c150c58e820fb2861c3ab07dd42fe0a683cb217d426e2bb818f0b021e5c3f5814b079a426a860c3db1f7d427684e86fea17f14e42bb818f072206fa85ec577098e1602383c707211a0fc285dc6a307c21b2285cc0e1095542de0a89070a16b1d2482b81c0a1671e843cf50b182660c7a1c8c39102d542be0a590708127057c21c8528812302440048092a15b141c2c150ab819a2c3a854c139163a13bc29684fea14f13bc09f84fea0f741ec1f950a585d60fca851c1bf079a2c3a850c69d07421ab2833c3ab20cd427e0c2809b00a241f284ec7eb0f2d426e37f81be87af0f5c84cc1610395425e1d286ac81bb057c06e5095833603640e450618a6613bc83050939f8242461f7908f8f3e42363d08748a11713bc299814b027e05ac37986f50fd61f8437f877d037e152c27f5089827206c2843c19d1f920e4c0ad8161064542161ee81611f91420e29c8582a1031fac3a083eea0ff063c34e857b02a20c5c1e583830e6e1f8438081bea0fb05140a18024a0f70bac58750798aea162a83bc43708d541d63f087dea0e714cc2778571027e4182837c53309de15a483750718af60f040c781bea0df04fc831506d862e0cca835c7830f421f9c356444f889e41a63be875b8fc21d6a833c6ad1fba3f023bfc7d10efd4196277852d20c713fc7f08fc0a0c313fc0b5905f8efa1f8437a505d82aa060282dc6ad0b063f767ee87dea0b3154c35650578f421c1a82ac3171cb1414e031810ca0a31a54827c79f0f421f52826c3ef20971bfc3f58740a09305643468354a08f0f1c58741e78336072a019c03303cd411629f816e8e27027c66d45e580de1c4c3ec86dc8bc717942f18528a0871a8c820c68d0d8540fe3ea86fb8f421bea81ec5bd0bf540ee2df85fa8537077c04f829b04bd40e6309809f053a097a81bc0a70ac940d6309825aa067101c1dc501583c24052818c60b059e025c128502f8bba08a480c502d81460972815c7190e1540a60f0866f06451d563ca8754a04f1eac38550258872009205ac0950169408e0f080150645172e02285caa04319ac19041a18c1a18c20cfc1a1033e009280fc7eb0f951b3e3678006a03b186c2b24fb983b63ee237ec16f0db71b6c37e41f383b6170c0f9501b8b9210be0ed81f28557106421741ed83b600fc15581eca033016c10250178b9a07be0ed81eea02b04cc80647ab8fb21c4a36ac1db008e173c0f9468f8bae17ea127c24f0c121c6c2c886d50f55093e304824e8c1f183c308856483ff16bc01281ff0b5e0094347816306b1404e309825c83eb076c00581f4a023065c1c9500f83b607d2216c419008e173c21647c983b6170c0f747198fb21c623dbc7b70dcb1e5437247538f921d4a806c66b0649402e0ed81eca013076c02385cf03e11c3e3e4870ea00f028c66dc61904b918e615786358c6a165431c4cbb83ae013c16381fa939f1b9c077c7eb0dfd03b6076801301dd271e4e38cdb139e132425989d8938f32ec4e789cd096e271a65dccbb198212e46644cbb89a2131465d500583c2064c0cb832499b7135c26584bf19b53ece7d98faea00713242f68f9e939f273c4ea84bd1389400602685d303f53ffe59185f117753ece7d8864f1f653ff605485649ff702942b24ff98146184c1304ff787e61d7e3e787d10e891b66506813f16f918063008a8d15e217bc57746d78fa61f5436b86d90ebe1bec226851102d93fd63e2875e9fe7150427185889fe327bc4fb85ed13f1037606e8fec8c03180454b85ed152918062f885f3161917fe30085930bfd3fbe17e82e9145d0b7e17682df1759355610a820d1aa93fb60c881c89fd7186432646a78c360972352c6a70d4a16ba236c19b0049119e236851908cd172e20c85cb085d3fa60ed85cf03e9185630b86150ac93f9e2a281829fcb064c0ca80249fc715140c24fe18f323f7e3f0877c9fbb1f843cc4fdb88e2121a7ecce0f045e392a7ebcd7b045e360235ac5290d6a15923bac6d90ee912b626e843709593f5621b84dd09553f4e35186c49fa31a8c33783249f9f18641304fcd82de0e4637f87eb0de5061e12c825d032e186c30e856482fb061c28e817c871f0e442b1838e9f970e741f74fc9833a072a7e3c317067d3f1629f86949f8705fc0c0808106cd3f062bb852d0ad2160a7dfc19103953ef60a881be9f7715dc26c85390b0d028629c857e813b027405085649f73010c0fa4fb782660c8a7dac1d303cd) (ReplayFast.packedGroup 6 0x450e31a86251cdd450609f816aa27f037405c8111227b009489dc15b1fd93e9e26686251f4d44e60de8551092944de00a8146814314e42bb816f21a2028237ec6fd0f4542661f19098a26b167c2fd5133827e4182898c0b9004944be21b8528a25b107c232512b85f6199a894c7e70ed71e843b551278f061f9a3adc75b0ec91df683484488deb1df428987e10dea05b2892c1551f91160e2bb8582a24314dc89051238be61a62890c7df0d59447e2bd814b037d1d7e3af83ec8ebb1f443ae46f78dee1f443a283eea23b0554041817ea237413c34b5119a19e059a88bc4f90a5142e621b84df217144563418696a2270b940fc8e1ca2230f8c820510f815a122a27ec4ef09f943562bd90d4a21b17bc2f98bb8a21710cc22651098cd2441e3e787d10f8144162668ba48da3001c3ca86d0a2070f1c5c150838af6420a66dc1df19b544060a5816aa1ff083472250fd80ce05ba5c3c67d0d0614a40ac8b86a1f705f487bc17f02b20d9a7dec57b079e3ef2879c46521e314940bf50a3a1461f4a3c1c7a10f0543762ff8ea88ddf1d34377501380ba03aa3b6c7eb0ed905c60ef901282cf05c42838166a1971cb43a044bfa19e1d12035c5f30a7601ac21984bf0899430e3d190b58e960fd2851c6670f871f143e14b1d8d1a2c7485d509780c611aa826c74b07e5412e0fc8340a08715ec82647df8d2a0d4e1a987dea00f0f040a583ef209641c2591c57b05d2033485a83f096433f2c4298b1fa0ea1d0a58ec6a307be06748038a86962f14fc87f4a8782c2148e0ce81d086ab1494291835490a30e8434e905a8dff14dc879410f90a2043c37f8a870d961a343618eb30d3e19d2589c3a51d092a1e08783d910a127ee29f814b21fd1e7e1e886cb20850d4e3f087cc86a30d4429383528dff21440878b23163e27ec589856d0a6e15dc2c183d7150e063c3cb87eb0dfe1e7c85148538d3a425a3cfcb1d1642043c428835f02b22c7c59185370aee15b42c1879b0fa21d743cf87a10faa1e643f0877d10a606040be854500c62c5c2f684d32153437434849fb821e21441eb8a87215227ec0a58b1f164614dc2bb856d0b061e6c3e886f702d604fc58e50a9821e0ecc42883d106be42a484f831d0cea39ca854c10f0766065c0d890c3163d428e4fd814b2145427e2ad855d072513fe27784fe821f42a4543810f13f6052c8398b1c962b0f7c821410fa1522a1c58a8b23021e2c4c823c3c11f961d043a287eb0fa21bfc3e790711633141c4b1c5130d29043e58a9047213e2c641d58963021e432c1fa410fa13e411c2a185891632258c0cb84b110a2056458a87430e8e1f843e2877d0dda43c40d7817f015a018c865810ea1e32c8c09c90f0a1af05841f18fbea08f427c58a8b23163e15dc29b856d0b061e5c3cf879b0fd61e843e886ff0e921bdc86b89fb21522a1c0a5907102d62c4c09c8197208e06c2854c85102c242a286bc85102b242a454390d721ee2c4a86bc57716462c5429b856d0b0621440ac90a9150e1e7c3d08749032e435c823c39b208d42a68548fbea1ef063c58a83c10aee3f2c85685691639435e84f90d6a1ab06fc855d04b07e52c665918ff3162e17fc5908b190c6a17b43128ea2a1530f8c428509f962a2c8c2b38575163e2c7458c853709de3f043cc87e10efa13ec27f8421162e427c09f89faa13f2c8c7e087990fc21f7c8508b1309de14dc3be84ff02721e7c3d087d50f2e1fac37f857710a205642a290d502fe2a1c041869512c6144c8338553215606f284cc55d2131411e82383eea043020c7f14e419fca06ba588cfdf0f992c3e03f80730049214e2b490a881b306440e480dd01b2046483e817e90a32c8c428885316221a0c5878e4107360ecc58983170d3a416c58f9021150e05441e5818f0e5d408684f836b1ce6408472c505b8aee14dc2b6905a9c832c4487d8a8702a22c3c87b8b1f0aea43f44fd910103621b2c7428e411d6544065888b230a7e1a0c09c90ff82d640fc7e250fda1ee2c7c2ba8b0f0a861b2c2c550fb961e43dc58f90f98aea4304365851d0b1543de59185370aee15b42c1879f0f421f5458887378d061a52397c33f07061cbc3f08736a1eb13bc21084faa1e32c74876c4ef0a6215c427f501fa03e0cfa396c7eb0e5943ae3be87e121cb1f3434a509f8aea06440aa85431f7e3fb42c583fb07fe06cc84f81b09c8321440cb819503262c4c12c8e4106f2398c3358326a1af06c4861c139164614dc58e906389de15a483150b78d2a407e80f872c8f0f1fac3c38514a11b1a2434585aea11343041ed85270d8541ee1e2907b216d420684783f2961f2c3c86b507b8dfe0e848404b0fa11a2c7c2a1857516222c545878a870b122c84591868320f61a5429d8b1709c60d9c844507b878a1f3c3e8874520f542365888b15161e2a1c1e281510af62c8c29b90c2a0cb0ca47044d098ad24192587cb0f06da3424876908992c62c54590831305fa3912684cb1116462c54587836d1a1227ec29f8b1f0ada43942c18b130f3e0ef4846474b8e9a1d2a379c7410de60fbc0b58b1b87364222587c191162a214442981551f7e3fb487885750a86162c2c490eb12c62c8418982fd0d7e1ae46828e53161e1594321849f163543ce8288fc0a1e32c8c58f85370aee05547df83bb162a15b4872858316261e7c846c3a12119)) (q (ReplayFast.packedGroup 6 0x12c426e8bad05be2e9c31286430cc91f460bf81af006a466a247cba51752123c09c856f0fd62e1c2a185750b1212c43e88ba709ba2e8c5d6852f0c4a467e27f916d0efe153c3f186a88fa315bc3e88baf89fe14c45d751718fba1aa23e8c4710fa218945d647d18efe1f8c3c087690fd62e1c2a185750b1212c424586b3015a0e6c1d291710365123e5d48ba50ade1fac5c385430aea467c2c480ad091e140c2978ba309ba1f445d3448f8fd62e1c2a185750b1212c48cf80ad17522e942b7848f174e13745d18bad084218946f1c4fb22d61232247c7eb170e150c2ba85890962467c0568ba903722e9424786751fb610845d18ff312fe2eb431a80cf0c4a378c04d80c7001203a27edc56f1fb645ac27d47d188e212c45c38ff312fe2eb40678625092a1f4424551db96221a428ecc69d0f11475e34191d58d321b4c3ea51afa35e06f239ec3830e7a1fa28e9d0b30b05474635186c8a39f10dc25451cd8bde1a628e5c54f091547263c9875d2065465631291950909471e041817ca38b063c8e1c4710f11470628d852702fd46fe0208428a37b149c0c051bb886640028b3c5690a5a131c210916681bf037c01251a98ad214b48d44bab8be644525c3cb8717462eac5d485690a5a2e947f0c4c708423f842c051b9810205f284ac155212a037483e51b7893203ec33351758eba1e4c8ba51b58b9e0aaa8d9c6830dfd46c60aa8fec8ee71dcc3ce51af8a2212528d6c41f0cf52e561e5818f22ad2e1e5d48bab175a2e1c4bf84d90ad214b42c087990eca3f7c83a91a9174a189435986a90736153c34e848b172a02b40cb81aca357055c8a551058aa206f25c3cbad0fd615140419105170e2eba873c3cb21cd03660aa80d8970f15a429687eb0b0242b43cd81390f2605fc2908525170e1a528d4c13909fd469e1f181caa31f10c48c7444f884215bc22784fca34b43ac27f51a38cde3eda8d0d1270d51467e0d781b7032e0ee28cec0e51fd9466e04d80c6a0cf15d40d94169827e05a48c946078c0e419a8ccc625232f122c8cac54f0d51464e2b890a6a3231a341f186c8a31f018c23447cf819e1f3a8c6c3e123171a8c36147058ee61c128c4c96302d5461e2f38468a0bf417c0b347958c0a16cc2fa862d0f2a1eba8c2d179207e44528c1c037011541a683484faa303028c66d517fa2f240fc7e244a78c2a129c23c517d886e12aa8bdc42122dd45e60a6816ea2ef10cc24a478b8f161eba8bac5ed215145ce2ba8ff282bb058c0ae5171832e2e528b7c5691f823f867f084faa2db108427e848522d71da43c051698e5a439a89ec0dd022a02e405f913ca2cf13f47ef87990b011df62b784210efa13f28b2c4930cc61f1e3ba87c68eb711243ad84849c8315d4720516382b600928b0c6250cc9457e29c8586a2bb14747f64a138fc61ab233dcb1109f519d633d85970ce91fae3f58a1317522ebc8adc5330ae2456627f90611fbe144c87251398aea1622890c6830a6613bc2b88fc50f961f343c38fdf087e13ea863c551092942b62b4909b8b023f8427f508b82b604da833c6d10f1905a682f8168a06740cc3485035829645027f4c0471fd140ce2878448a00311c424947eb8fd62ea26aac5c1084d1fae09f8a128fc3058c02bc0570a511f6e3128e9a82bb057401247d9896e189424284930fa31db43b147cf8af244e2127c1d7049d1f162b691208f7715b483347b98aee431a3dac57721591b5e29e86d6830f077c0c347b38a72426a3d4c57b211516ee01f8fe8806716ec01947a783be40d23d2c2a720651e861098d5485bf0ba416f474d842e40020e0c57b0381161e2bb858683f707540fd425183ae0942129c1d704a5108e2098422884b104c21244958af2125227dc4ef09f516162bb8584838b15ec0e241bd8af606f20e1c57b038512662bc8498892715e424944978af2125a39ec74d0e791cae3a6872a8aab1e842aa46d38f421b4a3b0c7a10ec11e2e3ed878a8ea31f6c3a8470d8fb61c323cac7db0f691da63e287688e3f1f1438f46ed8f8a1bb2378c7d10de11e4e3e887ce8e4f1f4439347598fc21d623b2c7e10ec91c963f087248e3b1f8438e47898fd61e22097c7eb025d1cd63f587348e431fac390473f8e7e1eea3c8c73f0f651d5e39f8756886b1e5421a46df8f2a1b7a2c8c7d90b211b3e3ec86ce8f1f1f643dc45918f4a16423c6c7a90b211e2e3d385908aab1e4c2aa47898f1e15523acc7910aa914563c585148de31e2428a46d38f1a145221ac759086904be378812e800f1b4c00341fd83aa07f22bfc5770afd455e0a881bf8af606fa8aac5390b0315dc2c05153832245460aa81ca9f8b1a0c7e2511d8a8a4472858c1e1216140c60eb9030a05b077c816501983ba4062389c1df0e253fe60ef8ff8a01b0784806514f8bc23faa353c1df0d4d3f460f08fd09f9f077c7e744278832109a09bc4f9026d07c60ed81f0840f0774103420983ba082212cc1df04b108160ee820484070774101420183ba080223cc41d08f110a620c842888571064215426183be098212dc1df04b5097e0ef825e84bb077c12e432583c20c92193c1e1064d0c8e0f08322863f078418f432183c20c827dbc1e11f6d2a1e1ee8a86a073077c81c502f83ba40ba8a6c0bf0172452e012907d02a605fa8a4c139035d451e0c883e302c207428a2c56920c1) (ReplayFast.packedGroup 6 0x7143588141027a1a143438099009e16e430341a986ba06a462b8363147e04fc0b59201247d06a6365835d06c605ac90081a9147214fc56185751e2e307c0c7858d240e162c61c851b053606c40db85630d860eec1fe8bdb0d42030c08a84e118aa2e3462583a305c2035c6e946a19472052c4d181bf00d23f3214dc5750b16146c1fb86750536158c361429b8aea3c5c60f858b0a361b0c34f86a106420a6a900c575032206c42029204835305ac2ba81a91e2f065c1d981b09bc715bc2108de29bdf37bc1948de4835305ac1b1835d0cea06a41b1835d1e2e28cc830c13f1be93c5e1b1835d0d3a0e944f490611e2e10242018f909e2f0e941b1835d1e2e283c1db8e829e2f0e942ba8263238a06c40db8f31032a064c18f8f4d065a3b7401f9245201e3e3c2ca826b04be3c5a8e2c4051d6541866fd8403076e37dc9108a0e93d304fc83041a9957627a434e83a5027e37ec20183b7240237da0b5d089035205ac916836306ba49548e2926f24e62aec85f89e8a4e70d741b1922d02d6471493792550272418c8308a3aa4e3030c15d526f98a6307c936c69d074a416a8e2c36302d649540d4867506ba48b485881390d0649b40a8870f238a15b43ef8b171491471664382bf074a4712936c68324aa1c3c935cb0315a6499e2b687dea0d741ac56952158aaa1f9a900d221153147161e59200a0c3052c2b89060a1131b2c91d506b862e3d62792c69d23893b4e2b88db9a0d613fa6d5c0f109c2039a387c6832421093e35086c883530d8c91690c102b6051c021867506ba42c412781a924391b8e38786e2849f0d8c91683db03220734860815b028e010c01e926b008a14740b5867524b60d748588139242a0e6c20290890b161a6c350925504be093c6d5856d0ae2321c6298bc7057e3c1c6064dab8d621f9c3f187830e4e13fc19982bf0f8a3e5c792868306fa307a15fcc87062e314a127c40521121a6c860851d0b16100c1cd83db03220734935835d2162093c93382bf062e3d4c6d58ed307920a245bf42bf98f618ac5ce424f8f8a3d647cb8db91e8a3ba47ce8f250cfe1a0414485b908260df415f824ea4cf2e3c3158c4482d70d8c916835d02d6309451f8c57241b14cc85fc57123261dfc906416ba45a0d8c09c816b1916487c527416b862e05aa394c62b0d5d05ae34e867506ba48b485883630272499c92b83a50e5229fc583818f079642fc1c18cf70e721b2c867857514fe162c295816a8e530e942b8906d1e9a1ca41fb87831ea613fc1e5853313f1499e1b1922d07b6064486081cd02b6051c01e804324ce49ae18083b724d30ac47fc82baa4cf04e41b192671442482c5e5526786c60f6c92d835d245a42c409c82591e0e3044518920b8a66482a783c3c904963c1a932d06d191d482e836920b2325497e92f926724ca3bfc1428da0a4cf099413d82791b454996136826f1b4d497e92f8ec71b3209cc75c525fa4be365c13f8ebca4c7099413e82791e25498613682711e5d497e13482671b3544de0049136a4bb173480752158322485292dc00b0036051a92ac53724a90e460a58391223d496602282aaa4af05440a689f8a4ab14c429f8a7aa4a715bc27f445188b6114429445db8bb6176429452518ad213fa927ca7f0a7233da926cb1109fd492e2b7848b22d613fa924c26d04f23c12922c5c92489491e2f38244a48b0ab48075145829a4512921c569234941468288582a48305340b5521d9d064874730523f947e47c462b523d87fe48ee33a8eb2a47339dc1ff8e84a46f14c491ac56f234948ce2b78683234913f621084fca4631a54917d04f0b0148b61b183b3032e0d741ea86a323ea0e547db81330cda165c2d281470d86002c01e8043081218bc15d825ca457395407b8d92a45314fc8f952278cda3eda912c66b1f6d1a9e1c986a7071d488e005825ca4430ebc298857109fe1e143bf872b0fc60cd413e86b0a3e315c48f8906102962b2290fc57123e148761948e18a4370a740b852198ae215cc6715217880a162a90ac1cb0366056c909c03d028d4846298920f8ae24692906c7e310a5482e3c18728a413108474b506d874a41b2903c5410b1548162c583f70a3a072a8ffd07523fd0a6e0d8840507ee3d647cb837d1e4a0a6c0d752038d061f7e3ef8852a4033d4c1fb8f4ca3ff1ab41cd81b0a3fb35dc69781011b8147ee26c8584a3f30f140a887b98f720fba8fbc08706c205647f151f5832e2a728f9c56d170e160a01dc03b08c547c60a69060a3df177410451eda0ea1c028f5c00b011545b6297916c8d8b18ec36251e9a0ea1ab2003c757000d479e0518024a3cb0bb408651e38b221d3a8f0c7050931477e04f825c807700ec15551dd883a15928cacfc5209e3f028c2c7a30dde0432882c5690b012ebe17680cd02192eb603485ed23092ea61e780cd03852e9e1e681c0974b17245d1c03f201d2e1e8278fc496ef1e343aa8422953b1a8c1c9497f80ce47343ea86fb02dd21c605681b490df033c88284968fd7154424547d1819e06f2050c14b014116be32586490b5d123e3f5848f153a05545d48ba50ade2e1c2a1886f10e215d40c88fed0b1203643e88139175e2ea43f58b870a86123c54e857510de21c42c480d912fe12c45d2856f0f021dfc3b487c30fc62ddc5d38ba3084246545d64ba78fd62e1c2a185750b12))) (q (q (ReplayFast.packedGroup 6 0x48be0898121095548b629b84cd2461488649585ed11f5219e2f38019002210644328867011211a42f6885ea43f17240f8509b8a5a426a903c6ef0f4548161448ebca40300fc805508d81320daa766c60d0b9242348074ec19d823b9c1358ecca3e748bc34b51f18c32096a75ac2171d69478e118900aa3c3323c18b8c5a9f7317247dc51b38b9207ba846c00f002242328d1d1a3099e136453851a3929213344a051998ad616028acc56b099a16028a2c7b10be9001e00384248f171e2c2fa513f8bce0502898c5a10b4e1932875c5950c99422e3e18664975b14fc5d6507f832e06ca836c66b20d7171433950618ab615741ca46118c2211e282bc39523460e3a236d163039e07340af846c836f00fc92241ad835a15740db4e638d3a1ab26fdc6a90162472a392c48b091a11cc8f1842487ef14e42c142bf817e44fa122c209048905ae0ce81cc8283147429284688133026415f8363028249541fb816b0ad204fc8ac416b857e0fdc04c8363028249541ae816b2476101420485690cea1c9434186950faa42cc2c08dfb149a381e2668a449bf715a4901472594660e944298f310fce1f8c8598793147a1604330869882d705ac91e83f701320afc37f867d231505ae33a923d057e0fdc2b4809906c6050492a816b06ba101420481971e2e06b484f80ad062a381c6fd80c31cc61a543e687251fbe41d427d9057142e0ebc798833104fa207282bc4cd09021acc1d78a1e9cc71a0c51b84cd1479381e2c087990f361d9483a87930d2a1a0c51b9199147937ee8d98a37099e24e26f7c5a50ced0fde1b1814101320afc1ae83f724aa0f541ed926f0d0649ac30391f3149137ae6f58def065a0cac7054deb9bd6396c1978e0687ef0d8c0a0809924aa0afc0b5835d0cea15b46fa85831d661e643cd840520ea1e4c74188530d2a0ebc1978683171a386460f86a3032e0e5414b81ac813302641ae816b18ae37ec82b8c8b074a0c5c73183bb07ee48e2731d163063e396c2028e62a0af0644491892507663c5c86c83d3123606b42ad815f072607341ca832319c6028c2cb85a5004a03145e58637075e18ac73f4dfb81320d7433a8c57160e1cac6458df7079e30426fbc3d51d1d1cae1d2907e81330d8c0b582bf01321cac6848675032e0ecc78b81ad0ab63a0c19783af1c3228841ea8a2d852e0e52395c16b21d51ac605f913081330afc2b4852d02d60d8c1ae8675013204fc8c987850efe1cac3f186b1228a3092358c3a50d3a41b46fd83350d62100c1db8df704fa2e4a04cca3f149e02641d28a2d07ee0ffc7c84a2d949e28fc18b8a2d079228c215fc14102d60d8c1ae82bf18b62a0c82b8cf7027e47c282bccf70a6604fc494892b032219d48c987850e5649941d990d907a6246c0d68dfb02be07341d7809b179e031401241998332422a516cfbf1ea6056c18f473387960544381818f0e66415c0e2491b82b6436240ec69506a61aca15fc14102d60d8c1ae82bf147620744fa860714960d8c0a0816b0cea0ecc0cb81ad1bea3a0c19783af1c322874111822f052e38b472a8a2d057a38fa40ec81f103a246c83091e11495246e0c883b307a643640d68675039a057c0ad8df51d06026c012832f007e386215fc14102d60d7483582bf21d6246c48e8b03032e0ecc1e990d9035a19d40e6815f02b6026c0128e83018a0ebc5e342bfa1d62c0c15f8c8723c319d41d28e611d060c7c1fb916382b63efa8abc191036143ae09f86751be941ae0a0835d029641ac83990e798a6181c643506b82820d744f48c530cea0f5474783cf1819418651d831714953d362fa8dd380de1b7c3d84d29894a13a2640c4b5172b11c424b46078e06181c5ca482b82be458a414c6351f611b4e298853b14c5163e18086348aab1504271858e85c311c43ac41a98c4a1a74357414186c605ac0d4814105c21b4c2aa473ba1d613ea381c15121cd1b4e34185310ae21f7a2aac5751e2e1552350c6cb1d65155629886830d2a1f347ef86cb240e1552343c13f243d15562b8919309f6290c2108a4485c306a40a0868302d648042ba8f1706c60d741708ff30cea15545698a49191231c42bd81510a7e17b488a87d50d96163469484e10da610cc64045558cea15d49008f17062e1a1c1d285548d0f15d420283f70b1a162c27085170d0e0c8418f85a50cde006c0c984790ac91a1e18b906b07963d4a170c1a902d648042ba8f1706ba0b8456983170d96162c28d8675074a15541fb86c30d3e0c84835455583623d340c9831e85c31b2c0d4815102821a0c0b585751e2e481c2aa82e118e1181e82b87328aab15d42c5852b035205040b58f1706c6155452489af175a32222aac1a902a2050434182e1862e063c1e5833f0e66415c8ab4141835205ac90085751e2e0d8c0a08c8b14fe2c1c36592070b16334429582e113be2e540348703219e45e2170c14106c605ac2ba920103523c5c645835d0d96162c28d920719a216342588b0707960c5c92b84e119f2338c677843305c20fdc1db86c30c6a1a7c31283211ea10b8678b8c8b031e06c42b186c1182218ec06b829a82830d8c0b5814103510a6e8f081c4828319d42ba8f172402418404c413d832606c204cc4ef24ae20ac4148a4f13f20c5c0c783cb0af615c434e83a507061ce439d87350e4e1cc482b85550fba41b4198833b067e) (ReplayFast.packedGroup 6 0xe0298fc64317294c762b983a125664c6e58f83f0a0ef150426e9076a15703341e390ab03854c6623880cf037a1c1424a5317a2121a5a98ac2f905e6043a865c3f321960cfa989c3a103524c4658f83f4a61f0e74803530d87520bc41fa51cb831e0f0486a45498a92472a899c56f22654c2e3e58694a613189435553078a7e1a5a909c3530d513d2e0d8921303653c6e0ca80bd03653c267848f1b1ea20de47bb4f099e963c4c1b98f089e970df41ba8f4aa60b2b8406789bca607106c27a8528a60324f433789bca35715ac2bf40c181760304012467b8a6219ea791c51d23553c0e8508c729d833b04781827d04ca3c8a781cf4304e23c0a09bc153026d46f628d91bca1ef151404190f7238d4bfe2ad8563035d4bf697c8545010602fc8a6859b0b460aac2fd8140a5f707840ee8356a1e3146487852f9810621b495652f788d6119497ac5c105554bce2a2817f0302021c1b352f18a621a52977c4ef0ade1d62976c53b0ae61084834d06908911a4e34985050d31113e26485ed089d4bae2b7853123b14ba63418b1aa14714c417c85ef21464732973c53125b64b5c34192c918454b6e2bd8c75031e4b6a972cc390c0e31c2792c5310ade3c948ecc5ed084219ee33d86989e4b15bc29884ef0af618941d5881d0d561a0c3ee8c371e4a306a85bc18f23b11c0e34190b70e054b6e2b784ef19921a7496d8852a5c71a0c96b52e182b202041b08184a5bf181c4cf513f8a6213ec34c841f227d20d62989160906720cc41a8024a5bb15ec4cd89a1134e4acc34e818f25b711c490a52d982ae01ec0bf52d78a764b326f7c5951bdd4b562b985370b021e6483a87652536220e09c8882a2fb137c8be52d3896e11c431285ed0ecd1a26346868906454b4653e8a6314ea459631285ed099211c42199164963714c440e8b1b24214b3e2a084dd0b114b362b984210e754b2e29f813f24691d9e29d8573084247243b38484a59315cc21090a1224e13ea963c4e10b12146428e84ab0ac2072227ec56f09f9057e0af8131004906a62b981a882d314cc0b450fd8a7e43f28bfc53f22fd45ee29a917aa4c314fc8e644a78ab2129a227c52f089d1df6297877c96470f1c59146338c2618ca84dc5692135493e1329260a2f349549274ba982a22ea28b7c52d22dd445629f9114886b14fc8bc412f89e604ba20ac41508694b162eb903ca3c700e48f146d38a7e1b4a8d3c0a304b1464e0b091a68cdf14cc8c9403383a600ca336c66d0b4a167c326866f0d9143660aa90d8a5871c1c0e052c18afe134c95fc79d257b1f0c33452bb81de15ec34e9071031e14343c452b98aca129e05284a68fb311c42b987d8a56b06740e451e580d24792938c30524e14ace1d081a8a4e30edc06182b6810b04a4092808509c91ace18292708cf319e41db83050186102c0d683d50d6519e62cc85a70c6e16ac33c88771edd4ac62f78fac90db16842cc85fa8d6721b409c83af25662334958857109fe1dfc3f186b30c56231a959c1392566249495a8573120d4ad642987e721664ad448e92b78d960cf295ac5370b0212c476488f9098e241a959c5710d3a36e4958c52d0a6214bc4959221120121ee2968ed290db04e4958887b10da1a741d292b2a563169c2cc862f25614ace2b886ad0fce1e0c27f8531110d4ac62d3801f060a030c1db8261056d220e2b986a90d66153c1cd848b015a06b243bc8770c4a18ac4414877921a189c43b52af8766065c1ea8a9ca45b41d435452218832106c2d085990a82138c2318465010a17ea856c79920ea214a7d0cf9f1e6a194c7d04eb78a6e248448690ad22ce12c476488fe9ac720b42f688169abb15ac9164d4da442249a3d0cd4d1ac61e8475b82191ab94ab620c841b0a8a11a2955c1e3240a0a1c91c438b87161592786d2a91e1a09f477e52a984ca09c479352a589ea106c776c68d254923d677684b5098e23d2776c903097623c2764c4190836020c2a284649ac735346b18ec9041e3bb2953c233251d4a960ac85288c670a5431952a391ba108447151a181b611dc25551618ae2468427f438189a245821bfc3810aa60dfa950c13921da2c1294fc2f525391aae35585490d654a763138664867b15d419e529b8a6e42b294cc5490aa6420a94bc5c705550e5e0f081df072d486e04f921a8e9b07543a65295823a0c2290fc03f243d4a4e2ca81f0a523027c12c528f8b864a3601f81f0a517177410152898bba0d241015287831e447a942c03903e14a0e570842115b54a062f08202a4ff016c100527d80aa081293dc055040149e602a85dd040949de2f0820483fb01340fe52758ba217d2027c04f05a617540fd527381463f3a882c52d220949be2fa926b8f221c5a815c5e12031162e8158250867b150c2c5433b867a144c19d526580523ed222bc02d1f6910b622b842ca4af030c0d652458c86130424b460d8c1a18ba6f1c52f1bc548fe29a84bb0b0148f629a8586a21b369c76382891e5d422e30985c9053218ca752ceab1ca619747524d598a6e35642c34eb58f861e726acd08b0f39354621d85f89a9b354410d8215043e35326a8cd51043a08446ac4d519d6a35427ffc10f221a3ffc5e8408f806e023a6cacd95050a386a902d23d240a368c1388d9aa40b09dc902523d9b663b641378f12a47348e413982851d7d48e66d2826d1b39)) (q (ReplayFast.packedGroup 6 0x4d163418b16a427484c34a5343813e031a950c3af254248d206fc0db01bd4bf6429923514214a860f287e30e4e0cd212ac255072948d631583af0d5548ce2e6842ea2df19d47ae5145874a4512782c4031ce93b0e78c8f0504f23b0a8a2c3af173944ce0f28edc9beb37d470c832f1d0544b62f9856f084219ea88fc50b0d29105620a9144a0a30f547e94eb7876e495a359c3b70d651fae3f5911e8e4318ac96a438587aa462a03dc07b0e4234a44748cb711d63adc09c909519660e144e04eb78a6e15ac8a98eb70b021e6c3c983e318621a0c9788cb29d6f131c2678c9b223a2702694c15521812e7e84a911c8e4301ec3908a5b166f4c8c659415f8322057c7df484981c23fb20afc1cd0136057a3c5c5370b061e6c3c990cf23111c861eb8675211a39ca16bd1f721ed01ee03d8cb715c61b3416b8c31162a31a49a48cb28c431e6c3c9873685af1a0c03d8cb70a6e15ac828407b8ae6188403d8b090a6e0b5c1248ac706be05645828fe115de1514810818112be04e41c2c4cf25350b5e29b884b10921f343ea8fdf20ea42cc8cc84c7099e2bbc4af8b9f25424d02124c6830a6e1a5203dc5730f160d7c0ac867500f633d429882492042334c21084fb0efe1f8c4298c8d26722db42ff85f31ed5092603d89e100f61e2c1af857307b2412418a824907360ecc1db8b9f191a2f343ee818f0d3a1cd41c2824b182509261af868d02b20f641ac81f7209233d4298840b104a0b6c09c814309fe3f443bd877f0d921c843f1863b1826214c0668c8d05ae065c124839480f714dc3c5835f0cea05642bd85730d1a01ec1d983b7173e1f743f390b30f06466426384cf096a2cdc8108c75199e063c34e84ef09f611ec3c44b378c6a15cc59b898713b215143158d27225d01ee1af868d02b20f641ac90490ae6102c41281431fa21b242f0807b166e0c1431a8f6f0c5648ca59bc4ed166e27747f089cc966f133c74f407b82b247dc7f1807b0409209634683d902b20d7c0d6817d03021514412478b966e316434181510c0e32341d983d523ea0c5467a92f10f961cb43c54b378a6e2cdc1d98b9f0fce42cc8cc84cf267e14dc5cf87e72166466425a84b10fc61e4c3c185370ae61cdc62a916f189e13ec2a28083086e44b259bc5370ae62cdc69481390286051475b9133233212c426384b525fa1a0c9a1854501064bdc21b923519d94bf68b78c4f25fa10dc8d053438d0614dc91a8ccea5fb22e48b78c4f161e15148dec43725ed34a629b8573035a030c33a86351a5246f4341934306c61a5497e87d521664664263860718e94d0e0d680bf0172030c0be91b9238e047480582591d8248ce5e48fe1177146f645c88bb268245ba694c1ad0a6e065c35183d523ea0e5418a8d2906c64bf48b7868302a21a543e587d50e5a42cc19f9199079e131c600516f98aa3f8461e4b378a6e15cc59b81392266466426789a724662772899c7990f363f7c3c984ff0e6e315259bc5730a6e160c3cd87930f323f7c33a8d0d166e4cfc2678e9f09da13a42a28e730d2a19f4341912f18aa05d489f4b379d6606b40cb86a307aa0e54694836308121a543498e550cfa1a0c8e88b37250208547164d29813e0f548de93430815209601a840b06b2047411380550119208683a8fdf0ae614c427d934725dd1886310882113ed208e2e6867290434c8c58246218c422a040a5913319e91e2e19f83cf1825093e306824f0c5d18869a285370ae6160c3cc879b1fbe433c310813909fe29f409c91008dff1a8c7fe83948c4315cc29b85830f3241d45cf8d2910a6293431081ad267202fc06186751412402c50f81e51c3118862b985370b061e6483a8853149a0f4434691d10c762e7c8fa831d104e208c3cb876d1292468c51780cd172a29dc2d785b10ae614dc2c18797019a2094410879b0f2603bc53e86210aa6258c0de46218ae614dc2c1879922f645bc3d186ef0f361e4c83a86a90c42120c37f869302161a0433f82e50f1534a62b985370b061e6483a8b9f1a513da63158fb0973f0e6c1d983b71ed22e7c9a6c62b0d553da62b988529a5334a40d680c30c6a19d49a5862b1d5934a62b985370b061e6483a885307b2052c2b985370b061e6c86787930cea375c8fa8d2906ba0d14349816f1c5a085c9918b689baf4c8c6444d298cea1a341ec85730a6e160c3cc8fdf23a2303c33789dd099e03346eb8d291ed1303e9918c0ea6974c8c5e453498ae614dc2c184ef22de1e6483a87970af615cc0c7869d0f124d1e23f86a8a68b15cc29b85830f361e4c39b8a3d264631526fdd0750eca15cc3158dfaa68747441498cdaa683020c2a281ad25b2453299fc9a70e0626ca99ec4b125ed4bf62a2808325b24bf40bf533b88724bda99cc35d060e437a99bd10121a20fda99ac19701860ed40d9533387564c24998c3530d254cbe17583bf0c860fb433387c30e8d4cb65308a270c4a035c3e3532b85d60bcc506532985e60fca31fc5ed0bde25aa2f4c18f07422c8a16cc3ab07de410c3a1855305ab41d40a7c3ab0d5902be06684d105d60f1c85583f30a0e144c0a8814f0e821d143a380ef0e421e4c37681c10d2e438c085810d031a17bc2f480b1015e01c436e87ab0e3207f416c82d50c7e094a993c3ed264b2c7c35547c78c864c7c3e38664a6474b2c2899132a6431344321931f0f8e) (ReplayFast.packedGroup 6 0x52c1e3904387de410c8f4c7430a96154c8f453b78a8210dc26e8464a04b106c8125325a61a0eb43159324a69b41d4355530185e60ea41fa5197875a4d3284bc76520ea465a438c13910e11a063408bf483a705b40e98675212e0da47395097832e15d41ef91f51fab0c6c7a5472589a20bb43e3471f8bce425a340c56f0c4a469434a921302721f340da8765015a152220bc30f1ca1074e29f816d076a123c9db8629277210ec1cd814b0ae64c243f387e30fca207437d876b0f061e4c38f86810cfe19bc34c85eb2602134405882f51faa05bc146841700ca074c3925301a2e64c029dcd3b7073614fc98487e70fc61e0c3c9866f0d3217b464b53b782da0ed424792350fce1e0c3378cb28077137421b8541007641da9dac9bd25d626da9d6d2eb19294c8e11e836e9baf1d141f9416d82da4c3c9d691731bae4c8c9d9c2fd27630eac9885323a64626ba9d6d30f264631c481f8c88a6234c44984503f8bda4cca7eac4d1016218a42454d559d26355474c4db78af611c406784b9263206f428487590e012cde3218bf482db05b42b9814b0a7e4c8c63289bd10a61f7c3ee87e70fc6142c37d8793216e05bc34c847100c601a42f38ca920ee325a23ec0c91fa90a9e29f80690bda05bc81f869282db4eb433a8b370c4a030c8b985730a7e4dd434e92130d520a9c28587e3027245c43c981ad08e21a640b693b11b6e138423e8fa4a6eb319463492eb18bd0a9e35488350fc632cc9ba8c9682db030c8b9814b0a7e15d41cd82a727661aac27087dd0fce04b409480ef0df61e0c03180c902da04e40d78189038a19bc63283cd17e94ece2b9881d0d56142c3f187930d324ec4238917118d217b462f53b1995a17b464a53af827e36e29d6c48f077218ac1d786750c6a3e3a9d5c2651dbd4ea609f88349ffb3ff40c353a78bda4c5a9d2c5bd0bf117963a6804d0bc94e8e5ee939f13494e869d082eb05e62dfa9d0cc1305ba2f329ccc573075a18ac1f7904321931d0c2a990c8962f1a2c3644a59a7322c5c51d8151052a29641e2939ca2df0ed48b7501f8c560b7499349fb878a4e4c4fd83ee962f4e6458b49fb8d06052c7e2901f13f52c5e58b814b273a3ef61e383c517b92c5e0a5853f052a30bc34185730d2a1f2c3e680ef0e5a41d45fb83cf067e2c5c7de9059865641629cfc2e921554e762b982d8a7370f1c6065399a3da4e5e14a93958d9a2c529c9c7450f263f129c8c4b701ae4c7a9c7c4b701ae0714382931ea20f1a4c8838662a71711c43b687890a1240028f6c29523da0a5495b524783c6491a9c4c59b0b5a19ca95bd2b726df0f1c1e08beaa56f4adc63351ed8ae647b295bc3cd17ed4a1e85b87dca3db4adc52c8c67250e47b442952b7a56e2c8452552b782960b6239ec73d10a512362cc85ab0ce50a5614a92b709194d7e3128faca6bb178c10351458b264dba7abc5990b4217e223bc41d08ee41f23f0c1950abe056497d93030fc241f2399cb430e662cd27a9c6831dcf14c48d2448d8cea12347594dfd81364e22246c48d052a0f9c9b1836306be0ffc33a8f53032e01ec31286a323ea0e546fe8fb726aa3ab26fec675035a37f414e829726b937f633a863526be37f47c7803f1dcd3d4e14a936306be0d8c2b9848d07ce01ec3128f5302724e2c8734f5386c60d7c33a9145035a03147a98f57032604dc190935526b93d5e33a8f53063e48727a9c1b7085e37f47c7859706560c847ab4ee19dc20cb47a9538d8af6063c34e8820a03f0cac80f538b8a6245842c7869d1fbe2d0c3e691cca28b18d48a28f8ea713014407351b5874a3d72246d23b080a19d41f3807b091a18947b7441181320c042084047808e46d29c3c429237e01140d65385808610ba22fc45f0bfd4e0e099832480bf0804101805f0bc505b629f814b02d94e060548260a6ff184c12f537d83b6077c158537b86523b5a246c3b70c691226244854709194de66f8832b1cb92d662f78b58a6db0f542054deb87b2102a14ad0890529163e29884fe852b4db431286751d5a15cc6f5813926da163c31293790d3a4dec0cb869b0c6a0edc1ea839523ea0a5414c8613026618bc0a391370b2616f401b82050f42281c9918b66a6f749546438a4b168613fc5889260a6f320d43548a7b16ce1f8c3c992609ee31a7441a4829832e1a8c1ca458f9bd64db431281390ae619d42c79371013249541db830108160f5435f8f291ee2195c34987cd1fbe41d427f86a90d3a321a2c7c099105210442c78fb0a6ef0334176810a96af45cc2708b56893f127c2b253758bda4dce3c98698a6e318d475650a980c614ec2f684c921514dbe2ce862ea6db0f9c844807aa6d718ac5e45369874a3a0a9b3c0cf09294d960288088a42f18947564deb8cea37ac9b18575242e06c42b1809906d6410636583d92081485e04c8575076e485c20286350a823ec42ff862b1ffe3eba9b1c6751ce54d8615186349beb3d741978ed69bd70f9c03d86251bd619d475986751d5a10140d686750c6a0ab46fa535fa0164d766fe8f8f1dcf0cbc7734829876e20a26f5c3e700f6189433a8ead0c6a4d541db81ad055a4d6420583d507b20c846f5535ba6aa41aa8b8c69d216e45c29acc2a90c694d5e3358822a6ab165c2d2862ea6a7214c2f69330a16f15ec85b53518a6214ec666534f83ca3b5a9a3c4b52331)))) (q (q (q (ReplayFast.packedGroup 6 0x20c394871f03ee14c42b784ff246e1dec289868301de4e546268fbd17ba0eac6dc80d70aa607120fbc0d50cf604e428b8545028a020c394871f0cea0a541d581f716ce4a845e383b522de30341b383c707be3de20fbc3ab01aa020c8fb8c530d060f140a8878d0d564c9c3ee87e305b61cb4393879306820cd434981f7248d1e363128cf48e3f1c7c2b7853109fe1dfc3f183ab0a124c24646471f8af6321c67585730d3a063c28484710fba1f8c3c487930a02447a28bc0d50cf619d40a28139052a10a438f878d246e1a0c9ca851718760ed41d5896388423e124a1c3611ce51e36666878d16ce17cc9998cf48f1b035438f878d18a621c61e2815127391e361d5836122de250a38fc0d50cf6051421493510cea04e438f856f09fe1dfc3f192091e051c7e6668c870e3e33d233dc0d5052a19ec2a28083238e43dc16b8fc30cea1b340a98dff05561dac7de93a11286258c7a285310ade1a0c11e8695235a0502155c31f1eb20cac1968f911dd20ee411b81eb03d20aac0a0467b81aa4d443c6876b1286145c320867b17fe21c45db467b8ade108427d867b0efe17cc3f19235021d145e7de89630d064b5c5ff8517176d258e5c7851717b9250e6068bc710e30eac1e3901e8f1b4d443c6887118e64bac64648718c0e21c432092c916b64e343e691cd19a521c69648c3a8f1b4d4466690e7190e19042848b670fc617cc9b94759852a15cc06a875902720514658858f0ef61db45fb878d0a8a020c3948cab272232da3c6ccb10cea326421492088eb315cc47388e50eb2151404192d905ae45346588c2f00f606b429886830c4a0e6c40e47598ae6326429d875918ce32c421084fb0efe1f8c91a848f0ed70ed492b47598a76214c90187e3185e1e4c320912316a11ca621b84df25ed1bfe0ac808706c23f9a368d02508d119061b091b88c7b15cc1d687288a1315cc85044b988e2033c25c40d5852a035452c447d817e06b20c3c2b30562187c887410989f61e047ef8ff50f9a40ca06ac10901aa061c8b9816d08fa14222f5c5ef0d25142633a85eb0a1206e4992863d076a3fbc07693b1075629dc0678dde8c7b4ecc50f44f39fee1a52256c683146511f608480d5264a061c2a0857308fa05b433a85090c820ed427984ad0c7919062798a1e8c7b0eac9ce8d1b1eba3de40a48369069644ba2f5c3c10a1a29dc17e931c8a331a8c37f83950a17187423c4509a766293223ec18f078242843ee80ef08fa4aea06ac18722e604240b6850901aa250a284c16d030e45cc084894909e7189426e84370a824ec499986750bce19847d2803b0b8e118a23ec46f08fa070206ad173129218941d586ab0fba1db49c8893681a712dc31284710ae615ec0c7869d214245c43ee87e70fc61404284850b09e213cc3b6938b0ed61e4c34884950c8218f4242848b0bd6034c06a878d005e1b420c3c10902da061c28c93b314cd146636985730a3229f421084fb0f0a1d2c3ac48218d064b323acc3ab1fde0fd2286c0cf08e215cc2bd818f07821a740e08db70e0214343ac47678f26258a28cc2fd099618942f686690f821e4c29d8698895b0f1c51741878ae604240b684ad0c4a14640c3876714c629842778471096e45c452193c1142a0bcc99647678da618942b985ed0992208443893c114564b4c2108767143247242a783ad142528ae53a92d10c8628aa438ca4925a6291a410c5ed0c4a15cc95992c9277229d228cc6d30ae625148ec893e830f12b4084816d0aea13842c48519234220840c38a43144e4f041e38a150a2f0eb480f41878aea162428b86250ae617b4264887114562924175819727821a8c33485650c6a286c0c387bf08de3cdc8018f1d0eca122c185826f04663b8a438c4c90bda10846aa48218da618941e083a11042289c1759326904315cc95987e50f8618942f684c9259219a41758a2a8e3f17b429d857325661f8c3c987dd01de1a442899070895b04240b6894914ce29f429d857308424b2427d8a4d0efe4f043f19197143d04260b69143127a296c31290770aea05b48a1893d14b64f0c52b8109091e150431284d10ae615ec21b84dd095a29040cb83b5144a033417688210e3e1d947ef848b10e2163a38fc6e90f7e043438f8668904315442a791cf104218ec3df8380895b13bc3128573271a45c43df91cf0c764efc1c041098a62150426880b105ea37ec9de876f0dd21efc2f3929f0c76473c2568a55019e3f6c24a8109083e463a83bca55019e1c9451244ad895a41dc829c0c920a5473e237847114aa13748e753c382da450c49e8a5b14a217b429d862509a215cc51280cd05da19a43de87bf0f8203bc83a87930d521a442a9851303794efe1768a24a77b189426882f51bf61efc33444b9897212529dcc43308e213243ee87e70fca1db43b587610f861254245910b0cd20324056806305b604928a1c16d14b645cc52892eb14ad3c9e18786251ca1303e2f3911493f70c3c79341d3876a06c20b6c1d3029605b49cf93b3181d05b60e9816d02964ee49df836922864f049de89faa78315d499a53bfa77205b41ef93bf23ea0c6c0cb85751e954efe1da86350cea485a9dcd3b927770da49b149fb93f6262a9dcc16d0d46074c0cb814b0d1a0f7c36493b9072a4ef49dd8996a77b0f1c9ce53bb832e15d499a871303654ee60e9839b181e) (ReplayFast.packedGroup 6 0x17fc16c84b9275a2d2423886250bde45c49af9375278218d216ccc9b225a2d4a076c68d0ade13bc2a185890962270431293b523ee4b3c4b489bb0bde11c488391710c76145c4d540d3815e03542a185750b1212c407684b901a60d042b7862505b2112c2708f250c4a12e42b78575032e4f049748b89186e0eb428c864317ad112e96f899f135a065c97442d981da18940698341015e03542b7853109de150c2ba858909623fcc96782d925ba1a0c1d5881c85b318942b7819725d22c6c4d0867d07564ccc28c863b0cae47441dd932681db02bc06a85430aea162406980ed09c61384973856f0a6215d40cb93c105b21a0c97492cd0c562ee216ccc3d1722108491a9127104103b605785750682034c2b78531267e269c0cb868325d24694315813903a6261a069c0d5015e150c2ba8589096203b425c83410c4a056429882d90c2e112c069836125c206044d681391ee1034e06a80af0a8615d42c4896b10b6217459e80d316ad112e30b80ed01aa02bc2ba83410cea1a342a18589032e0f7c8e8863b128612c431291070a620b6425c85750c7e112c5ab461781aa02bc2a185750b1212c429880ed0682189416c8ff323ee4b3c30b869885b30be42f782d88d331fc43f9896701a625ba30bc6250d1a065c1ef91d10c76441c2f7896f08970eac28c40ed81da03540578575068214c42a185890896185c89692c9168a4b844d94617939a138496d444b8d1a056429885430aea162425883df23a218ec30b912d08424b34410850f0ef61e043b68ff52002112c031818506c225d42708b648c2f065c2588575139a0eac27093c119922ee4315851881db02bc2ba83410ade13bc7f992cf13b20eac23880ed13664a1c28440ed815e03541a089d90cea1a342a185750b1212c40dc819707be474431d85190c56261c1da80ed132e035c6ef45198ade2c6c355850f0fba1db480044b98ade10842f68108868314641a080af01aa15bc29884ef0a8615d42c482950cea1a64975862509721a748b8921308e21a0c61584dd184d12e634c92eb0c4a12e4079856f0a6202bc2ba80d50a860a540dc8c1926ea1a0c96791a5163620746318139032a064c19580cf25b203a418f8dd4897315bc06a80af0a8615d42c484b1052a065c30b8b1b0ede143c3418c27259e12e461546998a62035405785430aea1624258829518621a0c303869518d21f3430bc1970a623f7c6fd9253091e04e40e94519852a02bc06a83410cea1a340ac85310a8615d42c484b11a1a39cc2948361086207dc28c818f271a1f3434986950a264c6430b92eb0bde2d249678b4c8c2f2d4c656912d09ba326a28ccd0d26ea2cec6348451094f17bc7534341894e0d0428c90472766308a28cc341094e19d499283ab1d060ed49d98b90894f02bc06a86750d1a05642a185750b120a547398d0d06c214a40fb84a70bfe3a9c28c85f30bda411c5a24519a08e2cf42f78c74894f10c42b785310a86162425892cf08a605fc09c84ff234a1dec3bf851301de1db43f190710f9e320c189c3ab261107de686868d01e6065c35183df0aca474430b84a70936373428c8479076a0274189922a815f07dc38f80af02a24e7c6068341878a0d02057c0af03ee1a6438f40af815e07dc38f8973272e02bc0fb871f052a1bfc174904717d51bfe37f8c730842208495b904d0f0925ce4b982e9181925ce9a8897318192086298856f09f50d060a886830a6215bc8d283410d2902be05781f70e3e265434c8151273e303234cc0f30d323ef45ee93a305d220824cac0af03ee1c7c07985311f7a1a6427982e905fa304a34cc5130d064e8a16cd1090d3102be057871f05b2411c64346ff8dfe141c8e542d9815e07dc38f80d5052a0b624b9c3c712e642aa37fc3c113290b662b78531208e0b645a186ff027227845f542d9a56e0b62057c0d50e3e07dc05789a523ee2d9a4d2d39b05b30bdc1f989a50e8a141c16c49e1a34a0ba428990aa934b0bdc1f984f30e8a144c16cc793273e1a4c2f78c12815f03540fb871f052a0b644d291f7015d2696079820b05ee0c4433a8f2885b30f7c34691d101aa0d8416c80af86e21c7c0fb80d502ca2db40578b2a85b318ec0fb871f05b20f1c4d290a31825272e3a583ab07e926962688c1285b307dc38f82f70ade14c4279851305b126568e589738a2613ca410c50709e51e3614b93428eb317bc03d471f852a1c7c61781510d0615cc0fb8cb125e248dc3e587cd01de1cb483a8bf7019a0f3c0e29059067d1c7e06a81590e3e151414a8759272a319a3acc57310a61f743468cb10cea13bc85b8471195644bc3668d2a8e3f0a540fb8c99099615cc6588421021217b465b467b8d1a145e1ef91d086831f2c3eb872d0e960cfc19583ee83ef0a540fb89bf13b614c428b89730cf6269434183c502a21cdc3e5872d068207e44ca467b852a07dc28b897313b619ec9ca89b08cf714c49c687cd239a278228bc1f713b614c4277857301aa19ec2a28295137e15ec0438517134a1a0c0a886950e761f2c20f8787086211a42f3933313c1145e28b90471361042629d81088cf707dc4e5867b12e644b44ed467b83ee272c29d8295137e03544ed92c91362145c41089a48a2f0d841ef89950cea0f1c7b0418382b20d840c141f783ee1d6219ac683103907de06a82950cf604e40a285170a8a)) (q (ReplayFast.packedGroup 6 0x4e45028a7114da43b47ef87cd07aa47345b4840b01322802502c56d0a6e01ec31284cd0b024b543cd8793239a1cdc502933914710cce18a833296c715b429b807b0c4a13342c090970f31286e0dd84ad11062d641d98eb70cea18d450d8a71142e0ebc3138f8e943701ec31284cd1f1e4b541d78a1a96b3220c25681bb16b2296c5b18a52975742cc4d04b638272133494d8a5696b315b429b876b091e294c5ac9234910714dc256888307662d1409c8eb7035a19d405f8e731d0602641978971a0163862441c56d07ee1e6483a8fdf0a6e12b40dd866f168a04e43b5848f246a3282256cb63110612b4537488396c6220c2568970945315840d949718ada291442989710fce1e0c1ec867514da43b409c8eb7142e29c431a862714523e525b4c30714e247345004b63895a14fc5b18c7b217e337a14dc3cd0c860a6a5b2c14b1f9a06f25b1c883095a15b41fb879920ea14fc5a281391d6e214c5cc8c7d13b30ebc4ec4883895a06ec4418a5296b715c49d74883837612b465181bb18c215b485683f6895b03548f685370ae606ec03d84cd0b021e6483a888325fa0edc182879b0f262d6c42984ad0d292d6e6f5835d10a647344ff48838a6e15cc26685810f3241d43b2862511062d125acc7e7216616045abc4cd00f5035633a80d496a715b48414b4d896a318a5a4cc450e1e337a5a2c56d266d28a61e68a28967714ec5d542478fc61aaa121c08106060614123824302ae47ba58dc3c502a2435253ac23d1d11296601f809f052e4a4c12e4a47878e2f4a51bd34d0f3128ce3a583f0945718ac3128b9094330e6c0d64a158df64112509c63b0cf5278609c921093b3189c355470780b6039a0dfc707037d26ee25991ba934b3fbc49b82eb1291268629b885a932b17cc349458f8d2615c429d87cd0fa63f7c7fa858f221604e4031817e930f31144e98ce519be1a0c30385310ae2469463d881d02721dac3138bbe92e325c451b49738e7610f48ea49718c0e29124b7c75f0d2525ae3f187930bd525a62b890a092cf15c49a948718bfe3daa3b8c77109311fc63f88cc10be62d823f8c5ef0bda2d5214ac2fd019e4b0a0ddc2950376411c3b383c7078a1fc242ec54f0a8e053a42dc56d0b051fce2b687d68fe32f9c1f3939517b11f5e29b92308f9f0f1c17590d4875342d43eb41f7827e456a0ddc1bb0ece0f1c823829517cd06ee3b383c5078e0eac14a83e70cea3a0c73981bb0a860ea46048575076a07dc2c447758eea0fd20fbc6351d5a189c4c18b8b02b20d840fb47758e961e121d4cc09278245cc31a8ead0c4e2e2c5d885ed075106ee33a8e7307563a0c351876707760a541f383690d1a47443ba81970aea0ed4686863525723ab46e686270376285c8398bbc8eeb33844f48a708ecf0eac1f787450f262c6482146ff8c760bcc94e44a18d1a05648e884a10a51152631580b10a9218f234cc5730d5e153c2424681878a4c9a31fc2fd1315185e28387668a330f1c87744518eea1d221d4ce731d4e0d842ff4341878e288a14ac675015e03b61f3857d01ab1b3475940d38a6e47e2057c0ed01a602bc06a8295068231942a185730c0e214c61687e70fc632cc0ac87610f2617ac5a791f706c2325c854818486830a5407680d301aa02bc2a185750b1219d42b9834109c613849e08c97195232cc247853b0bda18949dc9234868303b414a80d3032e035405785430aea162425881b9137a0d0461686830752325c29d86950f9a1f4c83a87c319664c242f68625073619a41768680875326f42ba92cf196632a431293050e4a2fd21a0c0ed01a60a5406a80af0a8615d42c481590682325c65984e70d1a0f7c2f6862523a2128432585291d4e4e94693434182b226f42a185750b1247dc6598b4f06221a3417d85ef1a22114479f42458606091216cc3c5184503b61a080ed01a602bc2ba82d90a320ea499a903f25c90ea630b82f30c520ea499985ed264e0f1461c4617a07e2ed228cc2d9068203b406980af18aa333c2b983ab0d06181c29d881d19124f049b542d981da034c16c45178a764e9a24dc3ab264d0d0606980af0aea3fcc07682d985b24ec417e82eb13250b664388c5481db02bc06a854301da034c16c834125c2277481f89c886830b64057857501aa150c07680d30b120d0427089dd0c7e4cca1a0c0ed01aa02bc2a185750b1217fc06984b109ce0d0424d93330a1b17b45ac449b8cea32245b48ced199e14242f9857308e21f7469190b686831a341ef93c123a218ec1a093150c4a19943df844ba0ea0c4a1a0c6350cea2da4667936b0be63eb216cc0d5015e0cf434680ed02b2150c2ba858901e6139c16c83611a0e06040c2852902861f8424d85650d723f4482442d981a60b649d9904719110b6606a80af0a8615d42c4829502b219d40fb40ed81aa02bc2ba91f71fe6034c076897105ee2772076c0d5015e15d48fb92cf01a60b64076850d1682322417bc5ef26650b6614a80d5015e150c2ba858902b219d48fb81f78d1a34340fb852881db2d8c67682f72761034e14a80af01aa034c1a0856f0a62150c2ba8589096203b422584e30a2e12e4613862524061a0c16c93748a2f30c49718c9a889715bc29889c1133a480c312868313560b660cb8b1a81db0a5405780d501a619d41a0856f09de150c2ba8589096203b427184e125c2) (ReplayFast.packedGroup 6 0x1e2a1cbc197072d24261388e34910702bc50b487185123942410d32b145e0b7450f473f8f6a0fc2390c73f0e2d1c7e0578b5e8e13474c3a447038086402a348c125025a137c0784495824a04b406484b1092919061e28a468b1f14c4381450d815e297a256c6591cd511ee4fe80d7140510f675086bf1d0d0b5e0f081df071d0796021923280ff01fc0dd857b03ca0b5c5298ca10a8613bc2989173192632942f6843d1852054434186910f961e1c2198c9f09c244e221ecca50bda150c0ac91390a8612c4270858f193d0bbe17785ea86631a341ef91d106b6453c1cc42ef8f9a41d498442d783ca15f405742ab82a20f3c82541bd8eee1c240de429b897a10cc06b829a80ff06ec03f89e9015e328203fc57d00fd07960f281bb00fe1c7c25682ab05ae471c810813902b22d2216bc909121603cc1af8b4902724d041cd8986855707940dd807f0e3e12b465f82ab19be19d467285ed05ae31ec1d9936d060e21c216bc5710a761a741d288531b721f8c09c8793237226545af42ab8a7607940dd807f0e3e12b42bd835f06c631145af868302a22cec2f987d30f86337c5a484ef0ae21cec09c91d51d6e339421e8bbf0c4e0bbc33441e58376281403fc2ab095a06ec03f81e50a8a020c16b8821167a020c2a283b306be0d8c50d92f90d0622b49a08139028a311c94d87290982310216bc4ad03ca020c2a2807f05560ecc2b681bb05ae241c4829341028a1ca466c8331204214940ac92f7188612c444143318ada0d7c62186830fae130467042d7876615b429b8b570b021e643cd90750f2648d416b8737204205644b942d78a6e16043cd879306be0d8c3eb8683166617ac03d41e5895a01fc33a82ab076615b429b81bb06620b5c0f2847b0c8230d4286858125361e6c09c87932372265459846418d0619049088f5d02720ebc75b8bb08a1b30d42698c4688f74ce42ff87f11ed507961d9835f06c611ec1b186830c8248445aa81391d6e06b45d880bf075e07948058edc88f730d4598899517561f5216bc6750ada14dc7f0847b05ae2d5c2c0929b0e421e6c09c87931d6e1cdc5c442d7a672437c18282d700f617fc7ff863526bd11ee2b685371fc20d7c5ab929b0e421f5c09c86831d6e2e22198c4ad00fe0aac1d993870cea15b429b857b066232f42868b0f18861a0c0a887370fae345c23d8f62961f32f42b6933921be0b6c1828ce10fe24b043138bbc8a1b15b41af8c430d061f5c2698ce0866312b403f867505560ecc2b6853703760cc42868b570b021e643cd90750f2648d439b8973971a0c149b6450da672437c182807b0bfe18d4312850d1f590cc62b6853706be0d8c5ab85810fae1e6c341879318722654599407f855612b40dd807f0a8a020c1988973161e2cf68e3902102720514292933d25352c3e2a2856d0a6e0d7c50d8683183a1a741d288531b721f9c3f181390f061e4c89f817e943715142b6853724221cec3eb8139083e12c48794973866220865ab92d5098f189403d4331898e0d7c1988b58898f020c2a2856d0a6e471c81081450a4a056497b84b114350cc62b6853706be0d8c198860710a62ccc3f18793239a01ea198c35f183e1a0c6ae807a80ff0aac2b68537095a131c33a807f104225cc198464189de15b429b857b0c8125ce2b6853712e61a741d288531b721f9c3f1813921661e4c8dc857f132a2d824b9c56d0a6e25cc2c0929b0f3604e43c991b9132a2cfa4b9c4d318f90cc66368b0f0d3a0e944298db90fc604e439383d91d6e46e48248bb116aa0c540f28330904315b41af8363161e208460e897311052086303885310422cc24b9c4ef0ada14dc2bd8c1d167e1a0c0a885f312e52c3e6368607186901fe2b685371fc24d2446288c316d201fc1828eb7018604e40a1929b096212d40968c6f161e04a203fcb97246a1f9c3c190ed027205f48dc807f167a402c9a74b6986be306c34186070e6e48dc3e6813920ea3adc91a8b96898f15b42638cbd18f2214c3f390b30afe33825accc430c0e31e2263c2ab0ada14dc25684c716b216043cc879b20ea1e4c42992350e6e2e6c60f8305076e37aa5acc1bb16ad131e2b6853706be4b942638a1b8b021f5c3cc868320ea214c60f42ab895a06ec1558139028a286c5ac929b16d21514041872916ae327c2608ca496d32d5c64984d319492c3e06d8b0e96b315b429b8ca116b2325c2a280830e5232a425a85810f361e4c39b8c2d23ee2d3c2f58cb296b315b429b84c70b021e6c3c98737272a30b250dc56d14364a6c876877f0fc6214c5ab8c60943715b429b8c651942214c3f390b30b0212c426384b5192e32a42a2808323790aae0dd82ab0ed6123c33a8a1b0d9a329431a86271f61190634181510e6e1f5c39d847b8f9610f43c342d796ae1c82155c4ad03762d6416b82ab08f631843038c28855719d404190f7238e4bcc3668153055637fa16bc56d0c820b5c23d8c6119262d2c42988218be64cc223dc4ef0ada14dc7f08c5f10a64e343ee87e70f3242dc3c1858108f620825acc56d0a6e3194650860710a630b43f382d7216642f464b4a3990a6306250dc76b091e1b3431a8f6891071a0c3eb44ad8376220c38f8a6f0376220c38f84ad1436337c09f866f16923f7c99c87cd16be17ac6724a1b8376220c502c71f1945220e25681bb0a6e220c5ac83b31436))) (q (q (ReplayFast.packedGroup 6 0x1ccc5b7457781820d8c8238173060a020c09283b7028a1acc7fc8cc88487451481e40c181063f8c0a9904702ae090c97c80c10a8a15da121c08302fa04e47f1815902ae14940a48f6d05c2411c1828545048607ac0f492590e524bdc0a084e301860edc33c8fe50366179c205856720360eec3548b0b19e2339c60a8cfb203e323a354c6a9160602bc66f46a98a6213fc502877f0d061f8c4298c2085c3030c3688083060a02647f1815702923db42a29047025a137c1708537060a04b42588125019205f480d8701076e19e40a2904d1fca06cc205861f0ace0eec2c087970f3203bc83a81c50aa61aa2380c53702720edc33c81451fca06cc2b385810f3241d494d885315a50b8604c817d02724b84182901b05c22b645868afb160e1a74296862522c10b860ab81490ada0c1480d812d09620494064817d02720edc33c8145209a102c30f83bb204a1c0464282e118a11c0638082e1031e31249c78be08e03322c63f8bef0a5a4e3c2a991608da3411c041854525f21b440a98157018215de18281251d6e0edc0a2904f2295140623884ef24290b8634e8577031e3fbc38080ef0f2e1604882850119c60b84677502599f232446798ce9161a13bc8828471216e1e5a368c0830a8a05fc0a292f9208e020c18285450da2409494b84690872030c1db914b024a413e0518cc8a04b411c359c0830a8a05fc18280c30d6649c40a181252042028c812504d860a030c938914b01460492825ca950c4a2a3a368c6d10b8616f435946d1885e1b448a286b28da3020c182854502fe496482380c3076e050c0928cc90bf6028c3685047860a076c0ef80c3076e0ac236cc6830db1410e46888b71256181c42350338a6e47ca810c6d5085e170c234501f831e4e3a80dc3b126d9400e7b48fffa40e042a7b8cf711c113ff61f0819d23163f4c293918103a13fde80d82b720153bae1738eea8aff14dc2f6911b0afd3fce3f390b322090c8633583209fdf063c0a883cb03893f9e025802701ea01ba7f0c5b30ba6111c32d85f49fb716d43a684230ea21c527e6ce0b04ca38d27e5d2690086406c21782b70b2a3de605182608c7f18fc5ef4cbf9ef232fa226c5070a2211327e1c19d0d4642ec8c083949f7b3d249bd8f5c9f5b06445b4447d828a11f22c3c5370b0d3e5601c81f29f0b06440e64f799ef23e1413c827b1b653e167bc8da9050a44327bcc287051209f46d34cbf9ef232fc6cc828b221932fe1408cbe9ef33b2c6ce827f1db13dc6722821b1cd9186e30d825a9edb05547f14f698ad6133c2c24f658af215ac8e14f5989ae47927a2c3c321490aae34182aa9e7f064448d83b31e953ca634686c899db038496385590aba12ac29281c88bfb16f42fe41bd898612643cb8ced0379073e0aa81ce9e4b1a8c3604ee986923ba278ec0270b66120c781c44508453ba6111820096fb0ef47e54b7997022df45bd92eb22e62de24bcc3e716f625e45c08edd8c6a0c3c31282fd1ca12dce17e90c323f521a6309902c8db314dc93340158a6e005450686d91689005676e801516e621a43038b7490d33b7400a8b730d062df443481391a4521a676e83b316fa15b400a8b730d0614dc435886916f63f845bc934112f2133c3eb4edd8376123a207c185081601541138204802b0594506815906be00548208b7f0ada14dc5c08edd16fa19d47718b750d3a214c6dc87e70272103a771c3b31d053b761cd8825027234245be401587b200543658b7f0ada2e043518b75141a0d7c82481591fa2214c0a187e7081f060485985450afe2de200ac3d9141a05641af868d06b2412436385e11fa200540a1820502fa089c207440d8d96103224cc76d01de12620dec5850b0e151c0de4dff8ada16120e1c3c717dd07060e18797038137ee84683689bd712dc98f4ddf8a5a494259fc52d167d375629b935089fb14bc27e4db78a8a4b6230ec61d2701366e26291b690cf106c433497f8a7e25fa6aec52f22e9355629f91889a5705348904d238a62490a68dc2d7210d345e2b992b2999b15b4856885a981748b43cc4503819e033460541c1819e130c66685870a96151c28181c10e0a4d9a0dec507037933b62a58584837b033c0de849699d70eac1f84a3394661e8a669c4c303853336261858503861e5a664c2b720360ac2620c3af188132fe1418d9a99632ea484e85849957008c0088146992f13e427b8322989b14e48fc4c418c4e1aba617c539168930ae00c801f0836039c25541c38eda03bc06781c3038214448634c0d8296070a5fbc53910b52f9e17489a697bb14dc9284bd99eca11147b64bd38a8a4a923c6c03f0f191fae07787650fd52f1e29b9100976b0f3460c451f8d46065c1ca8ffd0e26147c8e84bab90a631825d3c2e502192e6e315848a971b0f1c3b34b59873e2d625c4c2fd05d22fb25b4c4f523b92d7e0a591ca96b30b741f84b5789b2161a26ac4d5136e136464d45df8bbe1932331c5ed0cc5135626a84d313812d564298c6496933f743574b3f8ad213ea320c3c10c812cf617e82f117212cce3b680ef0aa6153c8d74499819e1262310c5370c42216a598c33f16230f3c4c9486f8b0e1e6483a8b0e893321bc2888498961f15b44294a47831e03345d34a1b96221a4a4cad105209e2652502d1db09fd261e29b8569249a17aa4b9c581209e17aa3c5c569027e) (ReplayFast.packedGroup 6 0x60c21f814923ae30a2382c5ff047a08fc0be4699992602bc56d463f994e32e464e86250c7e32d427dc5730a5e10846f184fb015a1e043bf81ad0ed21f8c1cd86988c7f15cc09c8cb50a5e467a06cc1550391020619e86cb0102036415a870481b3036404089db067a1b2c2be875b0e721f6431f872e8fb332940578ae28eb706440aa919325e604e439c875b194a30c465985731ea51d6e3ad868324222fd4176840e8eb726741768bd48e0b036404089db067a1b2c2a185751eca139c07287050e73270c65c82ed17f51c1606c8f65067a139c04089db0d9615d42be84270e0a1cbe4dc82ed17e51c162be833d1eca15d4365808101b2139c21389db0c7f02bc4aa82ed155903960c8915302aa072407186bd0d72127c072930309f241f401281af006a05fa213cca5015e2b8c892819122a605540e4919318d21ae424f8c31062e19d464b8d1281b302044ed833d0d96150c2ba8f650afa45cc15a80d9168a45cc7b284e109620be46538c9d195e18942b98471086632d429784210eb6195c3ec42f980fe2b7456d92eb15c10ad646b88ed11b623a497588e081033d94258889d0102166c0ed81df0b520be48b9862f056a2214439887910ea12e444042b581860ad217cc08113b60be417e82eb0fe902064ed808105f20bf41758427224a06448a991930776262c4c6814f1331109e4ed808105f20bf41758383037625421c1c2eb05fa266217cc9db05f244940c8915323260eec1c18427029e185e60b82e913c5109e5c489b287072f9c31f414f8d3a0eac18b8683029d0be64ed86b505d22dea0a7c2f90a96053c3ef87dd0a0e45a217cc68307061cbc30b8738848b212c0dd892e810322744ed833d0d96150c2ba8f650afa45cc27080d9010101260619173002205140f48049048a109a040c2f925c202045e480c3266a2dfc3828b0d15ae2b1c57c8aef0d0615cc29d87de8e0b0494064807f19d232446798cd718ba3fbc23884330e0a12525e4c97905d62e065e881bb15492dfe32082eb16fe2ae45598aaf25d62ac25bfc07f17c22fbc90c818f1ed90be65bf82eb05f22a2403f8b2c96ff2dec1718b7881b306448a980d90d722da244ec9db1eca150c16e82f305e22dfc44e889f01b2265a5bfc9db05e60b745bdcc1703762ada5bccb7103762a525a2cca515c602bc65c46b593c606ec4af41d3832e074a2e0cca1015e2b821aac5650d6a1ae47e88354848b164c2e082449663255405789b88d934bfc3644b1187562aa631293268093012472040a58aca029407549df9b0203d469b46418c8211e455d83bf155111e61de83c315550b661e082d8813b1adc04e84790ac90cb61968ed693bb02bc3f849db8cea39522efc5df1c09185613b8eb88bbf38bc1378d8089432f8c55683cb17a912760ac868d07be19ec25085290c2a177a1f2c15902aa0f9223cc615093a11e224fc1c7093d25e64bc8b7e93a31f347ef866e92f32e0c5bc8b8116f6189431a89791d5e1b2c24749c99392498c9278efe93933b1c76c826b1d7926f66fa8df88f9308cc3e44255804a067c12a4029805207f48138fb4935f0a7c8f149a38b720a2422b495b82aa4ad24a2c62b0c4a2f223cfc03d02bd103e79489bd135e103c1ea8b15134619d47cb8f731bf64364588895a881f3ca44de840f0d96276a207c9df0a6e103c4d1868326161cb44d78f29137a0ecc20789a30f3e43644ad815113be1a0c1ea91f5062a2cc23cfc79f13be103c4d18945029a4d123cfc9af1e5226f41d981390f3e277a207c9df135e3ca44de9363080a103c3cfcf17035a15d405689db16c62742207c9af210a256c207894502721e7a207c9df0cea3ca44de89af02b20d7c1e883b3081619ec34689dd06b217842078545139217b475382290bfd1e7e4ef853f135e3ca44de8b450f3e276a810c4cd0b093fe67ee9198935f3fe44ad89af13be49b44ef80af13a13fe67fc8f2907ae26f27fcc9af1ff2256c4d1860713bd3fe64d789a31e5226f487c8ff88e131c241f8501b8ada14e484885829e53277c794895b094606448c989a3203626bc8928945094648a44ed499387420efc1f744a393be128c4ad89930ecd404e1e28766894715d486b89dd032240844d781e79f920f8435185210a4e3e1495c86c8839f150c0b0868d07c6464c84c81cf03ce157c2c485290946404a810c9d11a2e1fa43a58b7d1345407e2b685390e122df280dc9a31ff3276c36c89de9fc70bac1df83f08e7b1a7439e4f6d8d3a0c5c1d2873c93270f1c4c94f658a8644e2794c1bb13bd0f761ee91529b6f4c6c68b4cf1896a46647b2879696ef104c5bb4ced8bba4062664c4810886108a399c3450405136e32884da8e5336ec70682cb1c05136e24884da8e370cb470c470186f239dc1b9837d1c690de61b983791c6d1b46723820d1c411ace07c8d808d53481491c828b04ea365a048c17b08c2024222dc45b0bfd1a4638b871b000b07ec00282508aef0584794856303a1115629e90e885c304fc82f866e8487138467640c181061514182904701820d8c17090d90762030c09284550d22002402e81570d66090c94b846888ab002c82742e18186020c182812d09c6049406480c106c64be41af82e1208e15142bb911d1b6e43c40bf81530d521154810800b0d21115622a82010f41115622a82430092479c15a46a99526)) (q (ReplayFast.packedGroup 6 0xcf42ba8f650a8602c4273815322a6073c07283bb029e22b20a9caf915ea259c57340b1814a01e40588af915ea14c42b888530fbe1f8c3418793158217ac8fb8a8e8163024c1d580790092020416d833d0d96454c0aa81cf07764bcc1f6814f02721d0c6218fdf21d902960dd809280f30cf42be80af0092024c0408f650d96150c2ba80a509ba0c4433a82db09620c3c03c81d30212060c0ac815307ca02c418f86411ec208bc770418382fe08ec0c0410982aa417411d817e80f319d416d84b10272051421480790162454c0aa80e51fda0eec35c849f0b3616a431781091a4e3474312842111f9042647b891f0bda0eac4b740b181620be203cc143028a056434692a506c24bec0c287e100f2089c012847706ae0d6478d8355070e13dc19240b18d0648441d58b05156618941e19326814b0cf47b285750d96020404980490afa02bc0588183014a1a0c2588109056a02b416c4109867a3d942ba86cb0102024c024857d015e02c40c180a50c4a0b6c08491530776126a052c683066e139c25880a5224a454c1dd92f3027248dc0a78c8883070bdc19e86cb0102024c02480b11eca139c2b98183224a06448c98c55184614c41d0869d25e60cc609c8db883070bdc0248f65067a139c2be80af01021b2c0c18ac685ef0204049804901623d94273857d015e0b6c19884a306662b0c8fb82f715210cce0c88fed23262f6c064932118950cc6312856f0a62150c0408093009202c47b284e705b612c433a83ab066220749ac867d1a4e3e3c29481a508a643c2198c62506260eac15a87e70fca4c9c33e87830f860eec8768665027218ec36440b18afa02bc16d815502b202c49d88ac6816305547b2857d015e12c42ba80a5016202b41988afd0c4a15cc238848b0ed21f9418943318d060b662b7862525e2425c3e640a58d061ad457f8b0508e214c42b792110fbe029409c8ad703a62e02058c1550afa02bc16d80b10c4a04261d5932707862aca058c68305690126049808105b63d94258833d0d96150c2ba811b0242048c8b984e1236202c40a48159009201fc08482f90d060b6217ccac3157e12e456342d980fe0b6457792d716090b6603f82b515d6189428b42b58a6215bc3129211103a04e450c410995ce2bcc57a8af9158214ec2f684330af213bc8eb40498a860cf436585751eca12c40408093024645cc270811b236202c40ac815702420b6c15a8ce915f6243c4888c49078a04241d58139264e390487d862700922f0a15ac15905b60b6409c814502e610a433a82b519ae33e42108f62856b189415a8b0719de315c1e283ab07da1d043b682f8856b0ad45788c3f07561a0216cc2db035e06b40c4819707360b6416d842706622c1c62b83331915109e5808c51190a0cce1e28db6866313bc2b9857908e20cc43c483330d3a2b62199c76d08e213bc2b990b727222fba198c5730c4a1d8c3ee84851a2e108463b42d999e62c3467c8c9105b211c42b984ef216e4312058c2db02fe04e4058833119ae33a467c83ab0eea13f2198c10905b618942b984271996334457883ab08e213bc8b886ab264e31dc3f183c5032e1a8c3938c3f06660cc2213c62505b60ad45838cef07560be43b787770eda41d43a587bd1a2e0fb43328c8b078a18ec33d8c5685f34e4460842b58ae613f48b6877f0a9e1f8c1d586ae8213330c67183ab243214bc6dc84ff0d3a1dfc63f87e3266a27645e140b180fe02c40848ae715ea17b450d90ec82130b6c312844b0f7e19a433285ed15d2190c55740b195f22bbc58292d7225a1a0c5bc92e1158d024e0408f6509620cf4365857d0126046c8b991b10c7e0be43ec409381023d94258833d0d96150c2ba857d0212137404980b11386329c65c8caf196a4864312847109de029424781d318d645c4572819102aa464c97940b18afa150c19e8f650aea1b2c040810909ba024c25880b1015e060c979815515be255455e84710b8214c42b98683014a1f7c24781d31595060e8fb83108163150c33a81090afa0cf47b285750d96020426e8093194a32842988571016230a40ac91f702fe117c2538b4a81631a0c39b87df0f9a318483a843e81270b6c2588139012602c40c18ca5194217bc29890ed16963f7c8fb87cd0e6e30a20c1c0af056a109c2388182884f32b456f8ca90c4a449441a869d18c50ad64e08955081e189489288350d3a26aa0c1c2db03061f9c3f287830f8643b46598b370701060e2b98183224a06445aa91930a6243b451c8fdf0d0643920c1c573015e1f642e08625261214c4429839b24962b2c056907e8163270c6538cb9195e4864058885318d64494572850326422fea058c7e50f860e043218bfa814b48d405891291735024e33a82db0962024c0c189c3194e32e46578ae50c4a033c3928bfa812706448a981551fda1af435c8311010e061411e8d25012602920c1c1390fb21704298818324a61e0431292bc830714c42b890ed140a3f7c34187cd185247348fb8b4a8213150c19e86cb01020b6c7b284b10aea15f427382b501ca18fc21386990bda042429d81390b8212e42b890ed140a1e043bf86830f861f8c614866714262eaa084c5430aea0cf43658f65096218fc2be86990bda020433a85c109de14c425c8add0ae215ec08487050306018c6ae87e3175610fe4ec81d3091d060e6b9817f21f6) (ReplayFast.packedGroup 6 0x44c383830907ae49fa097c49d04ee182413581d70af6174c09d81cf1a66085c18c863f1976093416482c5025d073e2bd849d04ee35ec03884e704c6047427f8e08827715ec24e82771af6139c04bc0310a9901c6273849d04ee15ec038802b0062164404b826b046207f204bc26b067e34da038c49d04d615ec03885d30a2a01c42e9847f0af601c42e9809680e31274135857b00e20ad428a8071056a127413b8263027608846be8dbd007e159209dc57b00e20ad404bce01044a150a038c20b0632139c2db8413093a09dc13581d70af6025c65d84f10f5a1ebc3d887510dbe10940e78415009601c4367813b0a3e08842c8cd7b0a9b06946f2451f9afa06946f341cf893a09ac0e744f1841616dc13185f50c52108c3ab86e109e214567028e1d04463912278c20b082a012c03780f308fe125e70d8407061d11fe11782211c3d105620a8d35044234ca20ac2270462380218cc5b70e2a147c38b42b584160c6431f849d04ee09ac2bd826303fa0ad419fce05046a391218cc20b093a09dc304826b03ae15ec131824d058e0b24162812f03fa073c15ac2311af636ec01a811d233507f66998d37045e34ea097c5b70826013419f87ad0f5e1ec43d585910d9e1d4436f81fd09e2332415a842500e201bc0a683190d0a18a423f85330276042c37386ed0eda04bc24b854d082a145219fc04d0b6e104c2fb85f51fc218a415a8b770e9e1d5c33f87ab0d9e1b840fe807100de053418c810b067e1cc437544e7893a09ac13a857b0c3e098c28b84cb1c8e00fc273820b046208cc1108d3d1cfa388431f82c71b8e159604d85648c7f174c222802b0b6e3f6c3a6862924dd139e30f857b09ce145a307c03f0c17098c80544e784c6480426544a384c63fa224ec57b1c061274273857b1c06098c80b8e3e893b098c2bd8e030c3e1274251849a8b87170c5d145e984760c222e0c05302ea02222bdc2710cea38fa2b2c113018d150e70482711c65147e3a88791084618a42fa44cb899636146bf82751b1d145e7018e1504ea382a283c507050e2422283ce3d04da39fa281c23b02ee0dba27fc403061113de71d82731cf9139e1178e328997132c71e82731cfd132e14582771c6906ae13184a70356073c25c84e704d238fc2e484ca89cf06ac0e784b9094e17241318d93099737bc31b44b9897235fc1328d7a897309ec1348e02839f06ac2538e2f1b02098c1378e050b9218dc6f78e548357129c13184b9099613dc0e781ab0346139c3078636839f073c1338fcc89ef34141328d0089cf171472a85c504ca3862265c4b904c6129c6818e2f1c0609e471a81ab0346183c31b85c51c7d12e60db84a784c6127424d849f094e38f41328e15007e497475644a784c609f41358e03094700fc92e8e3e893f098c24e849b1c5e39441388e05007e497472a449d893a0a0c13b8e2e893b38f41348e50893736046c7826b1afd11362268454890b037435844778a662d6a0e9c3c1031e074a237c1ad25fe10143614451a306022c01a81ae870f0e1c27e444b9c92101c73b443fa326158c8c8442785d20fc21f6cfed0032007c07543878ef61db44dd4359897e059a1abc43b0842132c6c591bf1d250be67ff858483a704fc1c8415f85f2057c36683ed134e30c462c83590f461d2c1ab8c23261a2e441da83ab1d09057e2ba838706ae308c0cb88b91176109c1da81d3036600f41f0815e884f15d41c383ed134e0d5c611819705f230c45c88b3d075a1a8c7e483e10a3a14842938f8523a216242b280c90c761294258846f189e0fd42288496870f0be41c38c3087db0be461883ed070f0e1c56343ed87da28f46238427027e3152213c3571846109c62c93c10486313c8b98c3d0ae628ac23884b322da3152213c3ed147a14e442d87991fbe19bc62a43ed85f2035602480d487cb10843158e94870f06ec62e4361a19e375a1accf69188d0d5e17c8c3106ae1fa43a5899317bd0d5e17c8c310a12311a1aac8530fba1f9c07790b320e2141c42d42f985f2311a1a8c1970a3e06ca17cc33305f22b1a199d0f90666311a17cc2f90afa0cce1f3807b18b90be60578c5c85ef418483f42d983c207741a842b58b6a3c0a129c19d0d460f841ca40058baa182c164800484a3080c9408b16839f38bc723826d1c0906162de862e83070bf48fd84d9257d055e1d08fe28213055c8ce4095877e2d62049c5ef225502061d083ad1741012603c80490126020416d83ab012a04240c29153077648641f693270e8641d4850818318fd0616040804901260eac03c809502122c3457d82db15b2189455c83bf264d04261d582db224a2bec58689610c4a1aac3f287e90f861d2c1c0863b0cf62b241f683c31571025604980790092020419e86cb021202520c1c625192102561d582db067a0c3c188820b030619d41318e830f4a0a4414f82a51d5a38fc70c8d930c12268c04a870b0e32094c2f48250830706e41d586b5136a275c0a9c3c11551042604983ab0092020419e86cb061e0ed4072c6751d0502c6745864f1d1901e605280790092024c040833d0d96150c2ba8f6501620c441d5912515f2065c33a8af50a6215c40728ac10d06484440e81390c4e074c55040e586c2346424e40b18162029403c804901020cf43658543159e31e40e78311183a042434189e08163029403c80490126))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33c0d2881500d6239c05288ee80d7033c0d2881509ea106c26181c1037a0f2c3cd88a70eba3bb4035854511b1069629f81a4887f021c2b288e70aee2164477820711d6488421f85ef11b2229c29d8433097a2cec3e98ff5254611222b2c0870aca081a21fc5a70b42193421f45658aca15de41d807f11dd15962bb88d925f2205447788e321ae237445384b50ac915de42c88ef097648f43cd8793167619f20ded10511c5021e1038087102a06f447388eb098223bc104c53710dd021e47583710b4e007c13080870ffa23bc29f85770cfe229c3418685029a224447788a70d06081c2d385a10032082432686808d0b23bc103922111ce13042b690328d03190c2bc8f5711b23c7c77c8d21086612f416386f10ee10a6e0c7829a8cff23bc04387fd21ae01fc41d4577810e1ff447782070b4e16842f688d92442239c26088e311ba15a488284710f2e1db42b288a7112219343d99245107603241f185768acb2e1c882408791d6021c0de881511de1a7447188dd0c4a4ea20dec07911dd021e4758207010e190c448408791d623bc4738207098a03cc20c841b11c644143cb879b0f3a1db43ae87c30aca23640de8815010e15142748464837b081c47788eb098a239c47191050f361e4c0de883b1f8a19f686b88a68acb131429d85ed08661592322c067112203445d3433387ae0cca1bcce7706f2397231fd2ab0d510fb60aa83ec8c531ed41f745e182c20fb2198c8031a2e1ffa103c919040e237c19888410bc2232486b88b1029f0ef40a745e18bee1782198c3311036081c46f85e1261e23242fbc6a30aea065c5b445e98a660eac5ad45e192322454198881b0f16244a2e7d2f10f9a41d44b443318662012448a43319232081c46f81bb1082454c10388df037621041f090d7119222c41d0869d0d061f12103c2070132218448c85ab0b3219c42d385a11206245c31785fb0c4a4ac2103c207066224541d985cf0272240c0d685ab0b3219c42d3891726da18bc26686251f4a048427445cf92260cc468489148663105c103c913004616ac19288c90b420064246833111620c5c7a4809910c2081c77781f9112d0cc648c8531004616ac19288c90ae21a741d285cf066212340088599065a403c1db8f5c865b3d241968df88b9f23241d2869d123214c41af8b5b1035145e11c8f948a0f141c28b45c389623b2447a45bb846a48ca2c8c56d1fe6214a2bdc57110a513de27b8d8c8acb366c885454d81ee34b22a1d1bf03fa06ba24dc72d0935147e1d789c88a2b1a9c12e85a5064513fe351839889e305341b0c0690a7a0d840b744e782964e7a25bc0690bda135c87187d30faa3fd437d844c893b2f440578bc0893705347e344598d06348a20bc6cb070a146c83c4415929e260c05789888613012420a8bb9082a2ec420a8309091e15f4312841708b22a7c1218bb3096e25e432182eb093619943df90751a2e2e5c24bc3e102d5116620b8415061201fc5dd4417882a189431a8309091e260417e8416882b0c2420a8459092d0cd62988334893712dc06487c712f1125e50b848f22e624d417e86350c4a28841fc90d706d227ea22cc4150612116223fc0c907763e1222cd1730c6a11644c1848f0afa3c9c175897888b345cc22c8edd091d116624782fd0afa2f0c0dd8aa121ae2e2c22c83c312f11166341853f09e5105650f8bc126962f421fcc1bb13cd0c2618485410d9641e2184c30921f22a7a184cbbb0afa02bc5d841c58296033418481c4867f2a9455385ed153d0c662978421096610cc834430d9cb241947324309939e3d62167c13f24150b360968125094a03c2165ce010436389a15ac2191c01093627c855f1e9508ee01b814683fb011421441ed82f205cc29441d7827e2f720d2c067031e2d9204bd0d1248101c604b8543012e01c42518e68812f01c424e827704d609d42bd861f04c6025c28b8e791c8e08bc8044097812e06946c48fd7201106965d181ed0b9e3f6204bc0971c0a06946bd41cf8a520d3c9ae41a5834a100c18741a58b66047408981211c22196c6998dbb088e0694700822508060c2a0d2c5d3042e17d49358cba812f025c0e78d7b1c26383c702806303ae08f420181a50e0a116487d41d788064c8a0e7c1fd1c9616ec6c04071893a09dc135857b04c6139c03881cf03ae07f46c085c31c9d07f611787c903da36320ebce051c26100c11e830a839f150c0388e6d093a09dc30f8263025e1f2424d412f84c6170a04bc1cf1c0a35ec699840304764a52038c4e7093a09dc135857b04c601c42228441025e025c0e7c1cf03da402c01c8d2c839f08bc11a8d36812f38146bd8d330806025c2f4412f8af61274097807109ce110422282771af6098c1358e05012e125a097c071088a139c24e826b1c8a26bc69d4097823a04846a0407189ce127413b826b0af601c404b8e0503da360204bc07109ce127404b827704c604bc0f6900b135e07bc0048d2d0b2608146be813b842e18fa097c27704c607b40978d8707f20c2a097c2c5059a0b2c6be8d91205635da04bc07109ce127413b857b04c635ec0978e01027636ec04b82cf0e52385c94083490a85025e2f381cf040a178404b41cf883e00240098055018e0484708846709022ff204bc0971c2e073c2408e1102420c320e7c5b70846174432786090e9e1e3c322413b8136) (ReplayFast.packedGroup 6 0xc9c25a81151d3d0f96043806b102623341eb919511490dee0e9808700d60dec1f28813086b1e2c46643e580d6074c1bd80870a6e081c0c888cd0ad20f94462923f0f361e4c8c983ed8e6e22921f2c1d3010e14041f6437b8afa0dde7e485270d9a4632193c8af1032465448341d380d620e41038377108e212c2608087064e0044011801f003219ec419868303a50c9e1038377108e212c26080870c7620fc19381d286ef01ac2fb883881af035c3fb432d8a723d148479158864f12d42b585050a1e16043b9900083831e8c377810681e30ba41e183f2814b17c48854087810e01ac46a80a5224a213a052c20700d6235445080a50b4e007c2d08019037203c4497864d0381029606480d712b6213a043c91100d6235404383271256081c25a856b105a14e4238808700d623549a387970f321e6c3d1876d0eca433c3a580a511de0ddc84288bd114249041e1813907de0e6c3b5832d035902961038539268e1e5c3b684b500d623540528376865b0cb44434377909e081c4509391125d02961e990db02d60324052863b21750cb60568b9a864f244420c85a70b324f048b988870c6e24041f28924810f021c03585f711a9021e00f801901d6021a052c56d22aa1e5c3b680a4810f021c427806b092e2352052cb951221021e043820700d623544958807105a065c26186a316d2159c0529154810f201c03588d5040e021c42780491256130c4929105014b1e5c24c8cd3142622f41e788a0810f01ac46a801f003203ac4ad406b814a0cb4495869d040e2444035818f124a13bc2968cf080d70294497869d065a24ac103891108e218942cc85a70c5e16ac03583710af2008c42783d7010e0f6c193882d0a724d1c492879920ea4bbc0d4837706f63d42104d0b322b102c60a381ac814b0294058818f065a0824493882716a60f3444f4209840e0824196808b01610db61b685ed0be621921b6c8ff0bde217a196c5ab0b3219c4350806a814b02c403585a10b32029433c83630bf64be4246832d0afa2774753432d80d6029433c836325f20d7c05881b906e2081c821832d0db222ca196c58f02be215c45584c11329029605881b900d6081c00f801901d20dc4052832503720dc4246904309760cb4198c0cf1b990cb62c8840e864b16ac011835f07b20c9482442d5819e12346e64295896a241a08ac01f0032045407540b180d602c487c82d48163081c058884710960826260820883a714dc2b685810f361e4c9788842816301ac00f801907ae021c1ed8f85016202640e9840b060e03aa0e9c5ab0b3219c41b88023064e00441db900f19560cb2058c06b2182149c1ed80b122621b1a058c5990b4217ec03581bd07b643040588371004616ac1eb832707ce1064008801903a602240a084eb138e0a547c98f9f1eaa0dcc43b83b71f0d0a563f8875910cd074e03581bd07b60dc401185ab07ae0c9c2d3801f04c201ac93888771e12101473741c18c86372a058c06b003e006428e8fed01d612340118011028e16641eb85a71d6e18bc43b8dfb1edd021e694806b887e0704043806b01620a5419881b906da2f4c0e9436d815e243417e80a516be2062198c29501e602c42f082d5907e212c2d385ab0b3219c43179216852b02c421f81c1010e0a5416a90d7108d0b5691085e10fdd0a56057890b24421ffa058c43f0382021c035820701620a54057890b244241ec3fc4295852a181c0af4295831e0f041d08294816310fc043806b0162057c45b92210ff20bf498988ae816310fc0e0808700d61a0c1de833101e602c44258927032215d41f688270a7e053424d86f2816301ac04381c1087e0cc407983bd0aca0bf43a28793219e0b54224854120f20fb42ba8fad0b4e166435b86b90c5e399c72480b114ea0db216ac4190836211c2a080491012445416a8434866315dc5be874320ea0cc49108d17121515de4019221124d159617e83f28a0314dc04185c3255a179c27a879b0f261a4a27ad199220a241a25dc4c30982200a0e9c91d00d6207c0e0853f03a6211a224c68316fa1d143c992f1123910fe0e0885100d50b560319186838301ac16a8207124a24bc49584c10382441216ac2d5009220b216ac06b010e45cc16a87dd0fd203bc3a590af109e17845be88bc85ab0e8449781a91221022e057890a810f01ac04386cd040e022c47f892709761a742b6923d05aa1e62045c207011624ac48084c1247a07063cc90751a2e2442045c69d07423d5c2468faf20b63532043c06b010e012440b89010a7e23e49878969107a1f8c86b87930e6e22aa043c06b040e10cc043808b048a12f40e0807f0bda210c976883e838315e4427892512221a742b98d17031e14020dec5a70b3218ba045c0490aea00440118fad0116070435c81bd0b1907062ba8fad0022008c7df851d227206f608a814725fd021e2ba801f0032021c7d680eb01173fb47c2851d0d7241e2043c049002200640458f57040e16ac00f859901d219c4043930f109e1fbc42580690bda35ca043c5ab0b3219c47ab87ed1012209c0678d631bc101ae47781bd11ce14dc103843f0ffa130c04388590ada16043d186ef00d6191440a406b887e0fb403541bd91de01e40438859087e1ff440a806711de0064008808900d616842cc90d711d617ec1b685ef1ac901ae21f87fd010e216447782071076)) (q (ReplayFast.packedGroup 6 0x38343228e8b2436361c13d82851c92193473b464584c60f5403886470c8a383414382890896361c38990508c8b0f543238e4900e2098c3318e7705161912331c3d50c9b101c748464780e2098c13e82831c1a19166c3809f04ba16545d1464187aa3a422f3c4d9230a3eea195c4d91ffe3eea186c07b16c10036186800d1ce640542f3400d801a0c367328e59061a0cac6f681e51ce517c61c79029072917962f293628bcf3994704832f1bd9146e28d8975099a25b228dc4d9099e2d82006ce73201a0034919437986f21c0428d83751c611796204923a8bc303847c2415582aa05fa0e0c1c1220909be2368ecb1e0209bc6d445df8786432a2eac3a90d2d125e32886591ca10f2632084970baa0f241e78aca8bab2ed455e45c3880a395a0a0c3e1028100be2db802f084516ee32787948b3b16746a08dc901f639322cec59d01fe0414697459d9a6e03f46e0458f9c9a35040808d8a8b1b009c2f24587899e30220cdc19b1b1515e68bc92550a5a14cc541457794de2a041778a068a5f26f49c18fbc858b3dec78c82c51de9146e3808e5a8a173dec7a7837d1e3114162668ff9035114064b58b0e89eb2d242c044eb89b21642274d31b0d5d136e18b8f46898f157c2ab81ae8987167480c44bb8976086c10c8cfe897733f410f8d0e846f08dc0f9423b82ee08ea25cc34924f5072e07e8481039512862ea804f0e42191a24dc2671b6509de24d82771b4209d46d34277851609dc77f449b9b523c041398f2e88db11b413d828304d23afa236c46d1b3a09946d2446d84d609f46cb44698a6645821c6c9cf175d0e2e00c801f01cd0e0629790f485eb0e341c541cb88da110c3a9877909b5060e25c85de8283067454e410d912a043444f8023114215d4967889925d6224a086c10d0b32227c44d8023083a106c0a084df095222542668ea10d761afc12787da8283224c08685990b4e227c011841d083618bc0a084a9095e046c7ab80e8828318ec44f889b112a46ac3ce87c309a618940c1410d913e008c20e841b021a225427681410951060e33188a0821b227c011841d0836007c00c810d01ce12bc44a81418c4a126a086c18307b6227c3fb810d05f6215417a886b05b60edc25d410d9142060c44d889f0fee13642c3879b0f461e743c986ef0f861fdc44f83810fee106400f80190192039c08683db07ae064403191530396222c0a08c0f101d0e06011841d083612bc31d83811129060e44d889f0fee136444884990986223c45085870f461e7437787c30d9a15b40dd84691062224c8c6851b030511a644f889b0fee136445085870f3a1f0c261888f0932008c20e841b0bda199c31d84a10951060e44d889509b2008c20c841d083618941c081830c76179c257905308d1130e450889b0fee126444f84d90046106420e841b0b0e1e8c3ce86ef0f86130c25584a9019218ec086866700c6179c2f684671125130e448889b0962161c3d1874b09320e741fa44a18962226c45085870f361e4c9ca888b0d064bc444c449b8c761fdc44d84d90ada126c3ce87c3253e21ac3cc90750cca0b6c24c82fb10aa12841d883d50977026420544a1913615b4447869d074a1aba24dc5851135126624c88eb11220bb43fe44998932227c174880289330bac17e87f6892f1904250448d87c23f0a00ac01512f10dee176837a86db15c41b644798a7e4902236c5b7199111261e28478887f04446fe409184820242116c22d25110c9620e8324886b00e42dd43ed85424a9a1f2c2ad243d02a6054850a85b340642ce902c83ff0b640ff437b81a24c821b6c5310e750cc60688724864f15bc8b643259856008a18cc4cf20050bfe0c7856d07421cfa16ac27d050635ea103d1a3128e2a042688a6e83a7077c005801f014611b206bd1a701ad066e74d84831d2503a675280e90ca6195c75140e99ca2193c72740d7839a066c12c40b18e460bfa045c5972269021e7e48527217501e61d991f48047008c0e9406b82722f1a011c08701160b54192806b00f20ecc1f380110046035c4838b63015a02c206bc3b307ce035c6848139035a02b45b1832681af0ecc0cb80110b4e008c00f83d11e96051c8308eb704b901e62d585990ce201e40dc8207003e0064074833101ae3732045c32500f2022c04342d5864a021c10382d50cf2026497c836d123a242c43188fb0ae617cc18c436d810e0c9416a867901324be46ea85c309ea1e6c3c9836d0d250b56035832507660f9c03c81b9010e081c00f801901d20b5440087ff081e15b429b84bb08e24d1c94d879902721d940d680ad098e122a192c5f700d5074e03c8087064a074c05788dc864b021c2be80790b4e166436681d311d601fc31788dd09d23e9a0e9c0790376021a035c06b040e021c08a81d30d960c94409843511a10c9646888d3098214dc2b685810f361e4c19283ec83a701ac03c80870376230208ac5ab0b3219c47594079810e01e4035837b102614fc08a88d103a606442ba8fad0d36464c45288cd0d06483c2b892f1027247fc3e6437b8bee04540438079103e14fc1bd88b70d06247409f920e86f742140e9407983a6449408a808700d601e4468411583a60dec6948114852b1a0c0a68786822b0f5c0438207022a22cc341856d052a1f5a08ac3e507a616ac04385990ce205ac1d983d70a6e081c8318139035a) (ReplayFast.packedGroup 6 0x1eac3a881fb0002108a047c177011d114e75a9158869f0d3c29441cf8b820234229845d039d1a4615e85d30bea1e44348472f8c9e49d2394c559145113b60bb81ac8247048c276472784c618d2392c20b19d900a62e980288e4714cc81a4721894a3faa38fc59527091c5e01a93648e2b14c4354450d8a1a29a2383ca4f015e2912382c71f16dd1c0662280af18b51bee9878c908def294c0578a5c8de7252c05789408c3b184c30e903704c11bc61df8ab68dd7189456e46df8c3a4072364ca6f13ea02bc54142699c7e39541348d928d8f31ac03f8aca8d7b4a0c56e46bb80e239fa13dc27b1c150a2673f82891c150c3e131830e8d73189c3158ce4896f189c3158a70854f12dc28982a68d2b1024742453b9972189465342c38a761a543e5876d05851ade1de83c317d51ad6131826504d2382c5d28d8485870b0c4dd46a98ebe1cda353c4d71ab90ea61d4869485ff0f0417f438387061ce2014c20f0051170e86c8f3e8807100c2e141cb8056072a126c55704990676351819c805f120c01746a180b63ba219ac571066905b60b2816c852b14fc14a45d1827e3b9a2ddc5d10b750b0e161869a8a9b06ec49844a1a3fa277c07d854c8923124416984a08d3711c434d4433960210cc578441188361074208469b896645da2c2ce070b091a668488f688d2f12d464087730b091a3e25580228cd7189433546178a7a199a144c2891b09109e1e184268acb159451743838706185a345c43309661df2342c6cd0d8d1a061f08fd28a4746341f085270a4506761f0819d073119fe70e8e4f042e34da33ec2b30b9a0ada33cc3bd0cf10ce67a38ef106723d6a33cc3c317d912f61e18c1280db12f4036466b899a199225fd241097e3d12333c6f7248113a6175862509d11916174853f078613ce34184f28c8317bc87e8513260d17ce32e8e988bab100472344f58ada1a741d284f4867b14dc19e457f89b232c22b2c3bf084d155635f8e808a6b17548fd448d82023912208c4af004503461768e5481230d7c9b14079891a0e6c03c8af50c8232840688c790122337c671856d082229b41fb879b219e0f543518bc7075e19d409c832f177a065c0d68a2d1c31123603c8af50c8232840688c790cea3b8a208c07915ea1904650809119be338c29b89a10f361e4c33a873718860d7c73940d199c602449368cde80f301e40688ca0867b2d5c180d08f0ac901e60488cdf19c601e463c83d70db2310a068c0d100f30f8403c915314d901e61f0809119be241c482816519c60cf486083d7076601e428e85250a4e056c0b58c4304a615b424680a319c21a0c41580c51bf60c8c0d687f326da165c022857f09620c04322846319790cf629a8ca081230cf43658ca101222bd433180d0867b0cf4650809115ea1044068cc7907420342208cfc90a4e463219ec09121f22bd2048c09114da199c19e409199c6024420786670aaa32f42088b5d0be64372208c641194202643338e74812319046508ce101222ef431a86270d963aba048c09116ba190465083b70d961042048cce119c603cc03386670bde41e46a58e7501223aa2333c6410d9632822eac2fd146514d61d580d18c822bd4068840f21ae310c602853519be45cc6708cbd19c60bac29d85ed0d06175229ac64115ea034420790d7188630141e185350c9b424442d4535920e241429a8539197a2e7c536436185fa430a068c64115ea064460282e90c9a31e41df866719be01242ba8a6d21ae310c671814d16fa0d843a28747197a433c3768541259e11e42c48cd9027212c406890e1035d199e602864d18f20efc17483f10e9242cc4d08ce28c9b190457a86630c9a337a331c3e10d4606442ba8fbf010e3e1429092b88c9b0ba43208af507c2454c53685392186216a323d08f1f7519060dd8ce2814b42cc5fb406d8a7a01b405246158c8645922e6c03f03e515be1b191b88abb02fc041854526764532254c04d0ba63d32055c5590aba02aa24dc49b095209b413c8e2e895338141338e028937382c71a82651c8d11b6761846d27563cca236d24904ce3b3a225c41b083a12a40114381813e097a13bc56f070109ae13b826b089609a424d444b84d63c4c13f8da484d70a04141826b1b450e1622583851d890b562648421091109be0388e3c84b3096416a8e1504f6363a12cce0510e236020e4c46d04dd029e12c91a7014e072212dc5370b0107d612d82590b2a07d2137c26f0b9a0a2430a45cd9b3209c46d0444b9e1a3aec1358ed4881717345d14385a5523bf217bc471064d043e1ea8e8f07aa043c706935700f1043e1ea810f076639da087c3d51d1e0f540878e6706520cbc1ae8e5d244a37c2087c3d505ee3a2c1c2844b1c1a191c724864d021e0ec43208e7708161b2c3318e890cba2db45b889a10a6e1e6c3c990cf0d2a1a0c0af908506be2a54504832f178d198e1ea86450b7e3a3a326c20d04360864326464787aa191a326ce891c4649e469f46478c821024733444b87aa399c1ea844b080a3a42225c3d51cee3a3c0f2935726f10bde1ea86350762112c7068299055a0bda322c3d50bf61a3c34591d088970f5431a83b11cee37dc194906b0cd639721c2c3d50c8a3a2c323908b0c8e0f543228e8b04c638dc0db8d8704d209cc22583851d9a4142323c3d51c1a191c71b826504da112c320464787aa))) (q (q (ReplayFast.packedGroup 6 0x1bec54242258c4e18ac57c40198322089400c8450844b064422887530012005c02881d08353144c50a87e6834b04e488c41a39f0a04643ac40f98ae613f4193877f0a9e1f8c357406d9106279a014c06d0aea143c024802901f232e452d807f0a7e2b8c86b815f0d0632940f385730fbe31a207cc0490a1e06a4036850f005219d4024839b01f2150c31281a3076a4dc20d1c6c7005a1a748b9807f15b619e457040f994ba01fc4f640298052039e86b80490a1e4eea014c50f00da15f45a2806d0a1e15f4288806d0a1e00a41da80e7091e189c33a86391d59039e01481970aea06bc036850f076a123c02486270736496c89b86ab0fca1f0c073854705220da433d863b253e03f407c8d2c8053143c036857d0a2201b4287802903460ee415782a5018a15f402486f70aea19d40d285410b123ab472a8d0d0ca6027475841a58cea0a9c21486eb0d7900b66358477196900a6024806d0a1e00b41b4833706de0ee413181a50f4a0a7c11e822500510a9e24680af054e324a246c53b0ed23272014c6751a9238647168ead1d4e16e401441a58afa069428842918cea37320d2c6751a92364c0808e54805b143c03683b904c601242be86ad0a2212342a387a505220a7c0648e6f0c4a188c375853b18c206946c18e09005a38ca356c57d0ded19e62f68601a6621ab22f4c82b1f7d16ee38d8e608a9b34dc727821d1c09151e69d8d8301ea37122a1cca700fe2b72288cb311385123669d848d1b05143e2029362898b135c2f680690dae438a24ad18102d511c617d8e54837f189c1799329037e152c864444394e606ec4f843f9953606ec5d0433f8c4a189c55081bb17850b0e6488c7d015e2b5a036c3e700da01240d4c19123264eea036c04905860fe48b983e70afa0e6c036843300fe1434539833f149e06a43f3878304ee29fa19fc06d07ce45cc219807f14e618941da833f064110ce4f889f91fe24cca19fc3b50c6a45cc1f3857d00fe143453984c9067e19d47d2433f87ce01fc539857d22e6143426482f3076a18d4270833f024219d47a1433f87ce01fc5398a7908e215f48b9850d032e15d40d78139064e29fa036d17307ce0e6c19f83b901860ea4036812d0cea0c0c1b785ff0c0101b625884e1088615cc312806d15e22ba429f831305de207423887dd151a143c3b68303092901b681f843315b22c040d484710fba1f9c3b68761092a01b41818a9688871dcc5738af3159e17b49978ab087530f9c03f930f029641cc645433fa2e615d40cb83b50c6a131419f8627075219d42a18d7513b23e947cc87e708861e0c3378aea867f2a84553833f266513161da863522e60f9c03f814b20e62f2c03c8cd109921152249d301163e2762226c54d12950fe6161857d0736033c22382fd07f2054c98889f082a706ec383815314e50fe616180cf076a0c8431a86750c4e3ab21d4c4b108a90c861fc8a20819f15d41f3839b019e0ee413183210ee206ec4a9869d0bd10c8617e83f50e863f7c337832105fa0fd43a1907526120bf41fa8743098a1d14867875d0f2641d43a0876d0ee614fc930844d0752217434986ab0b762b9c2878493259e2bca262cfdf0cde4c3c20ac1bb1915033e2ba857d07360ed4067841526021d0c7ef866f081d11561f38627260239bc3a383690f861bfc33d40cf85fa0fd43a18fdf0cde033c190c4d100f1033e3a290cf0eba1d0c83a80cf13b20c242268aa6819f1d14867874320ea1d940dd814b08aa0c242a480cf19864b3c66e40cf819e13143a08743064203bc59990750a221dd43e84321819e1d043a1876d166641d42a393668587012437881910aea0e6c19091730486464c0f3815f0c8a19e43bb853f029e1a0c3548c8318fa31d41618bec8eef32441678cf886431bc40c885752326079c0af83210c8b29340a78a8486430f9c0c8919306d206448c9815f06420c5c64889b30c8a2fb2190ce59064239ca300c6011ed51bc62be8777093a0ed437887638ec62a12378c57d0df61e042b980af15ae1bc4590478198fa4c3c57c449d893a2a923bbc3e704c60ee433187770c56098c31a86751d591df64fb81bb15091dee4f180af12bd1de657c8a7113aa139c604477795f206ec67445478a8e31023bac54b188113ee09c84fa8ee731fc8038afa8ee326d480389608df71bec586476b84c60ee23b4c0691a8919a63e086688ec727dc0578a7083cf06440f3444d8bda01a426b844c8d7b1af47cc45e98bd2103a23bc69d08ed1d7e2b980788eb315d47df851d0b111ab62b886ac8def1bdc4f646f38aea45742c444478de624c21a7c4470eb10d361a6834e8eb7030c31a4135826a0c7a3accf871ad611147be468f883610743474753802647aa368c6d11c151c862678b4a8baf098c12e40b38166391a02bc5d70e41014e02980568e63013439841ef83de402c2ca92228ea3427c83f474d8616030c188473f9db609c478a44478e7e3dfc2238d688e7f11042218d6c8e77354c6b782711abd186e3608f250c351ce64a2807888af496c7e741d190563fb205bc82b03a102ce22b8dc6800702cc00180b68e63009c03746e3820635022e0c193028d11763028490800b1c64002445781f634f20e7c055006a047c0e7442b887610aa211c0f301cd02d630c81fa805b00b43718456805b00b405a41fb8526477a000c7ad0f5e) (ReplayFast.packedGroup 6 0xc140618eb702ee0fea014c01b02f200a462d91e1161633dc1d2818f079615c439e402982ca00a4068815f18a617bc34e8185874a1802014c683074a181c0148b0282f32b5464780af18f505ce33a83b726d219d41b1801b02e626d45a38c9105f63acc2048e5482e70d8c00d862113362cbc0af856d09b20952068c0d106ba0d8c51d40d1940e0d7c59a40c192660d7c4b240999292252c2f7860081270e947c8405f8a9a086c699821f1c25006e20b8093003602641d8805f060a030c75b933501a20f441af909f20c204cc1a28257028e030401b8043057606143d040d180be3adc1d880c3060a02649578fb706d6165c23e842f0885017e1ea801b0132017c1af86c901a22a4c4f48b6681a3017c1af801b0d9203440b7416780ce0b82068c14b01a202bc4e9897f19c903468398cf680bf006c04c80c100be156c00d809904a20f3c0688ab512ba2b1457b8b0316120b9434185310bde1894268931681a302bc3808c070586339202fc3d501a205940b3805e82df257403382e11605059e1d881971faa4aba087c2030402167c81140d18036017c1af86c880bf006c0cb809907623c5c83f905705260a5c1b5805f01831c14549405f8cea05e40bb80c12516017c25d8d10818305dc3d092af01163eda00dc01b01270f5c86c908c8037034400d80c106be0f4404c83b10d464abc58a867b00160c6c1a284090c76024c0878a97129a2a248258a950a360bb46ac410f82ce2ae4586896105da043c1d482d11c39059e29c816700ce216c3cd8793219e2c640b7416792be25642f784cd0c4a441a06fc14b20e6103a068c01b0ada03041e8809907ce4abc58a868d068a10241fb8447185e1e643d181391fbe1bbc75b846f015a034428d80df02ce2cb49bb8b7082cf0c349bb878b1651037e4bb81d7081d034633a8e55042638b200dc0c100360d7c4fc8537013227944fb85eb0faa08244f8401b876203041e882d706be02641f386a3255e2c5433d800b063a0c6c204801b0127030c75b8147001200dc166401b8c76006c40589331402068c50485af0c4a059c72a85c51ca1006e10380d11bfe1e743e1801b012607e2068c94b126e25044a48537067e4662060c5e5013203441b58eb70762030c9be847d018205cc0bb8179028604b409292af0d12139498180de83f301ec53840d1813219d40fc856d08a214dc28d85810f361e4c39b8965164a03440af41f98cea065c1d883d50d4609441ca81f902be11dc72a42558a6e25ca0fcc67503f209548898471182d095634191130fe613642c341f98cea103c0fc899912c211544f141f98a5a1a0c97892110f961f5409c872d216606b414e81f9132e45644c841f983f20aac77d89590c4a257a00dca8514e628c4173866a8017007c0054013842a34d2005c0130016006c12a4451952e2cb42288b38879f2dbc67d8b0b18b60b0c60a421b8a9a086c10c8d4285870f3c0fc82c308a911de17382fb131511561e781f91dd511461e7810e84ab0b5c12a41a3940611ec5048a0113fa190c0d144478a72052c37e83f688870ac415d82570c5d100e4f5878b15b10a7e14f8f5e857f0bec20182be8867193c79c43fb9f9604921d4c06705f6179a0b4c3a9099a05a21d4ca71098229aa1a9c5150be10cfe3ce82e70f8619aa161c4091ded0afe34a8e4682cf0bb40b342af810e1254129406d9ffa01b20e7c22b039d0a9e2d9872e853f0fec2ea429180321b32088c1110e2d096600c92568487047c088868f017e02e40e841af8ae613a20d4c21709510696764855c834715ac34b4183842e16320b4c4b514ed059e17d89fc82a7098c0c1937f04b103e61f19152819f3da47ee8f69099e1e643b2854880db47c405385270c3500b629990a68033006491d40298ae24bc41a98e6280330064365806d005a01248b98a5114a615f437b8a5d0486295452d861514490066016806d0aea1b2c014857d0092296c37b893d14a600649678a5506f62892016c06d0d9600a4031857d005a052c06780af02d232d2067c14b00c605a403c402d80da1b2c0148063073600b457280cf15c100b6073857500c6435c0f3802d0a7e033c63292031859039e2b8875e819f14fc2b8829e80db033c0369173005215f41cd81530092039c21984430376143431284c901f229fa0a9c0490efa435c0d1815f07c21912067c16702a6033c036802900c60a441d483b50cea18d419f8eac82cf1b2c0a980cf00da45cc014807f02ca018c33a8e7306de09041708ea70bda2baa0a9c06d0aea1b2c0148063073606440d183bb07c20ee41f780c30e8a06940d740cf8052018c06782e119f1033e1cd802900da1b2c067806300fe0b8458240cfa2e615d40c881a30486033c86b83bb004624b466b815f057e14f48a48666819f15d4031819103460eec1f78745219e059c8228139029206bc0888fec80db012403680e7019e15f4223406d8352039c024857d07360bf4067806d13f229cc2688153076a18d422a8a2080db15f402480e7019e06a417e839b07ea124c3a1806d20ea0ed4189815313e1033e07380cf03510a461708b068353039c2be81a90ef627520d4c02900c6039c024857d0ec60a9c16182910f0214fc2b9850903521f7a153c0e7009215f41da849d261a1d0c83a91970ef10a9698d857a81f313ec07c429f827e19bc37a85d08523)) (q (ReplayFast.packedGroup 6 0x39cc4bd835f091d09be0408d09027206b405f86751d060eac197848f1c3215bc80540158102005418082ab1f821e6483a91b1019244942b6826f091e03cc68490a102720b840d68b99015a0c6216fc2df14190c061728a2105ca02041808621141d0c06172880d002a020458e831c84df00541eb82e51a5243041ed815b1f0a0abc8d38a11063e0de200ac309002a0f7c33d88290c320c04186826f035a496c12e430d86760202180c309002a2c54040857d0d9900561868b93060202041558fc10f2e03bc00a430d86020c2407981bb091e0f544148081055619d46848e8302720cbc0d6878d1c310c065538301153100565d4801486130204184830d15350c260408309067e49b41a6c72b17250cfe0408b850c422e82184c32101020c241fc848f0677209409c8d0905550c26040833b09b20c246ff433b810249b45e8432185ca0204510831da4da2842186d26d154d0c263cb80ef148e0052182c13902cd076684982aa83ab07540ec833a8603188404042ef829a4502172c0810a72216c172879885cf01fc51042e192fa0b7c5ba41818a5a15a4180858282fb14b42b485830f36433c39140a18a5a15a4050408182fa060424780811702012419082e7154e0b842ba8019261e0fe41ef835085cf0c2415581bb25d62a82170c04906420b8415581bb0ae22a6434185d085c3012418483210a7a15d400c8aa717264c3c1e283f9032e06c409c82cf8756199a040c0490aea0064166819121ae0c240d88139059e2e845c98081077a185c51042cf855643b4387877f170a09de3f18968830342240becbcf030205f450e8bbf04ee05845c7868325960aaa13bd0d721823f245c7848f029e2e720bec17d130a21f443f82ef173e46c45df8bb7019203841558bc50d361dbc7ef827683030b9c551417d830205f424782e1173a0ef41678b8e830305f424782e1173a0e740c08a1d059e2e3c1f79393179d06060be848f05c22e741ce81810322454486b8979171e0b7c1f583170e821cb439a833b06fe0b241dc85551d090b3e86b818182fa123c1708b9d15460e741708b9d02fa123c0c78b2312f105f61708b9d02fa28740c08b8f059e0aaa0c0c3d705dd05f60be8d29154505f61708b9d179e181c34e83a5171e0d7c0ac82ab0a6215ec76987e3027205f40c080630a8a2edc3538bcc85c30b8450e830521b20bbe1778aa2860b123c1828aa3061a25e416f83ab164647a41f8430d860a2a8c24783c712f10c16170912514390bbe5e782e7815e2efa172cfdf0cde0aaa170c2ab03ee2f3a16bc56d06a90b3600c82c387c20aba15fc39d0c990aae33a80790c6a2514756426f87b20ecc41487130cf5094616d825104a9005600a8b8280c301841a6425784ae3cd479d86511e79095e12b865b0caa3d0212bc4331e6d09567d086590cbe3eaa128c6570cc23e8a10dc21b050e0a146c7421b9af60a2c70a4209893e099c1374203840609e41438e50840738141408e1483f336046c282791af5075e722821f1a75068e258909a830b07e45424173874a136a0b7c38b0821023e1ec808e82cf433c3c98d5481a30e345d440c1827e11a2050c6251816456200dc01b26c5026636f82608127196c796408f80321032033c56b0ad201e2014c07b15f1006e00d8d2907ae37ea00dc09900520d741af801b152e282c0a5907316d5006e033809900520d741af83b70036024c1db85751e360c140618eb722e6023a049c09301421b2c742409386be024c06083a5241a0afc20740c1936a059c6454093949e2a144a582fb074a19d4060809280cf0264014835d06be006c0338b47141648345b540a1874a3242033c09900520d7c00d80671d6e04e40b980a1241a0d7c2bc8cf9241a0e9467b850500f1028600d802906be026475b813902e61a7454183a510f629fa033c0d10142019c67c40a1827e48340b94067881e33dc583806709b215b405040d1949e2a1453f894b09d62a0a04cc0d101323adc18280c300520d741af818481a3034404c8eb7027200a41ae801b02de068c9068b67185e2a420d1cb43185e2a2a0b7c0d101323adc09c801b07ce05bc0d1807b241a01e20d1c3a5241a0bbc03c416f834643b47ef87cd24c205ba0d1cc87185e2b4a068c0991d6e030c182802906ba0d7c0688185a2e6496c047d137011e04946d5812c81a300a41ae835f0036034450389ff141214dc1d2850514010346014835d06be006c1f381f901a20e94280857681a3292c52685370bde1a4c3ea90b322b2291204cc09900520d741db801b0cea4da40688ad312a6059c54540d1830a03440fb8b40830b07dc64440d1829625fc20789d124c10266014835d06be006c04c89f713d6279434e83a50bde18044f9409981a215f4057802906be006c33a8099148a1d8c2be80af06ba0d7c50083b705f60e947c880c188123cc204cc35d06be0cdc20780c112760e9434e809882df01ec63e40d1803600a41af835d03460344936818502de2a4a0c2d20d0296103c5b3897f19e90346936869d06be0cdc0688a7b150217bc0c241a38346075c569840315a9075e0a581d7136232344bf8b4283af052c617813f081e32244bf8b40834715e4524893b149627fc526856909b225ca0b9c173191d00a60148dfa82e7293c6178ad880530124014413da16204f418f402986c60edc00d802902e6) (ReplayFast.packedGroup 6 0xa6614c8014851f0a3c00a42938526005205ec0bd002907c613181f08613098c185430784c618da12fc26304bd0aee15d801483d707ac00a42b185620052181c303002902ee05d8014812b02541f38ce500f633ea04ac30702be0c2465b83ab012a005467d86cd029e404c6468b09076a0f847bd4307996e304c86b8306861312f465b4095982632dc04a830796122e3467d409586ee02520fac2631dfe4a443d381f5197d02566468cb71826025465b8c8d0d3a1d0c83a863d19c90c0600e8d2904f9007600e8049161100762be801d07ce09f602486cc83df36041408d8e800b1eac002402383de008a101c2031cfe382c13e8e468023004424241d18022074205bc011016d0b9e008882a85cb004435842d780221e7a14fc0111e450576008815c8513004489e42658022425211fc01120f9086e0088fe483ff00443524025802200920cfc01b002a4d8c33a83af238a3a0a02cc0110a4201640cf8ffb004907863668fd2833b458c84283230339045600885e881af086c14440719cf60a2c6c54029888a060a010c3b30036035a00ec0291619005e0388e9a801f0454007823f2712076c0f088e10b763422007c23f001e1a7493687bb1245003e11f829f0042003c00e801703fe20dc16283df1066188442641ff847e0a7c13281ff0736077c0f0819d2126232a132c3bb058a099441b824507862232132c3bd077e0994417429f83fe0e6c11f82d7053e0eec1e3888d058b077c0f082b3832e13fa14fc7672126248a132c265111109be1b08b56848b0994451423f847e07840ef824504de21140ce88cf04ca22d40a7892884df077c0f0829f119e065c3518399077609ba14fc3c104df1d9c49442658d1a07740f083e302c20d6a12ec6a3072d091608a88e5047f00640ffc5ad03b6166c0f0867724390726170811302421bca0dec1df03b64df492f801482df0acc28f8014822b16a408a816f080a166c203801b002a077c0ed8631070905be0b7801b0b5a16a42cd86730c6e006c00a81df03b63b020b7cf05022b006c00a81df03c206f41d785a903b6166c0e481ff022a05bc76882710c623c220ffc01103be07841c785ad0b520084007801d03ba166c446823f081207fc19c88a2847f077c0ee82c4837b006c00a85ad03be076c0f0823f0a3e06f41ff906b1f7906f600d81bd002908fe00d8015080206f61d781bc8393006c00a85a903be076c2cd86370a3d06f600d801503be076c76f8f1908da09941fe829e82df045400d801507460df47ad84091ef5045600d80150746077c0f08f0b0812142a086c5750032455a061c0c30029031e2c990ea807700440ef91e6804746cc805803f01d9007e1da8014802304540de801f004600447ab922109ba0c9422586bf0eb10046008801f003216ac2cc8671004600ec063810d11fe18942fb8f8f07422312086c01f018e17dc008801f0032106408683a102de18947c48f81084224920b7c01f003216ac2cc86710832258c490410d91a6235497588cc818f166400f80230076004400c85ab0ce2244448688f10bda3e2c1d085f7118d0046063801111b9031e2cc85a70c5e007c2d586710046106400888eb018e189491093b700761264436823f1e85031e47788e311b24bac475401f8022007c46e85ab0b3219c42d3862f0d9a4334475401f821a169c0b7863b00221b342cc862f003e031c29b856d0b5619c4011841903760724490890d10963e747d884810b023ea43cc84a520ea148c4b488d283b3114c33541c985d614dc42d87a30f3a1d2c3e181571e8a19ac4638b15115d05be208844b00221b342cc85a70c5e16ac33880230b4205bc07084df0bf23ecc122416f8022007c2b680c70a6e112c25885810f3241d436685990b4e18bc2d58671093205bc490831300f105be208838b0a6e112c25885810f3241d420c89691f3a3ec40b78681118d05be20880c9089612c4312848305f2200a063c01f0022008c20c85a70b322494488852d0c5e1b344978fa722b2189417587990f3a3e6c83a87c30842345c335890111aa18ec26f868102dd007e48580110b56166433885a7124e18bc36690cc8023006c43b80c70036169c2cc86310022007c172825d04de0724183840703b109be2d3801b003e031c2cc863104ba00542d586710046004420e841b245e403c76040c78036007c00880c70b4e1664318826f0036169c2cc8631003e0044063887705ca0054203825d09950b962d585990ce23ec2170c19104d50b7e1dd86c30d1a0f220ecc1f103b10ae64e587a2856f15b41d58b7285570f4c830426f84ba072600d80150022166480781c88413082435d426b8032419a0ecc5a7003e097404040ed84d60adc00a409180e239fc71a86b51c8d020615c863f002b0764076848f012203b424781d9002a34a40404015802a03b424783b3067d0206040926d069a2a9a076c67501da02020ecc32105ca076400a83b3091e0e6c0408a21126a26843d1874b05be0fd20ecc2e504de00541d9848f073602044f390d7141a283c1e181d884df00541d9808100fe15b4247839b04de0fdc3d1874b22060fba137c01507660b9a00ac2ab04de0b9400a8935010214b46668a110586279c6848139144219d4310807f1d0639cc50781ad065e0d7405f897084df09bc040852d002a33344be9125129e262433a86210376)))) (q (q (q (ReplayFast.packedGroup 6 0xaf60b085068407058410142879b820a1c6df409b806a026c19041618cea058475942a3808608da119c23305450ac60d685c10365070e0ef81c2851708d41b142838b2a0d82049c2830cbe024a141cf870cba3caa0f7c1ef1cfe394413f8d8e83df0a0c14581ee8507391c1418d84852340140d881331e950a1e15e8dbc84eb18240fc4207840e008212cc66f00f1081e634920d196503766758b1f12d102ae06e819103a244ec17280ab036505ce2db84830c5a1edc0014161833e0a4209ac699212601e2072c2072381034e1f18161026900661d580d301c900362ba801901860c7c0d9855f0ac6003409882f7003215d406181b303260964024814682630ac430e81e6801b0c0c0988575063e0c0c006413180920dba081c99d0ff6040c00c80490aea0da4098810d05c200f402c89ab027a05ca098c57d0a21040e4df899d0c42270a02cc05902623f2202cc6a307c23f2402c8f8481ab270408180d51371040e36689c1137e14dc08191591371040e3cd8793162a1cdc4ce40d58c4a26ac0818049137e035429b84f4820718944d5801b0a7e040c4df80d509e9040e31289ab0afa1444207869d020620d212fc59504bd09b639d8275050e09b46b042ab8e7e0aaa187c72116a10b760cf830e82d30eac1d28c5e803f09cc170401b8646252c00f893d21f2251c1eb89390db224ec1d9801a803f0c8c49b816907c2252c1f383ab210a24e41b483c31eb6006400f894705ba14dc3544169926e24ec1df816912810c8e226819f12790c860288024846708cc1844319817a0092134c67504d108262d483068123082404843179c7239ec1368e1085f339bc732828b1b050bde021803f03590bbe7088e9b050e39ea13acd4f04ea355a171c03704350b5e2e4804303e10aae7908f8d04da3b92139c2d70219099e0db832103590826104827304fe09e41338e03036e35fa139ce2f04e609b46c081b71c09074e0ae91170049006e48d83d70322006c2e183d30556074c1a940978a72025c5fb42d59d0a3abc1438e1a8497027c2eb40a9815218440b741f585ba0e7c12581f4857718ec0ec42af89fa45ac16a42a58dce1fac37442858ad6408213dc35907e5095e7fb8250810f00ac043425589660bda129c53305dd094692f82b0840f0d1c91341f9842a1a420f3ccbf0575003600c800c8387166c0ed85a9060e147a0dfc00f0322036492d81d0820704e408640f781ee06fc6bb81031b8106fe07f86b2835303140f482ba833b06740fc827f04f506760fc8e47050a38120c2cd351a6e0834699416b9cf6362c1428e1082d315cc590410f868a043a09ac68d06b503de7268d8b01ee372206ac0d5137e134404a40d5899e13344e040d381a603540c783c1073615b431440d381aa0f043b380d5003204d400c80d507820e6c67b82a50032034c62d8c1505c62dbc33a8942826b4c3c54140d5826a0f9c06a413582d206140b58135078e06740dd8c10833b06140be816a830b06ec00c8a83182a33dc1e387a882d70f9c0dd80d3147e00649ca4169803205a4647936f0ecd05a60dd8a4f038604d61cd853902961ee2069d07b073605a40698135003e0f148498c8a82d31cac09a801f003205468098c8e826b0e6c09a80d302a20f140b4939919d105a61cd8151078a06fa09ad01302a20f1400c939919cd02960528748819f0c94129408f84ae094432e8254810f16d422281a880430e04010801b14b6021c2ba8095019e29340478949040e0dfc6ff408f819e29340438575012a29c453e8559011e27dc2c8917b06fa05a48be8a66819f021c2ad8021011e27dc1f0801f0282033c68d816b01c219b2067c021145e021c2ba809514fa14b400d8a5b14e2159c1c0808f13ee252410389a506ee37fc1e1879902be3f7c543835d01922cfc24182f8810f008400d8a5b011e27dc86b81e70c8a057a010c08f13ee06140438a5b07b60f5c19990c10766008409a8a4d062e3c1c5174087811e27dc0c283e70ed60f840c880cf010e05ac18c80e109fe19b40ce40cf830a006404a8949019e29c20c2c381011e27dc0c28a5b055e0f845178323149a092c1c282e106a23bfc0e4830e870b06141c086cd1d090abe0c28a5b0702023c4fb90d7055e057c5268727096e0ef47bb4185811e27dc1f390f903090e0604789f707360e041d383ad149a296c1e982ae8703006c1d58a5a86bb28dc7e0408f87020d740478a4c86bb0f9c20b8184811f023c0af86071509023e1f3818500361b2c58a8a4d074e41042b1855b0032023c0d9835d0cea183c8998a08870328bc52d8b8d15090dfe3d1874b0ac90df68d180e102d10dde4d2870880f7329403d8cb884c7098c1c0402384c6008a1b5c2630e710b0e13182c2859b098c1664015a4d20052005c00b0029006e00d801486a7098c1a942af84c60aba036c26300d90d8e131928486c3098c94641a184c606820b8c26302e10d7e33e801486ab098c20540a784c6029a1a8c26325210b6613182d8869b495c00a433f84c61c0a19dc26310d1061e0c380148673098c3e4432584c63ff2191c2631041096612c80148643098c7dc431fa66a005218ec263251d0c6613191808627098c66d430d84c6469a156c2ad00290a8e151801483d307a400a430b84c6403a14bc29700290a86150801485530aa400a429d853a0052062c0c50029) (ReplayFast.packedGroup 6 0x3d143a490b316ae27120c0c05901c604240a7800d01ba104400c83bb07c20fcc32389568213055c02c80e3001a006408483e1155e2bc49c98f448213055c02c80e303ea003400c83cb062a007c5578af10d060c82071c00d03ea038c1f0801f01ba038c00683e122a624fc0ab8059144e0f0c0a7833d14d1038e00c89ef0032016406e895702ae2abc1e18049029e060457540dd801a055c00c805902822abc17583c316222b9a006c19f070203740ab805901c6290c084800d17ca31b4196814e821303740718a4300322b340fa815700b204240a782e1021a31dc13981390a7e0eec167410981ba038c5218059135a055c7dd87a30e963d145f240b7815a02f4062832b019202da071c01901ba2b340fa8059009246c40a78be518e20324175852d18da13348ac87970f461db43778deb07ba042407080e3047e26b487081ac83eb037412e88c281bb01641d080dd029e0bfc1ae819f00920da20e4d08122bd037602c81c902ae0ef42b683a10a6a104406e840e8393067c1b8815705fe01640e4814f009215d41b4813d073a0f420e4c019039201641d08aeb0a5a141457341c9801e01640ab81f50392407c0a741c983ea0dc402c81c904ee300a0fac37100b207d40a780490392289a0fac0590afa07d4132834d073e10220fac05914be298c29683a10a09055e00c82ff157e0adc0a081571835050635183e10282178433683c882af01640fa814f05fe30d42668c39220a1e8c3a5815717ad0ade0fa814f00b20bfc15b899e83eb0bfc00c8abf00b2012451a8277187d072617081c903ea030a00cc01900b10e06249805885ff016417f81bb0637435c1fd89ef081a053c18d8acd241a2baa18dc5750d46065c1ef838106360f3a206c19f00b215f4366841908190fee0cf90d7009209f420c83fb15990bfe17f90d715e10bfe17f804914d2052c8398cd08823104402c42ff833e053c02c86cd162a31dc17f82eb1805104617e82eb131d0ae615c8bf6874f139c6004059833e0e9c02c814f21ae309c3108c9c874f067c02c814f074e13546ff879d0f8615b464d8411136e2b6c6498bf105da15fc3358a13184d10460cf8adb18be0e9c4db8059029e2fc452380ef0f2e268464e43a7833e2b6c03f8c9c80b3067c649805915b60124528816d193905a61d3832280b3067c024810d05c200f42ba88d721ae0164613836918be04f40b483d0829f067c64c814f08222bb20a7c19f029e31cc0a0831519aa326420b8a6517fe106461d86830642025220cc19f2729105e0a78c7308324494576414f833e053c20b8aec829f067c64c90d71876053c66a441b8742345c175931a8833067c20bcc99082306ec66a4319818a0c62206cacd07420b0a205c3a1066510260cf86cd058509de086813905c200f42ba90d7081230e445490ed00b21dfc13b8c1a8813043409c82e1007a012436985750e1e23dc1398059077631c41d08666880f18ac19143dd833e325447983dd198e332c2038ae905c209cc86b83e1186e053c63743dd99961024637840715d233143108c3707ba41bc5304409880e2ba46658537033e325466289690fc61e4c86b8737186d101e0cf8c950376332a202c19f00fd100e01a803903cd07ce17b81f284eb3ab471f8e551c5a09d475340b7832202da200c19f00190c260cf830886cf067c1b3420983b6077c10482bc87ff0eac16143fd8756406a1b2c19f06c90a9e6e982a68413166c10441b38ab6158c0d9434f87ca129a0b0c161069d024e0b08092838705840e141ef82c207ba148c16105210ac60b082b08157058405542ab82c20aaa1fdc161162504c60b0813087f3058480842ef82c20bba0b5c16102d506760b0819c835305840d443f782c213b2136c16104d907d60b081f485f3058417c40a982c202a21fac16109ed0bde0b082f687df05843a8426782c2099a067c161019d008e0b08022869b05841a6425d82c20972038c16100e106f60b081bc87d7058439443e782c214ba1edc16123690f660b08828827b058409e401582c200521ebc1610da1002e0b0800a8167058405943d582c21aea1afc16106bd0f4e0b0907e84af058412b40ed82c203b21e8c16109b505060b0814086f305841bc424d82c209320c3c161030d079e0b081e6879f05847a5425182c209421e5c16123e90f260b08d1a878305846cf43bf82c236c21dcc1611b590ede0b08dae876b05846ec43b382c23dd21d8c1611e1d0ea60b08e78874705847bf439b82c23bca1ccc1611ef90e5e0b08f82872b05846b8439382c236d21c7c1611bb90e360b08e8081030584040438b82c2382a0b7c16102dd0e160b08d0a836705840d941b582c206d20d8c16103610e060b0839286ff05847ae437d82c235aa1bbc1611b9d0d8e0b08d5a86c3058469e435d82c239921adc1611bb50d660b08d7886a7058478a435182c23c421a3c1611ba10cd60b08d30850705846e342638506098a199c1611cf50c5e0b08316835b05840d641ed82c206b40d9855703d90c960b08e2085eb058474142c382c23a120e3c23f026d028e0b082c2800316d400040998146071c17a8098863b0c7414b432382c239fa190c14d05d6177a18fcc67169a3182185cabf066a2baa125c1611cf900062e980010be902460b0803f06161654125809085cb058424d42d582c20b5206bc16101ad)) (q (ReplayFast.packedGroup 6 0x3fb4292801107d612bc35f8037005200be00881ad03b6010c055806d051d00a60c8801104d607341f58fed0a4a12bc35f84ab01be00dc09186490c9606b40fe83e101b2435c01783030052020492d8260805300342fe8365005100de00883eb1fda149425580370249021612c82d4809b0644008826b010a0132043c09702bd00de00881ad006e04640df406f9c0a34cc07d8dba809f486c067404d802200ea025c5450019011611584b880833a6c74e86531c9900be6ca82c28057166c2d4862e80532f646b3402780820244013802907da00aa014c091004e00a405a802f07aa16f40d0402f8122009c020802a805302440138041005200ae01580468053024416e8091004e044c090802901c2082c114921b064600bc07283950ca20df2017c0290122009c09080e103f6180c90d83230452082c0898041071a00bc1cc83b507361944248402f8646044c090833303960a0a014c02901220b743ad802680530e2c0138091055600a4015c12105b900a6191827101220104013826d06a202a408982dc804f1c9c06b8041012204a40138339008d009e258809105b6078c013861f00520a3438e87bf06c201141e0804d00820edc01580f302360d6402583bf010e111410b806f0dba1eac0278664805302441b08045004e00bc11980410122011c2e482dd01e6046c1da835b06ee18cc0d08029068e0b241c7402f86c2009c2e48045005e04bc07b81a1064a04c416982c706a504c607a818307e903de02080f6825f009c025c233012100be845802786c20114020812f01220c8c02382c301ee00bc1db839b07460b7410b804d004e03cc08d8183054e0ed416883970d7e0eca017c2dd01e6046c025802f0eae1b84098835b06ee085c3984131805e1d5c3708fe704160c22025c02b06b20efc1e0804b042e04ec15382d107261afc1dc412f86720242022c09104420c22020c129025e010402281ac825f10a439383230122128c06b800f22e604840d2801106d61ae4112817d096d04a616e8090823b012401040f786c2092c22283a8810f0edc04383be81cb0d8c1ca837d08ba0cd201dc11d05fe00ec73a405d825203dc00d403b80760fdc15b403ba6c60adc09281ad02860514097803b00ba04c40ad819703da03941f7834b06cd056e00a871f1ef1054e8358e728263008c19d81e6825f095c17b8250824b04940a9411d84d6157c08e81970aea158c097813082a7128400d412f85ee01242ba82b0823b065c0ca81ad02a60bdc16b81f104be03b2070c3d10186033c070921b0405038606180bf0c15033e1a782e481530ec40e58346814f0ccc1d484410495026606781b0808f119c0b0800c802302e408e80bf022a0744008811301c2090c14482e70186011c0db817105c9011e04c8047025e119c00683af02c1026627c80a902de02640538389034e066208ec2090185037e26f8849217214740ad83eb018602fc00891bd023a070a06ac445001901f603e800c803706bc1a680df067e006c057801b0afa0352050d2990141037e0d780df063d002e0c881b10ab60f8412e80a3001607d218fd0d7035e0d5217ac437001906be1d5867505e9040e2a0800c81bf0cdc081401b86d20c7c024801b035e037c4da840707c60e0a203c0df136a0c7c024801b100a0da400f838392c20e0c5af40df835e0c7c024801b210a037c4b041af863e201420381af07c2007a0d7c369075626a41b4831f0092006c4cc89e3070605344b083c321aa154c0d789d6880f26a44da8369077a278c4cc841b13ad0c7e17f83ff06d1067e0cf831e840f067c1034233833e08ca187c19f061d040e0cf810287f7067c5a240d5833e035213ec19f04f901ee0cf807a85bf067c16f43dd833e1bda1e8c19f0e990f3e0cf86ea8797067c34243c9833e140a1c1c19f070505b60cf816c874f067c5a84311833e0c421d0c19f16950e7e0cf8c9e873b067c56e4387833e329a1c0c19f18510dbe0cf8ca286d3067c4e14355833e26721a6c19f13710cfe0cf8954865b067c657432b833e2b7a190c19f18c90c6e0cf8a56862b067c616430b833e32d217fc19f0d990be60cf8b4e85ab067c52942cf833e31aa166c19f18310b160cf8c60857b067c52042bb833e319a15cc19f117d0ade0cf836e84ef067c5f14273833e2fca133c19f17f109560cf8ae483c3067c571419d833e2af20c0c19f15c1055e0cf8aca829f067c5564149833e27b2084c19f1865038e0cf8cb881bb067c63440cf8e4e024406780dd1bde0d540fd82bc81bb39cc067809101ba067c2ba86cd05a90376117860e819f02440d680d7067e08bc17c4091819e080c04881ee819f06ac1338083a4360672033c0830019016612a83870c9e1a2a00cc19f17f5003602c800d19ae00640af868300ce31d42e78cce8033006418d407f8e4e0eb42034067801a335c0cf800d00b201fc0338cc10d9a10641d6862b0376033c185407f80ce003402c8049059a008457780dd033e003403382cd15de01fc66b40dd874e2732033c067001a2bbc66b81bb00b1019e1f09153001a0084162801f029e14e406e834d1f7e019c09c814921a6160a06ec059058a007c0a780dd001a273417482b881bb3004006c19f001a037420880e30212053c29c818102ae2ff415d81e083eb045406281ac82af01640718109029e14e40ab80dd065a) (ReplayFast.packedGroup 6 0x842be80af001e021c007808104d5008600f806b0afa02bc03f800f0296030c13581890f9e2fba00fc06b003e2b640498027012a00840d6402780d6007c567807f15b2024c41b868d001e024426880950aea009c5458aab06f62b4404b8103002a0bd404c80c5017a01ec03e800c8133131c0da8561032a14a425581630845025e9758ad2812b003c09c83ab02ce091a048c2fd001e2b6429f803105fe02441378e571d5e06b41d682a881271894035801f03762b3a048c00f0a7e216c182879a804f0bf401385ef0cd1021e0568bef09a20f1c1529376810306245f783c7038901ee34681d280d70b3c00f815700d601ce05782c480d7003c167853f003e055c2be856d05fe160c3cd90cf00d601cc0d8855b05be0b14050832080e706242b182df16a501ae035800e803f1a3419b800f048a00441f1801f079600c417f863b0a72216c26c91110f3a156c34f87c3253e01cc17682fd04ed01ce0088337048a0f8c00f803109b2451c939863b0322003c05b8665036a187c07680812706021c093406d820601b2031c4ef0d063f148bf836d0f96018c695841f052a10c406c40278f26433c320400f80f6003c0248030801f01ec0d782b906420b140078027012204e40d680c5017a0a7c039817e81233424190400f8642342409c82c5035a02b4031809102ae003c26781c1019a09da048c00f236203241908fc10f321e8c7ef86ef058a133c0488063020e02b48d481ac81230b141908fc10f323f7c6ef813922f6012c0aa407b80160af41d58a450c4a0c8c03d935b1bf60dfa03dc2bd1022293c03d8031148a02bc4f583e3003d01ee1d5856d16e6003c00889eb0682003c1d5856d00f60fc43a490b30b0901ee1758a2280e745ec025400f809200c4008800f15a601cc01380c315b206b409c929b0962006c08c800b130e2a2a039c00f00220124569803100ce45ec567400f80e6003c0d68139009200c46848414801f06b40a28139001e0124018832100f60b140489167047e012c06a81a3001902460d681390062426c258819f01b6048a013c3af004d01ee19080490062019c8b382c480e7003c06180b9017e0ebc0138073047e086c04c404d87560132032c04b00ce05fa026c031009a0194008807b14922fdc3d1874b084e2fa203dc03121260f0c3438a2280cb00c40328449212501960188a49189a2b4a026c031009a0194224909300610196018804d082a2b4a026c01122a60eec09a4031991e0134610803105760eac5f586b7190e0ba438a404d80620aec647806501f22b545f58519273e1d143c9804c80cb0aec525803117d6139c86b8ad4809b144c9788c86806300440bc4007829a4e7c5f583c505fa0fcc3a080ef181a032c39681d50e8a433c3a1876527262c6c0c6818b0aa2152c0c484f10062440413d853300ca03f407a8c7f0916121c2db8413000d00c62ba8139036a02b463f84d10916121c2db841300621b3c3a7825308490076005804d078a00742ba807b027206b40d880c303120bcc58d407b8aea01ec1c891010312433c13587452652030a03dc52b0a7a01b60498588803b00740a8804d802200840d6813915a61c3c56c40218022030c03f8ace803b0074008844907f9007600584d905fa07241de83c31f761e6c3c98fc517dd002e026801d0372002c18083fe8017007400583e107760134036807b012a008429c8091057e2e22048c04d001600841dd807b012a02941f940878442034a005c01d21ae002c03d8095003a454c0108539009a01b40af808710b61e8c3a580f117d9021e026801d22a600840af807b203e0252006c00d25ea0362005c01d22a6008403d80950016435c09c808680f7047433a81651ce6007408682e1007a031c1f18dfa809b01ec0268049040d01b6008801c809b0074331807a803b007404b80950146038c4d080910f2e03bc0368097012a028c07189a10f2e03bc00e809105fe2c5402680dc814702a404bc0a3012d0236079808c811303cc04440eb81e603aa093c0f30621006e096801a8247049c00d41218256006a03bc0770035019e033801a8187030c00d411f89c2006a08dc11f00350466181801a80eb01d400d40bf817e006a05dc0bb003502e605c801a80e701cc00d40db81b6006a08bc11700350046008801a805f00bc125402b80560cca089c193038d033e067826881ef088c08740e584c60a5a046c43b0119038621d85fe801b11ac00640df88c6003206cc4650019035e230800c80ef01dc00640d588720032063d163028d02ae120845e8147007405180490042139c0dd8c168147007400d80910152028c67440a985fe0ffa051c07f0801007605480210146007416140a9960a07dc58640a38756078204bc57d07f5024e00684e300350246202801a80db057c5d48266809b291c133404381260c8a01bc2791c1d00be70982791c9d00ae70882791c9900a623380d4802b13740064011802a076c00881ad04ca435c6fd8011032209ac17f8e74802b00a4008802f0056050400a402b802200a401790d7035a0c0c01581df04ca05041b28f790b4a37bc1f3402ba1ae0044014802f060606b4040802b26aa09941b28152805f028c393830d010100a60c8801104d606cc7f6852700520bfc3604029805201340c881cd07c2036400881ad0d7e031c017860d08ae0202014c191039a))) (q (q (ReplayFast.packedGroup 6 0x3a6c1998031087a0fa4312827305da030a010c02b0666008400e82971c2200be194832f1cbe37cc7358133047500ae05a8e9d0526486c74d82ef07da3a64327800a804b163c00d40238cbe17ca00ec01d0356486c19d805c803b07bc253809f062600c400540018002008c17282030c260c1c00080230056080c00e85bd0b8e00bc0538441006d008e00e8009007602b4061802505d22c9c1ab8b28803b00040048013003a008c0b7803505d200e40208b27099e2caa020c40b000d00e61748b271656133c1998e1107d23a1c1c483291cbd00d60008009003a004c1878e110012004c1d383a11ed21e647ef830f06660cbc6ef82f88047002401d80230002007400980ad0c3e0a7400582fd05da0e9c1d0830f050a15ac7088e390f321d940c3848908e611d42c580328047000400e8009002600ac178830e803b00ec00e80c2800300ec1f280011cde00040118e6a804b0e841ab82f88047197c00540138aea040c2c4400180760f9417b92330002043c0f986d50c1610bc14b85b11d5a3a9c74b8e9f0cba110413a400185ee48cc01d83e51d5a0bdc919803b00023a7c14080bd0186076c08280ff1a92004c6e6400183e6002401d83e505ee076c1c2824b00860ccc36a860b014e011c1d480c3017a0a5c022848101fe004c6de82870001004e04d811100a2044a004c0090416008c067835f00260094105804c8063010424b8e530cbe3aaa009c009004600c40b78517002500c6004820b01c2013c01880130012002c17d80670236082c96282b7007100c6105804f002600d400485bd0046033c6828e450156393402a80d70bf617642ed803100a605d4044403180ce01dc06b85a30bb600c41b24055809e002c1058023019e135c061404f8012004c011851704a100e62568e708027082c0098039009a34dc00582fb004603b410580cf018500fe33d80068047004c004820b004600e418e8125007e0d8469b8d2d04fe0a646a2805500ae013c6a340559a5a34dc371801a807f008c1058009002600e418e8125007e38741928d7d04fe040414c801b1c52015c715804f8ca6002a01fc2130046082c00480130072022c4118e5480730614012c025041e084c702402580260ad470e40238046004c1eb820b004a00e401f8e05065e0adc0bb8de8807f082c0048023004a117c1068e110016196432f8e17258a385201cd0ff1c11009601180131c3e38041eb820b056e05dc1978de680470024105831d0075004e00480250416002400980230b9a0492012c5dd041649f2009c013004a3912018c03502b2057404480ba804b004c68280090bba082c676928b24fa0814010845b00c1008e392800880270024009816f0416177481e40218b3a0482009c20b0076004c00ec04f0405004e009820b0076002467685dd018649f403782191a75004e10580090bba1ccc0098009045a082c01d8ced0bba077400e83f903fe16fc2de8203018601bc10c8d48803b004c004822d041600ec67690390406030c03780b30432007469f4013841649e4004c20b00720024009805f00620b2c011840300aa07740b781e7013e009427c92770041008e011803e808b00d402a81dd01860c6410d808902ee04dc0bd8175068a4d7201fc01300be002401882cb00720114009800900620b2c035801e806308541068e128047008c14e806c803b001c1b9801c8047020c009c039041601cc009802307ca172401880cf05b20a2c092403184160a6400f86a10061008e011801300e600e401f806d052e011400f406d841600ea01fc0130012082c01f806d024900fe105803f2466352410f8ea68047082c01140138072004c0044073801200e4105810f0027004c21a8e2d042a3a9a009c073043e004a039ce270426350a004c0391c9e002433f8e1d0422381421a8e548013341401c820b00d600241a4801f00e6017c02a92770042020c14e803a8043079c0e7802080e7296401d406da05603a40054009841649ec100805f001248cc72a406b8072082c1a280f724f6017a01cce451ee2082c01c804d87ca00ea01ccf7104160d747378e6d0502085432e81d71c3e015401c9277004239c408d86051b0610b40b98e6880733dc41058e6d03ae00e410a8e1f00aa341c044808d009601341058e6d042a387c93e81d6809b178c0ac927a80630ab4092803904ad0086047800a803f0de41598006803b00742618f78803b077400e8055007600d40729039013e009410181130112030a00ecdc31c8634e409280fb01ca40e410180c2801f15d403640078042003c0dd8006801f001c010800f0a7e007c005801d11462aec00882fd009a043401882ff04de0cf41d683bb016e307497f86c503b10136007801f000e04e48ad8c1e803b003c010801d0016001c010800f009a0bf45d6810300d614fc22484f280d715d4170810d015a162409c84b108f21be486786ed0e8a042c23f83f2800f007c010800f184a01340038ad9021a002c09c8c8b17de14cc25f40078042007c612800f00160074026857d000e003a010c021003f007c005402180d600c416782cd00e60082035c2cf00d60b32039c683021a04e4908832080d7003c8ca8320804f030c0d6402180e6055a00fc06b0152007c0358021037631fa010c0210206007c2be80af0c4a15d40368589002a32141988bee8043007c03585730c4a) (ReplayFast.packedGroup 5 0x12416a81f700f100c61b780370ada0e1c17f825b0f321e6c83a87930492214c0148380800f48ec00382fe801300240df402d8e4e010c0184007809215f46fd90d707ba001c03c830b015e0602003c0e7005a483409f85330f0a001c36d81f722020952011c575018600aa005c02300150086010800a800b0014005405980b2002a02dc2af0015015e068800a80ab13140054053879e002a028c29b0015013e975800a809b0714005404b8662002a023c44f00150116930800a8087189c00540418c4a002a01dc4c9001500e6268800a806f1364005403589a6002a019c4c1001500c61d78322803f14e42b685830f323f7c0b28084803700c401d81ad04d6006c00f82e28063070c06181bc801b0bd4025806500ce051400640078cc6001a017c371027900ae1e9800680532c540034025832e001a011c62702d100860a7839d06f60caa00bc675002d007e03a801a803b0f7c003401785fe3aca004d13724b603aa002c5890002135c08140038a3a149406f40019d420014001800900023844199832f1be60f2473540058006082c0008e11002e350400e820f1c4a177481d8e9e8007000c71c83330042007c7268e87000a1afc74e40058002384400b8e9300060c5c019870b0e3238e400290311c4a3724817801d044e049c08b402187760dd41ec8006803f002c0108e990cae3a74000800305b605bc17f827d26aa1afc2ba8291003d0086000800305b605bc2de82ff228a3544009401780023844199832f1d3e172c6f94001800600040109361002d0086000802104620a840d681e51d3d008673580010542008400e82a303590086000822f0da9007674c8d4100523a4a000c0031c723934000801d03d607a401080251a820ab474d86091cd608dc1118e99004638942d981f9088a10ac74940219c9a00ac00040038666002c01b8e1100060ca474f906d1cbd000e00580371c2200846c58e9b03ce00bc6a080391b9201044d180210006002c01b81e700623a6411e8e6a80631c443aa80211b1606b40178d411d363c740188e9280071c44372800b006e00840f38d8b02d6049c01a80028083083c10e8e25205e3a6201ac021006900e606480f5024500be00580371c2200bc1994037804200dc14782991c9a009474d80010472008a01bc02100e2422c74d4035835a066c018c5cb1d3d00ae11a8e6a804300ac7268001003a0a740d4802b1c9a007414e8e9b052e38442dc80090042027c0ef8333006200dc74383e9006900de015801d052e38441998329065e3a7c72f8df31cd60d0c912403581860eec08a843f0846350402d92651c4a1c3416080b0806300ac726801d053a)) (q (ReplayFast.packedGroup 4 0xc9c2a780c08007005c00580090022007c029801b001e040c00a82f5007200840ce868d003a001c00140218016002400d800f00720054081801104aa01240a4802126b6004c68f80628043002c0248011066e002400d800f007200540298dfb1ecd006e00580110036095200fc01f002301240048011021a0b8486b8139015a003400580210616010402d402180160084027831a8043002c0348047062a1a0c02a401f80a60e9400383db26b60c8a00dc04f0301002600b857d001201241ee8013003e0cac010801a803f002c02080170afa02bc196801b0096006200dc00b004e003c09c80588013005c08682e1007a0044024800880073d9c68a824f0a52171c2de80028003047c000401380160c2c0b68180801b0054009400b835e00b401880c3035a04e40058381000e003416a801b0aea008c0179054803700c4008839d185e0dba006c13900160e04024836f00f211641c3400b8062002c16a804902b20dbc03c802d018606b409c909b096200d4019800d073d002e018801f001600b4011400b80361c9c005401b8062007c0218011073a052c00d811f073e0144139401b8062030c013813900360e1c03c811921da0e847ef87cd0089009e2ba802703621c9c0058024808700c4007801f803e0dba01bc18f079a0132018c031070e) (q (ReplayFast.packedGroup 2 0x15f402483dd000e001400a800d0aea01240128029007e093404e802a800b001c2ba8004801b00dc00c4007800615f40dc804907ba003c0098007004d00060058109000606e4004800d0076005c2be804907ba0044000400d802e0034004401180d2015c00c4007801615f400181b900920f7401d80410272) (ReplayFast.packedGroup 0 0xd780010afa005a000c00b000202bc0014001802e000400181b90012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29010 : (runProg 6 (evenMask 217) (s29010,get4 s29010 0) p29010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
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
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6667 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6681 := (m.poolC false [51, 57] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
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
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h58 h62 h64 h78 h80 h87 h90 h102 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s29010 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4032,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z983 u87 87),(R Z4944 u102 102),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1660,(R (R Z5555 u87 87) u120 120),Z1660,Z1660⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7293 u16 16) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z184,(R Z4354 u120 120),Z184,Z184⟩,⟨Z1110,(R Z5047 u120 120),Z1110,Z1110⟩,⟨Z1955,(R Z5732 u106 106),Z1955,Z1955⟩,⟨(R u43 Z3007 43),(R (R Z7367 u16 16) u80 80),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z365,(R Z4612 u124 124),Z365,Z365⟩,⟨Z1238,(R Z5295 u124 124),Z1238,Z1238⟩,⟨(R u43 Z2210 43),(R (R Z6234 u16 16) u80 80),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3462,Z7574,Z3462,Z3462⟩⟩,⟨⟨(R Z614 u80 80),Z4804,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1488,(R (R Z5427 u87 87) u120 120),Z1488,Z1488⟩,⟨(R Z2457 u16 16),(R (R Z6920 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3712,Z7778,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4105 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1016,(R Z4963 u124 124),Z1016,Z1016⟩,⟨Z1742,Z5658,Z1742,Z1742⟩,⟨(R u62 Z2742 62),(R (R Z7311 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4412 u87 87) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1133,(R Z5214 u102 102),Z1133,Z1133⟩,⟨Z2028,(R (R Z5762 u102 102) u106 106),Z2028,Z2028⟩,⟨(R u127 (R u109 Z3145 109) 127),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨Z395,(R (R Z4680 u106 106) u120 120),Z395,Z395⟩,⟨(R Z1302 u90 90),(R Z5323 u120 120),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2234 107),Z6677,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3536,Z7627,Z3536,Z3536⟩⟩,⟨⟨(R u109 Z664 109),Z4842,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u62 Z1523 62),(R Z5461 u124 124),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u113 Z2513 113),Z6959,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3763,Z7834,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4228,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1035,Z5002,Z1035,Z1035⟩,⟨Z1849,(R Z5680 u102 102),Z1849,Z1849⟩,⟨Z2793,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2793,Z2793⟩⟩,⟨⟨Z285,Z4516,Z285,Z285⟩,⟨Z1153,(R Z5250 u102 102),Z1153,Z1153⟩,⟨Z2057,(R (R Z5792 u102 102) u120 120),Z2057,Z2057⟩,⟨(R u127 (R Z3258 u111 111) 127),(R Z7421 u58 58),(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩,⟨⟨(R u26 Z479 26),(R Z4743 u102 102),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R Z1385 u28 28),(R Z5367 u106 106),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2273 107),(R (R Z6773 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3614,Z7682,Z3614,Z3614⟩⟩,⟨⟨(R Z748 u16 16),(R Z4864 u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1575,(R (R Z5484 u102 102) u120 120),Z1575,Z1575⟩,⟨(R u113 Z2551 113),(R (R Z7056 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4288,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1094 u87 87),Z5022,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1883,(R Z5709 u102 102),Z1883,Z1883⟩,⟨Z2859,(R (R (R Z7351 u16 16) u58 58) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z335,(R Z4566 u106 106),Z335,Z335⟩,⟨Z1205,(R Z5271 u106 106),Z1205,Z1205⟩,⟨Z2084,(R (R (R Z5824 u102 102) u106 106) u120 120),Z2084,Z2084⟩,⟨Z3359,(R Z7466 u58 58),Z3359,Z3359⟩⟩,⟨⟨(R u107 Z557 107),(R Z4781 u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1447,(R (R Z5393 u102 102) u120 120),Z1447,Z1447⟩,⟨(R u109 Z2326 109),Z6814,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3658,(R (R Z7746 u28 28) u58 58),Z3658,Z3658⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4894 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 Z1614 127),(R (R Z5529 u87 87) u124 124),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2614 113),(R Z7165 u58 58),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4056,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z988 u87 87),(R Z4948 u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1669,(R (R (R Z5562 u87 87) u102 102) u120 120),Z1669,Z1669⟩,⟨(R u49 Z2688 49),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z188,(R Z4374 u87 87),Z188,Z188⟩,⟨Z1114,(R Z5194 u87 87),Z1114,Z1114⟩,⟨Z1966,(R (R Z5739 u106 106) u120 120),Z1966,Z1966⟩,⟨(R u127 (R u107 Z3037 107) 127),(R (R Z7372 u16 16) u80 80),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨Z376,(R Z4630 u102 102),Z376,Z376⟩,⟨(R Z1248 u87 87),(R Z5303 u120 120),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u43 Z2216 43),(R (R (R Z6255 u16 16) u28 28) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3467,Z7584,Z3467,Z3467⟩⟩,⟨⟨Z618,(R Z4810 u124 124),Z618,Z618⟩,⟨Z1503,Z5445,Z1503,Z1503⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z6925 u16 16) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨Z3719,Z7787,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4109 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1022,(R (R Z4971 u87 87) u102 102),Z1022,Z1022⟩,⟨(R (R Z1779 u102 102) u106 106),(R Z5664 u102 102),(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,⟨Z2750,(R (R Z7316 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z239 65),Z4478,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1137,(R Z5223 u87 87),Z1137,Z1137⟩,⟨(R Z2043 u111 111),(R Z5768 u106 106),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R (R Z7391 u16 16) u64 64) u80 80),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4698 u124 124),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u26 Z1312 26),(R (R Z5334 u87 87) u106 106),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z6709 u58 58) u64 64),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3569,(R (R Z7650 u28 28) u58 58),Z3569,Z3569⟩⟩,⟨⟨(R u78 Z716 78),(R Z4846 u124 124),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u26 Z1530 26),(R Z5467 u106 106),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2517 113),Z6978,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3773,(R (R Z7842 u58 58) u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z87,(R Z4238 u120 120),Z87,Z87⟩,⟨Z1042,(R Z5006 u106 106),Z1042,Z1042⟩,⟨Z1858,(R (R Z5684 u102 102) u124 124),Z1858,Z1858⟩,⟨(R u127 Z2827 127),(R (R Z7335 u16 16) u80 80),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z300,Z4528,Z300,Z300⟩,⟨Z1161,(R Z5255 u124 124),Z1161,Z1161⟩,⟨Z2061,(R Z5798 u120 120),Z2061,Z2061⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7429,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z512,(R Z4747 u120 120),Z512,Z512⟩,⟨Z1391,Z5373,Z1391,Z1391⟩,⟨(R u45 Z2300 45),(R (R (R Z6777 u16 16) u58 58) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3618,(R (R Z7695 u28 28) u58 58),Z3618,Z3618⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4870 u106 106),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1583,(R (R Z5495 u106 106) u120 120),Z1583,Z1583⟩,⟨(R u113 Z2555 113),(R (R Z7062 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3854⟩⟩,⟨⟨⟨Z159,(R Z4314 u87 87),Z159,Z159⟩,⟨Z1098,(R Z5026 u124 124),Z1098,Z1098⟩,⟨Z1887,(R Z5713 u120 120),Z1887,Z1887⟩,⟨(R Z2866 u64 64),(R (R (R Z7355 u16 16) u28 28) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z348,(R Z4574 u120 120),Z348,Z348⟩,⟨Z1209,Z5278,Z1209,Z1209⟩,⟨(R (R Z2099 u102 102) u120 120),(R (R (R Z5832 u102 102) u120 120) u124 124),(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨Z3393,(R (R Z7488 u58 58) u64 64),Z3393,Z3393⟩⟩,⟨⟨(R Z587 u16 16),Z4789,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z5404 u106 106) u120 120),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 Z2330 45),Z6849,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3675,(R (R Z7757 u28 28) u58 58),Z3675,Z3675⟩⟩,⟨⟨Z921,Z4925,Z921,Z921⟩,⟨Z1627,(R (R Z5536 u87 87) u106 106),Z1627,Z1627⟩,⟨Z2633,(R (R Z7176 u16 16) u80 80),Z2633,Z2633⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4078,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z993,Z4955,Z993,Z993⟩,⟨(R Z1677 u80 80),(R (R (R Z5574 u87 87) u106 106) u124 124),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2713 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z192,(R Z4384 u87 87),Z192,Z192⟩,⟨Z1123,(R Z5202 u106 106),Z1123,Z1123⟩,⟨Z2006,(R (R Z5747 u120 120) u124 124),Z2006,Z2006⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R (R Z7376 u16 16) u64 64) u80 80),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨Z380,(R (R Z4640 u102 102) u124 124),Z380,Z380⟩,⟨(R (R Z1252 u87 87) u120 120),Z5315,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u43 Z2223 43),(R Z6486 u58 58),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3495,Z7599,Z3495,Z3495⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4818 u87 87) u102 102),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1514,(R Z5450 u120 120),Z1514,Z1514⟩,⟨(R u49 Z2505 49),(R (R Z6929 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3735,(R (R Z7796 u58 58) u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4200 u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1027,(R (R Z4976 u87 87) u124 124),Z1027,Z1027⟩,⟨Z1784,(R Z5668 u120 120),Z1784,Z1784⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7321 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z263,Z4488,Z263,Z263⟩,⟨Z1142,(R (R Z5227 u87 87) u102 102),Z1142,Z1142⟩,⟨Z2049,(R Z5774 u106 106),Z2049,Z2049⟩,⟨(R u62 (R Z3183 u58 58) 62),(R (R (R Z7395 u16 16) u58 58) u80 80),(R u62 (R Z3183 u58 58) 62),(R u62 (R Z3183 u58 58) 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4734,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R u26 Z1329 26) u28 28) u58 58),(R Z5355 u102 102),(R (R (R u26 Z1329 26) u28 28) u58 58),(R (R (R u26 Z1329 26) u28 28) u58 58)⟩,⟨(R u43 Z2245 43),Z6739,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3575,(R Z7658 u58 58),Z3575,Z3575⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4854,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1547,(R Z5473 u102 102),Z1547,Z1547⟩,⟨Z2522,Z7004,Z2522,Z2522⟩,⟨Z3799,(R (R Z7851 u58 58) u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4254,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1065,Z5012,Z1065,Z1065⟩,⟨Z1869,(R Z5690 u124 124),Z1869,Z1869⟩,⟨Z2843,(R (R Z7339 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z310,Z4536,Z310,Z310⟩,⟨Z1165,Z5261,Z1165,Z1165⟩,⟨Z2065,(R (R Z5804 u106 106) u124 124),Z2065,Z2065⟩,⟨Z3325,Z7435,Z3325,Z3325⟩⟩,⟨⟨(R u43 Z531 43),(R Z4770 u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1407,Z5377,Z1407,Z1407⟩,⟨(R u45 Z2310 45),Z6781,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3633,Z7708,Z3633,Z3633⟩⟩,⟨⟨(R Z776 u111 111),(R (R Z4877 u102 102) u106 106),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1599,(R (R Z5503 u120 120) u124 124),Z1599,Z1599⟩,⟨(R u49 Z2576 49),Z7098,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3861⟩⟩,⟨⟨⟨Z165,Z4332,Z165,Z165⟩,⟨Z1102,(R (R Z5032 u102 102) u120 120),Z1102,Z1102⟩,⟨(R u45 Z1892 45),(R Z5719 u106 106),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z7359 u16 16) u28 28) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4592 u102 102),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1215,(R Z5282 u124 124),Z1215,Z1215⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5844 u124 124),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3401,(R Z7522 u28 28),Z3401,Z3401⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4793 u106 106),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1466,(R (R Z5412 u120 120) u124 124),Z1466,Z1466⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6853,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3683,(R (R Z7766 u28 28) u58 58),Z3683,Z3683⟩⟩,⟨⟨Z932,(R Z4929 u102 102),Z932,Z932⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5542 u87 87),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2647,(R (R Z7180 u16 16) u80 80),Z2647,Z2647⟩,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4092 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1001,Z4959,Z1001,Z1001⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5653,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2720 113),(R (R (R Z7305 u16 16) u58 58) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4400 u87 87) u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1128,Z5210,Z1128,Z1128⟩,⟨Z2021,Z5756,Z2021,Z2021⟩,⟨(R (R (R Z3078 u28 28) u58 58) u64 64),(R (R Z7383 u16 16) u80 80),(R (R (R Z3078 u28 28) u58 58) u64 64),(R (R (R Z3078 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z386,(R Z4664 u124 124),Z386,Z386⟩,⟨Z1270,(R Z5319 u102 102),Z1270,Z1270⟩,⟨(R u107 Z2228 107),(R (R Z6562 u28 28) u58 58),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3517,(R Z7604 u64 64),Z3517,Z3517⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4823 u87 87) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1518,(R Z5456 u102 102),Z1518,Z1518⟩,⟨(R u113 Z2509 113),Z6934,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3759,(R Z7828 u58 58),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4212,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1031,(R Z4996 u106 106),Z1031,Z1031⟩,⟨(R u107 Z1819 107),(R Z5674 u106 106),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z7326 u16 16) u80 80),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u78 Z275 78),(R Z4498 u120 120),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1146,(R (R Z5232 u87 87) u124 124),Z1146,Z1146⟩,⟨Z2053,(R (R Z5783 u120 120) u124 124),Z2053,Z2053⟩,⟨(R u127 Z3241 127),Z7411,(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩,⟨⟨Z459,Z4739,Z459,Z459⟩,⟨Z1371,(R Z5360 u124 124),Z1371,Z1371⟩,⟨(R u43 Z2249 43),(R (R Z6768 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3593,Z7675,Z3593,Z3593⟩⟩,⟨⟨Z724,(R Z4860 u102 102),Z724,Z724⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5477 u120 120),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u49 Z2529 49),(R (R Z7036 u58 58) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4276,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1089 u87 87),Z5016,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1877,(R Z5698 u120 120),Z1877,Z1877⟩,⟨Z2850,(R (R (R Z7343 u16 16) u28 28) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z328,Z4556,Z328,Z328⟩,⟨Z1173,(R Z5265 u124 124),Z1173,Z1173⟩,⟨Z2069,(R (R Z5817 u102 102) u106 106),Z2069,Z2069⟩,⟨Z3337,Z7457,Z3337,Z3337⟩⟩,⟨⟨(R u107 Z548 107),(R Z4776 u102 102),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1411,(R Z5384 u106 106),Z1411,Z1411⟩,⟨(R u109 Z2315 109),Z6794,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3649,(R (R Z7732 u58 58) u64 64),Z3649,Z3649⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4885 u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u127 Z1605 127),(R (R Z5524 u87 87) u102 102),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2603 113),Z7138,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3866⟩⟩,⟨⟨⟨Z175,(R Z4346 u106 106),Z175,Z175⟩,⟨Z1106,(R Z5039 u124 124),Z1106,Z1106⟩,⟨(R Z1939 u102 102),(R (R Z5726 u102 102) u106 106),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R (R (R Z2997 u90 90) u106 106) u126 126),(R (R Z7363 u16 16) u80 80),(R (R (R Z2997 u90 90) u106 106) u126 126),(R (R (R Z2997 u90 90) u106 106) u126 126)⟩⟩,⟨⟨Z357,(R Z4600 u106 106),Z357,Z357⟩,⟨Z1219,(R (R Z5288 u102 102) u120 120),Z1219,Z1219⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z5857 u106 106) u120 120) u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3436,Z7558,Z3436,Z3436⟩⟩,⟨⟨Z607,(R Z4799 u87 87),Z607,Z607⟩,⟨Z1471,(R Z5422 u87 87),Z1471,Z1471⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6892,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3691,(R Z7774 u58 58),Z3691,Z3691⟩⟩,⟨⟨Z941,(R Z4934 u124 124),Z941,Z941⟩,⟨Z1653,(R (R Z5547 u87 87) u120 120),Z1653,Z1653⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7255 u28 28) u58 58),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4036 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z984 u87 87),Z4945,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1662,(R (R Z5556 u87 87) u124 124),Z1662,Z1662⟩,⟨Z2681,(R (R Z7294 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z185,(R Z4356 u120 120),Z185,Z185⟩,⟨Z1111,(R Z5048 u124 124),Z1111,Z1111⟩,⟨Z1962,(R Z5734 u120 120),Z1962,Z1962⟩,⟨(R u43 Z3009 43),(R (R (R Z7368 u16 16) u58 58) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z369,(R Z4624 u102 102),Z369,Z369⟩,⟨Z1239,(R Z5298 u106 106),Z1239,Z1239⟩,⟨(R u43 Z2212 43),(R (R Z6242 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3463,(R Z7576 u58 58),Z3463,Z3463⟩⟩,⟨⟨Z615,(R Z4805 u102 102),Z615,Z615⟩,⟨Z1489,(R (R Z5428 u87 87) u124 124),Z1489,Z1489⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6922 u16 16) u28 28) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3713,Z7779,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4106 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1017,(R Z4968 u87 87),Z1017,Z1017⟩,⟨Z1754,(R Z5659 u120 120),Z1754,Z1754⟩,⟨(R u62 Z2745 62),(R (R Z7312 u16 16) u80 80),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u65 Z232 65),Z4470,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1134,Z5217,Z1134,Z1134⟩,⟨Z2029,(R Z5763 u102 102),Z2029,Z2029⟩,⟨(R u127 (R u109 Z3147 109) 127),(R (R Z7388 u16 16) u80 80),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨Z398,(R (R Z4682 u106 106) u124 124),Z398,Z398⟩,⟨(R Z1304 u90 90),(R Z5324 u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2238 107),(R Z6681 u58 58),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3546,(R Z7628 u58 58),Z3546,Z3546⟩⟩,⟨⟨(R u78 Z705 78),(R Z4843 u106 106),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u26 Z1524 26),Z5464,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2514 113),Z6962,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3764,Z7837,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4232 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1036,Z5003,Z1036,Z1036⟩,⟨Z1850,(R (R Z5681 u102 102) u106 106),Z1850,Z1850⟩,⟨Z2797,(R (R Z7332 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨(R u78 Z287 78),Z4518,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1158,(R Z5252 u106 106),Z1158,Z1158⟩,⟨Z2058,(R (R Z5793 u102 102) u124 124),Z2058,Z2058⟩,⟨(R u127 (R Z3260 u111 111) 127),(R Z7422 u64 64),(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩,⟨⟨(R u78 Z486 78),Z4744,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1387,Z5368,Z1387,Z1387⟩,⟨(R u107 Z2275 107),(R (R Z6774 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3615,(R Z7683 u58 58),Z3615,Z3615⟩⟩,⟨⟨(R Z749 u16 16),(R Z4865 u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1577,(R (R Z5485 u102 102) u124 124),Z1577,Z1577⟩,⟨(R u113 Z2552 113),(R (R Z7057 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3829⟩⟩,⟨⟨⟨Z141,Z4296,Z141,Z141⟩,⟨Z1095,(R Z5023 u106 106),Z1095,Z1095⟩,⟨Z1884,Z5710,Z1884,Z1884⟩,⟨(R Z2861 u64 64),(R (R (R Z7352 u16 16) u64 64) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z341,(R Z4568 u106 106),Z341,Z341⟩,⟨Z1206,(R Z5273 u120 120),Z1206,Z1206⟩,⟨Z2093,(R (R (R Z5825 u102 102) u106 106) u124 124),Z2093,Z2093⟩,⟨Z3375,Z7475,Z3375,Z3375⟩⟩,⟨⟨(R u107 Z558 107),Z4784,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1456,(R Z5397 u106 106),Z1456,Z1456⟩,⟨(R u109 Z2327 109),Z6824,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3671,(R (R Z7752 u28 28) u58 58),Z3671,Z3671⟩⟩,⟨⟨Z883,(R (R Z4898 u120 120) u124 124),Z883,Z883⟩,⟨(R u127 Z1617 127),(R Z5532 u87 87),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2616 113),(R Z7168 u58 58),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4060,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z989,(R Z4949 u124 124),Z989,Z989⟩,⟨(R Z1672 u80 80),(R (R Z5569 u87 87) u124 124),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u49 Z2694 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z189,(R Z4376 u87 87),Z189,Z189⟩,⟨Z1115,Z5197,Z1115,Z1115⟩,⟨Z1967,(R (R Z5740 u106 106) u124 124),Z1967,Z1967⟩,⟨(R u127 (R u107 Z3042 107) 127),(R (R Z7373 u16 16) u80 80),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4632 u102 102),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z5304 u124 124),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u43 Z2217 43),(R (R Z6258 u16 16) u80 80),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3488,(R Z7588 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u45 Z631 45),(R Z4814 u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1506,(R Z5446 u102 102),Z1506,Z1506⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z6926 u16 16) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3721,(R Z7789 u58 58),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4111 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R (R Z4973 u87 87) u106 106),Z1023,Z1023⟩,⟨(R Z1780 u102 102),Z5665,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u62 Z2754 62),(R (R Z7317 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z244,Z4480,Z244,Z244⟩,⟨Z1138,(R Z5224 u87 87),Z1138,Z1138⟩,⟨(R Z2044 u111 111),Z5769,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (R Z7392 u16 16) u80 80),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4700 u124 124),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u26 Z1313 26),(R Z5335 u87 87),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2242,(R (R Z6710 u58 58) u64 64),Z2242,Z2242⟩,⟨Z3570,Z7654,Z3570,Z3570⟩⟩,⟨⟨(R u78 Z717 78),Z4849,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u62 (R u26 Z1532 26) 62),Z5468,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u113 Z2518 113),(R Z6990 u58 58),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3774,Z7843,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4240 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1044,Z5007,Z1044,Z1044⟩,⟨Z1859,(R Z5687 u106 106),Z1859,Z1859⟩,⟨(R u127 Z2830 127),(R (R Z7336 u16 16) u80 80),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z305,(R Z4530 u106 106),Z305,Z305⟩,⟨Z1162,Z5258,Z1162,Z1162⟩,⟨Z2062,(R Z5799 u124 124),Z2062,Z2062⟩,⟨(R u127 Z3300 127),Z7430,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4748 u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1393,(R Z5374 u102 102),Z1393,Z1393⟩,⟨(R u45 Z2301 45),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3619,Z7701,Z3619,Z3619⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4871,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1584,(R (R Z5496 u106 106) u124 124),Z1584,Z1584⟩,⟨(R u113 Z2556 113),(R (R Z7065 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3858⟩⟩,⟨⟨⟨Z160,(R Z4316 u87 87),Z160,Z160⟩,⟨Z1099,(R Z5029 u102 102),Z1099,Z1099⟩,⟨Z1888,(R Z5714 u124 124),Z1888,Z1888⟩,⟨(R u113 Z2928 113),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4576 u120 120),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1210,(R Z5279 u106 106),Z1210,Z1210⟩,⟨(R Z2100 u120 120),(R Z5838 u106 106),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3394,Z7504,Z3394,Z3394⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4790,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z5405 u106 106) u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u45 Z2331 45),Z6850,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3677,(R (R Z7761 u28 28) u58 58),Z3677,Z3677⟩⟩,⟨⟨Z922,Z4926,Z922,Z922⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5537 u87 87),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨Z2639,(R (R Z7177 u16 16) u80 80),Z2639,Z2639⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4080,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z995,Z4956,Z995,Z995⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5577 u87 87) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2714 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z193,(R Z4388 u87 87),Z193,Z193⟩,⟨Z1124,Z5203,Z1124,Z1124⟩,⟨Z2017,(R Z5753 u102 102),Z2017,Z2017⟩,⟨(R (R (R Z3074 u28 28) u58 58) u64 64),(R (R Z7377 u16 16) u80 80),(R (R (R Z3074 u28 28) u58 58) u64 64),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z382,(R Z4652 u106 106),Z382,Z382⟩,⟨(R Z1253 u120 120),Z5316,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u43 Z2224 43),(R Z6526 u58 58),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3498,Z7601,Z3498,Z3498⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4820 u87 87) u106 106),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1515,(R Z5451 u124 124),Z1515,Z1515⟩,⟨(R u113 Z2506 113),(R (R (R Z6930 u16 16) u58 58) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3739,Z7803,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4206,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1028,Z4991,Z1028,Z1028⟩,⟨(R u43 Z1789 43),(R Z5669 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R (R Z7322 u16 16) u28 28) u80 80),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4492 u106 106),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1143,(R (R Z5229 u87 87) u106 106),Z1143,Z1143⟩,⟨Z2050,(R (R Z5775 u106 106) u120 120),Z2050,Z2050⟩,⟨(R (R u62 (R Z3184 u58 58) 62) u64 64),(R (R (R (R Z7397 u16 16) u58 58) u64 64) u80 80),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4735,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R u26 Z1330 26) u28 28) u58 58),(R Z5357 u106 106),(R (R (R u26 Z1330 26) u28 28) u58 58),(R (R (R u26 Z1330 26) u28 28) u58 58)⟩,⟨(R u43 Z2246 43),(R (R Z6764 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3578,(R Z7659 u64 64),Z3578,Z3578⟩⟩,⟨⟨(R (R u78 Z721 78) u80 80),(R Z4855 u120 120),(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨(R u78 Z1548 78),Z5474,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u49 Z2523 49),Z7005,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3800,(R (R Z7852 u58 58) u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4256,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1067,(R Z5013 u102 102),Z1067,Z1067⟩,⟨Z1870,(R Z5693 u106 106),Z1870,Z1870⟩,⟨Z2844,(R (R Z7340 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z315,(R Z4540 u120 120),Z315,Z315⟩,⟨Z1167,(R Z5262 u106 106),Z1167,Z1167⟩,⟨Z2066,(R Z5807 u120 120),Z2066,Z2066⟩,⟨Z3327,(R Z7442 u58 58),Z3327,Z3327⟩⟩,⟨⟨(R u107 Z542 107),Z4773,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1408,(R Z5378 u120 120),Z1408,Z1408⟩,⟨(R u45 Z2311 45),Z6784,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3635,(R Z7710 u58 58),Z3635,Z3635⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4878 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1601,(R Z5521 u87 87),Z1601,Z1601⟩,⟨(R u49 Z2579 49),Z7109,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3862⟩⟩,⟨⟨⟨Z172,Z4334,Z172,Z172⟩,⟨Z1103,(R (R Z5033 u102 102) u124 124),Z1103,Z1103⟩,⟨(R u45 Z1898 45),Z5720,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R (R Z7360 u16 16) u28 28) u58 58) u80 80),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z353,Z4594,Z353,Z353⟩,⟨Z1216,(R Z5285 u102 102),Z1216,Z1216⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5847 u120 120) u124 124),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3432,Z7532,Z3432,Z3432⟩⟩,⟨⟨Z594,Z4794,Z594,Z594⟩,⟨Z1467,(R Z5419 u87 87),Z1467,Z1467⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6876 u58 58),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3684,(R (R (R Z7768 u28 28) u58 58) u64 64),Z3684,Z3684⟩⟩,⟨⟨(R Z933 u90 90),(R Z4931 u106 106),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5543 u87 87) u102 102),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨Z2648,(R (R Z7182 u16 16) u80 80),Z2648,Z2648⟩,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4096,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1002,(R Z4960 u106 106),Z1002,Z1002⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5654,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2725 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4404 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1129,Z5211,Z1129,Z1129⟩,⟨Z2023,(R Z5757 u120 120),Z2023,Z2023⟩,⟨Z3105,(R (R Z7384 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z389,(R Z4674 u106 106),Z389,Z389⟩,⟨Z1292,Z5320,Z1292,Z1292⟩,⟨(R u107 Z2229 107),(R Z6594 u58 58),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3525,Z7608,Z3525,Z3525⟩⟩,⟨⟨(R u109 Z659 109),Z4838,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1519,(R Z5458 u106 106),Z1519,Z1519⟩,⟨(R u113 Z2510 113),Z6937,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3760,(R Z7829 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4216,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1032,Z4997,Z1032,Z1032⟩,⟨Z1837,Z5675,Z1837,Z1837⟩,⟨Z2787,(R (R Z7327 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z276,(R Z4500 u120 120),Z276,Z276⟩,⟨Z1147,Z5247,Z1147,Z1147⟩,⟨Z2054,(R Z5789 u102 102),Z2054,Z2054⟩,⟨(R u127 Z3242 127),(R Z7413 u28 28),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z463,Z4740,Z463,Z463⟩,⟨(R Z1381 u28 28),Z5363,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2250 43),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3595,Z7678,Z3595,Z3595⟩⟩,⟨⟨Z741,Z4861,Z741,Z741⟩,⟨Z1572,(R Z5478 u124 124),Z1572,Z1572⟩,⟨(R u49 Z2532 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4277,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1090 u87 87),(R Z5017 u120 120),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1880,(R Z5699 u124 124),Z1880,Z1880⟩,⟨Z2852,(R (R Z7344 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z330,(R Z4558 u102 102),Z330,Z330⟩,⟨Z1201,Z5268,Z1201,Z1201⟩,⟨Z2072,(R (R Z5819 u102 102) u120 120),Z2072,Z2072⟩,⟨Z3339,Z7458,Z3339,Z3339⟩⟩,⟨⟨(R u107 Z551 107),(R Z4778 u106 106),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1412,Z5385,Z1412,Z1412⟩,⟨(R u109 Z2316 109),Z6797,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3653,(R Z7733 u28 28),Z3653,Z3653⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4889 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 Z1608 127),(R (R Z5526 u87 87) u106 106),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2604 113),Z7140,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3868⟩⟩,⟨⟨⟨Z176,(R Z4348 u106 106),Z176,Z176⟩,⟨Z1107,(R Z5042 u106 106),Z1107,Z1107⟩,⟨Z1944,(R Z5727 u102 102),Z1944,Z1944⟩,⟨(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126),(R (R Z7364 u16 16) u80 80),(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126),(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z359,Z4604,Z359,Z359⟩,⟨Z1220,(R (R Z5289 u102 102) u124 124),Z1220,Z1220⟩,⟨(R Z2176 u58 58),(R (R Z5863 u120 120) u124 124),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨Z3437,(R Z7562 u58 58),Z3437,Z3437⟩⟩,⟨⟨Z611,Z4801,Z611,Z611⟩,⟨Z1472,(R (R Z5423 u87 87) u102 102),Z1472,Z1472⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6917 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3707,(R Z7775 u64 64),Z3707,Z3707⟩⟩,⟨⟨Z959,Z4937,Z959,Z959⟩,⟨Z1655,(R (R Z5548 u87 87) u124 124),Z1655,Z1655⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7263 u58 58),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4038 u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z985 u87 87),(R Z4946 u106 106),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1664,(R (R (R Z5560 u87 87) u102 102) u106 106),Z1664,Z1664⟩,⟨(R u49 Z2682 49),(R (R Z7295 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z186,(R Z4358 u124 124),Z186,Z186⟩,⟨Z1112,(R (R Z5051 u120 120) u124 124),Z1112,Z1112⟩,⟨Z1964,(R Z5735 u124 124),Z1964,Z1964⟩,⟨(R u43 Z3015 43),(R (R (R Z7369 u16 16) u64 64) u80 80),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z372,(R (R Z4626 u102 102) u106 106),Z372,Z372⟩,⟨Z1241,(R (R Z5299 u106 106) u120 120),Z1241,Z1241⟩,⟨(R u43 Z2213 43),(R (R Z6246 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3464,(R Z7577 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R Z616 u80 80),Z4808,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1491,Z5443,Z1491,Z1491⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6923 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3715,(R Z7780 u58 58),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4107 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1020,(R Z4969 u87 87),Z1020,Z1020⟩,⟨Z1755,(R Z5660 u124 124),Z1755,Z1755⟩,⟨(R u62 Z2748 62),(R (R Z7314 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u65 Z233 65),Z4472,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1135,(R Z5218 u120 120),Z1135,Z1135⟩,⟨Z2032,(R (R Z5764 u102 102) u120 120),Z2032,Z2032⟩,⟨(R u109 Z3150 109),(R (R Z7389 u16 16) u80 80),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4684 u106 106) u124 124),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1305 u90 90),(R Z5328 u87 87),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2239 107),(R Z6682 u58 58),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3564,(R (R Z7632 u58 58) u64 64),Z3564,Z3564⟩⟩,⟨⟨(R u78 Z714 78),Z4844,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u62 (R u26 Z1526 26) 62),(R Z5465 u102 102),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u113 Z2515 113),Z6967,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3765,(R Z7838 u58 58),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4234,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1038,(R Z5004 u102 102),Z1038,Z1038⟩,⟨Z1853,(R Z5682 u102 102),Z1853,Z1853⟩,⟨(R Z2809 u63 63),(R (R (R Z7333 u16 16) u28 28) u80 80),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u78 Z290 78),Z4520,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1159,Z5253,Z1159,Z1159⟩,⟨Z2059,(R Z5796 u106 106),Z2059,Z2059⟩,⟨(R u127 (R Z3261 u111 111) 127),(R Z7424 u28 28),(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4745 u106 106),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1388,(R Z5369 u120 120),Z1388,Z1388⟩,⟨(R u107 Z2277 107),(R (R Z6775 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3616,(R (R Z7687 u58 58) u64 64),Z3616,Z3616⟩⟩,⟨⟨Z750,(R Z4868 u102 102),Z750,Z750⟩,⟨Z1578,Z5489,Z1578,Z1578⟩,⟨(R u113 Z2553 113),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3830⟩⟩,⟨⟨⟨Z152,(R Z4300 u120 120),Z152,Z152⟩,⟨Z1096,Z5024,Z1096,Z1096⟩,⟨Z1885,(R Z5711 u106 106),Z1885,Z1885⟩,⟨(R Z2864 u64 64),(R (R (R Z7353 u16 16) u28 28) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z344,Z4570,Z344,Z344⟩,⟨Z1207,(R Z5274 u124 124),Z1207,Z1207⟩,⟨(R (R Z2096 u102 102) u120 120),(R (R Z5828 u102 102) u120 120),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨Z3378,Z7483,Z3378,Z3378⟩⟩,⟨⟨Z565,Z4787,Z565,Z565⟩,⟨(R Z1460 u90 90),(R Z5399 u120 120),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z6843 u28 28),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3672,(R (R Z7753 u28 28) u64 64),Z3672,Z3672⟩⟩,⟨⟨(R u26 Z894 26),Z4921,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R Z1619 u87 87),(R Z5533 u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2617 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4062,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z990,(R Z4952 u87 87),Z990,Z990⟩,⟨(R Z1674 u80 80),(R (R Z5572 u87 87) u106 106),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2708 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z190,(R Z4378 u87 87),Z190,Z190⟩,⟨Z1121,Z5199,Z1121,Z1121⟩,⟨Z1969,(R Z5743 u120 120),Z1969,Z1969⟩,⟨(R u127 (R u107 Z3044 107) 127),(R (R Z7374 u16 16) u80 80),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4636 u102 102) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R Z5307 u120 120) u124 124),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u43 Z2218 43),(R (R (R Z6286 u16 16) u58 58) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3489,(R Z7593 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u45 Z633 45),(R Z4815 u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1507,(R Z5448 u106 106),Z1507,Z1507⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z6927 u16 16) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨Z3722,Z7791,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4112 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1024,(R Z4974 u87 87),Z1024,Z1024⟩,⟨(R Z1781 u106 106),(R Z5666 u106 106),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨Z2757,(R (R (R Z7318 u16 16) u58 58) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z247,(R Z4482 u102 102),Z247,Z247⟩,⟨Z1140,(R Z5225 u87 87),Z1140,Z1140⟩,⟨(R Z2047 u111 111),(R Z5770 u120 120),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R (R u62 (R Z3181 u58 58) 62) u64 64),(R (R (R Z7393 u16 16) u58 58) u80 80),(R (R u62 (R Z3181 u58 58) 62) u64 64),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4710 u120 120) u124 124),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u26 Z1315 26),(R (R Z5337 u87 87) u124 124),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2243 43),(R (R Z6715 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3572,Z7655,Z3572,Z3572⟩⟩,⟨⟨(R (R u78 Z718 78) u80 80),Z4850,(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨(R u62 Z1534 62),(R Z5469 u120 120),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u113 Z2519 113),Z7001,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3793,(R Z7844 u58 58),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4242 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1045,(R Z5008 u120 120),Z1045,Z1045⟩,⟨Z1862,Z5688,Z1862,Z1862⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z7337 u16 16) u80 80),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z308,(R Z4532 u106 106),Z308,Z308⟩,⟨Z1163,Z5259,Z1163,Z1163⟩,⟨Z2063,(R Z5802 u106 106),Z2063,Z2063⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z7432 u58 58),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u43 Z522 43),Z4768,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1394,Z5375,Z1394,Z1394⟩,⟨(R u45 Z2305 45),Z6779,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3620,(R Z7703 u58 58),Z3620,Z3620⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z4872 u120 120),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1586,(R Z5499 u120 120),Z1586,Z1586⟩,⟨(R u113 Z2557 113),(R (R (R Z7066 u16 16) u58 58) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3859⟩⟩,⟨⟨⟨Z161,Z4328,Z161,Z161⟩,⟨Z1100,(R (R Z5030 u102 102) u106 106),Z1100,Z1100⟩,⟨Z1889,(R Z5717 u102 102),Z1889,Z1889⟩,⟨(R u113 Z2934 113),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4578 u124 124),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1211,Z5280,Z1211,Z1211⟩,⟨(R (R Z2101 u102 102) u120 120),(R (R Z5839 u106 106) u120 120),(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨Z3395,Z7507,Z3395,Z3395⟩⟩,⟨⟨(R Z589 u28 28),(R Z4791 u102 102),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1464 u124 124),(R Z5408 u120 120),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6851,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3680,(R (R Z7762 u28 28) u64 64),Z3680,Z3680⟩⟩,⟨⟨(R Z930 u90 90),Z4927,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R Z5538 u87 87) u120 120),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨Z2645,(R (R (R Z7178 u16 16) u28 28) u80 80),Z2645,Z2645⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4084,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z996,Z4957,Z996,Z996⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5578 u87 87) u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2718 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4392 u87 87) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1125,(R Z5204 u120 120),Z1125,Z1125⟩,⟨Z2018,Z5754,Z2018,Z2018⟩,⟨(R (R (R Z3075 u28 28) u58 58) u64 64),(R (R Z7379 u16 16) u80 80),(R (R (R Z3075 u28 28) u58 58) u64 64),(R (R (R Z3075 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z383,Z4656,Z383,Z383⟩,⟨Z1254,Z5317,Z1254,Z1254⟩,⟨(R u43 Z2225 43),(R Z6546 u28 28),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3500,Z7602,Z3500,Z3500⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4821 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1516,Z5454,Z1516,Z1516⟩,⟨(R u113 Z2507 113),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3756,(R Z7813 u58 58),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4208,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1029,Z4993,Z1029,Z1029⟩,⟨Z1807,(R Z5672 u102 102),Z1807,Z1807⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z7323 u16 16) u80 80),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z272 u14 14),Z4494,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1144,(R Z5230 u87 87),Z1144,Z1144⟩,⟨Z2051,(R (R Z5776 u106 106) u124 124),Z2051,Z2051⟩,⟨(R u127 Z3238 127),Z7399,(R u127 Z3238 127),(R u127 Z3238 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4736,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R u26 Z1333 26) u28 28) u58 58),Z5358,(R (R (R u26 Z1333 26) u28 28) u58 58),(R (R (R u26 Z1333 26) u28 28) u58 58)⟩,⟨(R u43 Z2247 43),(R (R Z6765 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3589,Z7673,Z3589,Z3589⟩⟩,⟨⟨(R u78 Z722 78),(R Z4856 u124 124),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u78 Z1553 78),(R Z5475 u106 106),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u49 Z2525 49),Z7006,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4260 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1076,Z5014,Z1076,Z1076⟩,⟨Z1875,(R (R Z5694 u106 106) u120 120),Z1875,Z1875⟩,⟨Z2846,(R (R (R Z7341 u16 16) u58 58) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z318,(R Z4544 u124 124),Z318,Z318⟩,⟨Z1169,Z5263,Z1169,Z1169⟩,⟨Z2067,(R Z5808 u124 124),Z2067,Z2067⟩,⟨Z3328,(R Z7449 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u107 Z545 107),Z4774,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1409,(R Z5382 u102 102),Z1409,Z1409⟩,⟨(R u45 Z2312 45),Z6788,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3639,Z7718,Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4879 u102 102) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u127 Z1602 127),(R Z5522 u87 87),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u49 Z2588 49),(R Z7126 u58 58),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3863⟩⟩,⟨⟨⟨Z173,(R Z4338 u102 102),Z173,Z173⟩,⟨Z1104,(R Z5036 u106 106),Z1104,Z1104⟩,⟨(R u45 Z1899 45),(R Z5721 u120 120),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R (R (R Z2995 u90 90) u106 106) u124 124) u126 126),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R (R (R (R Z2995 u90 90) u106 106) u124 124) u126 126),(R (R (R (R Z2995 u90 90) u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z354,Z4596,Z354,Z354⟩,⟨Z1217,(R (R Z5286 u102 102) u106 106),Z1217,Z1217⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5853 u106 106) u120 120),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3433,(R Z7538 u64 64),Z3433,Z3433⟩⟩,⟨⟨Z599,(R Z4795 u120 120),Z599,Z599⟩,⟨Z1468,(R Z5420 u87 87),Z1468,Z1468⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6879 u58 58),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3686,Z7769,Z3686,Z3686⟩⟩,⟨⟨(R Z934 u90 90),Z4932,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R Z5545 u87 87) u106 106),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨Z2651,(R (R (R Z7186 u16 16) u58 58) u80 80),Z2651,Z2651⟩,(R Z3994 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4102,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1005,Z4961,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5655 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2726 113),(R (R Z7308 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4406 u87 87) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1131,Z5212,Z1131,Z1131⟩,⟨Z2025,(R Z5758 u124 124),Z2025,Z2025⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z7385 u16 16) u80 80),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z391,(R Z4676 u106 106),Z391,Z391⟩,⟨Z1293,(R Z5321 u106 106),Z1293,Z1293⟩,⟨(R u107 Z2230 107),(R Z6646 u58 58),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3528,Z7619,Z3528,Z3528⟩⟩,⟨⟨(R u109 Z660 109),Z4839,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u26 Z1520 26),Z5459,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u113 Z2511 113),Z6942,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3761,(R (R Z7832 u58 58) u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4220,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1033,(R Z4998 u120 120),Z1033,Z1033⟩,⟨Z1838,(R Z5676 u120 120),Z1838,Z1838⟩,⟨Z2790,(R (R Z7328 u16 16) u80 80),Z2790,Z2790⟩⟩,⟨⟨(R u78 Z281 78),(R Z4504 u124 124),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1149,Z5248,Z1149,Z1149⟩,⟨Z2055,(R (R Z5790 u102 102) u106 106),Z2055,Z2055⟩,⟨(R u127 Z3244 127),Z7414,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u26 Z469 26),Z4741,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R Z1382 u28 28),Z5364,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2251 43),(R (R Z6770 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3596,Z7679,Z3596,Z3596⟩⟩,⟨⟨(R Z746 u16 16),(R Z4862 u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1573,(R (R Z5482 u102 102) u106 106),Z1573,Z1573⟩,⟨(R u113 Z2549 113),(R (R Z7054 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4279,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1091 u87 87),(R Z5018 u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1881,(R (R Z5702 u120 120) u124 124),Z1881,Z1881⟩,⟨Z2853,(R (R Z7345 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z331,(R Z4560 u102 102),Z331,Z331⟩,⟨Z1203,(R Z5269 u102 102),Z1203,Z1203⟩,⟨Z2080,(R (R Z5820 u102 102) u124 124),Z2080,Z2080⟩,⟨Z3351,(R Z7459 u58 58),Z3351,Z3351⟩⟩,⟨⟨(R u107 Z554 107),Z4779,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1444,(R (R Z5391 u102 102) u106 106),Z1444,Z1444⟩,⟨(R u109 Z2317 109),Z6801,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3654,(R (R Z7739 u28 28) u58 58),Z3654,Z3654⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4890 u106 106) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1610,(R Z5527 u87 87),Z1610,Z1610⟩,⟨(R u113 Z2605 113),Z7142,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3873⟩⟩,⟨⟨⟨Z177,Z4350,Z177,Z177⟩,⟨Z1108,(R (R Z5043 u106 106) u120 120),Z1108,Z1108⟩,⟨Z1947,(R (R Z5728 u102 102) u120 120),Z1947,Z1947⟩,⟨Z2999,(R (R Z7365 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z360,(R Z4606 u120 120),Z360,Z360⟩,⟨Z1221,(R Z5292 u106 106),Z1221,Z1221⟩,⟨Z2177,Z5970,Z2177,Z2177⟩,⟨Z3439,(R Z7568 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R Z612 u80 80),Z4802,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1477,(R (R Z5425 u87 87) u106 106),Z1477,Z1477⟩,⟨Z2435,(R (R Z6918 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3708,Z7776,Z3708,Z3708⟩⟩,⟨⟨Z960,(R Z4938 u87 87),Z960,Z960⟩,⟨Z1656,(R (R Z5551 u87 87) u102 102),Z1656,Z1656⟩,⟨(R Z2678 u124 124),(R Z7288 u58 58),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4040 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z986,Z4947,Z986,Z986⟩,⟨Z1666,(R (R Z5561 u87 87) u102 102),Z1666,Z1666⟩,⟨(R u49 Z2687 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z187,(R Z4360 u124 124),Z187,Z187⟩,⟨Z1113,Z5193,Z1113,Z1113⟩,⟨Z1965,(R Z5738 u106 106),Z1965,Z1965⟩,⟨(R u43 Z3019 43),(R (R Z7371 u16 16) u80 80),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4628 u102 102) u106 106),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1244,(R (R Z5300 u106 106) u124 124),Z1244,Z1244⟩,⟨(R u43 Z2214 43),(R (R (R Z6254 u16 16) u28 28) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3465,Z7580,Z3465,Z3465⟩⟩,⟨⟨(R Z617 u80 80),(R Z4809 u120 120),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1493,Z5444,Z1493,Z1493⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6924 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3716,Z7782,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4108 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1021,(R Z4970 u87 87),Z1021,Z1021⟩,⟨(R (R Z1778 u102 102) u106 106),Z5663,(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,⟨(R u62 Z2749 62),(R (R Z7315 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u65 Z237 65),Z4476,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1136,(R Z5219 u124 124),Z1136,Z1136⟩,⟨Z2038,(R (R Z5765 u102 102) u124 124),Z2038,Z2038⟩,⟨(R u109 Z3151 109),(R (R (R Z7390 u16 16) u58 58) u80 80),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4696 u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1306,(R (R Z5332 u87 87) u102 102),Z1306,Z1306⟩,⟨(R u107 Z2240 107),(R Z6694 u58 58),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3566,(R Z7648 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u78 Z715 78),(R Z4845 u120 120),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u62 Z1528 62),Z5466,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u113 Z2516 113),Z6973,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3767,(R Z7839 u64 64),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4236,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1041,Z5005,Z1041,Z1041⟩,⟨Z1856,(R (R Z5683 u102 102) u120 120),Z1856,Z1856⟩,⟨Z2810,(R (R Z7334 u16 16) u80 80),Z2810,Z2810⟩⟩,⟨⟨(R Z296 u102 102),(R Z4524 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1160,(R Z5254 u120 120),Z1160,Z1160⟩,⟨Z2060,Z5797,Z2060,Z2060⟩,⟨(R u127 (R Z3262 u111 111) 127),Z7425,(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4746,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1390,(R Z5370 u124 124),Z1390,Z1390⟩,⟨(R u45 Z2299 45),(R (R Z6776 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3617,(R Z7688 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z764,Z4869,Z764,Z764⟩,⟨Z1580,(R Z5494 u106 106),Z1580,Z1580⟩,⟨(R u113 Z2554 113),(R (R Z7059 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3831⟩⟩,⟨⟨⟨Z158,(R Z4304 u124 124),Z158,Z158⟩,⟨Z1097,(R Z5025 u120 120),Z1097,Z1097⟩,⟨Z1886,Z5712,Z1886,Z1886⟩,⟨(R Z2865 u64 64),(R (R (R Z7354 u16 16) u28 28) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z347 u87 87),Z4572,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1208,(R Z5277 u102 102),Z1208,Z1208⟩,⟨(R (R Z2098 u102 102) u120 120),(R (R Z5829 u102 102) u124 124),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨Z3392,(R Z7484 u58 58),Z3392,Z3392⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4788,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5403 u106 106),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨Z2329,(R (R Z6847 u28 28) u64 64),Z2329,Z2329⟩,⟨Z3674,(R Z7755 u28 28),Z3674,Z3674⟩⟩,⟨⟨Z906,Z4922,Z906,Z906⟩,⟨Z1625,(R (R Z5534 u87 87) u102 102),Z1625,Z1625⟩,⟨Z2628,(R (R Z7174 u16 16) u80 80),Z2628,Z2628⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4068 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z992,Z4954,Z992,Z992⟩,⟨(R Z1676 u80 80),(R (R (R Z5573 u87 87) u106 106) u120 120),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2712 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z191,(R Z4380 u87 87),Z191,Z191⟩,⟨Z1122,(R Z5200 u102 102),Z1122,Z1122⟩,⟨Z1996,(R Z5744 u124 124),Z1996,Z1996⟩,⟨(R u107 Z3045 107),(R (R (R Z7375 u16 16) u58 58) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4638 u102 102) u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5313 u87 87),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u43 Z2222 43),Z6330,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3491,Z7598,Z3491,Z3491⟩⟩,⟨⟨(R u45 Z634 45),(R Z4817 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1513,Z5449,Z1513,Z1513⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z6928 u16 16) u80 80),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨Z3733,(R Z7792 u58 58),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4198 u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1026,(R (R Z4975 u87 87) u120 120),Z1026,Z1026⟩,⟨(R (R Z1782 u102 102) u106 106),Z5667,(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z7320 u16 16) u80 80),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z260,(R Z4484 u102 102),Z260,Z260⟩,⟨Z1141,(R Z5226 u87 87),Z1141,Z1141⟩,⟨(R Z2048 u111 111),(R Z5771 u124 124),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R (R u62 Z3182 62) u64 64),(R (R (R Z7394 u16 16) u64 64) u80 80),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨Z429,(R (R Z4712 u120 120) u124 124),Z429,Z429⟩,⟨(R u26 Z1324 26),Z5352,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2244 43),(R (R Z6732 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3574,Z7656,Z3574,Z3574⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R Z4853 u106 106),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨(R u62 (R u26 Z1537 26) 62),(R Z5470 u124 124),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u113 Z2521 113),Z7002,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3794,(R (R Z7848 u58 58) u64 64),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4244 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1064,(R Z5009 u124 124),Z1064,Z1064⟩,⟨Z1863,(R Z5689 u120 120),Z1863,Z1863⟩,⟨Z2841,(R (R Z7338 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z309,Z4534,Z309,Z309⟩,⟨Z1164,(R Z5260 u102 102),Z1164,Z1164⟩,⟨Z2064,(R (R Z5803 u106 106) u120 120),Z2064,Z2064⟩,⟨Z3317,(R Z7433 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u43 Z530 43),Z4769,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1395,(R Z5376 u106 106),Z1395,Z1395⟩,⟨(R u45 Z2309 45),Z6780,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3632,(R Z7704 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z4876 u102 102),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1589,(R Z5500 u124 124),Z1589,Z1589⟩,⟨(R u113 Z2558 113),Z7086,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3860⟩⟩,⟨⟨⟨Z164,Z4330,Z164,Z164⟩,⟨Z1101,(R Z5031 u102 102),Z1101,Z1101⟩,⟨Z1890,Z5718,Z1890,Z1890⟩,⟨(R u113 Z2937 113),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4580 u124 124),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1214,(R Z5281 u120 120),Z1214,Z1214⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5840 u106 106) u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3399,(R Z7520 u58 58),Z3399,Z3399⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4792,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5409 u124 124),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 Z2334 45),Z6852,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3682,(R (R Z7764 u28 28) u58 58),Z3682,Z3682⟩⟩,⟨⟨(R Z931 u90 90),Z4928,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R Z5539 u87 87) u124 124),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨Z2646,(R (R Z7179 u16 16) u80 80),Z2646,Z2646⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4088,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z999,(R Z4958 u102 102),Z999,Z999⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z5581 u87 87) u120 120) u124 124),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2719 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4396 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1127,(R Z5205 u124 124),Z1127,Z1127⟩,⟨Z2020,(R Z5755 u106 106),Z2020,Z2020⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R (R Z7381 u16 16) u58 58) u80 80),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z385,(R Z4660 u120 120),Z385,Z385⟩,⟨(R u26 Z1255 26),Z5318,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2226 107),(R (R Z6561 u28 28) u58 58),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3506,(R Z7603 u58 58),Z3506,Z3506⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4822 u87 87) u120 120),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1517,Z5455,Z1517,Z1517⟩,⟨(R u113 Z2508 113),Z6933,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3758,(R (R Z7817 u58 58) u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4210,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1030,(R Z4994 u102 102),Z1030,Z1030⟩,⟨(R u107 Z1815 107),Z5673,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7324 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z273 u14 14),Z4496,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1145,(R (R Z5231 u87 87) u120 120),Z1145,Z1145⟩,⟨Z2052,(R Z5779 u120 120),Z2052,Z2052⟩,⟨(R u127 Z3239 127),Z7406,(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩,⟨⟨Z455,(R Z4737 u87 87),Z455,Z455⟩,⟨Z1360,(R Z5359 u120 120),Z1360,Z1360⟩,⟨(R u43 Z2248 43),(R (R Z6767 u16 16) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3591,Z7674,Z3591,Z3591⟩⟩,⟨⟨(R (R u78 Z723 78) u80 80),Z4859,(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨(R u78 Z1559 78),Z5476,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u49 Z2528 49),(R Z7032 u58 58),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4268,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1077,(R Z5015 u106 106),Z1077,Z1077⟩,⟨Z1876,(R (R Z5695 u106 106) u124 124),Z1876,Z1876⟩,⟨Z2847,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z320,Z4554,Z320,Z320⟩,⟨Z1171,(R Z5264 u120 120),Z1171,Z1171⟩,⟨Z2068,(R (R Z5811 u120 120) u124 124),Z2068,Z2068⟩,⟨Z3335,(R (R Z7451 u28 28) u58 58),Z3335,Z3335⟩⟩,⟨⟨(R u107 Z547 107),Z4775,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1410,Z5383,Z1410,Z1410⟩,⟨(R u109 Z2314 109),Z6789,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3641,(R Z7728 u58 58),Z3641,Z3641⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4880 u102 102) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1604,(R Z5523 u87 87),Z1604,Z1604⟩,⟨(R u113 Z2602 113),(R (R Z7135 u28 28) u58 58),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3864⟩⟩,⟨⟨⟨Z174,(R Z4340 u102 102),Z174,Z174⟩,⟨Z1105,(R Z5038 u120 120),Z1105,Z1105⟩,⟨(R u109 Z1931 109),(R Z5722 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R (R Z2996 u90 90) u106 106) u124 124),(R (R Z7362 u16 16) u80 80),(R (R (R Z2996 u90 90) u106 106) u124 124),(R (R (R Z2996 u90 90) u106 106) u124 124)⟩⟩,⟨⟨Z356,(R Z4598 u106 106),Z356,Z356⟩,⟨Z1218,(R Z5287 u102 102),Z1218,Z1218⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5854 u106 106) u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3434,(R Z7545 u64 64),Z3434,Z3434⟩⟩,⟨⟨Z605,(R Z4796 u124 124),Z605,Z605⟩,⟨Z1469,(R Z5421 u87 87),Z1469,Z1469⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6885 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3688,Z7772,Z3688,Z3688⟩⟩,⟨⟨Z936,(R Z4933 u120 120),Z936,Z936⟩,⟨Z1652,(R Z5546 u87 87),Z1652,Z1652⟩,⟨Z2652,(R Z7236 u58 58),Z2652,Z2652⟩,(R Z3996 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4104,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1008,(R Z4962 u120 120),Z1008,Z1008⟩,⟨Z1731,(R Z5657 u106 106),Z1731,Z1731⟩,⟨Z2734,(R (R (R Z7310 u16 16) u28 28) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4408 u87 87) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1132,Z5213,Z1132,Z1132⟩,⟨Z2026,(R Z5761 u102 102),Z2026,Z2026⟩,⟨(R u127 (R u109 Z3143 109) 127),(R (R (R Z7386 u16 16) u58 58) u80 80),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨Z392,(R (R Z4678 u106 106) u120 120),Z392,Z392⟩,⟨(R Z1301 u90 90),Z5322,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2233 107),(R Z6667 u58 58),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3531,Z7624,Z3531,Z3531⟩⟩,⟨⟨(R u109 Z663 109),Z4840,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1521,(R Z5460 u120 120),Z1521,Z1521⟩,⟨(R u113 Z2512 113),Z6950,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3762,Z7833,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4224 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1034,(R Z4999 u124 124),Z1034,Z1034⟩,⟨Z1841,(R Z5677 u124 124),Z1841,Z1841⟩,⟨Z2791,(R (R (R Z7330 u16 16) u58 58) u80 80),Z2791,Z2791⟩⟩,⟨⟨(R u78 Z284 78),Z4514,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1150,Z5249,Z1150,Z1150⟩,⟨Z2056,(R Z5791 u102 102),Z2056,Z2056⟩,⟨(R u127 Z3246 127),Z7419,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4742,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1383 u28 28),(R Z5365 u102 102),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2252 43),(R (R Z6771 u16 16) u80 80),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3613,(R Z7680 u58 58),Z3613,Z3613⟩⟩,⟨⟨(R Z747 u16 16),Z4863,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1574,(R Z5483 u102 102),Z1574,Z1574⟩,⟨(R u113 Z2550 113),(R (R Z7055 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4280,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1093,(R Z5021 u102 102),Z1093,Z1093⟩,⟨Z1882,Z5708,Z1882,Z1882⟩,⟨Z2856,(R (R Z7347 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z333,Z4564,Z333,Z333⟩,⟨Z1204,Z5270,Z1204,Z1204⟩,⟨Z2082,(R (R Z5823 u102 102) u106 106),Z2082,Z2082⟩,⟨Z3357,(R Z7460 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u107 Z556 107),(R Z4780 u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1445,(R Z5392 u102 102),Z1445,Z1445⟩,⟨(R u109 Z2324 109),Z6809,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3656,(R (R Z7740 u28 28) u64 64),Z3656,Z3656⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4891 u106 106) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 Z1611 127),(R (R Z5528 u87 87) u120 120),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2613 113),(R Z7143 u58 58),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3874⟩⟩,⟨⟨⟨Z178,Z4352,Z178,Z178⟩,⟨Z1109,(R (R Z5044 u106 106) u124 124),Z1109,Z1109⟩,⟨Z1949,(R (R Z5729 u102 102) u124 124),Z1949,Z1949⟩,⟨(R u43 Z3002 43),(R (R Z7366 u16 16) u80 80),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z363,(R Z4608 u120 120),Z363,Z363⟩,⟨Z1223,(R Z5294 u120 120),Z1223,Z1223⟩,⟨(R Z2178 u58 58),Z6010,(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨Z3460,Z7569,Z3460,Z3460⟩⟩,⟨⟨(R Z613 u80 80),Z4803,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1487,(R Z5426 u87 87),Z1487,Z1487⟩,⟨(R Z2456 u64 64),(R (R Z6919 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3710,Z7777,Z3710,Z3710⟩⟩,⟨⟨Z982,Z4941,Z982,Z982⟩,⟨Z1658,(R Z5554 u87 87),Z1658,Z1658⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7292 u58 58) u64 64),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,(R Z4020 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29010 ok29010)
