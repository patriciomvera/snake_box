import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s13884 : Store4 := (node (node (node (node (node (node (lf 9518817189505810874372) (lf 129753110380586) (lf 9518817189505810874372) (lf 9518817189505810874372)) (lf 1441187619047702576) (lf 3359031) (lf 9372062969021915398174)) (node (lf 10805780629) (lf 134704470204565) (lf 524304) (lf 837765192497971246)) (node (lf 59926403964941) (lf 876647) (lf 116562057658446) (lf 136347495530560)) (node (lf 12819292311) (lf 8523833403) (lf 819738701508034584) (lf 10737762316))) (node (node (node (lf 110512261243017) (lf 129749620178980) (lf 110512261243017) (lf 110512261243017)) (lf 57729796874309) (lf 3547567) (lf 927833888658145320)) (node (lf 85837127663780156267462668) (lf 2023575) (lf 622620) (lf 1116988373153349678)) (node (lf 1433647) (lf 13282196222757367775272) (lf 927833887449874448) (lf 136347495694412)) (node (lf 137451571470490) (lf 1148555360443547838) (lf 1143997876692156440) (lf 103358119886860))) (node (node (node (lf 13825851535) (lf 855787287454646310) (lf 13825851535) (lf 13825851535)) (lf 42336231399437) (lf 3359067) (lf 837764093791649836)) (node (lf 3020234789) (lf 761931) (lf 11275075624) (lf 954863183003811894)) (node (lf 35737416622125) (lf 13503584176538181550126) (lf 102261024309264) (lf 14160281612)) (node (lf 35738356244527) (lf 3522833) (lf 139646433230876) (lf 8560136005003482988558))) (node (node (node (lf 14228324501) (lf 1062946276330848304) (lf 14228324501) (lf 14228324501)) (lf 44535523156041) (lf 3178861) (lf 94564443062316)) (node (lf 57727649128485) (lf 6510321749) (lf 136351656640566) (lf 1116994970222952506)) (node (lf 3422855189) (lf 7852679253) (lf 139646433230864) (lf 116011093688362)) (node (lf 69823216672815) (lf 3178789) (lf 819742000042917918) (lf 6936768486617095995412)))) (node (node (node (node (lf 4630683653) (lf 134151156957234) (lf 4630683653) (lf 4630683653)) (lf 46734412161093) (lf 3359035) (lf 9371765736944066543656)) (node (lf 1269787) (lf 729159) (lf 16643981328) (lf 954858784151830574)) (node (lf 33538393350157) (lf 7047258149) (lf 1144030862041055299) (lf 1144030862041055296)) (node (lf 16711606425) (lf 17114816699) (lf 837753098675372056) (lf 2550431756))) (node (node (node (lf 42333143932939) (lf 103358119952420) (lf 42333143932939) (lf 42333143932939)) (lf 128106595147973) (lf 3391821) (lf 1144006672785342504)) (node (lf 10551960982613777399822) (lf 5973385289) (lf 16643981340) (lf 7379535399074901999670)) (node (lf 25841409253391) (lf 15638012073) (lf 94564442800144) (lf 9150539936938691559502)) (node (lf 35738222026797) (lf 8523817057) (lf 1143997876692320280) (lf 846773490995822604))) (node (node (node (lf 10035389090457605750796) (lf 1062952873400696870) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 100344237589254090412032012) (lf 3375457) (lf 9150422824656682041388)) (node (lf 30239724216359) (lf 614427) (lf 116559775957036) (lf 1144014369366736950)) (node (lf 35737416605737) (lf 16040960233) (lf 5100797968) (lf 127557509644300)) (node (lf 35738356211743) (lf 3522841) (lf 7379472335485979164702) (lf 87970862678036))) (node (node (node (lf 3691241495) (lf 7674701321951836094524) (lf 3691241495) (lf 3691241495)) (lf 53331750412305) (lf 3342703) (lf 927836087681400876)) (node (lf 32438747504683) (lf 6241820701) (lf 12483035194) (lf 9371873833230728282170)) (node (lf 7852236837) (lf 16645005524) (lf 7822131139562495524888) (lf 129756532932650)) (node (lf 105015911309471) (lf 3162407) (lf 837756398552432670) (lf 7231970434992514236436)))) (node (node (node (node (lf 2617368583) (lf 1098982773421408318) (lf 2617368583) (lf 2617368583)) (lf 14228717765) (lf 3522875) (lf 92364077531176)) (node (lf 3959660571) (lf 974871) (lf 102264782405656) (lf 900815589428756526)) (node (lf 59926403915789) (lf 7852564549) (lf 83567178874896) (lf 1144024264971223112)) (node (lf 16644489368) (lf 137455329968316) (lf 900803493190172696) (lf 103358119837708))) (node (node (node (lf 42334217805837) (lf 1044938474622779428) (lf 42334217805837) (lf 42334217805837)) (lf 8560226109437932765320) (lf 3440975) (lf 783720899605282860)) (node (lf 8191210140627843104918) (lf 8120967257) (lf 10603724830) (lf 9371783759039157452854)) (node (lf 61027123585063) (lf 13429720636300764741676) (lf 1116988373152940048) (lf 9372062995410194464846)) (node (lf 4362575917) (lf 3252619) (lf 95663954444316) (lf 936852081955274764))) (node (node (node (lf 1946361877) (lf 1062946276330831914) (lf 1946361877) (lf 1946361877)) (lf 100949364644900102929465414) (lf 3490145) (lf 1144008871808335916)) (node (lf 1384489) (lf 1810635) (lf 11677466670) (lf 927843783054721082)) (node (lf 11879702701) (lf 16040730801) (lf 139646432968720) (lf 116008409186324)) (node (lf 69823350956063) (lf 3473693) (lf 6715398556030482104350) (lf 855771900063236116))) (node (node (node (lf 12282224791) (lf 8781695117560772362300) (lf 12282224791) (lf 12282224791)) (lf 53331750363153) (lf 3187075) (lf 9371900847131911159852)) (node (lf 33538393350187) (lf 778319) (lf 14227767360) (lf 1116994970223116346)) (node (lf 1387172460931465252) (lf 17114800375) (lf 6420241640352802766872) (lf 846751500763168776)) (node (lf 140200551866527) (lf 3391789) (lf 86867861667870) (lf 10737762340)))) (node (node (node (node (lf 40133852274697) (lf 3355787300) (lf 40133852274697) (lf 40133852274697)) (lf 98531217785703672605851654) (lf 3440961) (lf 1144006672785080360)) (node (lf 10478020865789331144716) (lf 2023641) (lf 136349643374616) (lf 927837187193028654)) (node (lf 12617908397) (lf 7449927719) (lf 86867861291024) (lf 1117002666804510792)) (node (lf 94905178124558541550665754) (lf 2089087) (lf 1143997876692058136) (lf 96760244781068))) (node (node (node (lf 43432789811215) (lf 1062953972912341028) (lf 43432789811215) (lf 43432789811215)) (lf 1663051) (lf 3424597) (lf 819749696624312364)) (node (lf 10805821592) (lf 14564368537) (lf 139648580960286) (lf 100062001201206)) (node (lf 131403519221903) (lf 69826438324303) (lf 100062001020944) (lf 1144050653250650208)) (node (lf 12685107373) (lf 3293449) (lf 6442975260) (lf 846754799298052110))) (node (node (node (lf 5704491029) (lf 1062952873400696874) (lf 5704491029) (lf 5704491029)) (lf 8781650092566125297862) (lf 3309923) (lf 900814489917128748)) (node (lf 26940786663433) (lf 1728715) (lf 102266795671606) (lf 1144016568389730362)) (node (lf 3959873587) (lf 130857723297968) (lf 113256140750864) (lf 129756532932644)) (node (lf 34638576082975) (lf 3408159) (lf 9150368773764572102686) (lf 855765297221894164))) (node (node (lf 1261056275853262856) (lf 1744981) (lf 3408255) (lf 6863008546213539004462)) (node (lf 24741897609229) (lf 2089183) (lf 14227767372) (lf 1117002666804314176)) (node (lf 11437260579116744491030) (lf 8121131113) (lf 7822194189957278826520) (lf 846754799297871884)) (node (lf 140200551768223) (lf 3391797) (lf 9150539910550412492830) (lf 129753110380580))))) (node (node (node (node (node (lf 2483101701) (lf 855780696961564720) (lf 2483101701) (lf 2483101701)) (lf 565315) (lf 3408183) (lf 783718700582027304)) (node (lf 10268876937) (lf 9003002018649834406084) (lf 14227767312) (lf 837765194645454894)) (node (lf 33538393350181) (lf 13060808272824844976194) (lf 13825212494) (lf 139646433067072)) (node (lf 135252682399894) (lf 8255266875) (lf 9371765728147973521432) (lf 103364830920716))) (node (node (node (lf 109962438312073) (lf 846773490995822628) (lf 109962438312073) (lf 109962438312073)) (lf 44535120437257) (lf 3342661) (lf 954855486422417448)) (node (lf 10478164998020038557708) (lf 9076798002143725928598) (lf 13825064988) (lf 1144009971320225838)) (node (lf 26941189349415) (lf 13282196222757233557544) (lf 92365419511824) (lf 139646433230924)) (node (lf 137451705688218) (lf 1148555359906676926) (lf 954846690329395224) (lf 104457765732364))) (node (node (node (lf 44531361898509) (lf 882808885621522470) (lf 44531361898509) (lf 44531361898509)) (lf 59928820162629) (lf 3490139) (lf 7600896322462261133356)) (node (lf 2751766533) (lf 1007709) (lf 100067101294636) (lf 9150539923744552026166)) (node (lf 35737416622121) (lf 17114718415) (lf 1116994970222805008) (lf 14160314380)) (node (lf 35738356244511) (lf 3375385) (lf 1144050653250650140) (lf 8781496933888400261134))) (node (node (node (lf 2080579607) (lf 8560226095687728234544) (lf 2080579607) (lf 2080579607)) (lf 53331750412365) (lf 3244397) (lf 1116987273641558060)) (node (lf 57727112224777) (lf 6510321741) (lf 139650191573046) (lf 1144016568389828666)) (node (lf 7852154917) (lf 8121131093) (lf 1144050653250650128) (lf 116011630624810)) (node (lf 69823216672799) (lf 3227941) (lf 9150404802561591132190) (lf 846758097833050132)))) (node (node (node (node (lf 4630814725) (lf 1044938478381236284) (lf 4630814725) (lf 4630814725)) (lf 46734412128261) (lf 3391803) (lf 837761893963087912)) (node (lf 2080612379) (lf 974937) (lf 17046683664) (lf 95663954591790)) (node (lf 59926672416781) (lf 7852630117) (lf 16643981408) (lf 139646433230912)) (node (lf 16711491737) (lf 16443613373) (lf 7822257240352062128152) (lf 2818867212))) (node (node (node (lf 15944059559941) (lf 129749620244516) (lf 15944059559941) (lf 15944059559941)) (lf 128107668906181) (lf 3457357) (lf 9372062974519473537064)) (node (lf 10551960982613777367054) (lf 8120901717) (lf 17046683676) (lf 837769591349788726)) (node (lf 61026049810471) (lf 7449960523) (lf 1116987273641295888) (lf 9371900865823608832078)) (node (lf 35738222026781) (lf 8523817025) (lf 92365419511836) (lf 1062946276330831884))) (node (node (node (lf 10035389090457605734408) (lf 1071960072789655590) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 100344827939109294114947084) (lf 3408225) (lf 9371783753541599313964)) (node (lf 30239321546759) (lf 1007643) (lf 11543511084) (lf 9372062982216054931510)) (node (lf 26941055115281) (lf 16040960209) (lf 113254932676624) (lf 129756532932620)) (node (lf 69823350956087) (lf 3375389) (lf 7822194193255813709854) (lf 792721505279934484))) (node (node (node (lf 3691175943) (lf 8781505966376422457404) (lf 3691175943) (lf 3691175943)) (lf 53331750395977) (lf 3482023) (lf 9150512896649229615148)) (node (lf 10994736874783114616842) (lf 6241755165) (lf 136351925076026) (lf 954865382027067450)) (node (lf 7852236821) (lf 2023543) (lf 711652310450946072) (lf 130856044576810)) (node (lf 140200551866551) (lf 3227943) (lf 9150422816960100646942) (lf 7674692292762348781588)))) (node (node (node (node (lf 4765048839) (lf 103358119854116) (lf 4765048839) (lf 4765048839)) (lf 1638597) (lf 3350935) (lf 954855485616947240)) (node (lf 3959676955) (lf 103367511432038938879508502) (lf 10201071640) (lf 95663954690094)) (node (lf 59927477723149) (lf 7852564517) (lf 83569326358544) (lf 954873078608461896)) (node (lf 1531963) (lf 137455329837244) (lf 83567984508952) (lf 104457765683212))) (node (node (node (lf 1171471) (lf 1062952873400696868) (lf 1171471) (lf 1171471)) (lf 8560262138234951729288) (lf 3457359) (lf 9150368781461153497132)) (node (lf 8191210140627843104910) (lf 6510288921) (lf 116558836432926) (lf 100060658925622)) (node (lf 61026049777679) (lf 13429720636300764741676) (lf 1144009971319816208) (lf 1117009263874277460)) (node (lf 4362575901) (lf 3293443) (lf 102261024309276) (lf 1044938474622779404))) (node (node (node (lf 46731190542357) (lf 129749620244522) (lf 46731190542357) (lf 46731190542357)) (lf 100948774286038799349235726) (lf 3514795) (lf 900814488574951468)) (node (lf 26940786663461) (lf 2056413) (lf 116559910174766) (lf 954865381221597242)) (node (lf 11879702697) (lf 15906709681) (lf 1144024264971190288) (lf 14161281066)) (node (lf 34638576148527) (lf 3490077) (lf 6862972508620426952734) (lf 1062937482922655764))) (node (node (lf 1253401) (lf 14027448521) (lf 3416479) (lf 1116987273641721900)) (node (lf 26941055131661) (lf 1040479) (lf 786496) (lf 1144016568389992506)) (node (lf 1387172460931465236) (lf 16712130743) (lf 6715389545532692463640) (lf 846751500763185160)) (node (lf 105015642808479) (lf 3457325) (lf 1116979577060163614) (lf 10737827876)))) (node (node (node (node (lf 40134926016521) (lf 103358119886884) (lf 40134926016521) (lf 40134926016521)) (lf 13893181639) (lf 3473729) (lf 900812290893873192)) (node (lf 10478164980977407000588) (lf 1777815) (lf 11543085084) (lf 954858784957300782)) (node (lf 15839133869) (lf 6912794663) (lf 1116979577059786768) (lf 1144024264971386952)) (node (lf 94905178124558541550600218) (lf 8523735103) (lf 900803494800850968) (lf 103358119854092))) (node (node (node (lf 43433863553039) (lf 1044949469739221028) (lf 43433863553039) (lf 43433863553039)) (lf 5302231115) (lf 3490133) (lf 9150404810258172526636)) (node (lf 1319070) (lf 16711885001) (lf 94569274638376) (lf 1116992771199696950)) (node (lf 1071961176731410574) (lf 69826438094895) (lf 1116992771199516688) (lf 116007603634184)) (node (lf 12685099180) (lf 3375377) (lf 136347495432220) (lf 846754799298068494))) (node (node (node (lf 1245333) (lf 1071960072789655594) (lf 1245333) (lf 1245333)) (lf 8191291231262545068174) (lf 3178857) (lf 9371846803936382615596)) (node (lf 57727649128487) (lf 2056403) (lf 12214337590) (lf 900822186498523194)) (node (lf 4094058533) (lf 129757943038128) (lf 1117005965339246608) (lf 14160314406)) (node (lf 69823216705583) (lf 3440927) (lf 6863008537417445982238) (lf 1098959680723779604))) (node (node (lf 1261056275853246472) (lf 102762089264516544363790356) (lf 548928) (lf 819750793988456494)) (node (lf 59926403964965) (lf 1826975) (lf 786508) (lf 1144024264971190336)) (node (lf 11437512784544503578662) (lf 16712114409) (lf 774702705234247704) (lf 87970862497804)) (node (lf 860289795624386718) (lf 3424565) (lf 9371900839435329765406) (lf 134151156957220))))) (node (node (node (node (node (lf 2483134469) (lf 103364830920754) (lf 2483134469) (lf 2483134469)) (lf 581699) (lf 3424567) (lf 9371729708147047514152)) (node (lf 10805780617) (lf 8117540287063797563540) (lf 786448) (lf 9150422825756193669166)) (node (lf 26941055082509) (lf 7852597349) (lf 136353267253326) (lf 954876376337989696)) (node (lf 12282306713) (lf 2089211) (lf 837753097870065688) (lf 104464342564876))) (node (node (node (lf 5033271307) (lf 936845484885409828) (lf 5033271307) (lf 5033271307)) (lf 57729259970569) (lf 3342663) (lf 9371900844932887904296)) (node (lf 1302559) (lf 1777753) (lf 14227767324) (lf 9372062977818008420398)) (node (lf 61026184060967) (lf 16712016073) (lf 1144006672784883728) (lf 1144050653250650188)) (node (lf 1548349) (lf 1148553160883421374) (lf 9371900836136794882072) (lf 114354578341900))) (node (node (node (lf 44531361898505) (lf 936852081955274790) (lf 44531361898505) (lf 44531361898505)) (lf 44535388872717) (lf 3539291) (lf 7822257251347178405932)) (node (lf 6778331173) (lf 761883) (lf 102266124582956) (lf 9371900852629469298742)) (node (lf 26941189333009) (lf 17114718383) (lf 1144016568389681168) (lf 116011630624780)) (node (lf 69823350956091) (lf 3408153) (lf 756691605259616286) (lf 87970862628884))) (node (node (node (lf 3691192343) (lf 855787287454646322) (lf 3691192343) (lf 3691192343)) (lf 44535523155985) (lf 3162479) (lf 1144008871808434220)) (node (lf 11879653513) (lf 6510321693) (lf 12482773050) (lf 927843784262795322)) (node (lf 7852154901) (lf 7852564565) (lf 83567178907672) (lf 116012436029482)) (node (lf 69823216607263) (lf 3309861) (lf 9371765731446508404766) (lf 1062930883168059412)))) (node (node (node (node (lf 1006706695) (lf 1071960076145508412) (lf 1006706695) (lf 1006706695)) (lf 97926681079912863791333380) (lf 3440955) (lf 837761896110571560)) (node (lf 1946378259) (lf 729111) (lf 94568200896536) (lf 900815588086579246)) (node (lf 33538124849165) (lf 7315693637) (lf 17046683744) (lf 1144050653250650176)) (node (lf 12215189656) (lf 16443482301) (lf 837753100017549336) (lf 96760244764684))) (node (node (node (lf 24740957921293) (lf 134148203626532) (lf 24740957921293) (lf 24740957921293)) (lf 8560262142083443769540) (lf 3490125) (lf 6715398563727063498796)) (node (lf 88521357582479) (lf 5973385241) (lf 94568603549726) (lf 837769592691966006)) (node (lf 61027123585067) (lf 7449960491) (lf 1144008871808172048) (lf 1117005965339394126)) (node (lf 4094124061) (lf 8523620417) (lf 94564442800156) (lf 103358119952396))) (node (node (node (lf 1220629) (lf 1044949469739221030) (lf 1220629) (lf 1220629)) (lf 61028331806735) (lf 3440993) (lf 94564442964012)) (node (lf 56628540153895) (lf 104576584825608356753915930) (lf 136350985551916) (lf 900822184887844922)) (node (lf 35737416605713) (lf 16040960177) (lf 6442975248) (lf 116008006533134)) (node (lf 35738356146207) (lf 3391773) (lf 774706003769131038) (lf 87970862743572))) (node (node (node (lf 10671562903) (lf 8560226102284798001212) (lf 10671562903) (lf 10671562903)) (lf 44535388905489) (lf 3252619) (lf 9371873825534146887724)) (node (lf 1417261) (lf 1810645) (lf 139650460008506) (lf 9150539925943575281722)) (node (lf 7852040213) (lf 8121147447) (lf 9371657641756916432920) (lf 134154579509290)) (node (lf 105015911243935) (lf 3326247) (lf 9371783745845017919518) (lf 8560136008302017871892)))) (node (node (node (node (lf 1122313) (lf 114354578309156) (lf 1122313) (lf 1122313)) (lf 1736901) (lf 3375425) (lf 92365419708456)) (node (lf 12550660251) (lf 1827033) (lf 116558433779736) (lf 1116988373153185838)) (node (lf 90671650296583557193433100) (lf 6778560549) (lf 1143997876691730448) (lf 9150539933640156676168)) (node (lf 94902964506261946789871642) (lf 137454792966332) (lf 954846689523925016) (lf 114354578292748))) (node (node (node (lf 25839664226311) (lf 1071960072789655588) (lf 25839664226311) (lf 25839664226311)) (lf 8560262142083443769480) (lf 3375445) (lf 9371729710346070769708)) (node (lf 8191210140627843072142) (lf 8120901657) (lf 10603986974) (lf 954863182198341686)) (node (lf 91277957943850287122137102) (lf 1941677) (lf 837769590141796368) (lf 1144030862041153620)) (node (lf 35738221912093) (lf 3326211) (lf 1116994970222805020) (lf 1062952873400696844))) (node (node (node (lf 5704458261) (lf 855787287454646314) (lf 5704458261) (lf 5704458261)) (lf 100949364644900102929465358) (lf 3539297) (lf 7600959372857044434988)) (node (lf 22542605918217) (lf 1810587) (lf 11677728814) (lf 102261024358458)) (node (lf 11879686313) (lf 15906513073) (lf 6443073552) (lf 116011094507580)) (node (lf 34638576148511) (lf 3522845) (lf 783713200876404766) (lf 81367216193556))) (node (node (lf 1261021641035644936) (lf 696403) (lf 3359103) (lf 1144008871808598060)) (node (lf 59926672416811) (lf 778271) (lf 16643981376) (lf 109956263641152)) (node (lf 1387172460931350548) (lf 17114783927) (lf 6862963498122637312024) (lf 8560136001704948105224)) (node (lf 140200551833775) (lf 3359023) (lf 1144001175227039774) (lf 103364830920740)))) (node (node (node (node (lf 40134926082057) (lf 104457765732388) (lf 40134926082057) (lf 40134926082057)) (lf 13826064583) (lf 3506497) (lf 92365419806760)) (node (lf 10478164998020038606868) (lf 1728711) (lf 11677319196) (lf 9150539919346505515054)) (node (lf 129754989985965) (lf 13282196222757368004648) (lf 1144001175226662928) (lf 9372062992111659581512)) (node (lf 105016045559963) (lf 115457101795695841518534718) (lf 9371846792941266337816) (lf 96760244813836))) (node (node (node (lf 43433863667727) (lf 103358119886886) (lf 43433863667727) (lf 43433863667727)) (lf 1687755) (lf 3539285) (lf 9371765739143089799212)) (node (lf 10805821592) (lf 14564270233) (lf 95668786282536) (lf 1144014369366573110)) (node (lf 1071961176731410574) (lf 13503584176538450182190) (lf 1144014369366392848) (lf 116007603879944)) (node (lf 1564735) (lf 3457297) (lf 139646432968732) (lf 846754799298101262))) (node (node (node (lf 14228324501) (lf 1062953972912341034) (lf 14228324501) (lf 14228324501)) (lf 8781650092566125265038) (lf 3228009) (lf 927836086473424940)) (node (lf 57727112241161) (lf 2056347) (lf 116560447045686) (lf 9371846811632964010042)) (node (lf 4094058517) (lf 7852679219) (lf 1144027563506122768) (lf 116010288283690)) (node (lf 69823216705567) (lf 3473695) (lf 819741997895434270) (lf 81367216209940))) (node (node (lf 10805780631) (lf 102762974726248130400632852) (lf 229392) (lf 819750796135940142)) (node (lf 33538124898317) (lf 12986944728738600517712) (lf 16643981388) (lf 113254932774976)) (node (lf 11437512784544503578646) (lf 1121531563521933528) (lf 9371720692151699734552) (lf 846758097832804364)) (node (lf 1144019321196298414) (lf 3506485) (lf 1116979577060327454) (lf 103364830920742))))) (node (node (node (node (node (lf 2483200005) (lf 104464342564914) (lf 2483200005) (lf 2483200005)) (lf 1613893) (lf 3506487) (lf 819747497601056808)) (node (lf 7969714099905612644488) (lf 9003002018649834406036) (lf 6442999824) (lf 95662612414510)) (node (lf 59926672416805) (lf 7047258181) (lf 14227865684) (lf 1117009263874179136)) (node (lf 16711606441) (lf 2056379) (lf 7379535382582227583000) (lf 129753110380556))) (node (node (node (lf 15944059559947) (lf 1062946276330831908) (lf 15944059559947) (lf 15944059559947)) (lf 99135164195684672269221896) (lf 3539273) (lf 1116985074618466344)) (node (lf 10551960982613777399830) (lf 6510288981) (lf 786460) (lf 837769590544482358)) (node (lf 34637770743847) (lf 16712016041) (lf 783720896249823248) (lf 954876377143345230)) (node (lf 4362575931) (lf 9408965512754617893054) (lf 1116976278525444120) (lf 129749620178956))) (node (node (node (lf 44533509398537) (lf 1044938474622779430) (lf 44533509398537) (lf 44533509398537)) (lf 59928551661581) (lf 3318163) (lf 837764095133827116)) (node (lf 10773348923201055662084) (lf 1007691) (lf 11543248940) (lf 1116992771199860790)) (node (lf 35737416622097) (lf 16040714415) (lf 109955995140112) (lf 116012436029452)) (node (lf 35738356211759) (lf 3424537) (lf 9371702681051725103134) (lf 87970862645268))) (node (node (node (lf 3691175955) (lf 1098981670956531762) (lf 3691175955) (lf 3691175955)) (lf 53331750412361) (lf 3244399) (lf 7822347323339725979692)) (node (lf 15637815465) (lf 6241820749) (lf 116560715481146) (lf 9150512904345811009594)) (node (lf 4093943829) (lf 16712114389) (lf 6346391613663047041048) (lf 127557509644330)) (node (lf 105015911309487) (lf 3326245) (lf 837756396404949022) (lf 1098959680723894292)))) (node (node (node (node (lf 2617319431) (lf 1098981673909780540) (lf 2617319431) (lf 2617319431)) (lf 97926681115941660810297348) (lf 3506491) (lf 900812289283194920)) (node (lf 1946378251) (lf 581655) (lf 100065759117336) (lf 7600959373956556062766)) (node (lf 59927477723173) (lf 7315693605) (lf 139654620758136) (lf 109957605851208)) (node (lf 16644489384) (lf 137455329968348) (lf 9371783742546483036184) (lf 3355738124))) (node (node (node (lf 42333143965709) (lf 936852081955274788) (lf 42333143965709) (lf 42333143965709)) (lf 7969930299079227113608) (lf 3359055) (lf 7822203208151649861676)) (node (lf 105014166282383) (lf 6510288969) (lf 102265185058846) (lf 9150422830154240180278)) (node (lf 61026049810447) (lf 1941613) (lf 95663954444304) (lf 1144027563506270286)) (node (lf 33539064438813) (lf 8120967233) (lf 1144008871808172060) (lf 129749620244492))) (node (node (node (lf 1946329107) (lf 846773490995822634) (lf 1946329107) (lf 1946329107)) (lf 61028197556239) (lf 3473761) (lf 1116987273641459756)) (node (lf 10847144907794660253702) (lf 1810643) (lf 139649520484396) (lf 102259682181178)) (node (lf 35737416572945) (lf 16040927409) (lf 136347495432208) (lf 116009215361044)) (node (lf 69823350956079) (lf 3440925) (lf 9371720695450234617886) (lf 846764700808478740))) (node (node (node (lf 12282175639) (lf 8781587031169715273788) (lf 12282175639) (lf 12282175639)) (lf 53331750395921) (lf 3449251) (lf 954857685445673004)) (node (lf 26941055131685) (lf 794719) (lf 622656) (lf 9371900854828492554298)) (node (lf 1387141673934684180) (lf 8523800631) (lf 756688306724732952) (lf 950362887279837232)) (node (lf 140200551866543) (lf 3309867) (lf 900806793335734302) (lf 9002857866071852417044)))) (node (node (node (node (lf 22541666230281) (lf 96760244813860) (lf 22541666230281) (lf 22541666230281)) (lf 5302198343) (lf 3408193) (lf 1116985074618204200)) (node (lf 12483543195) (lf 1777863) (lf 10201333784) (lf 1144009971320061998)) (node (lf 90673421238059478307602444) (lf 7047274535) (lf 102258473926672) (lf 9371900862525073948744)) (node (lf 94905178124558541550665770) (lf 134156258083004) (lf 1116976278525181976) (lf 129749620129804))) (node (node (node (lf 25840603766799) (lf 1098981670956531748) (lf 25840603766799) (lf 25840603766799)) (lf 8560262142083443753096) (lf 3391829) (lf 7600878308063751618604)) (node (lf 8191210140077751713934) (lf 16711885013) (lf 136350046027806) (lf 900819987475267638)) (node (lf 105015240155279) (lf 1957999) (lf 100059853537296) (lf 9372062998708729348180)) (node (lf 4094009373) (lf 3547567) (lf 116553870213148) (lf 1062953972912341004))) (node (node (node (lf 1946329093) (lf 936852081955274794) (lf 1946329093) (lf 1946329093)) (lf 100949364644900102929432590) (lf 3162467) (lf 7822320301741961707564)) (node (lf 57727112241189) (lf 2056415) (lf 136351119769646) (lf 1116994970222854202)) (node (lf 97318457409704) (lf 15638077617) (lf 139646433067024) (lf 14160314404)) (node (lf 69823216705591) (lf 3359007) (lf 783713203023888414) (lf 846758097832935444))) (node (node (lf 1261056275853262868) (lf 1745107) (lf 3383707) (lf 9372062976718496792620)) (node (lf 33538124898341) (lf 1827023) (lf 17046683712) (lf 954873077803057216)) (node (lf 34638307680295) (lf 2039929) (lf 7600833261072361553944) (lf 78067741605900)) (node (lf 140200551833759) (lf 3375413) (lf 7822347315643144585246) (lf 104464342564900)))) (node (node (node (node (lf 79791760605864921497911300) (lf 114354578341924) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1646665) (lf 3522881) (lf 1144006672785178664)) (node (lf 10478164998020038606860) (lf 2023623) (lf 524316) (lf 9371900848231422787630)) (node (lf 15839232173) (lf 13282128667113555558440) (lf 92363272028176) (lf 1144027563506122828)) (node (lf 1126004373065261210) (lf 1148555360443678942) (lf 83569326784536) (lf 3355787276))) (node (node (node (lf 113811198828687) (lf 936845484885409830) (lf 113811198828687) (lf 113811198828687)) (lf 59928551710789) (lf 3539287) (lf 7379535393577343860780)) (node (lf 1319064) (lf 16711884953) (lf 11274813480) (lf 927841585239539766)) (node (lf 1450033) (lf 13503584176538449985582) (lf 102258876825616) (lf 14160265228)) (node (lf 35738356244535) (lf 3490065) (lf 136347495694364) (lf 7674692289463813898254))) (node (node (node (lf 1736853) (lf 855780690384797744) (lf 1736853) (lf 1736853)) (lf 1712209) (lf 3342697) (lf 954857684640301100)) (node (lf 26940786647049) (lf 9224371956932425629850) (lf 12214599734) (lf 102261024456762)) (node (lf 7852236851) (lf 2007157) (lf 136347495694352) (lf 14160379946)) (node (lf 34638307647519) (lf 3490079) (lf 7822239229252087496734) (lf 846758097832951828))) (node (node (lf 88520954912905) (lf 102762974726246480931749908) (lf 11274616848) (lf 9150404811357684154414)) (node (lf 59927477723179) (lf 843877) (lf 17046683724) (lf 6443073600)) (node (lf 11437512784544503480342) (lf 2056315) (lf 6863008534118911098904) (lf 10737713164)) (node (lf 1144019321196298398) (lf 3522869) (lf 1144001175227203614) (lf 103364830920746))))))
set_option maxRecDepth 524288 in
private def p13884 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x133432385ad0122191c2e681c305ea0e1417c8905073e0dd431c88770a5218ec1eb44cd875e133231dc477029e10541004401850e131c47b838509760de446f863b0c8e16b433986390c6206fc1b680c911f6105423b840102b205ea31dc287098e23dc46f838506f212ec17283af0c9218ec3198091035623ec20b8473079a027c295802f0cc523e61a3825c91ef23e447b867291f30ebc47c490585ea0d141a186310cd2050c1dbc03d076d240e130866091bf0e140fc845091a30eb432d48bd91b601441e788c100f511e623c840a916f0e040eb88cc90eb019447083c508e60f3446d437985f607dc1bc425d85f600fc12e464f84ea09ea316c02f013d15e60298898895b062431e43bb88c6105a1dbc8bd04010dae21783ba850f0edc045838706d6131c32784ad0af6018c31683d708ee0f0c1e58579054a0ab4337827706ce198417582868c5b022c17a8883014e18e40e885cf0ce915e646880770cde01342b9c2b7099d12b625d83b706d6131c32783ad095a0a94146828b054e0acc43a857d0b9e130a256c3ad03660b9404584ad0b9e15f40318051116d12b61d681b305ca0e1c25682b70ae6014402c85788ae70bd422e863d0ae618b4458464f876e131c1b5864f057e23240d988df11d7062431c48df88ba2276175866091270d7c1b3866f05d2224a43ac3ad03660b940e4845d12060134267867103de18ba327c36b076e131c25d81890c9d19ae1af83670ce2194602c88928c9f0afc256c2e501160bd40d983ad098621dc22e83d7009a016423b84cf082a19c40f788fb0c5d101602c809c86d712ec1db808b095a0dac33982f5075619d417c81ef113a18c431c81cd019221dc1b6806907b623140bf43b38002111c1d9436b8c9e0b941db84ad01160bd41c384bb0ca219dc17c889d0c7621dc0e4806907ae0f6c23b846f089210140f78633019205fc1b5828b073e0bf4331834304c619aa0f7c38703dd19461d684ac8c9f0ebc256464d80c601da219c27705da10ca0f7c1ef08a118b617c81bd039a237c316428785da0e4c14381a5009a02720f1c2f503c621d22e7c2f9113912b6326864f095a0be447544ad8c9e0ea40c7889d0ca110ee229843a878310841e0442f88ee10ba03dc07b051a01d21dbc3b70959114617c88de876f173c22883b69207032447d817f11a61052228c451099523f616582c3013923260268059099e19ba228c8e708a2131a31ac8c1083111460d284508a4f053c0a18526899f09dc464445185ca0e1c1d6845111d2133a227c26905ca0bbc11d88ff07760ef423b846b085e113c129828905f911461d682ef097606f40f881ed0c7a23bc31a82010192105420e847708a61004228852d11fa0bf4480c28d051605fa47ec26f0cc90ede0c782fb098e07a447e83b70ce50d8e13a82ab00b20d8c174827c91ff00bc1328048876f0eac1db867491fb07a417d83af075a0edc33b48fb8286071c10048f9875619d247bc3ad0ced23d611e82de91e30a8c1be8325043923ae1d486508b9f173c25688e3870e07c447148e985f20dc41d048df868a0e8a2e7c8df11d619dc2e788e911e223ce05f889e91e30634474c189097619444778095070e23a40f6819e91d3199425d863d0c6a0324296815711d123be0a7852c91d7131c47583ad0b9923261b388c891d70e1c04a819f03d207b41d688ea91db0ab446848eb897618e431880c9028614a40ab866111d300bc3cc48e7913e062405f48e586920df2471c095033d2386028807691bf237c32883af0ce9237e1d588de845709cc11548df8752193246ec8b300ed236e04881ad00a2027246cc05905d20d8c44948a986ea22a244fc2fb113d235e20188d588e6102a469c477080110ce15c8286883f108420f429f88d610ca119c29f046523460298076919f0db443e48cd82b20662465c2af04e20bf2464c2ed050d231e1ed817d118b11bc20248c3889a230623783c6914b0bbc04982fd089211dc03181d91149229e45383d6917f09dc14348bd883a11b4054428384ee0a0a45dc45308a122e604881ab013922de03b88b5813a22ce23183c49163022c03183eb014d16ce2d98076915f0be40fc8345074922b6029889384ea224a455c37111530be41c283a0914f11dc22448a587ae029a44cc2ad04ea2262451c4511143114c20e447588ee11d244fc1e900e2220244ec1eb076d226e17a81c30126029a21cc46f087111e62398478913309f403b8897886e11cc1e24895886e11cc1ec489384fa10e423783cf013911b622983de88c711cc1e6446187ae11dc20a445d8116220c1f5c09d07d30f5c23b83ca87c7002c06343b787120de61ba83a0860b0c141bc831c872f11b422e4391876e0f22169c39105a60e5a1d8c47107d10cce1d883ea86471184199429788c611b41f1428188ee0f5a11bc00f062e033a115c2f704b908a61158229054508c611b8297046108561408214864311cc21b42ff86460bfc190489185d209ec04d888f887211bc1e7488d85ca026c17e888b879a11cc225488984760922443c387110b06e40cf425d843609722d9c3d708ee0f0a0ccc091035a06622d6c8850b6606a42d64885835606d4323488385ea022c43b4881812a02c243fc1bf10fb05640be487b853e0a64010823290f305640d3817290ef072443ac069014d21ce171826f0491) (ReplayFast.packedGroup 6 0x1fce088881a8eab1d541ec47af88c602623cfc88b013d1e3e37881590d8d0ff61fe878f01f603e43d7478f905604043c743fd90a62064088879e8557019415983fc81470aac46c409981320b1405142c184aa0b0417e43298652086a2d9c05b117d108618f844107cd02ce04a80b282e710840b9816102ba1fd2210c7cd100a059c3f9409b854e0b941ec828108c60c84224809b0c9e091417e432f824a0e72015c2a705d209bc01782fd0842112c16484130642092c197827c804f00ac01343fd80a20b9446e88da821304241fe85ac8af30ba40328578880f0cd4169410980d204221fec46d080d05ce3e7815b0f8904260ea88ce820709f41fe817281e303c40818109109e04343ce410381de041408187a0821303dc07c87a881e303c4411878d01fa205a078c0f10f16042440d40f181e603c43c8418182b2201a031c0630b660602407c2e104f91fee0ac853888771fec21d815f10ed202603280768ff7203c3fd88089103082432747fb82b61fea43bc1690fe510ee40281630fe90ff621d83fc8edf019411ac15903ae0dbc45b88d702f9086e10d827304691d56231809e86b30cdc1ac466b802e01ea331c26f005e108232dc3b507950cbe1af832e841b029c44a827c804f00bc013820d0847108c000465591a60f0a328c3430ca9192e17082fc8c930764054464788460f9a0f1c08b03c5191604580a68c870a04054464187120e9a191c21b04b10946045809c842f085c128430386060c8a31fc3850c5f0dc41cf45cd84de0bf22e4c5c904f9172e32785c98642112c17e45ad83aa024c216457d83ee02c22bbc42907a115d60f88389074114a614f83dc8a4f015444c44cf85920922262c095016d12b6103828488ef085c11d825288e70b24129432f865e0b4a232c2eb00a6119221bc3b3086d11c61ba83a088df0d0c235c385073d094611d825088d30b9421344658412193c21e839111d9117e03288ec88b30ba4213844d08af23044764453843608b2228c21b045d111e174865085eb0bd4458444585d222b2215c27511211086177888c87c70bbc46542f1862a0f8a11bc0dd046d02a617a80a8841b080c106420f8406083a129c2f104a509f613a827c84ff09d413f40ab85ea02aa1cec2f30739095e178825684a30bc4128425585e20952208c42108210ffe21083fe884b114c21243bf88a60efa1e9c45307a510a6235842a87e711ac1f943bd88d60ef21fdc46f07f5104e239842887f311cc1fc43f188e60fc21dac4770769102623b840887eb11dc1fa421988260862221c41308d11106209845e8847104c21143b9888e0ee2181c471060510fe23884648607115c181443788b20c0a166c4450599109622182cc876b11041664293887e0a4a10cc425043100061da8000885b01a4053c2f5014d109e15982fd85de0bf2205c2f510ed100e13988f885ef0e14228428584ee0a1212dc2f704b5096617b8258874f0be41d3439f85f20e7a1d1c2f9074502d617d80b488030bec44040b185f602c2059c2fb01650e8617c83a0874b0be41d240b785f602da1ebc2bb079b0c941be43c9870a0de21e3c2f704360a8a14cc371115d0a5621b8473078a01ea143c4530859089e45a807a83030bd403180a680f30ba402988b880eb12ec14384c700ea0a941eb82bf056e0aec0c08079070a0a6414a839f06860d1447481bd05ca089c04881ab078e0de41e48427003a173431786670b96099c45243c787ae01d415f818c84f709d402988b9111e09ea0c0c6590c8e19bc31d857a80f315d41d6864880eb0f5c263828700ea01e4192837106fa0d9c1af84cb098a06ac04882e509920a9c3284079898e01d41eb838506e20be41cf834311d20a1c25d8079098a06ac1e38379017206ec3aa8181043a0a8a1e3c28707ae01d425d84c7031a01e61c2837105f20e7c1a288e9098a06ac0dd8079078e06240fd43c780da0a8c1678395069a149c3b74079870a0dc417c839f0686087203ac3d7098e0a1c25d83cd064a100403c86750af6191c2d6809100ea18e41b9837d06ce232433782ad112501d60e280650a52053c00b82010b9a1064337846f099e0f1c026807480f30c941728575012206ac1d6857d0566100c31e81bf00f1100e1b9866b06f901e6032852d029e005c100863500f110061eb84c7050e12ec0c484010c8e19d42d68639038a23241b788b702b2102c204847308ee105c20183f7040205ec069816e880315d40d582e503120eb431e8401037e22e41e988a111de0802200c04d00b2133c33843cd87ae131c14384bb095a10042bb84c707ae12ec32c857b003a173433784cf009a01ec1e28473079a227445c4577898e0f5c25684bb050e191c200c57505ca0eb432d857d0c920074267804d080112b625d8287098e0f5c25685770ce90f7e1ef88a1040115de26384bb050e0f5c2568647038a06ac294814f0402105423b8409116e23aa256c5750aee07140df84ac8aef23440d582e5075a14b4177814f1196228c1004575875a192a2b8c8b90acf0eec10044278cae19542e482e900a60bc445843c98ae215dc2b383b782860bc41db4227868615d431f86450c86007402982170c8201ec13082090792089c210842687ab10841ea46498afa196c338863b803a17361748053080301ec45988b8872706941c943d7898e0a1c25d88f70802)) (q (ReplayFast.packedGroup 6 0x22c3aa840a814f022c10c83e9014d16b6445862c88f30dbc1c088b708f20e72293c8d310fd115e22b807889370e1404a81f1034511861008461110501de03b80750935133615d83250435132615985c888db11b42d6432384e60c8a261c8b7012206b420783d30765089e00b8226891b190c100443185ca22f21b5c45f116601e2129c36b04a501de03b84c7099a132a197c20111460cc2091c3b30796118c4698409082e05e40ca8123040101de0c5848d098e01dc1d684ca85c30f0c1e288c111a611d4231841902fe23f4197820080ef061c0c58077058a18f433a880505662024460844d0cca1ec4296407780ee19b433486370c7e0dc4032832705c20f5c1be865d0ca20adc135866700aa08242e54077886218fc19b8076886318f433a880505662024460844d0cca16bc131846880ef130c032807705c30d7c265843105c2149a218c367099101de1b8864907ae01dc2188267120510c632c82630ca501de15b82a500ee1964218865680ef0adc152806500ee198432f843180aa0cc4461880880ef085c218842f1182112403b881705c70b8c17e4817809a01542b9866e900b013402a85730ce11fc61a2863e8f031fc408087810efd1fc63c087f0852f035c18b8011052d1e0607d81110f0105ee18b817a8fab0eb42b140fd81fa1fc408687fe81fb03f407c87f48c8f0ebc391463580f616ee31a8200835306a443b43158b7618aa178c315041e191c178457d8faa0b9a16ec57d05ba0de2262c0bf017601b426242f585d2014c0e181ab05e91fbe480827c8fcf06d40a082008fc7014c32747db84260a0a3eac435085e085a3dac2e911591a060f684c4805700bc04c81a5005519ee19d839c84cb0bac01782648cb70bcc1748275012201e41c0865a8cab0bb416f45db850219122eac567013d03a607487fe8ba7073444043bf877e10721e3c2bb078d115e22b83ce82f7033c0bd831c82cf0cd40b345d183e222aa09ac14502690a56029801d0529162e0e481c30d5d021e0728086885b10b42c585db038217422c5c1bf038e174a216c1c30b151016080881687df1a042ea81d50cf507ee037806d03f5018e156808b00c50ece1748404835f06cc172845c82d302540b4416b919e19542e4416983da221a0b3c38703720e520b2c3b307dd057e1ef842c82bb01c4058c0bf0161056e0d581ae82270574089816702d2056c3f3415d82be057441b8165105105760ae816b1059057e3ea87d702be1f6a0b3c1130fc6058c3f7411382da059c0b0886681ff1ed440d811301fe1e2a05bc2dd016d1ec6171826f084d02d601f80bf01690a5614a82e68a5300f40e680a90f6214a23fdc7fb0a810f7640c8048828722540a181490c610d8e1b18059087a0f5404c4135819204d2162c3430c7d05fe1b7817e851f014417a425785da0e141c740ab84d20a3c12b844901550b06048880480c7014c031429f8312136a055c0ab01520a34162425787ba0b0414f828904ad207e419881e901f0a9c40742e785520b9a232c2ad08c922c60e481d10d890a3e134828e8c930dc4239c37d064e0632147c42f050200e405580a9051e11ca1c4c389074d07660ec86a6897705340a784ba8127024c32445cd85c61732162c2c505f90b061ee8281053e11241604649806e1922457c1df011610b20d7c1af098d22b6029827c911b06bc34c46798c2a0ea430c458b839219e2221c88d0de50fb622183ec8b13162c2c4483383a220ca454c08b00a2018a06cc0d90c95229e0da8698914b22cc326469985d600c404f41f583ea0e8233cc1cd0cf10986016809e842f098410b43a7868a0e9a321c64308290ca61a183450d31008601083288c830dd40f5864091130e1442981fb074109961328888874f0dd40fa83a691430dd41cf489d83a2072436448998772007a44ac603028212ea385c1d1039a1a8a36ac1cd039219f20eec1dd0daa074437941dd838607743854893839a070c3414249858e0922448c34b073d162e104858a911b0424364413d866e04f20f2c88d03ba0794341488d8de60764351434784e60d1a440c037015121de074819a906707240e186b0903f207c41985ec8a5314a4129485983ea22a2419c1c31065214e1c28345073d213e15e80870042063a1a3c347064510060f68400816b01c40f980b485cf0b9c4404833837e07142f2400582220012316c2eb0c59172603288e084a30b842e4421985ca0942102c205043115f6038857c8b970a9c17085ca8f4b0b741ca40f781ee1e92087c7b5021e206a106c2e904191e7e170879f066120ae0d680910139208e234888b11b5083602c808b04191b660d9805905d21172229c7cd02c61f120cbc27308a506560cb82cb0329111615684448b7b1b6436a83a90dad16ee1d68626887f10fc22d45b98b7216ec1d485bc855f0abc37b481f83a2072c0e285da8c97003c32547f3802204cc325c319019d0cc6153864a861f0eb42e24297819e0c7c0bdc44107d905e60bd829102f100161878005052e0cc2002c005018d0a0e15b82ed06ce0a0a3d8c289051e0bf445380a681ef03dc41780f90f6103de07e80f70f291e9642b87a5021a207a3dac7b50fe61e8407d87908fe704043f947b58f6a20cc07c88589037206c07e810d1041206e3d380f70f2d172615385c890330f0422a4805835a111a025c02f0095) (q (ReplayFast.packedGroup 6 0xd7c1bd807f027e0d341a88157023e06941c68201082e04942318321040e08f4077822d053a0b7c04483b281df0ba402c882b101e088203fc0f1023603ba03ec37d11e20d24167838e80070e143178343115606f40c582bf06e20be409a835f06f6076c1a68351042206741c681b900ea042c0da813f00fa02141008417064202941038231047a087416f807f0226000a108c2d50341076e0ed80f1866a0e2c078807483b704740774135870a18bc1b8837d06920d3c16981b901df03bc03a4125882e0c8405240f3807604d2052c2e900b209fa03cc27900c222ac0de8079014a02e40d9805908a6041a03cc8ab04f2018403c85cf03ee02e41dd80590f9a1f140b182c1095d01e6079807903660634174812506be12441f0848e824b0c9c1c2862f06e2192409282a5070a09e403082e90412016410881bb066a05541ad825f0b960bf40ed844b08c620aa104c58d0b36167c048811880f306cc0c6807906be11142bc809109b101e602982ad064e0e143178343066e09e4030837105d2049410881bb066a05541ad825f00f2196417e845908960194190820880f3014c110807908ae0f2c032842f0d721adc10b86be84431b6c372857d0dbd08461a283430fda0b4c1088335069a22443f480770fc21fac11081410d221a3c131868c81e709e403083710aea02e402c80f303661f3a079c3850c5e06e403b87810fa60d3407943e180b2040a1e6c5e90b8a18ec2f7420984121aaa1dfc14904010eee15382ad0ad5041e04583b3020e111a1dcc5190db214e21d8c091037e0e7a081c15910f2040c1fb828d0516149a1cfc56707650826174857f0d52082432643578b9e06421a5c3bf00910c7e036868083e302440d5809e816707c405943178776026218ac1b500ed0c4e1f4869883530244446401f803e06a2185c40911990c1e1ec846304cd0a8e18383ad05450c1e38383a90e110c1614085d286071a7c0b4867085e3113446084c885b322cc10c42a38e120ebc39b4287805a0262133c02d036e027a12dc02d0ef5039e0a3848c80ab039c02a8564844f089c18a425984b20ebc1d686a484b31a8c1d586a0846f0eb41d7850e845f19e430b4227875e0eac31441e5856a22a20edc5890b0d03e607c81e50bae076c2ff422584ee1952111c38b01dd044601886de81f307942f440f38f921f2c079877a81df03bc07c40fb80b201442d240f981f203ec088840481f71e3407d879c843f09bc30f41df91160b8a0ecc20904d6172a0eac051056a195a0e9c30b060500ae137833100b2112c231802a81f303bc413885101f21eaa0d3c02f07a60a1c267862c82db06cc0d385b48277162c2f181bf0bd504e621682f10272074c0ef85e6827307642ee4101827204ec40e81010f2504ee08880fb0f4504e63db883901f22172092c2bb06e20f3208cc1b300b20ecc44782e680ff046403f821f027101fe16782a3024a0d4c03f838e824b1cec39f87490612049209cc2770421046639d82a30e8a04e41a7835306ae1d2c1cf8747045e090c111811882731cec3a28749060e0894092c741062e037418f845b076208dc090815682331bd438783ad0e21044e08080f90eb1043634585d70d3619f436c85b082171e043c3880101f21fe2083c3cb051a176a082c051044d024e04883eb012503d60c484de801b00343b940e780b201442ca40e58102044a02ac0550b6d038e09f813a801f075400788cc81b30b941f140c7806e1232006c00d108d0176094812f1095011e08c804581e201da020c5c90516194200fc4090829003e236840e801b038c4094007810a008a001c757000600343a840038ea6001c00787670612000c042801f01ca008c10f875b01ae0c5c21080c6803f05b43b680f502320e2c08d400f801a1d4403f816d0ed9003602e80038e7a000c06a875a8007011c3b2873d00821d34022800d053a0b6412d800f0eba007c0738003018e148429183e504ce2262020c73d003e003c3ae875b01aa000c06383e10762041c02382d9053a0d3c12c8040808f003c3ae8357003f1cf400187670612038c06383e70882042c18b875a801f1cf406c8765008e000c06f80c707ca0ee413b875b001e007c10f82230209036609f80f502360d2c39e876b0006037c06383e107621d6c09280d8821709dc18e830506ee0da43b640c781ea03b4063831306121db403f8766820f048409c876b0c961d6a07ac0f502c61d7a082c2110ec503d63b680f507161d8403b810d0e8503d603b876902221d0a03fc27706f60da202ec75304ee01fc02e40ef81de041408580f3104103be07a879701de1e9a07ac0f5020e1e2a1f7c3ef0e0511e605780ba87df191c39242f1885a0fba0ebc1d708f1002e00582f08c9b0ab43f140ab807202aa262c2ad0f69009e101802684c30acc32640e1836a098206dc0e1098a209406d883a898b035c069886281c3213441f80e1102900f601e81cd015102ce26280b28cbb022c054411d837204721eec147089d043e06487c681ff01dc08780fe84cb0f44214826485c7098c17142db811622d432642d7828e080204dc08b0136078a151c2db05ae0a8a1a0c3dd05f90b5616a87a4867f1a8c0e086f286030cfc18083408cb30b944114657914a0262329c031005a155a328c06510f9100603684008c870154326463783a2018a2d7c2eb005e) (ReplayFast.packedGroup 6 0x105c2318099005a00bc03a822d0d261ae430e835f019203ba0efc22d00ea055c016879882bb05a418f803f097601d401981b5005a016404c83d108c60ef420b829d0d7e23fc35c406b80d618a40b4831f007e01640d9814f00ea00cc397802d01320f441de88ff0e45040e30684c30c0d037e36486f30c52034e0a7827e819b073c0e5867c8187053c0a3860480d71a8c3648147038e01640d98201082e118c152809880cf072c0e286ac804b034c06f818903160eb40ae82f305d209d43fd8539090e06cc2a0852303ae08d402c88b701220e04033806b02061034207836506c20fec46283d3084a05bc0bc80a10656009406180cd086d037e06981890316037c1d6852f0a72148c0ef80590366032419a81b9045a15543ef8849042a1e6c123884283bf01d429785390a4601640da88fb082e118c04c819d8062155206fc18b031210040f68169010201d41d685390a46072c02c80c10fb1034e06980df0a6615140e08123031214f206fc0d3031206cc02c853305d214f406f818b0a4a032447d841701de118c1af8099045a194c29640d3833a06cc2a2809100b20ecc1e583cf11a60fec0c4853d037e09fc0ac817902de034c0c58524833b15841538169007e14b42ae81b500b2194c2ab81df013105fe0178872827b053c0a38602822300ec1ee40df8a7a071c29940018366000200dc26d0036012a044c86d105e035c42240138006004c08883ad0222022409e817f06be016413c80610b1a07141c081ab01220ba4104844710560c940c3828b079615bc23a80df02260e7419a8197827e0d620bfc37302fb0f5c104413d811204442c684c30b01044e0d58570822302242c785a9012206ac056c5a1033a145204ec3d70461024e1af8446811302241d6808900f7024c0d982ad00a602b41af84c5088a10f419080910722112c371809d05c60c9415d86e900f6005410d40ad86e60ab4029818707ae027404880ad03b2198c2a940df837601d406087d6815b187c31d8710813b1b8c0ec86dc81270ab402981b3012602441b586bd0cc614f2049c0530d620a6c371408980a600f403f81b301260d7c2628445087a0224048841f07fe0e4409282cf02ea01ec10080df0159024e03f827900c2024c19a8373055a014c17483d7030e0274088865b04f608fc05f87d282231b6c14a860c812706cc1b9805305d206ec03b8093079e10e4262835f07ae061c04e87d705ce030430d40ad830e183204ec6df0e1e18ec30e40939172044404c407f83660ab4174807f0d721ab4048865b04f6046411d82070d6e1afc19282bb032d01fe1b580010dbd00f6379809103560dac22286c906be0dcc1eb81870225004e001825f00260eb4479859f0b0206cc02c827900c200f42bd80310132118c20b829d029a144a01ec1b9017e1f3a009c00304be0eb4479800304be06cc029803d0002004c1af84c5087a0f5404c802f0a71004e156805305d208b431c803101320f3c460843900f6193c1738015040e1adc19282bb04660f5a000c2ad00a60bcc17482750af2019422f836f0396024c03f83c3078a0e4414982030622082c469847508c605f40bf809d11fa0d74009831b011e02341ce8001086e0ce4102403d84f2018402986b908be0dbc0e582bf07860f14460869308ea118c20c803d03da23f414e87d1073a04fc056813c84bf097c2d485a10056145212fc8f303660b5402c825f053600ac29e429b80ca117c03f8459078a09143d7425f8d7a0b542bc806508be0d7c22c88c104be10641698697007a0a6c150847285a7071c10087e7027e0b4c33242d591e60b52169c33503720d6c1bd82d285ab06cc02c86c908be0f142318723013200bc2b042cf839e071434142bf8366014c0e7836f08be019417042a5805e1c8a14ec1cb040109fe0d583b0826b04d42d442318b4204642ce421d8a7a1b6428e41db8bfe1b64364415d8396071429a41358bfe0bd4379403f807e0c7a092c1f302b9044e37985a90e3618ec31440ef882a105c46983210fdd02c604582ad0366044a049c06508c900f604a81ed0161000e1c2800305d2049402c81b3026a08c4153827f01161b6410c83cb050203bc1ba83a708de08740ed8093007a156a077c0ef0a7509fe15380590bd6146c04886630be508c609a81b300b2000c092838505d217f42af86f10db2024c36383a70d4104d60d98059000604d40f785cf0462022c36c82190a7619fc18283ca8463000c09281350a3600ac2f9422d8372101a09ac003024a17f436c85cf0d8d04961c2800303660de4092849b11be04d40ed822d024614ec01586ba845b000c2a1802b0dc108860dc88e2824705640914125870a0de40d9805900061b1c11086f10f1e049409188df0d4108862af88df0d42051c0e38201082e118c04c802d11c606e43394123812206cc091421d8de217ac3708685011611bc37382178476098c2944211868608aa070c08b11060fa407041fb910607241ef41db8d0a14c434a8091033b09bc017879e826b01f435781c70d09049636381bf0de1046e08d8147029a18ca08dc531028214aa089c64311660eca085c5d9038217aa078c1c70b7503be33186ba816f02fc16e407f85d223b444b864c80fb07040df867e80f30e941d182a1016d000e03c818b057e0dc417c8385115618bc0de833706860d1400181fb00fa)))) (q (q (ReplayFast.packedGroup 6 0xdbc1008415082e106c23a8463077a00d439384f90c5a0b2c1ce8337011e059c168832303161c4c00d8622811f120c337802d0316188c0ab80c10f1900d6241806b00fe1a6c0a381cb040210541fa8035000501fe0b4803f063e00cc1d681b3039619bc393814d0402106c1de88ff09f101ae03a806b017e227c1d686c080d701d405f8483075a01ac34d81b3028e168c0e58201082e118c03080510f9e02640dc802d0cdd01ae0e5889f03da05a4337814d1006054c0c64035867603ca013c09503da068a004c0010012009c0358075006a01fc0c484e280ff0b940d98573009a0d9c176848b09da22e40df83cb08120104466814d06fe01dc19a838e806b009c0358075036615cc02686f30ac206243648035008306fc1008113082a0b0c18540278906009c27c87350dde0bac017826f03e20f2c231807f11a6112c2d282fd051a0a2c0c4887f0d89009e24188ab03ee137401382e509f200bc13784e703e20f2c23188d308960bf4146828b10fd009e02088ab03ee13740de829909061bac047869b03660564100841511a6009a020c48300820b9427c802f09ce07c4231844b0f621252020c8ab03ee13740de86eb011e168c0d58201082a106446988c10081023e0a382990d350026000809500120e1c04781a50341023e047857305f609dc1c3809505da0b7c11c8283040e013404e80a5005e21cc2bb8098814b174427f409d8ba2122a047c5d10a19023601d844e806b053c0c58628801306cc24185d109f21cd400488e70d890026137802f05d61744284809d0b4a029434f8147038e08042ea841708361074164808f011a118c20983bd1176069c125809900920f8c1868009041e00d421140a5824200fc18f83030e5600cc0a6844e813b0bac1788426812700c4052407f8cb210c41358263002a1c5c266872a80eb0d9c17682b70b6501060df804080d70dc417d8277056e0d9c2b9828306fa084c114806d00b5009e0bc80c90007062c311400180fe0eb403f82f3000201ac0b6800305d209d4378805901220e040e280270bfa22e41e58281081211d41da80a90c8a066c11c8291073a093c097872d04b20d1c39081190e31009e03f806b00021bc40e2805902da0ba445c8463082e157c01382d70d41009e000855f00d601fc37884c30d8e009c000806b00fe1bc40e282e900b2130c3638113029e024a035c06b075a000c000807500d701ac00081b3013a17f404583b307960a042e9855e813b02541c3809d03d22214035800100b206cc0018739039e157c339802d014b026423184170fcd027600180010e7201ac0d980590d8e1c842af8147005e0c5c14e406b836601fc1d6807f00020ba4350805900d617f404580b103a211741d985a7020e1b1c231835f082e08b433983bf01270614313406b8002016404a81690ce601ac01f831f0abe1cb4019814d005a02641e883bd11fe1c8203fc00100061ce403ac3ef0056158a035c001024a064201ec08b012217aa013c0010b4e02d432d872d04761c82010c2bd0041004e2d78724800300f40008013000601ac1d6802703a2022c17482790366016436c83b307960624140840908ea07fc35686450cba0e04148803303360e740978337021a038c089406b807a004c00083ad004e0744045805903661b6408383b306be0f2c2318189045a0a0420b86390d7219140188119051a10ac35b8207064a0f5c43d83bf0c0d014e19a811c804f062401383ad0bd2130c2f040278312014c17483ad004a178402c81b300f60d7c1bd806b05520ee40a78201073e105c077808d08c60fe419080cb013205d405280c5004d01ae0d9805901a20ba4035827d066a10f403a841f077d01ee068822d00ea17c41df8031062d01ae1b781b300b20ba413e8447086a10f41658475083e0e740cb829c80a7062c187403d8002004c0018189007a0ba440f818b043a01ac02986d90c1201640a7811280d717b42f280d30b8d014e36c86b0807b06240ed818b031200f40d9808b054e0ba402c86d90766111c30483cf07a2118c1af843907e6112c116864f05fa1af431e8243048a03040a48116807b17d4015851c8003004c0018001007a014c06181d100d60dcc1d681b3020e0d7c0be40538006004c000803d055a18dc03f8373030e0eb42f483cd05820d7c1eb403d807a163c04881ab015a04d201ec07b0079000600980030172024c00080c3011607440358187075a09e4030805903660ecc3e887cf08c6079c0dc841702860802000c0030026024c31b80530006004c04980b904f200040c38061075a037c2e240018006004c04983ad0bc200042f84093819a15b42d4808b054e1b642c183730366024c04e40cd8162014c05c8279019a061c03085c701bf06cc3e781b900ea03043e240cd8bfe014c2f281b3053617d203fc3ad00fd030e1d6856a80d70eb436c858080cf073c0e885d6804b072c0e885e08027000c00980250312062c0358067075a00ac30f814f0d7a09fc371406780d6062c0c4802501be019c0d982e900b2040c0a782010226105c2318099005e1b7a035c06b075a01ac0c58189004a0ba406680c300b206cc01586bd0d2e187c47d81c7019203bc1af81de819b01ac153818b004a0ba40b4831f007e12ec03a8033005a0d0413782690e3d01ae0c58189004a0ba4035815d027a033402c81b30402) (ReplayFast.packedGroup 6 0xd4002402f819e0fb419e4005805e0014024849b009501ae0a0814d0a5d012e07681bb036a012c3c180810efa03b40dd81b500961e440b087ac809700b40ce402f800a012401780290de61a8c00087e7082e118c0d48646805f00bc0c28561005a012c39a82b9005e1a8c0a081b50d92071c100841708c60fc404c804d05da22fc03582230f5101ae1c3804d012a01b4043806b033e0e543d080af069a01743bc406b8716040405783fd02c204543c481290eed00be31480c10d460504076856102ae00b43c64005806a00141e4802f00d5013e0c28628805f000403b85cf005d0016027806b000a19f429c81470d5a070404881ab0402105c231862d0d71001603b84d509d200140a38484800b12140e381b30402105c2318091066a18b403d8155000a071c09184f8800b03440d9825706be080420b83f908c610542048159119a21840b882c30706001203dc003031d001600281f080d7000435185610de600a40a381ab0122015e100841708c618b4323404f80ee0884000802f8ac2059c1768647005e1cd2025c00103660d8a017c1b3005e0d8c000404980020ebc24b404185d2024a01ec003032100d61d7800080070ddc0014029859e0cfa012c309052d004e1bb8190801f0134415400b80d2231c4414009839a031a000c0030a16004c001800105ca0024376848309f206ac048802f04de18b415183cb07a2118c14083bd08960f8c17e8715051a226c2fc88df0d3a051c04680490e5200cc10840098026000c27580290012003c15c8013000606ac04882ed075a00d40058285040e00f43658025037e05640fe825910ca051c0dd818f02aa217a01ec03d000600a4004804f001e0ae4176800b050a081c01a809103560b94020802f0c5a09bc0d383d1081e10a412488cc8083000c27e400b806a0eb40d5802905ca000c000804d11720f2c1e783d108c610241fd842908960f8c02586cb02b201040df816f033205340a783ef00160b1c0bf404b85ca013445c83cf07f6002446f803d0356000c020887902360d7c19a8256807b000c01484e0806b000c244402980120f240018236804b009438e840307de1cc4132862c804b0eb400182e507c6112c231862d0e490026001801309d6004c0018009001e0bb405d82b9004a22241508029009a0a1442782128053004c0048003007a0b9445c83cb050212dc20584e0804b004c0018009027602ec0ff83ad03021b2a004c003002613ac0098003004a21641ba846f001211ac25b850509120cdc05540258006004c0b683ad0006004c01e82e5001e18042b181c3030a18ac0a785d5005e1c9200ac03701cd004e0018025002600542e781b305da059c03b8029005a053405d804b0bfa00d4045878503ce031c12c404b802a00a405d80250006004c2e782ed02ce01dc016800f075a061431580c10efd00d62fe81d10e7100a600180130b9e1f540144015802607a404a83870345004e0098003075a142a009c003002a00d430086cb0ac606cc0094035802a000c01282ed03de059c08d802905ca01dc01a85e30a7619fc04583070ba500d60da8003006a038425b40358006146c01a8460802b003c01282b904ee000c17d809509361ce4365856305ca06cc176838705be08e402b86a5038e051c100841b083a0ef445d80d90e3a1c94137808d0096069c3988015040e09cc228405785ca000c0b4831f007e19dc0198731005a0534134834100920a241294025800600043998483004a1b0c151800109f2000c320838906861a740888728804b0004001873305460004001873309f2120c0d985af0bf200bc13780b30066009434e81c7028e0d2c10040258002000c27c8483036616bc46f85f8801f003c00182370051007e048801f0fcd003e00184990006009400785cf00ae0dd401482e5070a0e840de828f096d015e00181ab09d5013e46f807c806b14ec0e4851a8053000c28540258792003e00181908013070c0854003800600242b9800f0312016a007c573009a003c012807f075a06bc2714025801e01fc1d684b8801f15cc1b3807500fe003c44e81b3004a07fc0474025831615cc02682ed02ce01ac242400f80ea01fc1b3818b0ae601342f085c50bfe06cc012808100f607fc0c085e8801300040018009031212cc283800f075a06cc2d280fb05b20982007c2e5115606cc0de828f0929002628383ad0a0e00d42598009036622c404584f905ca1b142848883035e057c1ec83db0502013c02b813f08c6235446284150316229c04f862500ee00a447d8335023a1bbc0ac800f032a05e41c180eb0196059201ac2e5013a002445883ad006a1692004c371058a214c004409d89f2177c2b482b309920eb446085fb089a0b1417185f681270bac27c407f86ce0adc1b8863f11ca095a01ac1b3051d002627c82e50966134c280808b042d000e0008009006a0eb400180f500fd023e04087f7100e058c408407f8006121405f807503661bac26e85a300c2071402887d103e6061c311813d002e18d2001c4850366000c03a84e90ae601340c584c1029e0102001c1b30dd61dbc45b85a311aa105c14e814f000501ae03b84bb005a0c5c1004035801200040358035075a03d201ac035075a0e1c1b382ed072615cc1c38027009a0bb40e581670996135404984fa806b0eb40d9848300d601fc34d81470396)) (q (ReplayFast.packedGroup 6 0x762007c0010e0a13e423b86f6801309a401d833b06621124217847504aa0b1c020400780020244003800f09ea0ac400a81a5090200242774015866a047a007c00300020a7c0ac800f00fe0a64278805f09a201643ee80c9031612fa007c00300020a7c0ac81ad000e03b404882e509ee0e0445b81d7081a103c208833508720f4c00a800f0ae50056000847b05ca0bbc278805f04ea0a9c02c880f0c9e0b343ee87e501420d84120832b0632074a004c5ad0b99001e0c981bb02b6001a002c1450035000e0018191016e000c0c8800500a20acc0018001017e227c00485bd0122198c00540058006000401e4003800a006400a801f00ea01441598001017e0184012822d06be00a401587b10d6a000c2264029800213e42bc86b2803f00042404015808a00541378075005100560008015055614da00cc0010925001605f8071113e0dcc025800500ea000400e837300c21d3c00c801f08d2113446081870cd6182a00fc27104d21b341e386d080330acc1728001012206b40828663003d001615983730002005400c818707ae0014218404b8002007417285110b0a20ac1e784630872112c06c859107ae0d7c1b3880f0b290126134802d02960d02023c1b7050d0116159800108d2196422680030d4d010e00084c7037606dc003404186de078433d403d8b2e0ea42cc40398a92036437a4037854e0aba01ac49b09c900c6138826f0de900a602080010b261acc27c86cf055a21d2012c25b00ed008e1f481e2803f061c308401d809a15cc02a401986be0d9c1608482802f13bc00084a0802b14fc000851680231bec1d486f8800f007c003834d008d0036253800109e5002e01b83ef07560eb43904009806a000400b4007808e001c0a9815500ee0034005802900110036003815502a600640048077000e002e0c580bf01fa1e0a004c4d509a20ebc26b4007803e001c19a8044800f001c00f833502ad001e0038137003e0d540a8807700120bdc005847f01ee13041d6821e8017185428f86110c3209bc434839b10dd001e00c8007097a002600f83530015001e00c801f06a60d5400387bb0f861ee43df87c106320c2406b8009000211fc2d583ad075e09a4180843f0639002630a80090a3d001e00f835506a60064003800d08fe00444258871106a21bc012827104da1872008c019003a2114417885710da0044196830902f60eac00a401d849a0074310822b0c3a09b430d401d849a0eb41d782710602119c1cb833305fe1fcc423400d8032185428f8009108a20bc42b886d00220c240bd83a910de0cb400a400984de1842003c01f06aa0d4c006808900720934003801d0062021405e8023001209742ae83ad0ab100e6425887101ae20d2003c01f06a60d54044800d003a152c1158007006100de38186ff07521c0201ac54f0aa20ea42a6400b801a002c018401d803a00d402187c101ae1ee201ac79101ae1eca018c7f50ffa035c405402f844e08ba014c02908f200ba006c00d0062035c06e8770806320c43ba80d5108d00be01b87fc805300bc014884b024e216a017c85510d604ac4204029826204b441e401f823e03fa00ec79b00861eea00cc019109620f409787ba8033006402e812b0f85006642d81330f79005e2dc8017075e0eb42e140178b7e0eac2e04015863200ba005c085017d00260fc834500f10016002851f003a151a002c019002e183a001c8c10b9100060058315000a000c00082b5001200541c28375074206f44544015800a000c00083ab001601dc0ea80310c8d000e01a8003002a0e141d38008802b00041d5850c800700041d58003003e175c34186a3070a0de400a867c803f002c00181bb00ee06cc0028073003e0e140048379017203a42f4401f801601dc0a080010756001401486f300a2044c161801e800700041d5800500e6000c1c3803d0bae00e4351403d800a01cc0018357001601dc0a08001075606cc00282b500e617fc028803d11e61b2201ec0f1101100e61bc8190803f070400f4037901a04ac3ff400b8012002c1ba838500020ebc1d081bd006e001400082b5115212d2005c035007200dc00083ab001600f40e185fe807300d401b8039007b000400282b5075622a42ff40398e16019c2ff4037806a00041d580090792143200ac1bf000a019400082b502d5002e00083af07561bcc0a8805280130014039803c800b00d400083ab03660124002806b001206141ba838503ea022c2e7889306ea11bc26a8503076e1302004c0090ac100160048015006e0014000853906da072400581ef0ff5001600286d5000214e429783b906da07ec005848302821fec176804a806f000400280150d92220c1ec84630116110c0ed873505da059c323869900ed0056002851900130024024806d00d6005442c81b303ba00dc0a7804e806f00040458056802b0014035808b00da00240d98015070a0dd445083a1037a00dc0458049091a061409e4037806e00e4194401581f20054351406d801201ac26f81b30b5e000408486de80d7001425a4009801207bc286404b82ce01da004c1b3000a01ac004814700d90026025808b001201b62e786a280d70014036806b028e18c408682ed02cd01b6002806d000a01ec2f0808b0daa031a03dc00503f612d2036c5d703f619f2025c5cf0bfd001600083ab006a001446f850c800b) (q (ReplayFast.packedGroup 5 0x4c27b88ab037a029c007820c8027127c02c80030962026c27740078016000424f800d000612c400484db000a13d41b3807f000e008c27b4011800612c403485730f9a1f1c3e284f102c605dc153820c8017000424f800d000612c400484db000a13d402d801d0172002c3e681770f8d0026000800509ea00340c484930566127c02d801d00060b9425880b902e6069416d40058002003400283a909ee0e1400884b10026173c42c80090015004e002801280230004008800c800b000400680050023000c24f40058002003425883a909ee127c0458005002e00442728043035a0cd4051825709e1004604585cf03de08b426d84d100ee22bc0db8312800b0004258849f0116003417283a909ee0ddc1b4800505da136c08484e503de059c2688077115e0f6423182670901001e219804d04320694003400f834a0d7c0724001801e00341d783ad000212ac25487f1093a051c23e400f801a0ebc1d68001095612a400788ab037a000416284a3001a01fc252832f04c6005a007c1a50362005403b4005800a06241b4400b8926127c00581e509e9002e24f805b0926018c2b984f0801306f42388138800f039421d400586ea01bc0c181eb03ee0be41c28097044a11bc11e40038012126c00480950022000c00382b9001e001417d80010e1a0ac41768387044a059c11c84c7005a1c0c2e6844b08c6104c023804d095a21ca003c007000200d400880050002002a008c0110936000400285508023001c000853e801f001400080090ba213da005c70900561c0a004c007001d0016003800300020e641d4800505da120400480110dae059c263800b005a09bc00c827300421e54060802e8033001400880010752001c36b82ed05f60e1c13b809511e90046001800505da00240008007090209dc17d8367001e02541c382df071e009c2778335047a0c940c5826f04e612fc0ab80da801f000427240098002000c00383990752001424082b904ee0bb417d82e50fb61b5c0088095070e059c1f182df098e112c11c802d08c6104c023804d050a081c4398700800b000427880050056007a002c3a900021c0427c82a7000a007c003800305ca00040078059001205a418f84030316131c01986fd00921842004c1890d660c9415e868700121bf4010821b0c22020c042810e801f00043674005803e0ea4000801b000a00ac3834005803e006c00080370b9a1124217826f0032000c01580050d120c7c01f8033001d0016000801f003600dc2e6800300561bdc22a83c1000a062c309401b8032007c27c8001006200e402c844b04a2118c1af8047045a131a00cc00700021b4c36686cf00b2) (ReplayFast.packedGroup 1 0x2002426d800509ea003424f8003096201a4005800709e2017c15380590022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13884 : (runProg 6 (evenMask 217) (s13884,get4 s13884 0) p13884).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3935 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  intro h16 h26 h64 h72 h78 h81 h90 h92 h96 h102 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u69 := (R u81 (R u65 Z29 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u70 := (R (R (R (R (R Z295 u66 66) u69 69) u72 72) u78 78) u102 102)
  have u17 := (R u81 Z830 81)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u113 (R u81 Z2510 81) 113)
  have u115 := (R u113 (R u81 Z2514 81) 113)
  have u117 := (R u113 (R u81 Z2517 81) 113)
  have u121 := (R u113 (R u81 Z2519 81) 113)
  have u97 := (R u113 (R u81 Z2520 81) 113)
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u82 := (R u113 (R u81 (R u65 Z866 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z872 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z875 65) 81) 113)
  have u89 := (R u113 (R u81 (R u65 Z876 65) 81) 113)
  have good : Claims4 f s13884 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R Z7328 u16 16) u85 85),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,(R (R Z1646 u16 16) u28 28),Z3572,Z5311⟩,⟨(R u92 Z603 92),Z2201,(R (R u81 (R Z4010 u72 72) 81) u96 96),(R Z5532 u96 96)⟩,⟨Z1105,(R u49 Z2495 49),(R u81 Z4650 81),(R (R Z5765 u96 96) u102 102)⟩,⟨(R u92 Z1392 92),(R u45 Z3121 45),(R Z4997 u112 112),(R (R (R Z6919 u16 16) u70 70) u85 85)⟩⟩,⟨⟨⟨Z187,(R (R Z7419 u82 82) u85 85),Z187,Z187⟩,Z1849,Z3620,(R Z5398 u112 112)⟩,⟨Z696,(R u107 Z2240 107),(R (R u81 (R Z4158 u78 78) 81) u102 102),(R Z5578 u112 112)⟩,⟨Z1148,(R Z2653 u56 56),(R Z4792 u72 72),(R (R Z5829 u102 102) u112 112)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z3260 u128 128),(R Z5035 u102 102),(R (R Z6962 u70 70) u85 85)⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),(R Z7531 u83 83),(R (R (R Z349 u67 67) u69 69) u72 72),(R (R (R Z349 u67 67) u69 69) u72 72)⟩,Z1950,Z3733,(R Z5456 u102 102)⟩,⟨(R u26 Z894 26),(R u45 Z2299 45),(R (R u81 Z4294 81) u112 112),(R Z5693 u112 112)⟩,⟨Z1203,(R Z2812 u56 56),(R (R Z4854 u72 72) u112 112),(R (R Z6046 u70 70) u83 83)⟩,⟨Z1574,Z3399,(R (R Z5186 u78 78) u112 112),Z7140⟩⟩,⟨⟨⟨(R (R (R Z511 u66 66) u78 78) u90 90),(R Z7639 u89 89),(R (R (R Z511 u66 66) u78 78) u90 90),(R (R (R Z511 u66 66) u78 78) u90 90)⟩,Z2050,Z3810,(R (R Z5483 u102 102) u112 112)⟩,⟨Z1002,(R u45 Z2330 45),(R u81 Z4502 81),(R Z5729 u102 102)⟩,⟨(R u26 Z1315 26),(R u26 Z2956 26),(R (R Z4897 u72 72) u112 112),(R Z6414 u85 85)⟩,⟨Z1590,Z3488,(R Z5253 u112 112),Z7229⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z7351 u16 16) u89 89),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1742,Z3589,Z5362⟩,⟨Z618,(R u43 Z2212 43),(R u81 (R Z4038 u72 72) 81),(R Z5545 u96 96)⟩,⟨Z1109,(R u49 Z2526 49),Z4691,(R Z5778 u96 96)⟩,⟨(R u92 Z1449 92),(R u109 Z3147 109),(R Z5004 u102 102),(R (R (R Z6932 u70 70) u82 82) u83 83)⟩⟩,⟨⟨⟨Z256,(R (R Z7435 u82 82) u89 89),Z256,Z256⟩,Z1866,Z3672,(R Z5411 u112 112)⟩,⟨(R Z748 u16 16),(R u43 Z2244 43),(R u81 (R Z4178 u78 78) 81),Z5654⟩,⟨Z1160,(R u120 Z2673 120),(R (R Z4808 u72 72) u112 112),Z5840⟩,⟨Z1521,(R u64 Z3270 64),(R Z5050 u112 112),(R Z6973 u70 70)⟩⟩,⟨⟨⟨(R Z377 u16 16),(R Z7535 u83 83),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1965,Z3758,Z5461⟩,⟨Z941,(R u45 Z2310 45),(R u81 Z4346 81),(R Z5701 u112 112)⟩,⟨Z1212,(R u120 Z2867 120),(R (R (R Z4860 u72 72) u96 96) u102 102),(R Z6082 u70 70)⟩,⟨Z1578,Z3439,Z5213,(R (R Z7175 u16 16) u85 85)⟩⟩,⟨⟨⟨(R u43 Z531 43),Z7770,(R u43 Z531 43),(R u43 Z531 43)⟩,Z2058,Z3825,(R Z5489 u112 112)⟩,⟨Z1044,(R u45 Z2336 45),(R (R u81 Z4534 81) u112 112),Z5737⟩,⟨(R u26 Z1325 26),(R (R (R Z2996 u90 90) u114 114) u121 121),Z4931,(R Z6434 u85 85)⟩,⟨Z1610,Z3498,(R Z5263 u112 112),Z7258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z7375 u16 16),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R (R Z1778 u97 97) u102 102) u114 114),Z3596,(R (R Z5374 u96 96) u102 102)⟩,⟨(R u45 Z628 45),(R u43 Z2224 43),(R u81 Z4078 81),(R Z5554 u112 112)⟩,⟨Z1114,(R u49 Z2530 49),(R (R Z4741 u72 72) u96 96),(R Z5795 u102 102)⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u96 96),(R (R u126 Z3206 126) u128 128),(R Z5012 u96 96),(R (R Z6937 u70 70) u82 82)⟩⟩,⟨⟨⟨Z267,(R Z7456 u82 82),Z267,Z267⟩,Z1886,Z3683,(R Z5426 u112 112)⟩,⟨Z773,(R u43 Z2248 43),(R (R u81 Z4214 81) u96 96),Z5662⟩,⟨Z1166,(R Z2757 u56 56),(R Z4823 u72 72),Z5851⟩,⟨(R u26 Z1530 26),Z3322,(R (R Z5110 u78 78) u112 112),(R Z7003 u70 70)⟩⟩,⟨⟨⟨(R u26 Z471 26),(R Z7574 u85 85),(R u26 Z471 26),(R u26 Z471 26)⟩,Z2017,Z3762,(R Z5472 u96 96)⟩,⟨Z989,(R u109 Z2315 109),(R (R u81 Z4382 81) u96 96),(R Z5710 u96 96)⟩,⟨(R u120 Z1231 120),(R u120 Z2876 120),(R (R Z4867 u72 72) u96 96),(R Z6182 u85 85)⟩,⟨Z1582,Z3455,Z5223,(R Z7180 u16 16)⟩⟩,⟨⟨⟨(R u107 Z557 107),Z7788,(R u107 Z557 107),(R u107 Z557 107)⟩,Z2067,Z3866,Z5498⟩,⟨Z1097,(R u45 (R u43 Z2393 43) 45),(R (R u81 Z4566 81) u96 96),(R Z5744 u112 112)⟩,⟨(R (R u26 Z1329 26) u28 28),(R u107 Z3031 107),Z4952,(R Z6784 u82 82)⟩,⟨Z1614,Z3528,(R (R Z5287 u102 102) u112 112),(R (R (R Z7294 u16 16) u82 82) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R (R Z7412 u82 82) u85 85) u89 89),Z159,Z159⟩,Z1807,Z3616,(R Z5381 u96 96)⟩,⟨(R Z692 u16 16),(R u107 Z2229 107),(R u81 Z4110 81),(R Z5567 u112 112)⟩,⟨(R (R (R Z1142 u70 70) u82 82) u85 85),(R u49 Z2588 49),(R (R Z4779 u72 72) u112 112),(R Z5808 u112 112)⟩,⟨Z1489,Z3211,(R Z5020 u96 96),(R (R Z6947 u70 70) u83 83)⟩⟩,⟨⟨⟨Z309,(R Z7464 u82 82),Z309,Z309⟩,Z1890,Z3710,(R Z5449 u112 112)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R u107 Z2272 107),(R u81 Z4250 81),(R (R Z5682 u102 102) u112 112)⟩,⟨Z1184,Z2801,(R (R Z4844 u72 72) u112 112),(R Z5867 u112 112)⟩,⟨(R u126 Z1554 126),Z3357,(R (R (R Z5152 u78 78) u96 96) u112 112),(R Z7073 u82 82)⟩⟩,⟨⟨⟨(R u26 Z478 26),(R Z7601 u85 85),(R u26 Z478 26),(R u26 Z478 26)⟩,Z2043,Z3773,(R Z5476 u112 112)⟩,⟨Z995,(R u109 Z2322 109),(R u81 Z4470 81),(R Z5716 u96 96)⟩,⟨(R u26 Z1255 26),(R (R u120 Z2888 120) u128 128),(R (R Z4884 u72 72) u112 112),(R Z6334 u82 82)⟩,⟨Z1586,Z3462,Z5232,(R Z7194 u82 82)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z2155,Z3882,Z5521⟩,⟨Z1101,(R u109 (R u107 Z2420 107) 109),(R (R u81 Z4626 81) u102 102),(R Z5758 u96 96)⟩,⟨(R Z1381 u28 28),(R u64 Z3063 64),Z4960,(R Z6892 u70 70)⟩,⟨Z1618,Z3564,Z5300,(R (R Z7303 u16 16) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),(R Z7335 u16 16),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u49 (R u1 Z1688 1) 49),Z3574,(R Z5335 u112 112)⟩,⟨(R u92 Z605 92),Z2202,(R u81 (R Z4026 u72 72) 81),(R Z5537 u112 112)⟩,⟨Z1106,(R u49 (R Z2505 u17 17) 49),(R (R u81 Z4654 81) u112 112),(R (R Z5767 u96 96) u102 102)⟩,⟨(R (R Z1412 u83 83) u89 89),(R u45 Z3125 45),Z5001,(R (R Z6923 u16 16) u70 70)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u72 72),(R Z7425 u82 82),(R (R Z192 u67 67) u72 72),(R (R Z192 u67 67) u72 72)⟩,Z1850,Z3641,(R Z5403 u112 112)⟩,⟨(R Z697 u16 16),(R u107 Z2241 107),(R u81 (R Z4162 u78 78) 81),(R Z5580 u112 112)⟩,⟨Z1149,(R Z2654 u56 56),(R (R Z4794 u72 72) u112 112),(R (R Z5831 u102 102) u112 112)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z3261 u128 128),(R Z5042 u112 112),(R (R Z6963 u70 70) u85 85)⟩⟩,⟨⟨⟨Z357,(R Z7532 u83 83),Z357,Z357⟩,Z1955,Z3739,Z5457⟩,⟨(R u26 Z897 26),(R u45 Z2300 45),(R u81 Z4322 81),Z5695⟩,⟨Z1206,(R u120 Z2821 120),(R Z4856 u72 72),(R (R Z6050 u70 70) u85 85)⟩,⟨Z1575,Z3432,(R Z5191 u78 78),Z7142⟩⟩,⟨⟨⟨(R u43 Z519 43),Z7673,(R u43 Z519 43),(R u43 Z519 43)⟩,Z2051,Z3813,(R Z5485 u102 102)⟩,⟨Z1005,(R u45 Z2331 45),(R u81 Z4510 81),(R Z5731 u102 102)⟩,⟨(R u26 Z1316 26),(R u26 Z2962 26),(R Z4902 u72 72),(R Z6422 u85 85)⟩,⟨Z1591,Z3491,Z5255,(R Z7239 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z7365 u16 16),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1749,Z3591,(R Z5363 u96 96)⟩,⟨(R u45 Z622 45),(R u43 Z2213 43),(R u81 (R Z4046 u72 72) 81),(R (R Z5546 u96 96) u112 112)⟩,⟨Z1111,(R u49 Z2527 49),(R (R u81 Z4698 81) u112 112),(R (R Z5782 u96 96) u112 112)⟩,⟨(R u92 Z1459 92),(R u126 Z3202 126),Z5006,(R (R (R Z6933 u70 70) u82 82) u85 85)⟩⟩,⟨⟨⟨Z258,(R (R Z7440 u82 82) u89 89),Z258,Z258⟩,Z1877,Z3675,Z5416⟩,⟨(R Z749 u16 16),(R u43 Z2245 43),(R u81 (R Z4186 u78 78) 81),(R Z5655 u102 102)⟩,⟨Z1161,(R u49 Z2693 49),(R Z4810 u72 72),Z5842⟩,⟨Z1522,(R u64 Z3271 64),(R (R Z5083 u78 78) u112 112),(R Z6978 u70 70)⟩⟩,⟨⟨⟨(R Z379 u16 16),(R Z7536 u83 83),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1967,Z3759,Z5463⟩,⟨Z944,(R u45 Z2311 45),(R (R u81 Z4350 81) u112 112),Z5706⟩,⟨Z1213,(R u120 Z2869 120),(R (R Z4861 u72 72) u96 96),(R Z6086 u70 70)⟩,⟨Z1579,Z3451,Z5216,(R Z7176 u16 16)⟩⟩,⟨⟨⟨(R u43 Z532 43),Z7773,(R u43 Z532 43),(R u43 Z532 43)⟩,Z2060,Z3830,Z5491⟩,⟨(R Z1065 u17 17),(R u45 Z2338 45),(R u81 Z4542 81),(R Z5738 u112 112)⟩,⟨(R u26 Z1326 26),Z2999,(R Z4932 u112 112),(R Z6438 u85 85)⟩,⟨Z1611,Z3501,Z5265,Z7259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z7402 u82 82) u83 83),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R (R Z1780 u66 66) u97 97) u102 102) u114 114),Z3613,(R Z5376 u96 96)⟩,⟨(R u45 Z634 45),(R u43 Z2225 43),(R (R u81 Z4082 81) u96 96),(R (R Z5561 u102 102) u112 112)⟩,⟨Z1115,(R u49 Z2531 49),(R (R Z4746 u72 72) u112 112),(R Z5802 u112 112)⟩,⟨Z1466,(R (R u126 Z3207 126) u128 128),(R (R Z5013 u96 96) u102 102),(R (R Z6938 u70 70) u82 82)⟩⟩,⟨⟨⟨Z300,(R Z7457 u82 82),Z300,Z300⟩,Z1887,Z3684,Z5428⟩,⟨Z774,(R u43 Z2249 43),(R u81 Z4230 81),(R (R Z5664 u96 96) u102 102)⟩,⟨Z1167,(R Z2759 u62 62),(R Z4825 u72 72),(R Z5854 u112 112)⟩,⟨(R u26 Z1531 26),Z3325,(R (R Z5143 u78 78) u112 112),(R Z7004 u70 70)⟩⟩,⟨⟨⟨Z472,(R (R Z7584 u85 85) u89 89),Z472,Z472⟩,Z2018,Z3763,(R Z5473 u102 102)⟩,⟨Z990,(R u109 Z2316 109),(R u81 Z4398 81),(R Z5711 u96 96)⟩,⟨(R u120 Z1234 120),(R u120 Z2879 120),(R Z4875 u72 72),(R (R Z6242 u16 16) u85 85)⟩,⟨Z1583,Z3456,Z5224,(R Z7184 u16 16)⟩⟩,⟨⟨Z565,(R u120 Z2081 120),Z3875,(R Z5500 u112 112)⟩,⟨Z1098,(R u45 (R u43 Z2394 43) 45),(R (R (R u81 Z4570 81) u96 96) u112 112),(R Z5746 u112 112)⟩,⟨(R (R u26 Z1330 26) u28 28),(R u107 Z3035 107),Z4954,(R Z6797 u83 83)⟩,⟨Z1615,Z3531,(R Z5289 u102 102),(R (R (R Z7296 u16 16) u82 82) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z160,(R (R Z7414 u82 82) u85 85),Z160,Z160⟩,(R u107 Z1815 107),Z3617,(R Z5385 u112 112)⟩,⟨(R Z693 u16 16),(R u107 Z2230 107),(R u81 (R Z4130 u78 78) 81),(R Z5572 u112 112)⟩,⟨(R (R (R Z1144 u70 70) u82 82) u85 85),(R u49 Z2591 49),(R Z4781 u72 72),(R Z5810 u112 112)⟩,⟨Z1490,(R u64 Z3220 64),(R Z5024 u112 112),(R (R Z6950 u70 70) u83 83)⟩⟩,⟨⟨⟨Z310,(R Z7474 u82 82),Z310,Z310⟩,(R u45 Z1892 45),Z3713,Z5451⟩,⟨(R (R (R (R Z827 u72 72) u78 78) u96 96) u112 112),(R u107 Z2276 107),(R u81 Z4254 81),(R Z5684 u102 102)⟩,⟨(R Z1198 u85 85),Z2807,(R Z4846 u72 72),(R Z5954 u70 70)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),Z3392,(R (R Z5154 u78 78) u96 96),(R Z7086 u83 83)⟩⟩,⟨⟨⟨(R (R (R (R Z506 u66 66) u73 73) u78 78) u90 90),(R Z7602 u85 85),(R (R (R (R Z506 u66 66) u73 73) u78 78) u90 90),(R (R (R (R Z506 u66 66) u73 73) u78 78) u90 90)⟩,Z2044,Z3793,Z5480⟩,⟨Z996,(R u109 Z2323 109),(R (R u81 Z4474 81) u96 96),(R Z5720 u112 112)⟩,⟨(R u26 Z1312 26),(R (R u120 Z2892 120) u128 128),(R Z4886 u72 72),(R (R Z6350 u83 83) u85 85)⟩,⟨Z1587,Z3463,Z5247,(R Z7200 u82 82)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z2177,(R (R u81 Z3935 81) u96 96),(R Z5522 u96 96)⟩,⟨Z1102,(R u109 (R u107 Z2421 107) 109),(R (R (R u81 Z4630 81) u102 102) u112 112),(R Z5760 u96 96)⟩,⟨(R Z1382 u28 28),(R u92 Z3093 92),(R Z4961 u112 112),(R (R Z6901 u16 16) u70 70)⟩,⟨(R Z1619 u96 96),Z3566,Z5302,(R (R Z7305 u16 16) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z41 1),(R (R Z7344 u16 16) u89 89),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u49 (R u1 Z1694 1) 49),Z3575,Z5339⟩,⟨(R u92 Z608 92),Z2203,(R (R u81 (R Z4030 u72 72) 81) u112 112),Z5539⟩,⟨Z1107,(R u49 Z2524 49),(R u81 Z4662 81),(R Z5768 u96 96)⟩,⟨(R u92 Z1447 92),(R u126 (R u109 Z3134 109) 126),(R Z5002 u96 96),(R (R Z6924 u16 16) u70 70)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z7428 u82 82),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1853,Z3651,Z5407⟩,⟨Z724,Z2242,(R u81 (R Z4166 u78 78) 81),Z5585⟩,⟨Z1155,(R u120 Z2671 120),(R Z4798 u72 72),(R Z5836 u102 102)⟩,⟨Z1519,(R Z3262 u128 128),Z5046,(R (R Z6965 u70 70) u85 85)⟩⟩,⟨⟨⟨Z360,(R Z7533 u83 83),Z360,Z360⟩,Z1956,Z3741,Z5458⟩,⟨(R u26 Z898 26),(R u45 Z2301 45),(R u81 Z4326 81),Z5697⟩,⟨Z1207,(R u120 Z2822 120),(R Z4858 u72 72),(R Z6074 u70 70)⟩,⟨Z1576,Z3433,(R Z5203 u112 112),(R (R Z7173 u16 16) u82 82)⟩⟩,⟨⟨⟨(R u43 Z522 43),(R Z7697 u89 89),(R u43 Z522 43),(R u43 Z522 43)⟩,Z2053,Z3818,(R Z5487 u102 102)⟩,⟨(R u92 Z1032 92),(R u45 Z2333 45),(R (R u81 Z4514 81) u96 96),(R Z5733 u112 112)⟩,⟨(R u26 Z1317 26),(R u26 Z2966 26),(R (R Z4911 u78 78) u96 96),(R Z6426 u85 85)⟩,⟨Z1592,Z3495,Z5257,(R Z7244 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z7367 u16 16),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1754,Z3593,(R Z5368 u112 112)⟩,⟨(R u45 Z625 45),(R u43 Z2214 43),(R u81 Z4062 81),(R Z5551 u102 102)⟩,⟨Z1112,(R u49 Z2528 49),(R (R u81 Z4706 81) u112 112),(R Z5787 u96 96)⟩,⟨(R (R u92 (R Z1460 u90 90) 92) u96 96),(R u126 Z3203 126),(R Z5007 u112 112),(R (R Z6934 u70 70) u82 82)⟩⟩,⟨⟨⟨Z261,(R (R Z7442 u82 82) u89 89),Z261,Z261⟩,Z1884,Z3677,Z5419⟩,⟨Z755,(R u43 Z2246 43),(R u81 Z4194 81),(R Z5658 u112 112)⟩,⟨Z1163,(R u49 Z2694 49),(R Z4812 u72 72),(R Z5844 u112 112)⟩,⟨(R u26 Z1525 26),(R u64 Z3274 64),(R (R Z5097 u78 78) u112 112),(R (R Z6983 u70 70) u89 89)⟩⟩,⟨⟨⟨Z459,(R Z7552 u83 83),Z459,Z459⟩,Z2006,Z3760,(R (R Z5468 u96 96) u112 112)⟩,⟨Z945,(R u45 Z2312 45),(R u81 Z4358 81),(R Z5708 u96 96)⟩,⟨Z1215,(R u120 Z2870 120),(R (R (R Z4863 u72 72) u96 96) u112 112),(R Z6118 u85 85)⟩,⟨Z1580,Z3452,(R Z5217 u112 112),(R (R Z7177 u16 16) u89 89)⟩⟩,⟨⟨⟨(R u107 Z545 107),Z7782,(R u107 Z545 107),(R u107 Z545 107)⟩,Z2062,Z3854,Z5493⟩,⟨Z1095,(R u126 (R u109 Z2361 109) 126),(R u81 Z4550 81),Z5740⟩,⟨(R u26 Z1327 26),(R u43 Z3009 43),Z4936,(R Z6442 u85 85)⟩,⟨Z1612,Z3506,Z5267,Z7260⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z7405 u82 82) u83 83),Z141,Z141⟩,(R (R (R (R Z1782 u66 66) u97 97) u102 102) u114 114),Z3614,(R (R Z5377 u96 96) u112 112)⟩,⟨(R u109 Z660 109),(R u107 Z2227 107),(R u81 Z4098 81),(R Z5563 u102 102)⟩,⟨Z1116,(R u49 Z2532 49),(R Z4750 u72 72),Z5804⟩,⟨Z1487,(R (R u126 Z3208 126) u128 128),(R Z5015 u96 96),(R (R Z6940 u70 70) u82 82)⟩⟩,⟨⟨⟨Z306,(R Z7458 u82 82),Z306,Z306⟩,Z1888,Z3707,Z5430⟩,⟨Z775,(R u43 Z2252 43),(R (R u81 Z4234 81) u112 112),(R Z5666 u96 96)⟩,⟨Z1173,(R u126 (R u120 Z2775 120) 126),(R Z4838 u72 72),(R Z5856 u112 112)⟩,⟨Z1533,Z3327,(R Z5145 u78 78),(R Z7005 u70 70)⟩⟩,⟨⟨⟨(R u26 Z475 26),(R Z7597 u85 85),(R u26 Z475 26),(R u26 Z475 26)⟩,Z2020,Z3764,Z5474⟩,⟨Z992,(R u109 Z2317 109),(R (R u81 Z4402 81) u112 112),(R (R Z5712 u96 96) u112 112)⟩,⟨(R u120 Z1240 120),(R u120 Z2882 120),(R (R (R Z4878 u72 72) u102 102) u112 112),(R Z6258 u16 16)⟩,⟨Z1584,Z3458,(R Z5225 u96 96),(R (R Z7191 u82 82) u89 89)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R u45 (R u43 Z2103 43) 45),Z3880,(R Z5502 u112 112)⟩,⟨Z1099,(R u45 (R u43 Z2395 43) 45),(R (R u81 Z4578 81) u96 96),(R (R Z5753 u96 96) u102 102)⟩,⟨(R (R u26 Z1333 26) u28 28),(R u107 Z3044 107),Z4955,Z6851⟩,⟨Z1616,Z3536,(R Z5291 u102 102),(R (R Z7298 u16 16) u82 82)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z7415 u82 82) u85 85),Z161,Z161⟩,(R (R (R Z1833 u67 67) u97 97) u115 115),Z3618,(R (R Z5392 u102 102) u112 112)⟩,⟨(R Z694 u16 16),(R u107 Z2232 107),(R u81 (R Z4134 u78 78) 81),Z5574⟩,⟨(R (R Z1145 u70 70) u85 85),(R Z2650 u56 56),(R Z4783 u72 72),Z5815⟩,⟨Z1495,Z3237,Z5028,(R (R Z6959 u70 70) u85 85)⟩⟩,⟨⟨⟨Z320,(R (R Z7492 u83 83) u85 85),Z320,Z320⟩,(R (R (R (R Z1939 u69 69) u97 97) u102 102) u117 117),Z3715,Z5453⟩,⟨(R (R (R Z828 u72 72) u96 96) u112 112),(R u107 Z2277 107),(R u81 Z4258 81),(R Z5686 u102 102)⟩,⟨(R Z1199 u83 83),(R Z2809 u56 56),(R Z4848 u72 72),(R Z5978 u85 85)⟩,⟨Z1572,Z3395,(R (R Z5156 u78 78) u96 96),(R Z7098 u85 85)⟩⟩,⟨⟨⟨(R (R (R Z507 u66 66) u73 73) u78 78),(R Z7608 u85 85),(R (R (R Z507 u66 66) u73 73) u78 78),(R (R (R Z507 u66 66) u73 73) u78 78)⟩,Z2047,Z3795,(R Z5481 u102 102)⟩,⟨Z999,(R u109 Z2327 109),(R u81 Z4490 81),Z5724⟩,⟨(R u26 Z1313 26),(R u49 Z2902 49),(R Z4888 u72 72),(R Z6402 u85 85)⟩,⟨Z1588,Z3464,(R Z5248 u96 96),(R (R Z7204 u83 83) u89 89)⟩⟩,⟨⟨(R u92 Z597 92),Z2178,(R u81 (R (R Z3978 u72 72) u78 78) 81),(R Z5527 u112 112)⟩,⟨Z1103,(R Z2457 u16 16),(R (R u81 Z4638 81) u102 102),(R (R Z5761 u96 96) u102 102)⟩,⟨(R Z1383 u28 28),(R Z3099 u128 128),Z4965,(R Z6908 u70 70)⟩,⟨(R Z1620 u96 96),Z3569,(R Z5304 u112 112),(R (R Z7311 u16 16) u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z43 1),(R (R Z7345 u16 16) u89 89),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1731,Z3578,(R Z5358 u112 112)⟩,⟨Z613,Z2204,(R (R Z4031 u72 72) u112 112),(R (R Z5543 u96 96) u102 102)⟩,⟨Z1108,(R u49 Z2525 49),(R (R u81 Z4674 81) u112 112),(R Z5776 u96 96)⟩,⟨(R u92 Z1448 92),(R u126 (R u109 Z3141 109) 126),Z5003,(R (R Z6928 u16 16) u70 70)⟩⟩,⟨⟨⟨Z249,(R Z7430 u82 82),Z249,Z249⟩,Z1859,Z3660,(R Z5409 u112 112)⟩,⟨(R Z747 u16 16),(R u43 Z2243 43),(R (R u81 (R Z4170 u78 78) 81) u112 112),(R Z5653 u96 96)⟩,⟨Z1159,(R u120 Z2672 120),(R Z4799 u72 72),(R Z5838 u112 112)⟩,⟨(R u26 Z1520 26),Z3263,(R Z5048 u112 112),(R (R Z6967 u70 70) u85 85)⟩⟩,⟨⟨⟨Z372,(R Z7534 u83 83),Z372,Z372⟩,Z1962,Z3756,(R Z5459 u112 112)⟩,⟨(R Z906 u17 17),(R u45 Z2309 45),(R (R u81 Z4330 81) u96 96),(R Z5699 u112 112)⟩,⟨Z1209,(R u120 Z2823 120),(R (R Z4859 u72 72) u96 96),(R Z6078 u70 70)⟩,⟨Z1577,Z3434,Z5207,(R (R Z7174 u16 16) u83 83)⟩⟩,⟨⟨⟨(R u43 Z528 43),(R Z7703 u89 89),(R u43 Z528 43),(R u43 Z528 43)⟩,Z2054,Z3821,Z5488⟩,⟨(R u92 Z1033 92),(R u45 Z2334 45),(R u81 Z4530 81),Z5735⟩,⟨(R u26 Z1324 26),(R u126 Z2984 126),Z4922,(R Z6430 u85 85)⟩,⟨Z1609,Z3496,(R Z5258 u96 96),(R Z7246 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z7368 u16 16),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1755,Z3595,(R Z5373 u96 96)⟩,⟨(R u45 Z627 45),(R u43 Z2223 43),(R u81 Z4074 81),Z5552⟩,⟨Z1113,(R u49 Z2529 49),(R u81 Z4726 81),(R (R Z5791 u102 102) u112 112)⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u96 96),(R (R u126 Z3205 126) u128 128),Z5011,(R (R (R Z6935 u70 70) u82 82) u89 89)⟩⟩,⟨⟨⟨Z262,(R Z7455 u82 82),Z262,Z262⟩,Z1885,Z3680,Z5425⟩,⟨Z758,(R u43 Z2247 43),(R u81 Z4210 81),Z5660⟩,⟨Z1164,Z2734,(R (R Z4821 u72 72) u112 112),(R Z5846 u112 112)⟩,⟨Z1527,(R u64 Z3283 64),(R Z5101 u78 78),(R (R Z6988 u70 70) u89 89)⟩⟩,⟨⟨⟨(R u26 Z465 26),(R Z7569 u85 85),(R u26 Z465 26),(R u26 Z465 26)⟩,Z2012,Z3761,(R Z5470 u96 96)⟩,⟨(R Z959 u17 17),(R u109 Z2314 109),(R u81 Z4366 81),(R (R Z5709 u96 96) u102 102)⟩,⟨Z1218,(R u120 Z2873 120),(R (R Z4865 u72 72) u96 96),(R Z6170 u16 16)⟩,⟨Z1581,Z3454,Z5221,(R Z7179 u16 16)⟩⟩,⟨⟨⟨(R u107 Z548 107),Z7784,(R u107 Z548 107),(R u107 Z548 107)⟩,Z2064,Z3861,(R Z5494 u112 112)⟩,⟨Z1096,(R u45 (R u43 Z2383 43) 45),(R (R (R u81 Z4558 81) u96 96) u102 102),Z5742⟩,⟨(R (R u26 Z1328 26) u28 28),(R u43 Z3018 43),(R Z4947 u112 112),Z6458⟩,⟨Z1613,Z3524,(R Z5280 u112 112),Z7263⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z7411 u82 82) u85 85),Z158,Z158⟩,(R u43 Z1789 43),Z3615,(R Z5379 u96 96)⟩,⟨(R (R (R Z665 u69 69) u73 73) u78 78),(R u107 Z2228 107),(R (R u81 Z4102 81) u112 112),(R Z5565 u102 102)⟩,⟨Z1121,(R u49 Z2579 49),(R (R Z4757 u72 72) u78 78),Z5806⟩,⟨Z1488,(R (R u126 Z3210 126) u128 128),(R Z5018 u96 96),(R (R Z6942 u70 70) u82 82)⟩⟩,⟨⟨⟨Z308,(R Z7459 u82 82),Z308,Z308⟩,Z1889,Z3708,Z5447⟩,⟨Z776,(R u107 Z2271 107),(R u81 Z4242 81),(R Z5675 u112 112)⟩,⟨Z1182,Z2787,(R (R Z4839 u72 72) u96 96),Z5861⟩,⟨(R u26 Z1536 26),Z3339,(R (R Z5151 u78 78) u96 96),(R Z7012 u70 70)⟩⟩,⟨⟨⟨(R u26 Z476 26),(R Z7599 u85 85),(R u26 Z476 26),(R u26 Z476 26)⟩,Z2021,Z3765,Z5475⟩,⟨Z993,(R u109 Z2320 109),(R u81 Z4410 81),(R Z5714 u96 96)⟩,⟨(R (R Z1248 u72 72) u96 96),(R u120 Z2885 120),(R (R Z4882 u72 72) u102 102),(R (R Z6298 u82 82) u85 85)⟩,⟨Z1585,Z3460,(R Z5230 u112 112),(R Z7193 u82 82)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R u109 (R u107 Z2129 107) 109),Z3881,Z5507⟩,⟨Z1100,(R u109 (R u107 Z2419 107) 109),(R (R u81 Z4586 81) u96 96),(R Z5755 u96 96)⟩,⟨Z1371,Z3052,Z4959,(R (R Z6886 u70 70) u82 82)⟩,⟨Z1617,Z3563,Z5292,(R (R Z7299 u16 16) u82 82)⟩⟩⟩,⟨⟨⟨⟨Z164,(R (R Z7417 u82 82) u85 85),Z164,Z164⟩,Z1837,Z3619,(R Z5396 u102 102)⟩,⟨(R Z695 u16 16),(R u107 Z2238 107),(R (R u81 (R Z4150 u78 78) 81) u96 96),Z5576⟩,⟨(R (R (R Z1146 u70 70) u82 82) u85 85),(R Z2651 u56 56),(R (R Z4789 u72 72) u96 96),(R Z5822 u102 102)⟩,⟨(R Z1516 u85 85),(R Z3258 u128 128),(R (R Z5031 u102 102) u112 112),(R (R (R Z6960 u70 70) u85 85) u89 89)⟩⟩,⟨⟨⟨Z346,(R Z7506 u83 83),Z346,Z346⟩,Z1949,Z3724,Z5455⟩,⟨(R (R (R (R Z829 u72 72) u78 78) u96 96) u112 112),(R u107 Z2278 107),(R (R u81 Z4274 81) u96 96),(R Z5688 u112 112)⟩,⟨Z1201,(R Z2811 u56 56),(R (R Z4849 u72 72) u96 96),(R (R Z6042 u70 70) u82 82)⟩,⟨Z1573,Z3397,(R (R Z5184 u78 78) u112 112),Z7139⟩⟩,⟨⟨⟨(R (R (R (R Z510 u66 66) u73 73) u78 78) u90 90),(R Z7635 u89 89),(R (R (R (R Z510 u66 66) u73 73) u78 78) u90 90),(R (R (R (R Z510 u66 66) u73 73) u78 78) u90 90)⟩,Z2049,Z3800,(R Z5482 u102 102)⟩,⟨Z1001,(R u109 Z2328 109),(R (R u81 Z4494 81) u112 112),(R (R Z5727 u102 102) u112 112)⟩,⟨(R u26 Z1314 26),Z2946,(R (R Z4895 u72 72) u112 112),(R (R Z6406 u85 85) u89 89)⟩,⟨Z1589,Z3465,Z5252,(R Z7206 u83 83)⟩⟩,⟨⟨Z602,Z2180,(R u81 (R Z3986 u72 72) 81),Z5529⟩,⟨Z1104,(R u49 Z2490 49),(R (R u81 Z4646 81) u102 102),(R (R (R Z5763 u96 96) u102 102) u112 112)⟩,⟨(R Z1385 u28 28),Z3105,Z4991,(R (R (R Z6917 u16 16) u70 70) u82 82)⟩,⟨(R Z1621 u96 96),Z3570,(R Z5306 u112 112),(R (R Z7323 u16 16) u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13884 ok13884)
