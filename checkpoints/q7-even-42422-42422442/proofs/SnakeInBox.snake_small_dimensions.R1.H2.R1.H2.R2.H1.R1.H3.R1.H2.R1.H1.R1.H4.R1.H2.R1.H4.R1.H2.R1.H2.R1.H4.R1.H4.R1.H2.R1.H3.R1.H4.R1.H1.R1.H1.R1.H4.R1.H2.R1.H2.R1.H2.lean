import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s32510 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 140753863966768) (lf 57349)) (node (lf 127005338443943) (lf 7822176171160722800656) (lf 127005338443943) (lf 127005338443943)) (node (lf 35738356244535) (lf 7822347331036307374138) (lf 35738356244535) (lf 35738356244535)) (node (lf 1126020867216195738) (lf 1098981672701362190) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 13490004103) (lf 3375457) (lf 8560226102284798001212) (lf 13490004103)) (node (lf 8633913991695749628042) (lf 756691606870229022) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 46734412161093) (lf 134154580164676) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 6789167521225479897124) (lf 1892455) (lf 1892455))) (node (node (lf 26939175854093) (lf 878301993499017246) (lf 26939175854093) (lf 26939175854093)) (node (lf 1071961176664227982) (lf 783718702192640040) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1679437) (lf 7674728314962298044424) (lf 1679437) (lf 1679437)) (node (lf 16040714415) (lf 1071947978161651750) (lf 16040714415) (lf 16040714415))) (node (node (lf 118759605043336) (lf 900822190994817082) (lf 118759605043336) (lf 118759605043336)) (node (lf 9076653869361651925158) (lf 8265060173910305767468) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8265082710607389065360) (lf 129749620228108) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17249001711) (lf 8707709972986590625834) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 1335435) (lf 3473719) (lf 8781695112063214223410) (lf 1335435)) (node (lf 31339370061863) (lf 7527055287578597376016) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691372719) (lf 8265096213702441074752) (lf 106115691372719) (lf 106115691372719)) (node (lf 778271) (lf 7674584206371291693076) (lf 778271) (lf 778271))) (node (node (lf 10403045515) (lf 3195245) (lf 1153055657777168446) (lf 10403045515)) (node (lf 59927477755949) (lf 8264925058224903012382) (lf 59927477755949) (lf 59927477755949)) (node (lf 1630279) (lf 6936615357632695353352) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004680) (lf 1071946878650023972) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 44533509398537) (lf 107212987891742) (lf 44533509398537) (lf 44533509398537)) (node (lf 11215908654132547092496) (lf 7822284270745919422504) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 130306960629957) (lf 936826793187459084) (lf 130306960629957) (lf 130306960629957)) (node (lf 1990771) (lf 7674692302657953431590) (lf 1990771) (lf 1990771))) (node (node (lf 14765211796) (lf 954870336271843392) (lf 14765211796) (lf 14765211796)) (node (lf 12953526455) (lf 7600923345159537033262) (lf 12953526455) (lf 12953526455)) (node (lf 9003002018649834406036) (lf 855787287454646284) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2105537) (lf 1099008062859870250) (lf 2105537) (lf 2105537)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 9445588750832151019576) (lf 10000343173)) (node (lf 89464347826477860678582280) (lf 8264979093723850162192) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 35738356260913) (lf 1008919574282502222) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990885) (lf 7674647256766074994708) (lf 1990885) (lf 1990885))) (node (node (lf 43432789811215) (lf 3539321) (lf 9445795942803289505896) (lf 43432789811215)) (node (lf 26941189349415) (lf 7379562407478526738462) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874249) (lf 7674593206973476683784) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 7674692301558441803812) (lf 16040960235) (lf 16040960235))) (node (node (lf 5704425491) (lf 864785697394393132) (lf 5704425491) (lf 5704425491)) (node (lf 3825623061) (lf 6715398563727063498796) (lf 3825623061) (lf 3825623061)) (node (lf 131405532717199) (lf 882795691481792524) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147447) (lf 8781695105466144456742) (lf 8121147447) (lf 8121147447))) (node (node (lf 6509813777) (lf 1008918477656555596) (lf 6509813777) (lf 6509813777)) (node (lf 103916399648939) (lf 837769594302578742) (lf 103916399648939) (lf 103916399648939)) (node (lf 1630359) (lf 1071984262045827084) (lf 1630359) (lf 1630359)) (node (lf 3293449) (lf 1071957873766367280) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134610055) (lf 3490127) (lf 1099009163311038520) (lf 10134610055)) (node (lf 1400875) (lf 918813496874467344) (lf 1400875) (lf 1400875)) (node (lf 106115691421881) (lf 134154579902500) (lf 106115691421881) (lf 106115691421881)) (node (lf 7047258181) (lf 1098992668220456980) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911371) (lf 878304191582781456) (lf 96217938911371) (lf 96217938911371)) (node (lf 34637770711055) (lf 927828392710619166) (lf 34637770711055) (lf 34637770711055)) (node (lf 7969930299079227113608) (lf 1098976174740488200) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726061) (lf 1099008062457217060) (lf 15906726061) (lf 15906726061))) (node (node (lf 12282159251) (lf 878304194132918326) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407855654) (lf 7600896322462261133356) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53331750395921) (lf 828755793682972684) (lf 53331750395921) (lf 53331750395921)) (node (lf 1007723) (lf 1153014971685535786) (lf 1007723) (lf 1007723))) (node (node (lf 88255274378863047984037892) (lf 6715326490739862650896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548349) (lf 1008906380142968886) (lf 1548349) (lf 1548349)) (node (lf 1007709) (lf 828740400520232974) (lf 1007709) (lf 1007709)) (node (lf 3227941) (lf 936856480001851440) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548875) (lf 3309873) (lf 1098979476093993010) (lf 548875)) (node (lf 127005875364007) (lf 6715389541134645952528) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356211743) (lf 7527172407557188288576) (lf 35738356211743) (lf 35738356211743)) (node (lf 794717) (lf 7674728318260832927758) (lf 794717) (lf 794717))) (node (node (lf 11342520453) (lf 3490145) (lf 8707908141265799938108) (lf 11342520453)) (node (lf 26941055131661) (lf 7084324430306089467934) (lf 26941055131661) (lf 26941055131661)) (node (lf 117111747322053) (lf 140753864646784) (lf 117111747322053) (lf 117111747322053)) (node (lf 6912794663) (lf 8560054952304818077732) (lf 6912794663) (lf 6912794663))) (node (node (lf 44531361898505) (lf 878307491057238046) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416622121) (lf 7822239234749645635624) (lf 35737416622121) (lf 35737416622121)) (node (lf 59928551710733) (lf 8707800026287440527368) (lf 59928551710733) (lf 59928551710733)) (node (lf 17248936169) (lf 8560090982201348735014) (lf 17248936169) (lf 17248936169))) (node (node (lf 1302683) (lf 927843788759089210) (lf 1302683) (lf 1302683)) (node (lf 9076653868811560468630) (lf 927836089292013612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990867) (lf 1044932977064558604) (lf 1990867) (lf 1990867)) (node (lf 16577847487) (lf 8560145027595900534826) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 9445795913116475555890) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 783705508053106704) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953575599) (lf 918844283200045128) (lf 12953575599) (lf 12953575599)) (node (lf 123709823844560) (lf 1098969578475929620) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 13624500363) (lf 3162479) (lf 9445777908613570691140) (lf 13624500363)) (node (lf 59926403915789) (lf 7379517371482252951582) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893181639) (lf 1098959682065825800) (lf 13893181639) (lf 13893181639)) (node (lf 13282196222757233557544) (lf 6936777502612443775012) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 114358941237384) (lf 878304193193394216) (lf 114358941237384) (lf 114358941237384)) (node (lf 3959840787) (lf 7822320299542938452008) (lf 3959840787) (lf 3959840787)) (node (lf 1062970472298815690) (lf 882786895388639244) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16577880243) (lf 1098981674311974950) (lf 16577880243) (lf 16577880243))) (node (node (lf 14765490324) (lf 105564055994432) (lf 14765490324) (lf 14765490324)) (node (lf 1531963) (lf 7600977388355065577518) (lf 1531963) (lf 1531963)) (node (lf 729111) (lf 1062952873400696844) (lf 729111) (lf 729111)) (node (lf 3195139) (lf 828760191729549360) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3408201) (lf 8781532985775163473976) (lf 13221666949)) (node (lf 101716168335497) (lf 7600923328666862616592) (lf 101716168335497) (lf 101716168335497)) (node (lf 4362592313) (lf 116007603929096) (lf 4362592313) (lf 4362592313)) (node (lf 1990887) (lf 6936804515414115024916) (lf 1990887) (lf 1990887))) (node (node (lf 43433863667727) (lf 3391869) (lf 9445804952201567518828) (lf 43433863667727)) (node (lf 34637904994343) (lf 8265006123018195828766) (lf 34637904994343) (lf 34637904994343)) (node (lf 99135754527527676485861384) (lf 765686706665242632) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846282987) (lf 9445579732637779984420) (lf 16846282987) (lf 16846282987))) (node (node (lf 14295408787) (lf 918828887084204067) (lf 14295408787) (lf 14295408787)) (node (lf 4094107685) (lf 7822203208151649861676) (lf 4094107685) (lf 4094107685)) (node (lf 1071971074416656526) (lf 134151424737292) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2023655) (lf 9445795906519405789222) (lf 2023655) (lf 2023655))) (node (node (lf 158336117374992) (lf 1008919579315667022) (lf 158336117374992) (lf 158336117374992)) (node (lf 138001394393259) (lf 8265006136212335362102) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510288981) (lf 1153051255569743884) (lf 6510288981) (lf 6510288981)) (node (lf 3244301) (lf 882808885621522480) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3473749) (lf 7674701321951836094524) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 8265096187314162008080) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 106115624304824) (lf 134154579951658) (lf 106115624304824) (lf 106115624304824)) (node (lf 6778560549) (lf 9445795896623801139220) (lf 6778560549) (lf 6778560549))) (node (node (lf 113810124955783) (lf 918841536031588368) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015105904807) (lf 6715389554328785485864) (lf 105015105904807) (lf 105015105904807)) (node (lf 8560262142083443753096) (lf 8560117987306438590472) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1067481769849749676) (lf 1153055656032337956) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10134659209) (lf 900827140072210486) (lf 10134659209) (lf 10134659209)) (node (lf 101717107957927) (lf 7379562415175108132908) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027448521) (lf 936842186350477324) (lf 14027448521) (lf 14027448521)) (node (lf 2056379) (lf 1098976177022189610) (lf 2056379) (lf 2056379))) (node (node (lf 774711505958748292) (lf 7526983229984559317008) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 499771) (lf 7822284280641524072506) (lf 499771) (lf 499771)) (node (lf 1007643) (lf 1152999578522746894) (lf 1007643) (lf 1007643)) (node (lf 3211559) (lf 1044949469739221040) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 9445579740334361378866) (lf 1204357)) (node (lf 8486285992611741450374) (lf 7527046280379342618640) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 34638576082975) (lf 900825486644019264) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101305045) (lf 1099009160492466190) (lf 15101305045) (lf 15101305045))) (node (node (lf 110512261177481) (lf 3309923) (lf 1099008064067829820) (lf 110512261177481)) (node (lf 59926403964965) (lf 7822194193255813709854) (lf 59926403964965) (lf 59926403964965)) (node (lf 117111478853765) (lf 828737101985054728) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 801730896981262372) (lf 15638257831) (lf 15638257831))) (node (node (lf 1140957193) (lf 927848736225869854) (lf 1140957193) (lf 1140957193)) (node (lf 26941055115281) (lf 7379535391378320605224) (lf 26941055115281) (lf 26941055115281)) (node (lf 59928551661581) (lf 1099005861554880520) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906709713) (lf 7231952430489609371686) (lf 15906709713) (lf 15906709713))) (node (node (lf 10671579283) (lf 1008908582051905594) (lf 10671579283) (lf 10671579283)) (node (lf 8120639543) (lf 6863008546213539004462) (lf 8120639543) (lf 8120639543)) (node (lf 102762089264516544363790356) (lf 846777889042399244) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140753999085758) (lf 1098986072626987050) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 7010609525898806263864) (lf 2483101701)) (node (lf 57727649128485) (lf 7527091316375616405520) (lf 57727649128485) (lf 57727649128485)) (node (lf 105015911243935) (lf 8265096218100487585864) (lf 105015911243935) (lf 105015911243935)) (node (lf 843877) (lf 9445498659048394145812) (lf 843877) (lf 843877))) (node (node (lf 9887797105876965343236) (lf 3482023) (lf 1153055658179821636) (lf 9887797105876965343236)) (node (lf 130304812884139) (lf 819742001653530654) (lf 130304812884139) (lf 130304812884139)) (node (lf 13893165191) (lf 6936714436824497684488) (lf 13893165191) (lf 13893165191)) (node (lf 15638241449) (lf 9445534696641506197540) (lf 15638241449) (lf 15638241449))) (node (node (lf 13959831688) (lf 1008898686447255592) (lf 13959831688) (lf 13959831688)) (node (lf 133602945163411) (lf 8265060171711282511912) (lf 133602945163411) (lf 133602945163411)) (node (lf 61028331806735) (lf 1153002877057400844) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443654372) (lf 9445588740936546369574) (lf 16443654372) (lf 16443654372))) (node (node (lf 105014032031887) (lf 927851487487967304) (lf 105014032031887) (lf 105014032031887)) (node (lf 32439015923739) (lf 8265096203806836424750) (lf 32439015923739) (lf 32439015923739)) (node (lf 103367511432038938879508502) (lf 1153025966801928204) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3285391) (lf 134152364376112) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1006706695) (lf 3375437) (lf 1098992670636376120) (lf 1006706695)) (node (lf 128105521160357) (lf 7527172381168909221904) (lf 128105521160357) (lf 128105521160357)) (node (lf 4362575921) (lf 116009482878988) (lf 4362575921) (lf 4362575921)) (node (lf 1925315) (lf 9445561709443177447444) (lf 1925315) (lf 1925315))) (node (node (lf 96216999387275) (lf 3539325) (lf 96216999387275) (lf 96216999387275)) (node (lf 61027123601455) (lf 7822320294045380313118) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912455614601) (lf 9445498652451324379144) (lf 114912455614601) (lf 114912455614601)) (node (lf 15772246187) (lf 9445615761434799013924) (lf 15772246187) (lf 15772246187))) (node (node (lf 14295408773) (lf 1008900885470511148) (lf 14295408773) (lf 14295408773)) (node (lf 1387141674337452068) (lf 7084369473998944649260) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 44535523156041) (lf 846767993437601804) (lf 44535523156041) (lf 44535523156041)) (node (lf 70926621024313) (lf 828755793683021866) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 417827) (lf 1008922877850550356) (lf 417827) (lf 417827)) (node (lf 102816351084699) (lf 7822320307239519846454) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120967257) (lf 1098968478561632270) (lf 8120967257) (lf 8120967257)) (node (lf 3359007) (lf 1071960072789655600) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740061023700435124228) (lf 3424599) (lf 1098982775300014140) (lf 9740061023700435124228)) (node (lf 129204361732267) (lf 6420223629252828135454) (lf 129204361732267) (lf 129204361732267)) (node (lf 140750441922744) (lf 116012436029488) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241445) (lf 6789149506826970382372) (lf 15638241445) (lf 15638241445))) (node (node (lf 7600770206283894702214) (lf 89619862323216) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131404458746027) (lf 7527046293573482151976) (lf 131404458746027) (lf 131404458746027)) (node (lf 99740291179273090748661770) (lf 7231970428395444469768) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943823) (lf 7674611237864660615206) (lf 16040943823) (lf 16040943823))) (node (node (lf 14563844233) (lf 954863187500105782) (lf 14563844233) (lf 14563844233)) (node (lf 135802505339063) (lf 8265006130714777223212) (lf 135802505339063) (lf 135802505339063)) (node (lf 14027432137) (lf 1153014971685486604) (lf 14027432137) (lf 14027432137)) (node (lf 1711438235333132380) (lf 8560118005998136262698) (lf 1711438235333132380) (lf 1711438235333132380))) (node (node (lf 1026915284114751620) (lf 711647914015047696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362575917) (lf 7600959380553625829434) (lf 4362575917) (lf 4362575917)) (node (lf 2056413) (lf 1098979473678073870) (lf 2056413) (lf 2056413)) (node (lf 3326247) (lf 1153035862406725680) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 9445615769131380408370) (lf 1204359)) (node (lf 26940786663461) (lf 774698308798349328) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691405495) (lf 918839885153534016) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810645) (lf 6567779561946705330196) (lf 1810645) (lf 1810645))) (node (node (lf 1006739467) (lf 3228009) (lf 1153055657642950716) (lf 1006739467)) (node (lf 33538393350181) (lf 6862972508620426952734) (lf 33538393350181) (lf 33538393350181)) (node (lf 7822338331541218279556) (lf 5460875831733246869512) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 882795691481890852) (lf 15503777959) (lf 15503777959))) (node (node (lf 5435957261) (lf 1008895937332641822) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132681343016) (lf 837761897721184296) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 100344827939109294114947084) (lf 1153055654153289736) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130857723298000) (lf 8781478932684030279718) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 12550627467) (lf 900825489529700416) (lf 12550627467) (lf 12550627467)) (node (lf 8120705081) (lf 7084387489496965791790) (lf 8120705081) (lf 8120705081)) (node (lf 134705007206549) (lf 1062950674377408524) (lf 134705007206549) (lf 134705007206549)) (node (lf 8658034753) (lf 9445669807928862441514) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 8781496956978144444472) (lf 4630618117)) (node (lf 31339370061833) (lf 7084387473004291375120) (lf 31339370061833) (lf 31339370061833)) (node (lf 12819292319) (lf 954875279242330188) (lf 12819292319) (lf 12819292319)) (node (lf 876611) (lf 134150351093780) (lf 876611) (lf 876611))) (node (node (lf 9887797121270329483268) (lf 3424633) (lf 9445795929609149972560) (lf 9887797121270329483268)) (node (lf 129754989961386) (lf 7600896314765679738910) (lf 129754989961386) (lf 129754989961386)) (node (lf 44535120453701) (lf 9445471630853560107016) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 8707691955289546227748) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 819749701120606252) (lf 12013723795) (lf 12013723795)) (node (lf 1089973376418857106) (lf 927833890268758056) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 100949364644900102929432590) (lf 801730896981164044) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443539668) (lf 9445615762534310641702) (lf 16443539668) (lf 16443539668))) (node (node (lf 104464276209806) (lf 109962102505544) (lf 104464276209806) (lf 104464276209806)) (node (lf 94905178124558541550665754) (lf 7379535399074901999670) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728711) (lf 1044949469739221004) (lf 1728711) (lf 1728711)) (node (lf 3514795) (lf 882806686598234160) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 3359055) (lf 9445777902016500924472) (lf 4765048839)) (node (lf 1044936279962468516) (lf 900799098364952592) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 70922862534705) (lf 134154579722254) (lf 70922862534705) (lf 70922862534705)) (node (lf 1597603) (lf 9445588731040941719572) (lf 1597603) (lf 1597603))) (node (node (lf 113809185431687) (lf 878297594512916496) (lf 113809185431687) (lf 113809185431687)) (node (lf 61026049810471) (lf 7822338308443889827870) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668906181) (lf 1044909887320358920) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693613) (lf 9445669804630327558180) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302679) (lf 878307492130979886) (lf 1302679) (lf 1302679)) (node (lf 1499191) (lf 819749698234925100) (lf 1499191) (lf 1499191)) (node (lf 44535523123217) (lf 134151558971404) (lf 44535523123217) (lf 44535523123217)) (node (lf 113643749955258445145505848) (lf 936842186350526506) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1466531) (lf 123158389522528) (lf 1466531) (lf 1466531)) (node (lf 9224227824150620029082) (lf 918834387595395126) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777877) (lf 765690005200125966) (lf 1777877) (lf 1777877)) (node (lf 3244321) (lf 936853181466918960) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9740205152083120300036) (lf 3391835) (lf 8707746011679214305340) (lf 9740205152083120300036)) (node (lf 6862972516324592599178) (lf 7379454321087469649950) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1614019) (lf 1153022668267216952) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1098969579549671460) (lf 16443547845) (lf 16443547845))) (node (node (lf 7600842271574514024582) (lf 878296495940796446) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403384938639) (lf 774711502937882664) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772278987) (lf 8781496930589865377800) (lf 15772278987) (lf 15772278987)) (node (lf 1958063) (lf 828753594659766310) (lf 1958063) (lf 1958063))) (node (node (lf 118757323341960) (lf 100066497855542) (lf 118757323341960) (lf 118757323341960)) (node (lf 105015642841239) (lf 7822320301741961707564) (lf 105015642841239) (lf 105015642841239)) (node (lf 14027432081) (lf 104457765781516) (lf 14027432081) (lf 14027432081)) (node (lf 1711434935858593852) (lf 7010609518202224869418) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 88859811084653856798556166) (lf 6862945479326081286160) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12685107373) (lf 7600977394952135344186) (lf 12685107373) (lf 12685107373)) (node (lf 1728667) (lf 7674692289463813898254) (lf 1728667) (lf 1728667)) (node (lf 3244331) (lf 134156257165360) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 90117) (lf 3211569) (lf 6936804531906789441586) (lf 90117)) (node (lf 100616656707719) (lf 8264898028930557345808) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738356244527) (lf 8265096210403906191418) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810525) (lf 9445579720543152078862) (lf 1810525) (lf 1810525))) (node (node (lf 110512261111943) (lf 3408225) (lf 8707800054874742849596) (lf 110512261111943)) (node (lf 1417261) (lf 6420241643651337650206) (lf 1417261) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 134154580262992) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 6936741473815424745508) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361898509) (lf 837759151492251678) (lf 44531361898509) (lf 44531361898509)) (node (lf 26941189365801) (lf 6863008542915004121128) (lf 26941189365801) (lf 26941189365801)) (node (lf 44535388921925) (lf 1098986070345285640) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960233) (lf 134151559053350) (lf 16040960233) (lf 16040960233))) (node (node (lf 1269787) (lf 900827140340645946) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925142) (lf 918828890037256236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 696403) (lf 16374956044) (lf 696403) (lf 696403)) (node (lf 17249001663) (lf 8781496949281563050026) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 1597579) (lf 3506487) (lf 1099005864373452850) (lf 1597579)) (node (lf 26940786663433) (lf 7600842263873569800208) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691372703) (lf 954868682172563520) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 8707601874500905631764) (lf 1843297) (lf 1843297))) (node (node (lf 11476787339) (lf 3244397) (lf 1098992671441682500) (lf 11476787339)) (node (lf 59926672416781) (lf 783713204634501150) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302198343) (lf 7674485120582419595272) (lf 5302198343) (lf 5302198343)) (node (lf 13282196222757368004648) (lf 134151424835620) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5436219409) (lf 774711505823563816) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 8265006128515753967656) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 1152999578522468364) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577896691) (lf 8560136018197622521894) (lf 16577896691) (lf 16577896691))) (node (node (lf 120958896783508) (lf 1008911876090232867) (lf 120958896783508) (lf 120958896783508)) (node (lf 12416639145) (lf 8265006131814288850990) (lf 12416639145) (lf 12416639145)) (node (lf 9002984002601856041108) (lf 882808885621522444) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248821441) (lf 9445795908718429044778) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074084997) (lf 3293509) (lf 7674728341350577111096) (lf 11074084997)) (node (lf 101716168335525) (lf 837748703581650960) (lf 101716168335525) (lf 101716168335525)) (node (lf 4362592317) (lf 1008922872817385556) (lf 4362592317) (lf 4362592317)) (node (lf 1876163) (lf 8707664924895688933396) (lf 1876163) (lf 1876163))) (node (node (lf 43433863553039) (lf 3187075) (lf 1099009166532264040) (lf 43433863553039)) (node (lf 34637904994347) (lf 7527136360068471586846) (lf 34637904994347) (lf 34637904994347)) (node (lf 99135754527527676485877828) (lf 8560036922513145774088) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846266603) (lf 8560136017098110894116) (lf 16846266603) (lf 16846266603))) (node (node (lf 5704425477) (lf 878307491996762156) (lf 5704425477) (lf 5704425477)) (node (lf 4094058533) (lf 6862972516317008347180) (lf 4094058533) (lf 4094058533)) (node (lf 131405532684431) (lf 936838887815544844) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986798647) (lf 1099005863568146470) (lf 7986798647) (lf 7986798647))) (node (node (lf 6510092319) (lf 1008918479804039244) (lf 6510092319) (lf 6510092319)) (node (lf 103916399648923) (lf 7379562420672666271798) (lf 103916399648923) (lf 103916399648923)) (node (lf 2023575) (lf 134155988697100) (lf 2023575) (lf 2023575)) (node (lf 3326217) (lf 134152767078448) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208351879) (lf 3375445) (lf 9445804923614265196600) (lf 11208351879)) (node (lf 32438747504683) (lf 7822347307946563190800) (lf 32438747504683) (lf 32438747504683)) (node (lf 141300197744829) (lf 134154579918886) (lf 141300197744829) (lf 141300197744829)) (node (lf 7047258149) (lf 9445669795834234535956) (lf 7047258149) (lf 7047258149))) (node (node (lf 113810124955787) (lf 864780748316999696) (lf 113810124955787) (lf 113810124955787)) (node (lf 61027123585063) (lf 8265096195010743402526) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560226109437932765320) (lf 9445534681248343408648) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676941) (lf 9445795905419894161444) (lf 15906676941) (lf 15906676941))) (node (node (lf 10671546503) (lf 864791194952532022) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730989123407855638) (lf 7822257251347178405932) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53331750363153) (lf 846770192460890124) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007675) (lf 7674647268860702900266) (lf 1007675) (lf 1007675))) (node (node (lf 95119098552453) (lf 6862900443329807499280) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362575931) (lf 7379562422871689527354) (lf 4362575931) (lf 4362575931)) (node (lf 761883) (lf 846754799298150414) (lf 761883) (lf 761883)) (node (lf 3309861) (lf 1044942872669356080) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326257) (lf 9445561725935851864114) (lf 77978150488493595035746308)) (node (lf 127005875298439) (lf 6862963493724590800912) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738356146207) (lf 7600959383852160712768) (lf 35738356146207) (lf 35738356146207)) (node (lf 6241820749) (lf 1098992667817803790) (lf 6241820749) (lf 6241820749))) (node (node (lf 13490004101) (lf 3514795) (lf 1099005865044541500) (lf 13490004101)) (node (lf 59926672416811) (lf 7379472335485979164702) (lf 59926672416811) (lf 59926672416811)) (node (lf 125907840344261) (lf 140753863966815) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040927463) (lf 8707628904894762926116) (lf 16040927463) (lf 16040927463))) (node (node (lf 3288473615) (lf 900809546275553310) (lf 3288473615) (lf 3288473615)) (node (lf 26941189333009) (lf 8264961092519480180776) (lf 26941189333009) (lf 26941189333009)) (node (lf 59928820162629) (lf 8781587002582412951560) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040927441) (lf 1098976176753754150) (lf 16040927441) (lf 16040927441))) (node (node (lf 1269907) (lf 927848738104918074) (lf 1269907) (lf 1269907)) (node (lf 1515577) (lf 8265096202707324796972) (lf 1515577) (lf 1515577)) (node (lf 1728659) (lf 1062947375842476044) (lf 1728659) (lf 1728659)) (node (lf 140754267586798) (lf 1098982774092054570) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 1089541) (lf 3506491) (lf 1099009162908385330) (lf 1089541)) (node (lf 57727112241161) (lf 6863008529720864587792) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575583) (lf 7822347338732888768584) (lf 12953575583) (lf 12953575583)) (node (lf 140752589652184) (lf 9445480644649884631060) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 909820593553129611) (lf 3211631) (lf 9445795923012080205892) (lf 909820593553129611)) (node (lf 59927477723149) (lf 7527091324072197799966) (lf 59927477723149) (lf 59927477723149)) (node (lf 15503794375) (lf 9445399573259522048008) (lf 15503794375) (lf 15503794375)) (node (lf 15638257865) (lf 7674647265562168016932) (lf 15638257865) (lf 15638257865))) (node (node (lf 114358941237384) (lf 878307491728326696) (lf 114358941237384) (lf 114358941237384)) (node (lf 92487031319406406267060242) (lf 8265042157312772997160) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1062970472097464516) (lf 936830091722391564) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16846315699) (lf 9445579733737291612198) (lf 16846315699) (lf 16846315699))) (node (node (lf 1302559) (lf 107215269593152) (lf 1302559) (lf 1302559)) (node (lf 34638710399027) (lf 8265060175009817395246) (lf 34638710399027) (lf 34638710399027)) (node (lf 974931) (lf 1071960072789655564) (lf 974931) (lf 974931)) (node (lf 3219847) (lf 936846584397054000) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 3424585) (lf 1098986073566511160) (lf 13221798021)) (node (lf 128105521160359) (lf 7822284257551779889168) (lf 128105521160359) (lf 128105521160359)) (node (lf 4362592305) (lf 950367282642059272) (lf 4362592305) (lf 4362592305)) (node (lf 1892547) (lf 7674674278363839266836) (lf 1892547) (lf 1892547))) (node (node (lf 81604190059559036492267526) (lf 3416479) (lf 1153055660864176236) (lf 81604190059559036492267526)) (node (lf 26941189316623) (lf 864777997927317534) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614661) (lf 6936741458422261956616) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943819) (lf 1098982773689401380) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220741) (lf 918828892922937388) (lf 1220741) (lf 1220741)) (node (lf 4094107669) (lf 8264925065921484406828) (lf 4094107669) (lf 4094107669)) (node (lf 1071971074416623758) (lf 1153011673150554124) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2023607) (lf 1099009162103078950) (lf 2023607) (lf 2023607))) (node (node (lf 303139) (lf 113260637388878) (lf 303139) (lf 303139)) (node (lf 105015911276715) (lf 864791192066850870) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385289) (lf 140753863966732) (lf 5973385289) (lf 5973385289)) (node (lf 3293453) (lf 936852081955274800) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7305658333200028598407) (lf 3490133) (lf 8560145037491505184828) (lf 7305658333200028598407)) (node (lf 90068884532266470469812234) (lf 954842293893496848) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1153027620231151800) (lf 1153014971685822506) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 1153055654958596116) (lf 15906709733) (lf 15906709733))) (node (node (lf 113811198697607) (lf 1008885487810928656) (lf 113811198697607) (lf 113811198697607)) (node (lf 96218744414351) (lf 6862963506918730334248) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 1098979473275420680) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 765703199339659302) (lf 1957999) (lf 1957999))) (node (node (lf 12416376981) (lf 918841538581725238) (lf 12416376981) (lf 12416376981)) (node (lf 101717107957911) (lf 7527136367765052981292) (lf 101717107957911) (lf 101717107957911)) (node (lf 114912858284177) (lf 1044928579017981964) (lf 114912858284177) (lf 114912858284177)) (node (lf 16846315707) (lf 9445534699940041080874) (lf 16846315707) (lf 16846315707))) (node (node (lf 1026915284316102818) (lf 7600770206279531741200) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 4094124077) (lf 8265006138411358617658) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608356753915930) (lf 9445534684546878291982) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3227943) (lf 1062963868517138480) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 1098982774628925490) (lf 1335429)) (node (lf 8486322021408760414342) (lf 7600833256674315042832) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 34638307647519) (lf 7600977398250670227520) (lf 34638307647519) (lf 34638307647519)) (node (lf 15101305037) (lf 1153055654555942926) (lf 15101305037) (lf 15101305037))) (node (node (lf 13490266249) (lf 3342691) (lf 9445795918614033694780) (lf 13490266249)) (node (lf 33538124898317) (lf 8264916051025648255006) (lf 33538124898317) (lf 33538124898317)) (node (lf 125908377247941) (lf 846751500762972168) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911047) (lf 828752495148138532) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175837705) (lf 954852741804097566) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416605713) (lf 7527109343968265453608) (lf 35737416605713) (lf 35737416605713)) (node (lf 59929625468941) (lf 9445777875628221857800) (lf 59929625468941) (lf 59929625468941)) (node (lf 17248919761) (lf 7674674288259443916838) (lf 17248919761) (lf 17248919761))) (node (node (lf 10671579275) (lf 1008913531397734458) (lf 10671579275) (lf 10671579275)) (node (lf 66524816023607) (lf 7084369475098456277038) (lf 66524816023607) (lf 66524816023607)) (node (lf 12544200349672429731860) (lf 882806686598234124) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 137455464202430) (lf 9445615764733333897258) (lf 137455464202430) (lf 137455464202430)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 7674692312553558081592) (lf 4630585349)) (node (lf 31338833158153) (lf 7822239221555506102288) (lf 31338833158153) (lf 31338833158153)) (node (lf 12819325103) (lf 954873080219074632) (lf 12819325103) (lf 12819325103)) (node (lf 876645) (lf 801722100888240148) (lf 876645) (lf 876645))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 8781695128555888640080) (lf 81000834017446539126980612)) (node (lf 130304812884133) (lf 7084387480700872769566) (lf 130304812884133) (lf 130304812884133)) (node (lf 15503777927) (lf 7674584199774221926408) (lf 15503777927) (lf 15503777927)) (node (lf 15638012073) (lf 6936804524210208047140) (lf 15638012073) (lf 15638012073))) (node (node (lf 3422724115) (lf 1008913530189774888) (lf 3422724115) (lf 3422724115)) (node (lf 837769598262853778) (lf 918826691014000680) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 100949364644900102929465414) (lf 747687700647411724) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443654356) (lf 8560172046994641551398) (lf 16443654356) (lf 16443654356))) (node (node (lf 105014031999119) (lf 954873085252239432) (lf 105014031999119) (lf 105014031999119)) (node (lf 67623924949035) (lf 954858786567913518) (lf 67623924949035) (lf 67623924949035)) (node (lf 1777863) (lf 1044942872669356044) (lf 1777863) (lf 1777863)) (node (lf 3293443) (lf 1153019369732063280) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 9445669815625443835960) (lf 2617319431)) (node (lf 128104447385737) (lf 7600959357463881646096) (lf 128104447385737) (lf 128104447385737)) (node (lf 70922862567473) (lf 14160363532) (lf 70922862567473) (lf 70922862567473)) (node (lf 1925283) (lf 7674692292762348781588) (lf 1925283) (lf 1925283))) (node (node (lf 113809185431691) (lf 3383707) (lf 113809185431691) (lf 113809185431691)) (node (lf 61026184060943) (lf 8265042151815214858270) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147913) (lf 828737101985349640) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 8560226089090658467876) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1237015) (lf 1008913530458210348) (lf 1237015) (lf 1237015)) (node (lf 1387141674337452052) (lf 7527091331768779194412) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 53331750412365) (lf 882796790993436684) (lf 53331750412365) (lf 53331750412365)) (node (lf 66527500640313) (lf 846770192460939306) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1351843) (lf 116559172272212) (lf 1351843) (lf 1351843)) (node (lf 138001260109995) (lf 8265042165009354391606) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901705) (lf 747675606690611214) (lf 8120901705) (lf 8120901705)) (node (lf 3408159) (lf 134153035546672) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79791760605864921497911300) (lf 3473751) (lf 9445588753031174275132) (lf 79791760605864921497911300)) (node (lf 102815948431499) (lf 6715371534432717832222) (lf 102815948431499) (lf 102815948431499)) (node (lf 140750441906360) (lf 16376291376) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443613413) (lf 6936723459416915230756) (lf 16443613413) (lf 16443613413))) (node (node (lf 7600842263877932630150) (lf 107212048367632) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403384971407) (lf 7600833269868454576168) (lf 131403384971407) (lf 131403384971407)) (node (lf 13893214411) (lf 7674692286165279014920) (lf 13893214411) (lf 13893214411)) (node (lf 1958119) (lf 8560054953404329705510) (lf 1958119) (lf 1958119))) (node (node (lf 14564139157) (lf 954870335600754742) (lf 14564139157) (lf 14564139157)) (node (lf 101717107859607) (lf 864785694508711980) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912724066449) (lf 97859890708492) (lf 114912724066449) (lf 114912724066449)) (node (lf 1711438235333132348) (lf 8707691958588081111082) (lf 1711438235333132348) (lf 1711438235333132348))) (node (node (lf 30239724216359) (lf 6346436645261274316816) (lf 30239724216359) (lf 30239724216359)) (node (lf 499757) (lf 7822320309438543102010) (lf 499757) (lf 499757)) (node (lf 1810587) (lf 9445561706144642564110) (lf 1810587) (lf 1810587)) (node (lf 3457321) (lf 1071984262045827120) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 8560226096787239862322) (lf 1335431)) (node (lf 31338833174565) (lf 6715398548333900709904) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691405487) (lf 7822347334334842257472) (lf 106115691405487) (lf 106115691405487)) (node (lf 1810637) (lf 6789140490831622602772) (lf 1810637) (lf 1810637))) (node (node (lf 2885787659) (lf 3309929) (lf 1098986073969164350) (lf 2885787659)) (node (lf 26941055082509) (lf 7084333437505344225310) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412634141899923931268) (lf 6051171642093026263048) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 936838887815643172) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44533509398541) (lf 1008893184392585246) (lf 44533509398541) (lf 44533509398541)) (node (lf 11215841098488869093392) (lf 7379562412976084877352) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 100344827939109294114897932) (lf 78068546912268) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140753462198480) (lf 1098979475288686630) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 12684845205) (lf 900827140743299136) (lf 12684845205) (lf 12684845205)) (node (lf 8120639529) (lf 8264979110216524578862) (lf 8120639529) (lf 8120639529)) (node (lf 134704470204565) (lf 1071957873766367244) (lf 134704470204565) (lf 134704470204565)) (node (lf 8657838145) (lf 8781695107665167712298) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 1098981675519934520) (lf 2483200005)) (node (lf 57728186064937) (lf 7379535378184181071888) (lf 57728186064937) (lf 57728186064937)) (node (lf 12819226783) (lf 1008918474770874444) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 1153002877057630228) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1171471) (lf 3449251) (lf 1099009164921651280) (lf 1171471)) (node (lf 1062952877763674276) (lf 7822257243650597011486) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57729796874309) (lf 747672308155727880) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742763) (lf 8781478931584518651940) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013756563) (lf 878301994438541356) (lf 12013756563) (lf 12013756563)) (node (lf 8929061901273685835922) (lf 8265096200508301541416) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858267791) (lf 828752495148040204) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023543) (lf 8560226090190170095654) (lf 2023543) (lf 2023543))) (node (node (lf 104464276177038) (lf 109964249989192) (lf 104464276177038) (lf 104464276177038)) (node (lf 94905178124558541550600218) (lf 7527109351664846848054) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023635) (lf 1062963868517138444) (lf 2023635) (lf 2023635)) (node (lf 3178761) (lf 936849882931986480) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3408207) (lf 8781713129760258621496) (lf 9597689991)) (node (lf 1044928033423917192) (lf 7600977371862391160848) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8657575993) (lf 116009482977316) (lf 8657575993) (lf 8657575993)) (node (lf 8929278100447367282850) (lf 9445615752638705991700) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938927759) (lf 819744752043212816) (lf 96217938927759) (lf 96217938927759)) (node (lf 34637770743823) (lf 8265060166213724373022) (lf 34637770743823) (lf 34637770743823)) (node (lf 128106595131529) (lf 134149545787400) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315497005) (lf 8781695104366632828964) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237127) (lf 1008913530592428078) (lf 1237127) (lf 1237127)) (node (lf 34638441930791) (lf 7084387488397454164012) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750412305) (lf 1153012772662198284) (lf 53331750412305) (lf 53331750412305)) (node (lf 13872528070709319761976) (lf 1044928579018031146) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1351717) (lf 6198817656675055681552) (lf 1351717) (lf 1351717)) (node (lf 9224227824150619963546) (lf 8265069186607118663734) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101272265) (lf 6936741461720796839950) (lf 15101272265) (lf 15101272265)) (node (lf 3277089) (lf 1062953972912341040) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9731907719) (lf 3440987) (lf 8781532987974186729532) (lf 9731907719)) (node (lf 8633913991695816810658) (lf 7527028273677414498334) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1630403) (lf 1153022668267315256) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 9445480653445977653284) (lf 16443547813) (lf 16443547813))) (node (node (lf 1187857) (lf 783715955963707422) (lf 1187857) (lf 1187857)) (node (lf 1071961176664260774) (lf 7084333443002902364200) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 13893197963) (lf 9445579717244617195528) (lf 13893197963) (lf 13893197963)) (node (lf 16040714415) (lf 846767993437683750) (lf 16040714415) (lf 16040714415))) (node (node (lf 118759605059732) (lf 107214598504502) (lf 118759605059732) (lf 118759605059732)) (node (lf 105015642742935) (lf 8265042159511796252716) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101206729) (lf 107756703318028) (lf 15101206729) (lf 15101206729)) (node (lf 1711438234393477180) (lf 7231970447087142141994) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 88859811120682653817520134) (lf 7084306408210998558736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953559213) (lf 7822338323837052616762) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 8560136005003482988558) (lf 2056395) (lf 2056395)) (node (lf 3309867) (lf 1153051255569743920) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90119) (lf 3244337) (lf 7674674294856513683506) (lf 90119)) (node (lf 127005875314855) (lf 756683910288834576) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356244511) (lf 954865383637680186) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321749) (lf 8560145012202737745934) (lf 6510321749) (lf 6510321749))) (node (node (lf 9731907717) (lf 3440993) (lf 1098992670904811580) (lf 9731907717)) (node (lf 26941055131685) (lf 6715389548831227346974) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926681115941660810297348) (lf 134155989573736) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 7010528450110397169700) (lf 7047274535) (lf 7047274535))) (node (node (lf 1140973577) (lf 878304192522305566) (lf 1140973577) (lf 1140973577)) (node (lf 35737416622125) (lf 7084369471799921393704) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551710789) (lf 9445615746041636225032) (lf 59928551710789) (lf 59928551710789)) (node (lf 17248936173) (lf 1153012772662280230) (lf 17248936173) (lf 17248936173))) (node (node (lf 3959676955) (lf 918836589504331834) (lf 3959676955) (lf 3959676955)) (node (lf 9076626847213796245654) (lf 7822347323339725979692) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1745107) (lf 140746078683148) (lf 1745107) (lf 1745107)) (node (lf 17248936127) (lf 1098981674580410410) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 1335443) (lf 3359035) (lf 9445777898717966041138) (lf 1335443)) (node (lf 57727649128487) (lf 7822203192758487072784) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953575607) (lf 1008911877701107776) (lf 12953575607) (lf 12953575607)) (node (lf 8657838161) (lf 1098968478964285460) (lf 8657838161) (lf 8657838161))) (node (node (lf 13624270987) (lf 3309933) (lf 9445669822222513602628) (lf 13624270987)) (node (lf 33538124849165) (lf 6863008537417445982238) (lf 33538124849165) (lf 33538124849165)) (node (lf 4899528711) (lf 9445372551661757775880) (lf 4899528711) (lf 4899528711)) (node (lf 13282128667113555558440) (lf 1153011673150652452) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114908697059465) (lf 878296496611885096) (lf 114908697059465) (lf 114908697059465)) (node (lf 3959873587) (lf 864783495485456424) (lf 3959873587) (lf 3959873587)) (node (lf 990906280989769924) (lf 738671705165299724) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16846332147) (lf 8707709970787567370278) (lf 16846332147) (lf 16846332147))) (node (node (lf 14765490330) (lf 1008911880586788928) (lf 14765490330) (lf 14765490330)) (node (lf 12953526441) (lf 864786794020339758) (lf 12953526441) (lf 12953526441)) (node (lf 9003002017000365523092) (lf 936852081955274764) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248821441) (lf 1099009162371514410) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 8560172056890246201400) (lf 13221568645)) (node (lf 92919941079177) (lf 7379562399781945344016) (lf 92919941079177) (lf 92919941079177)) (node (lf 70922862583869) (lf 116007603634184) (lf 70922862583869) (lf 70922862583869)) (node (lf 1876131) (lf 1098976175545794580) (lf 1876131) (lf 1876131))) (node (node (lf 43432789794827) (lf 3219847) (lf 9445804950002544263272) (lf 43432789794827)) (node (lf 26941189349391) (lf 7600923336363444011038) (lf 26941189349391) (lf 26941189349391)) (node (lf 99135164195684672269221896) (lf 1098969577670623240) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726091) (lf 8707709969688055742500) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220755) (lf 900814494413422636) (lf 1220755) (lf 1220755)) (node (lf 4094058517) (lf 7527055302971760164908) (lf 4094058517) (lf 4094058517)) (node (lf 1071971074416656582) (lf 1044925280483049484) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2023667) (lf 9445777892120896274470) (lf 2023667) (lf 2023667))) (node (node (lf 6510092305) (lf 112163273244748) (lf 6510092305) (lf 6510092305)) (node (lf 138001394393267) (lf 7527136373262611120182) (lf 138001394393267) (lf 138001394393267)) (node (lf 1108004269683425430) (lf 1153049056546455564) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3178765) (lf 1153022668266995760) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355835527) (lf 3391829) (lf 1153055657374515256) (lf 13355835527)) (node (lf 90067113590792198824411146) (lf 8265069165716397735952) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 141300197744825) (lf 1153012772662566950) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693637) (lf 9445777882225291624468) (lf 7315693637) (lf 7315693637))) (node (node (lf 113811198697611) (lf 878307490117713936) (lf 113811198697611) (lf 113811198697611)) (node (lf 61026049777679) (lf 954849990474891294) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262138234951729288) (lf 6936804508817045258248) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676909) (lf 1099009161968861220) (lf 15906676909) (lf 15906676909))) (node (node (lf 12282224791) (lf 878307492667850806) (lf 12282224791) (lf 12282224791)) (node (lf 93696104730989123407757334) (lf 8264979109117012951084) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14027448525) (lf 855777391849848844) (lf 14027448525) (lf 14027448525)) (node (lf 2056435) (lf 8560090984400371990570) (lf 2056435) (lf 2056435))) (node (node (lf 125905692598437) (lf 7084261372214724771856) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738222026797) (lf 7527136375461634375738) (lf 35738222026797) (lf 35738222026797)) (node (lf 1007691) (lf 936826793187737614) (lf 1007691) (lf 1007691)) (node (lf 3326245) (lf 134153572483120) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3195187) (lf 7010609522600271380530) (lf 1106053)) (node (lf 6715398561535624495238) (lf 7084324422609508073488) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 34638576148527) (lf 7822320312737077985344) (lf 34638576148527) (lf 34638576148527)) (node (lf 761941) (lf 1099008060980822030) (lf 761941) (lf 761941))) (node (node (lf 11342585993) (lf 3162467) (lf 9445777904215524180028) (lf 11342585993)) (node (lf 33538124898341) (lf 7527046288075924013086) (lf 33538124898341) (lf 33538124898341)) (node (lf 112713432342661) (lf 639585914816921608) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577798375) (lf 1098971778572959780) (lf 16577798375) (lf 16577798375))) (node (node (lf 5435957263) (lf 900827138461597726) (lf 5435957263) (lf 5435957263)) (node (lf 35737416622097) (lf 819747499211669544) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535388872717) (lf 1098992667415150600) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248936145) (lf 9445534697741017825318) (lf 17248936145) (lf 17248936145))) (node (node (lf 1269899) (lf 954865386523361338) (lf 1269899) (lf 1269899)) (node (lf 4362543159) (lf 954857687056285740) (lf 4362543159) (lf 4362543159)) (node (lf 1744981) (lf 134152364376076) (lf 1744981) (lf 1744981)) (node (lf 140754267586750) (lf 9445588743135569625130) (lf 140754267586750) (lf 140754267586750)))) (node (node (node (lf 872488965) (lf 3522875) (lf 9445804920315730313266) (lf 872488965)) (node (lf 31339370061861) (lf 7084369458605781860368) (lf 31339370061861) (lf 31339370061861)) (node (lf 105015911309471) (lf 8265069196502723313736) (lf 105015911309471) (lf 105015911309471)) (node (lf 140752589652176) (lf 7674611227969055965204) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 42334217707533) (lf 3285391) (lf 1099009164116344900) (lf 42334217707533)) (node (lf 103915460059301) (lf 7822239229252087496734) (lf 103915460059301) (lf 103915460059301)) (node (lf 13490512007) (lf 6125057697579801018376) (lf 13490512007) (lf 13490512007)) (node (lf 15638257833) (lf 8707664933691781955620) (lf 15638257833) (lf 15638257833))) (node (node (lf 13959831694) (lf 918841537642201128) (lf 13959831694) (lf 13959831694)) (node (lf 102816619585683) (lf 900812292504485928) (lf 102816619585683) (lf 102816619585683)) (node (lf 1062970472298815684) (lf 1062930883167813644) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 9224480056519836713138) (lf 8707718977986822127654) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 4228112399) (lf 918844288233209928) (lf 4228112399) (lf 4228112399)) (node (lf 33539064487979) (lf 8265069182209072152622) (lf 33539064487979) (lf 33539064487979)) (node (lf 974919) (lf 134153035546636) (lf 974919) (lf 974919)) (node (lf 3227907) (lf 1044932977064558640) (lf 3227907) (lf 3227907)))) (node (node (node (lf 882795696851320965) (lf 3457353) (lf 9445615772429915291704) (lf 882795696851320965)) (node (lf 128104447402121) (lf 8265006115321614434320) (lf 128104447402121) (lf 128104447402121)) (node (lf 35738222010417) (lf 950373879711924232) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892515) (lf 8707691946493453205524) (lf 1892515) (lf 1892515))) (node (node (lf 81605370723237347941498886) (lf 3441021) (lf 1153055660998393966) (lf 81605370723237347941498886)) (node (lf 61026184060967) (lf 7527172388865490616350) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595147973) (lf 7674611221371986198536) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 9445588739837034741796) (lf 16040943787) (lf 16040943787))) (node (node (lf 1745045) (lf 954857689941966892) (lf 1745045) (lf 1745045)) (node (lf 3825508373) (lf 783720901215895596) (lf 3825508373) (lf 3825508373)) (node (lf 1071970524325265550) (lf 91262686642188) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577781943) (lf 1153055656166555686) (lf 16577781943) (lf 16577781943))) (node (node (lf 319523) (lf 113262784872526) (lf 319523) (lf 319523)) (node (lf 105015911211163) (lf 7527172402059630149686) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901717) (lf 9445399576558056931342) (lf 8120901717) (lf 8120901717)) (node (lf 3326221) (lf 1044938474622779440) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 3539285) (lf 8707718990081450033212) (lf 1122313)) (node (lf 102816082665643) (lf 1008885489422041104) (lf 102816082665643) (lf 102816082665643)) (node (lf 1153027620231151800) (lf 1153014971685920810) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 6272640672762163413028) (lf 16443580645) (lf 16443580645))) (node (node (lf 113811198828687) (lf 1008885487811190800) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403384971431) (lf 7084324435803647606824) (lf 131403384971431) (lf 131403384971431)) (node (lf 5302231115) (lf 9445561702846107680776) (lf 5302231115) (lf 5302231115)) (node (lf 1648378493627318318) (lf 6567806593440074252326) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 12416376969) (lf 927841589735833654) (lf 12416376969) (lf 12416376969)) (node (lf 135802102669491) (lf 7600923344060025405484) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101206735) (lf 1062942977795899404) (lf 15101206735) (lf 15101206735)) (node (lf 16846250171) (lf 6936804527508742930474) (lf 16846250171) (lf 16846250171))) (node (node (lf 8412490009117514285188) (lf 7822131135164449013776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362575917) (lf 864793391090106426) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 6936804512115580141582) (lf 1810643) (lf 1810643)) (node (lf 3260711) (lf 1071971067906097200) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 9445588747533616136242) (lf 1597573)) (node (lf 8486322024707295297670) (lf 7822194185559232315408) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11732417495893935505438) (lf 7822338327135587500096) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1843421) (lf 6272631656766815633428) (lf 1843421) (lf 1843421))) (node (node (lf 7379454313395251101828) (lf 3178857) (lf 1099009163579473980) (lf 7379454313395251101828)) (node (lf 59927477723179) (lf 774706005379743774) (lf 59927477723179) (lf 59927477723179)) (node (lf 117111747289221) (lf 936823494652559368) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 846766893926055972) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361882121) (lf 954870333990141982) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737416572945) (lf 7822257249148155150376) (lf 35737416572945) (lf 35737416572945)) (node (lf 100344827939109294114947140) (lf 9445795890026731372552) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17248886993) (lf 8560118003799113007142) (lf 17248886993) (lf 17248886993))) (node (node (lf 12550660251) (lf 102265521111098) (lf 12550660251) (lf 12550660251)) (node (lf 66524279136297) (lf 7822239238048180518958) (lf 66524279136297) (lf 66524279136297)) (node (lf 134704738771141) (lf 936849882931986444) (lf 134704738771141) (lf 134704738771141)) (node (lf 2105473) (lf 8560226092389193351210) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 8560136028093227171896) (lf 1409392645)) (node (lf 57728185999397) (lf 8264961079325340647440) (lf 57728185999397) (lf 57728185999397)) (node (lf 12819325087) (lf 1008916275747618888) (lf 12819325087) (lf 12819325087)) (node (lf 827459) (lf 828743699055116308) (lf 827459) (lf 827459))) (node (node (lf 9887797121270329483274) (lf 3375481) (lf 1099005866386718800) (lf 9887797121270329483274)) (node (lf 103365704237220) (lf 7379535385880762466334) (lf 103365704237220) (lf 103365704237220)) (node (lf 8486430125394151096454) (lf 8560027915313891016712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1049465172316979368) (lf 7674674287159932289060) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10403094675) (lf 92369916461096) (lf 10403094675) (lf 10403094675)) (node (lf 1089973376620322978) (lf 7822347321140702724136) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 100948774286038799349235726) (lf 765702099425329164) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 134706416615636) (lf 8781532975879558823974) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 87421510402190) (lf 1008916278633300040) (lf 87421510402190) (lf 87421510402190)) (node (lf 94902964506261946789871642) (lf 1008901982096457774) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2023641) (lf 134153572483084) (lf 2023641) (lf 2023641)) (node (lf 3318163) (lf 846777889042399280) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 3457357) (lf 8781695115361749106744) (lf 2617368583)) (node (lf 128105521160329) (lf 7822320286348798918672) (lf 128105521160329) (lf 128105521160329)) (node (lf 8657575997) (lf 140746078969868) (lf 8657575997) (lf 8657575997)) (node (lf 1990851) (lf 1098981673104015380) (lf 1990851) (lf 1990851))) (node (node (lf 87420906365063) (lf 734173610343907344) (lf 87420906365063) (lf 87420906365063)) (node (lf 34637770743847) (lf 900806794946347038) (lf 34637770743847) (lf 34637770743847)) (node (lf 128107132035269) (lf 846751500763267080) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 8781587017975575740452) (lf 1941613) (lf 1941613))) (node (node (lf 3691241495) (lf 94568939716652) (lf 3691241495) (lf 3691241495)) (node (lf 1387141673934684180) (lf 7822239236948668891180) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 44535523155985) (lf 1044926379994693644) (lf 44535523155985) (lf 44535523155985)) (node (lf 13872528070710259417144) (lf 855777391849898026) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1368227) (lf 116561319755860) (lf 1368227) (lf 1368227)) (node (lf 7010609527555859234970) (lf 7822338321638029361206) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101272277) (lf 6936723447322287325198) (lf 15101272277) (lf 15101272277)) (node (lf 3440927) (lf 1153024867290284080) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740205152082650513412) (lf 3490135) (lf 7674728343549600366652) (lf 9740205152082650513412)) (node (lf 129205167038635) (lf 6862945487022662680606) (lf 129205167038635) (lf 129205167038635)) (node (lf 565315) (lf 134154580017202) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 7674593222366639472676) (lf 15906676933) (lf 15906676933))) (node (node (lf 7600842271574581174410) (lf 878294296917508126) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 105015105872015) (lf 7822194198753371848744) (lf 105015105872015) (lf 105015105872015)) (node (lf 15772262603) (lf 8560136001704948105224) (lf 15772262603) (lf 15772262603)) (node (lf 16040911055) (lf 1098971778707177510) (lf 16040911055) (lf 16040911055))) (node (node (lf 14564139145) (lf 1008906383028650038) (lf 14564139145) (lf 14564139145)) (node (lf 135802102669479) (lf 7527172396562072010796) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101206733) (lf 101158828245004) (lf 15101206733) (lf 15101206733)) (node (lf 1711438235333001276) (lf 1098979475557122090) (lf 1711438235333001276) (lf 1711438235333001276))) (node (node (lf 88858040197222780681601030) (lf 6420223621556246741008) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115557187757) (lf 8265042167208377647162) (lf 106115557187757) (lf 106115557187757)) (node (lf 1728715) (lf 7010609502809062080526) (lf 1728715) (lf 1728715)) (node (lf 3162411) (lf 134155988697136) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 1098992670233722930) (lf 1597575)) (node (lf 22542605918217) (lf 6862972500923845558288) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691405471) (lf 8265069192104676802624) (lf 106115691405471) (lf 106115691405471)) (node (lf 794719) (lf 6936714443421567451156) (lf 794719) (lf 794719))) (node (node (lf 2885804043) (lf 3342697) (lf 1098992671039029310) (lf 2885804043)) (node (lf 59926672416805) (lf 7379481342685233922078) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412670170696942895236) (lf 639585917098639368) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 1044925280483147812) (lf 1908841) (lf 1908841))) (node (node (lf 3288473609) (lf 1008913529518686238) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681342992) (lf 7527136365566029725736) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 130305886871749) (lf 828740400519954444) (lf 130305886871749) (lf 130305886871749)) (node (lf 140753462165712) (lf 9445561719338782097446) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 14832607381) (lf 918841539252813888) (lf 14832607381) (lf 14832607381)) (node (lf 66524816023593) (lf 7379562416274619760686) (lf 66524816023593) (lf 66524816023593)) (node (lf 9003002018649834406084) (lf 134152767078412) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 70926620958785) (lf 1099005863836581930) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 9445579743632896262200) (lf 4630683653)) (node (lf 57727649128457) (lf 7527109330774125920272) (lf 57727649128457) (lf 57727649128457)) (node (lf 7084410014100092207262) (lf 8265096221399022469198) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1892581) (lf 6789203541226405904404) (lf 1892581) (lf 1892581))) (node (node (lf 43431850270727) (lf 3473785) (lf 9445804936808404729936) (lf 43431850270727)) (node (lf 129754989961380) (lf 8264979101420431556638) (lf 129754989961380) (lf 129754989961380)) (node (lf 44535120437257) (lf 6789149491433807593480) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960491) (lf 1098979475154468900) (lf 7449960491) (lf 7449960491))) (node (node (lf 7748434236364146507923) (lf 837764099630121004) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094107699) (lf 954855488033030184) (lf 4094107699) (lf 4094107699)) (node (lf 131405666967695) (lf 846766893925957644) (lf 131405666967695) (lf 131405666967695)) (node (lf 8121147507) (lf 8781587019075087368230) (lf 8121147507) (lf 8121147507))) (node (node (lf 855771350710796430) (lf 927853686511222860) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105016045559987) (lf 7822257256844736544822) (lf 105016045559987) (lf 105016045559987)) (node (lf 1728663) (lf 134154377887756) (lf 1728663) (lf 1728663)) (node (lf 3211529) (lf 1044936275599491120) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3440975) (lf 1099008063799394360) (lf 11208302727)) (node (lf 1044936279962468488) (lf 7822338300747308433424) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8657575985) (lf 1044951123033391140) (lf 8657575985) (lf 8657575985)) (node (lf 1876069) (lf 8560226080294565445652) (lf 1876069) (lf 1876069))) (node (node (lf 113810124972175) (lf 878301992559493136) (lf 113810124972175) (lf 113810124972175)) (node (lf 61027123585067) (lf 918821193455861790) (lf 61027123585067) (lf 61027123585067)) (node (lf 128107132035209) (lf 1152996279987863560) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429720636300764741676) (lf 1099005863433928740) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1499287) (lf 107214061633582) (lf 1499287) (lf 1499287)) (node (lf 34638307680295) (lf 7379535393577343860780) (lf 34638307680295) (lf 34638307680295)) (node (lf 53331750395977) (lf 93461709930508) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056315) (lf 1062942977795948586) (lf 2056315) (lf 2056315))) (node (node (lf 3020234789) (lf 6346391609265000529936) (lf 3020234789) (lf 3020234789)) (node (lf 9224218816401005428890) (lf 8265096208204882935862) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843417) (lf 8560054940210190172174) (lf 1843417) (lf 1843417)) (node (lf 3178789) (lf 134153169780784) (lf 3178789) (lf 3178789)))) (node (node (node (lf 92918464454791) (lf 3490139) (lf 1098986073834946620) (lf 92918464454791)) (node (lf 8633859947400709554314) (lf 7822176178857304195102) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663171) (lf 1062965523153518652) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 765702099828031524) (lf 15369543845) (lf 15369543845))) (node (node (lf 9346855575561) (lf 878297595452440606) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071952929991475342) (lf 7527055300772736909352) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15772246155) (lf 7674701293364533772296) (lf 15772246155) (lf 15772246155)) (node (lf 16040943791) (lf 936839987327270950) (lf 16040943791) (lf 16040943791))) (node (node (lf 972878684649324680) (lf 864793393975787578) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 135802505322663) (lf 900814491527741484) (lf 135802505322663) (lf 135802505322663)) (node (lf 14027399313) (lf 114354578391052) (lf 14027399313) (lf 14027399313)) (node (lf 17249034479) (lf 7674692304856976687146) (lf 17249034479) (lf 17249034479))) (node (node (lf 100617059377319) (lf 7527028265980833103888) (lf 100617059377319) (lf 100617059377319)) (node (lf 105565801365676) (lf 8265060181606887161914) (lf 105565801365676) (lf 105565801365676)) (node (lf 1663131) (lf 8707709957593427836942) (lf 1663131) (lf 1663131)) (node (lf 3326251) (lf 134156391399472) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 548871) (lf 3260721) (lf 8707691962986127622194) (lf 548871)) (node (lf 127004935774343) (lf 6420241635954756255760) (lf 127004935774343) (lf 127004935774343)) (node (lf 35738356211759) (lf 1008908579166224442) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321741) (lf 1098982772213006350) (lf 6510321741) (lf 6510321741))) (node (node (lf 92918464454789) (lf 3473761) (lf 9445669817824467091516) (lf 92918464454789)) (node (lf 33538393350187) (lf 6862963501421172195358) (lf 33538393350187) (lf 33538393350187)) (node (lf 97926681115943859833552900) (lf 140753863966803) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 7674611236765148987428) (lf 7449927719) (lf 7449927719))) (node (node (lf 26939175854089) (lf 864780749256523806) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941189365777) (lf 7527091329569755938856) (lf 26941189365777) (lf 26941189365777)) (node (lf 42336231399437) (lf 8560226073697495678984) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960209) (lf 6789203551122010554406) (lf 16040960209) (lf 16040960209))) (node (node (lf 3959644171) (lf 918841538850160698) (lf 3959644171) (lf 3959644171)) (node (lf 9076653869361651826838) (lf 8265069181109560524844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728707) (lf 936846584397053964) (lf 1728707) (lf 1728707)) (node (lf 16846282943) (lf 9445579735936314867754) (lf 16846282943) (lf 16846282943)))) (node (node (node (lf 1597587) (lf 3391803) (lf 1099008063396741170) (lf 1597587)) (node (lf 31338833174537) (lf 8264925050528321617936) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115691307167) (lf 8265060189303468556360) (lf 106115691307167) (lf 106115691307167)) (node (lf 106390194929471084095537232) (lf 9445471637450629873684) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 11476885643) (lf 3342701) (lf 1099005865581412420) (lf 11476885643)) (node (lf 59927477723173) (lf 7084369466302363254814) (lf 59927477723173) (lf 59927477723173)) (node (lf 6912860231) (lf 7674512142180183867400) (lf 6912860231) (lf 6912860231)) (node (lf 13282196222757367775272) (lf 6789203550022498926628) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 9731948680) (lf 878301994170105896) (lf 9731948680) (lf 9731948680)) (node (lf 7717969971) (lf 7527172394363048755240) (lf 7717969971) (lf 7717969971)) (node (lf 1062963875027697860) (lf 81367081844748) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16443662515) (lf 8781496947082539794470) (lf 16443662515) (lf 16443662515))) (node (node (lf 120958896783508) (lf 1008913531800387648) (lf 120958896783508) (lf 120958896783508)) (node (lf 105565532897448) (lf 8265042160611307880494) (lf 105565532897448) (lf 105565532897448)) (node (lf 974937) (lf 1044938474622779404) (lf 974937) (lf 974937)) (node (lf 3187075) (lf 1153055656434991146) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3375433) (lf 8707746009480191049784) (lf 11074183301)) (node (lf 128104447402149) (lf 7527136352371890192400) (lf 128104447402149) (lf 128104447402149)) (node (lf 35738356228145) (lf 950349690455752712) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925351) (lf 9445534687845413175316) (lf 1925351) (lf 1925351))) (node (node (lf 43432789794823) (lf 3375485) (lf 1153055660595740776) (lf 43432789794823)) (node (lf 61026184060971) (lf 7822284265248361283614) (lf 61026184060971) (lf 61026184060971)) (node (lf 99135754527527676485877768) (lf 9445480638052814864392) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726059) (lf 1098981674177757220) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295408787) (lf 900827139401121836) (lf 14295408787) (lf 14295408787)) (node (lf 3422855189) (lf 7600842279266732589100) (lf 3422855189) (lf 3422855189)) (node (lf 936862535504150670) (lf 1062939679260966924) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16577880247) (lf 1099008062591434790) (lf 16577880247) (lf 16577880247))) (node (node (lf 158336117096464) (lf 954876383787122766) (lf 158336117096464) (lf 158336117096464)) (node (lf 103916399583387) (lf 7822284278442500816950) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777753) (lf 134156257165324) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 855787287454646320) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208417415) (lf 3424597) (lf 7231979464182001549372) (lf 11208417415)) (node (lf 90068884532267570048622626) (lf 927820696129224720) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 141300197728441) (lf 1153012772662665254) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693605) (lf 1099008061383475220) (lf 7315693605) (lf 7315693605))) (node (node (lf 96217938911367) (lf 900827137522073616) (lf 96217938911367) (lf 96217938911367)) (node (lf 91277957943850287122137102) (lf 1008893186003435550) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8560262142083443769480) (lf 7674674271766769500168) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906480301) (lf 9445804912619148918820) (lf 15906480301) (lf 15906480301))) (node (node (lf 12282159239) (lf 900819991971561526) (lf 12282159239) (lf 12282159239)) (node (lf 105015777091763) (lf 837764096744439852) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858316945) (lf 882798990016725004) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056427) (lf 8707664936990316838954) (lf 2056427) (lf 2056427))) (node (node (lf 125905424130181) (lf 7379409277394614468624) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362575931) (lf 7600923351756606799930) (lf 4362575931) (lf 4362575931)) (node (lf 614427) (lf 134149948440590) (lf 614427) (lf 614427)) (node (lf 3162407) (lf 1153029265336860720) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3277107) (lf 1098981675117281330) (lf 1138821)) (node (lf 8486322024707362447522) (lf 7379472327789397770256) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 34638576148511) (lf 8265042170506912530496) (lf 34638576148511) (lf 34638576148511)) (node (lf 761933) (lf 9445795893325266255886) (lf 761933) (lf 761933))) (node (node (lf 13490069641) (lf 3228003) (lf 8781713131959281877052) (lf 13490069641)) (node (lf 24741897609229) (lf 7600833264370896437278) (lf 24741897609229) (lf 24741897609229)) (node (lf 125908377215173) (lf 74770012012552) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 9445498667844487168036) (lf 15638257863) (lf 15638257863))) (node (node (lf 44533509398543) (lf 918841536971112478) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416605737) (lf 7084387486198430908456) (lf 35737416605737) (lf 35737416605737)) (node (lf 59928820162573) (lf 9445669789237164769288) (lf 59928820162573) (lf 59928820162573)) (node (lf 17248919785) (lf 7010591501604692099110) (lf 17248919785) (lf 17248919785))) (node (node (lf 1532059) (lf 954870335869190202) (lf 1532059) (lf 1532059)) (node (lf 3825655849) (lf 1008900882584829996) (lf 3825655849) (lf 3825655849)) (node (lf 12544200349672429731908) (lf 1153019369732063244) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140754267521214) (lf 8560172049193664806954) (lf 140754267521214) (lf 140754267521214)))) (node (node (node (lf 1409359877) (lf 3162431) (lf 1153055656971862066) (lf 1409359877)) (node (lf 26940786647049) (lf 7379517363785671557136) (lf 26940786647049) (lf 26940786647049)) (node (lf 12819325111) (lf 927851482454802504) (lf 12819325111) (lf 12819325111)) (node (lf 140752589619408) (lf 1098971777499217940) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 9887652990688889487364) (lf 3342703) (lf 9445804930211334963268) (lf 9887652990688889487364)) (node (lf 130303739125925) (lf 8264961087021922041886) (lf 130303739125925) (lf 130303739125925)) (node (lf 15503843527) (lf 738665108900970504) (lf 15503843527) (lf 15503843527)) (node (lf 15638241481) (lf 1098976176619536420) (lf 15638241481) (lf 15638241481))) (node (node (lf 114358941237384) (lf 927848736896958504) (lf 114358941237384) (lf 114358941237384)) (node (lf 133603213631667) (lf 7600977385056530694184) (lf 133603213631667) (lf 133603213631667)) (node (lf 1695823) (lf 134150350864396) (lf 1695823) (lf 1695823)) (node (lf 134706416615636) (lf 1098982773823619110) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 86441664369572064459407374) (lf 927851485340483656) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576115755) (lf 927837188803641390) (lf 34638576115755) (lf 34638576115755)) (node (lf 974871) (lf 1153024867290284044) (lf 974871) (lf 974871)) (node (lf 3252619) (lf 1062947375842476080) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 3293515) (lf 8560226100085774745656) (lf 1105927)) (node (lf 101716168319113) (lf 864770301345923088) (lf 101716168319113) (lf 101716168319113)) (node (lf 4362575929) (lf 1044951121154342920) (lf 4362575929) (lf 4362575929)) (node (lf 1990891) (lf 1098979474080727060) (lf 1990891) (lf 1990891))) (node (node (lf 87420906365067) (lf 3506557) (lf 87420906365067) (lf 87420906365067)) (node (lf 34637904994319) (lf 7600959365160463040542) (lf 34637904994319) (lf 34637904994319)) (node (lf 110514274869385) (lf 1098971776693911560) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846250155) (lf 1098986072224333860) (lf 16846250155) (lf 16846250155))) (node (node (lf 14295408773) (lf 954870334929666092) (lf 14295408773) (lf 14295408773)) (node (lf 4093943829) (lf 6863008545114027376684) (lf 4093943829) (lf 4093943829)) (node (lf 1712209) (lf 828753594659684364) (lf 1712209) (lf 1712209)) (node (lf 66528440295481) (lf 801734195516145706) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 352291) (lf 1008922875703066708) (lf 352291) (lf 352291)) (node (lf 138001528610987) (lf 7600959378354602573878) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288969) (lf 6936714440123032567822) (lf 6510288969) (lf 6510288969)) (node (lf 3293455) (lf 1062952873400696880) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40134926016521) (lf 3359063) (lf 8781505966376422457404) (lf 40134926016521)) (node (lf 96218878664843) (lf 6346436652957855711262) (lf 96218878664843) (lf 96218878664843)) (node (lf 140750441922748) (lf 116011093688368) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241477) (lf 747687701318516772) (lf 15638241477) (lf 15638241477))) (node (node (lf 6420178585566483398790) (lf 1008913528579162128) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015105904783) (lf 7379472340983537303592) (lf 105015105904783) (lf 105015105904783)) (node (lf 5167996939) (lf 7010609499510527197192) (lf 5167996939) (lf 5167996939)) (node (lf 1958123) (lf 6936741474914936373286) (lf 1958123) (lf 1958123))) (node (node (lf 12416360585) (lf 927848737836482614) (lf 12416360585) (lf 12416360585)) (node (lf 105015777091751) (lf 7822284272944942678060) (lf 105015777091751) (lf 105015777091751)) (node (lf 14027448465) (lf 134151827439628) (lf 14027448465) (lf 14027448465)) (node (lf 8657936445) (lf 7231952432688632627242) (lf 8657936445) (lf 8657936445))) (node (node (lf 1026913085091496068) (lf 8264852992934283558928) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 532541) (lf 7527172404258653405242) (lf 532541) (lf 532541)) (node (lf 1810635) (lf 7674674275065304383502) (lf 1810635) (lf 1810635)) (node (lf 3309863) (lf 134154377887792) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3506485) (lf 8560172053591711318066) (lf 1138823)) (node (lf 1384489) (lf 8264916043329066860560) (lf 1384489) (lf 1384489)) (node (lf 11732417495893667069982) (lf 8265060184905422045248) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832804045) (lf 738671705970737172) (lf 14832804045) (lf 14832804045))) (node (node (lf 1138699) (lf 3211625) (lf 9445804925813288452156) (lf 1138699)) (node (lf 59926403964941) (lf 6715398556030482104350) (lf 59926403964941) (lf 59926403964941)) (node (lf 8412670172896167502018) (lf 1152996279987568648) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 855774093315014692) (lf 16577781927) (lf 16577781927))) (node (node (lf 3288473613) (lf 1008893184392323102) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 8264979106917989695528) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 100344237589254090412032012) (lf 9445804897225986129928) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140753462198504) (lf 8707691956389057855526) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 12550627475) (lf 107214866939962) (lf 12550627475) (lf 12550627475)) (node (lf 4362543145) (lf 8264961095818015064110) (lf 4362543145) (lf 4362543145)) (node (lf 134704738771093) (lf 1044936275599491084) (lf 134704738771093) (lf 134704738771093)) (node (lf 8658034785) (lf 1098992669696852010) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 8707709980683172020280) (lf 2483134469)) (node (lf 57727112224777) (lf 819734305072136208) (lf 57727112224777) (lf 57727112224777)) (node (lf 12819292335) (lf 8265096220299510841420) (lf 12819292335) (lf 12819292335)) (node (lf 876647) (lf 936830091722620948) (lf 876647) (lf 876647))) (node (node (lf 9887797121270128132100) (lf 3408249) (lf 9445777915210640457808) (lf 9887797121270128132100)) (node (lf 129753983303844) (lf 7527109338470707314718) (lf 129753983303844) (lf 129753983303844)) (node (lf 1646665) (lf 1098968478158979080) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 8560118002699601379364) (lf 1925227) (lf 1925227))) (node (node (lf 12013707411) (lf 107213658980392) (lf 12013707411) (lf 12013707411)) (node (lf 1089971177395601554) (lf 8265069178910537269288) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 100949364644900102929465358) (lf 90163174998028) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 134706416615636) (lf 1098986072358551590) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 104464276209814) (lf 1008916280780783688) (lf 104464276209814) (lf 104464276209814)) (node (lf 94905178124558541550665770) (lf 7084387493895012302902) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777815) (lf 1153029265336860684) (lf 1777815) (lf 1777815)) (node (lf 3350935) (lf 855785088431358000) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3490125) (lf 1099005864776106040) (lf 2617434119)) (node (lf 828755251310133384) (lf 8265042144118633463824) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 4362543153) (lf 140746079068172) (lf 4362543153) (lf 4362543153)) (node (lf 1990819) (lf 1098982772615659540) (lf 1990819) (lf 1990819))) (node (node (lf 96216999387271) (lf 878288798419763216) (lf 96216999387271) (lf 96216999387271)) (node (lf 25841409253391) (lf 7600977379558972555294) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455598217) (lf 936823494652854280) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742765) (lf 1098992669294198820) (lf 7315742765) (lf 7315742765))) (node (node (lf 1237139) (lf 107213927415852) (lf 1237139) (lf 1237139)) (node (lf 1387141674337337364) (lf 8264961094718503436332) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 53331750412361) (lf 1071947978161569804) (lf 53331750412361) (lf 53331750412361)) (node (lf 13872528070710259286072) (lf 882798990016774186) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1400995) (lf 123156242038880) (lf 1400995) (lf 1400995)) (node (lf 9224227824150620029098) (lf 8265060179407863906358) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564368585) (lf 1098969578073276430) (lf 14564368585) (lf 14564368585)) (node (lf 3490079) (lf 882809985133166640) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205152083120300038) (lf 3359067) (lf 8560172059089269456956) (lf 9740205152083120300038)) (node (lf 129205167055019) (lf 7084306415907579953182) (lf 129205167055019) (lf 129205167055019)) (node (lf 614467) (lf 134154580066360) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 8560036937906308562980) (lf 15906676901) (lf 15906676901))) (node (node (lf 7600842271574581174406) (lf 774708756708950046) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131404458746023) (lf 8264916056523206393896) (lf 131404458746023) (lf 131404458746023)) (node (lf 13758980235) (lf 8707709954294892953608) (lf 13758980235) (lf 13758980235)) (node (lf 1958095) (lf 9445498668943998795814) (lf 1958095) (lf 1958095))) (node (node (lf 101165137297544) (lf 1008913531129298998) (lf 101165137297544) (lf 101165137297544)) (node (lf 105015642841255) (lf 7600959372857044434988) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085556881) (lf 103358119936012) (lf 123709085556881) (lf 123709085556881)) (node (lf 14020102023849020457020) (lf 9445561721537805353002) (lf 14020102023849020457020) (lf 14020102023849020457020))) (node (node (lf 88859811120685952419553314) (lf 6715371526736136437776) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953559227) (lf 900822188109135930) (lf 12953559227) (lf 12953559227)) (node (lf 2056403) (lf 7231970431693979353102) (lf 2056403) (lf 2056403)) (node (lf 3195179) (lf 1153049056546455600) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 9445669812326908952626) (lf 1204363)) (node (lf 57727112241189) (lf 7084333429808762830864) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575611) (lf 927847084408291392) (lf 12953575611) (lf 12953575611)) (node (lf 778319) (lf 7231862348601457147924) (lf 778319) (lf 778319))) (node (node (lf 5033287691) (lf 3178861) (lf 9445777905315035807806) (lf 5033287691)) (node (lf 33538393350157) (lf 7527055295275178770462) (lf 33538393350157) (lf 33538393350157)) (node (lf 8412670172895966150788) (lf 6567680476157833232392) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500509225) (lf 1062939679261065252) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5435957257) (lf 89620801847326) (lf 5435957257) (lf 5435957257)) (node (lf 11215908654132681310224) (lf 7600923341861002149928) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 130306155323589) (lf 846754799297871884) (lf 130306155323589) (lf 130306155323589)) (node (lf 140753327947984) (lf 7010609516003201613862) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 12617728148) (lf 927848738507571264) (lf 12617728148) (lf 12617728148)) (node (lf 106115288719529) (lf 7527136368864564609070) (lf 106115288719529) (lf 106115288719529)) (node (lf 8117540287063797563540) (lf 1153022668266995724) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2105569) (lf 9445777894319919530026) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 1098982775031578680) (lf 4630814725)) (node (lf 57728185999369) (lf 7822257235954015617040) (lf 57728185999369) (lf 57728185999369)) (node (lf 1581121) (lf 954876378753957966) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 6936777493816350752788) (lf 1925349) (lf 1925349))) (node (node (lf 25840603766799) (lf 3506553) (lf 1153055658985128016) (lf 25840603766799)) (node (lf 1433647) (lf 837756400163045406) (lf 1433647) (lf 1433647)) (node (lf 57729259970569) (lf 6936723444023752441864) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 9445561718239270469668) (lf 7181262891) (lf 7181262891))) (node (node (lf 1220629) (lf 878304193461829676) (lf 1220629) (lf 1220629)) (node (lf 3825623077) (lf 1008898683561574440) (lf 3825623077) (lf 3825623077)) (node (lf 113813078204559) (lf 855774093314916364) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147495) (lf 9445669805729839185958) (lf 8121147495) (lf 8121147495))) (node (node (lf 4362330129) (lf 954875284275494988) (lf 4362330129) (lf 4362330129)) (node (lf 105016045559979) (lf 8264979114614571089974) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023623) (lf 1153035862406725644) (lf 2023623) (lf 2023623)) (node (lf 3227913) (lf 1062950674377408560) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 9445795916415010439224) (lf 13355786375)) (node (lf 1044936279962452104) (lf 8265060158517142978576) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 96718788228421268288241712) (lf 1071972720797663268) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315726437) (lf 8781587009179482718228) (lf 7315726437) (lf 7315726437))) (node (node (lf 113811198713999) (lf 837759150552727568) (lf 113811198713999) (lf 113811198713999)) (node (lf 61026049810447) (lf 8265069173412979130398) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560262142083443769540) (lf 7674647250169005228040) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726093) (lf 9445777891021384646692) (lf 15906726093) (lf 15906726093))) (node (node (lf 10671546515) (lf 837769597188259894) (lf 10671546515) (lf 10671546515)) (node (lf 93694038668630720082395158) (lf 7527109346167288709164) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 44535388905489) (lf 801734195516096524) (lf 44535388905489) (lf 44535388905489)) (node (lf 1007731) (lf 134151827488810) (lf 1007731) (lf 1007731))) (node (node (lf 6778331173) (lf 6420178585559972954128) (lf 6778331173) (lf 6778331173)) (node (lf 9224227823600260169882) (lf 954863184614424630) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777865) (lf 1098971777096564750) (lf 1777865) (lf 1777865)) (node (lf 3195173) (lf 1153025966801928240) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11342520455) (lf 3318163) (lf 9445615774628938547260) (lf 11342520455)) (node (lf 8633913990596238000266) (lf 8264898036627138740254) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1613893) (lf 134154580099132) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 6567806592340562624548) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1140973581) (lf 819744752982736926) (lf 1140973581) (lf 1140973581)) (node (lf 1071961176664260750) (lf 8264925063722461151272) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8634004080183119200394) (lf 9445588724443871952904) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911023) (lf 1044926379994775590) (lf 16040911023) (lf 16040911023))) (node (node (lf 118759605059720) (lf 878307492936286266) (lf 118759605059720) (lf 118759605059720)) (node (lf 7010591510958326464662) (lf 7600977387255553949740) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101206673) (lf 127550328537100) (lf 15101206673) (lf 15101206673)) (node (lf 17249034431) (lf 8560136020396645777450) (lf 17249034431) (lf 17249034431))) (node (node (lf 96218610196615) (lf 7600815242275805528080) (lf 96218610196615) (lf 96218610196615)) (node (lf 1564735) (lf 918836586618650682) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 8781496933888400261134) (lf 2056347) (lf 2056347)) (node (lf 3457327) (lf 1153052355081388080) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p32510 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fb2195c243198209446838685042e343c0f38ccd231a1fdc3d587e903f2001c00280010ff21ebc44787f50f4e1f142268cdf22d60c9c0f187b119ae0acc6798c95068a329c686832b1a02441428080b686572004330863b0d7a0cac6854453822e02ca195c70508a60c620f3c7b104a2341c1218cc10d0a343c2268cdf042e335c0e9912b001e0044015804b03ce011c64a8d01194e11d4330834519e634341958ccd22da459c89683270ff2140428887af1a12223c31d86b70dd10cae0998d010cc211d434289490d8e09fc37483bf0a0233f41ae81f70fce1fa43d387ab107a2034243832b0b1a1c8439a49499a02325468485270a222522895c1d3230d224e3d787ea8fdb460435d87fd0c761edc44947b199ae1ec48958ccc8f630a0c0e99187232a0a0c1288d07048633043428d0f089a337c10b8cd703a6079c0238c95194e0a8c14f81331a1233cc68686c704fe0efc67e835d0e6207dc39087ed0f620caa8cac28319ae074c00781f12253325433b82a31a11343e2268cdf19ae074c15f8d0f0506464c6738243225233028c9c1d306821a4e65386931a19343e2268cdf03a6343c666910b0486091c6738d07067a0d046798ca71a1a011c33d81f105663254684809b0cbe1aec13587f50f4e227c36e91918a0214448828d009a1f0afc66b81d31a1e33f48c78ce70486094466082cd0596342c65186cd014609f415788ad8f0a1c7a3edc8ad0fb5463e0e9833d068233cc6538d0d055a1a4e023867b03e1150e39c85970b361714271847b00ca150c34984b49a1f0afc66b81d305a20b241678d0b1982328c36682430146339c13e833d055a33ca226c1d31a1e329c023844d230f45e40f85123a24633328c0c6bb04cd11366878ca703a646042268ce722d60d648c3518b88a20c62226cd0f194e074c2269187a30a4342362c6c30d8a1802226d181199a462c8c687f50f4e20048c3844d07f233ca226c283042e335c2268318a31b45a466b518b999a462c66b51879a1e329c09b81d3230d462e88582c306ee33f28c4c19d0c0145ae8b58ccca303343c653813703a646048c3d1391a1946060f283cb07a60f441398275230246163938d0ca3071f9c4618800a30334348b9c1d321a204dc0238c4d22e645fc23e86010b321cda8bfc65b0052082c32d80290e9a45f60b38386a2e7074c1d190d09a1f343c666917322ed45ee00f8273067145de8bb91798cf634328bbc1d303e2003c00891770672193c13f5177827e0f041e88d0d223a18640d35155992a003c66b81d3053e0a8c6798d0907824552895c2891929343e895835922e6343c686517590020c6a687c1d30cf61c9c0f88011066d114e2298d0ea25744ac8b9c1e522e334348b7c7270e6144ae8b68ce7069633cc8958d0ca2db09848b5c21719ae090c1288cc12216341c34281f70fd21eac3fb9169992a459e04d828904c944ae10b8cd703a619ec39381f100220054015804b2272325468083bd01360a2467e82c304ca1fd43fb87a70f5620043f4912b1982090c6739165888e0c62895c1f70d021a1c895865b1a1614443608d08a2c71fa48b0c8c50fed203e0e9800f03e11ec63d8880ea2bf063c1ec515d83a607c28add1510f8944960e99124a2b311e4025867d0935455e23c804b0cfa12728aac6c704fd454e0e9867103d5454646187f4a29f17640bf452d802e09f2293c52d0bde149a8a6c479093e00a430d914b89ee14a28a4c4ad0bbe139a8a3c0b7228b22948a1c87f0f9545062eb913f8c32168289ec7c9227722cc42051398e4e0ce289bc09b052e02da89ac1d303d144ce0e9804b0cfa07b24a5c8b30fc125264a58341068e339c65981f103d6335c12882431292341a898c6d1015209fa891c3c119e52d1633d8727067200440f84949968a330434e822515e21a1415f89491296004401581e7192a448c8968ccd05e61c64897c6c70dd144b604d912b0f4e1f9c3fa81f704ca0d6419283a90666337a895c7c5016d2d16660894b168a44a688582cb059a328c68580a30d9a09f2893c6dd0fea230c44f5125877a0ccc19a80110c8207c2891cc95194604ac0808a10a24318442ea8628a23f144460c47d191a61f4207bc5fd0a4903d607a801701ed44763938734a23732cc679834f194d44660ec818b031e0ce288bc0530d0a07e288ac1ad13b9444e0c6911181521802887c0a30d8e0a02886c8b9117620da426c8b11099442e6608cd70582333265bc0d5221132d61128219196932a66548347196d44260c481b489b3136426685c4a20f1db43b5865a89d3064c01444e389d216cc271510588f2166c33c849e8d97074c33e81f08d931b2c3648600a2071c8c39851018bbe05f287fc18b031a00a287ec5df02fd218644186a991962192353c6a90c621a9a28bc4ed0a2d1ee63dc8860a1f712a42a550f98ed21e3a87bc4f30a4543d63b4872b067143ce65d8cd304523362878c6cd050143be13c827d031e1b3c0c0c6d10c0105de0c085b702ed0f5e1e380a704fd0f561eb85ff07a943b60af8191037943ae17c8214a1d306540db50e7871a1004872c32506c5438e04984e4a1c30c941f18352a1bf05e40bd808d074d436686c90dda1ba2b9c0df8a6ca1bb070c86dc1c513e143665658c250382293a86bc189036d4356329863f21a7011c0f850d1826e0cda867c1cb03c1) (ReplayFast.packedGroup 6 0x26c05b400999ae001c65980090432330410b836903b208c468386910426019c0348019189a0cdc32087290b8a177c35a400999ae07640038cb303961e9c1b487350752460415f8441199a0a148bb91850426092c8b68d0704ca1c8488d87dd11861fd444691870012027468582f91945446e0038cb30396446a132c00719660a1415f81d9039643448bc8ca71a1600ec17c81e119461f7404e88c30fea09928c2c0071966192434a86911a16341c3319178a2ef46148bb444199ae1e9c39a9181057e001c65982e9078233f46798299088146061d4836903b2001c659918522ee083410a824b0d2a341c685866322f233341e083cb19e633f414c82d1088145e60ec80071966072c14282c70d7a099c3fc88b30fc2078401d90d1194d45de1b4910b83b2006419b40098d7a1a0c00447358f4e0da48c044418e6a11043ef832b06311e9e66b81d919821e9c15f82cb22160b341648ca31a1633f405186cd07960a023d3ccd7000e32cc0e587a711861f748c5916d223745e40f04735800e32cc0e583e10532343439391771a12199c0f0911b007e340433c859b0e6945de0ec872722ee001c65981cb189a19cc8c781e1223619a433190d11a02341c1b684790092166c26c849ca31f001c6599179806e32523d3ccc119ae45e43d3518d8132040405751798fea1f9c0ec80071966072c1ac917906ce07d431886370d0e33f4000800500aa342c651918b03c209a43ef8ccd118a1b3417980a310060a041e08cf308820c628c5c0071966448e14d8c948f4f07643d39185066d1e9e3fa8cd703b204dc8c687a7000e32cc8c58299050a448a8c5c3a9000e32cc0e58267231546360038cb3026e1fd43f38cc119ae072c31b81f9000a46041d49187231733341e0911aa30f072c1428264a30307643d35179800e32cc0e5835906d2330410c81f6a2ef0dac09c8336a2e719b48b751718bae17128b6c65d22e145ae68091558b361ce2896d12d1a01451e0348212a25b001c6598347194e3434895c049220944a60ea8007196633cc88d834319be34341b4872721a1002613480090c75449e1bb9124a1a7201444cc8b31131065e0cc81970051343e25b850122b12d1608b8c948f571eac0574949918a1f1a456c8d31169229e175806304fa191c10a48a18fce230c4008316836706cc077488f839a0afc0fb81f906ba015467e82ef194521063678600907b460c18f452183a6434a28ec5210a3a18020f7c1d30ce207ba3e5c0350f95203633b87ed83a607ba3e5c117015d127e23c849e8f6f01a42e247b5865622820f3c6bb039e026c28881e68f63018c10847af863a1eae3e3832b918a200a0f8c20d041e005c323828083d719ec0f4c1d303d5079e8938268800f074c0f48007075207c4195828322f207bc0088d0d03ce44e415782b319be33341d68cf28a8700e404d8511228e1b72195c1f119ae074c0f586771a121ebc19541f183d2001c1d4854303e2339c8c98cdf1a1a074c5a241f18a8607a400383a903a6343433d81f10022011c89c8ca719be0d1467987ab199a0ebc67e846107f91eae0e981e9000e0ea433d81f1002244e466f8047194e3254025800f19ae09fc3638d09054625223d3d18506691a4e09b91388a8734342a18cdf03ca45ba2a1c693199a0a0c0f48007064a0eb467982b3192a342404d86bb0f62339c6868341194e07a41418693000e0c9466683ad19e6325404d82b31a121aec1d78cfd03c6079466b81d3189a46443d582471a0e197c36e889f0f4e1fd413482c5058e328c68580630d2a43ac1bd837d0a851eae66686bb042e330488582690fea1fdc3d387ab113e1fa40fb86310db91ec6666821704860944660910b1a0e1a140fb916304d11a4e0f48007055a0fa467946398f6e229a1e8c8c30fcd07a60e981cd039e07446608ccd19be07a41218ce70c7207941568cf30696329c686813722721c9c139827507960f4c1e891728c73074466f81cf199a074c8bb869283d3073c66681d303d20cac33b82af03d507a60e88cdf039e33340e9828322aa07a2003ccd703a6001c31c8283225207aa3d7c2a3192918e600381d30c7219dc0f581ef0566011c6798ca7068a34348b78cde8c73001c195444d83a6012c33e81ee865734340f3cd0919ae074c33d81eb03de004400a802b0096011c64a8d010a4e329c28881e70d6e1ae435d8d0b199a0ab4679834b068a339c66f872722720cdc32d83cb04da0da43458cfd1982341c11282c915f9079e68486650a2211d433d86dd114622943d787b510821f2c243858d016e026c66682ad19e60d1488e8cde800f335c10b844d19be343c0038ce7067a0d048c7919319e6329c6868ccd0506078c159918d192a34243fa87f70d761e9c3d58801113e1fa48c883190dba0e34318865f03ee341c1238cc0800f343c2268cdf042e335c12182511982341c34287b103ce078c19582ad055e33cc68483450cbe329c68687ed101a001c23a863903f234043f391050f4e140444f86dc8fdb0c9c3f6480d99ae09446838cf3048633043428217101a1fb60fb87e70f4e1fb2406ccd704a2341c684865f19e6090c6608685042e0d7467e87ed0f4e223431d86b91a16094445647ed9002462a195c7b104a2341c1218cc10d0a343c2268cdf042e33348b5918d064e1fdc3d587e903f2001c1958d090cbe)) (q (ReplayFast.packedGroup 6 0x20761dc881d104f232c41351c18c1e2ba62c184810b1d22265748af70c2a22242ee91c2a35f160c2e6860d0b252ba657491c114de05548d7888915f21d042e891c507ee2bac1c88325081e1d5c8e3c8ad06c5206e469881aa38b47148e381a8a38b2be42e891af15d21d048e288650722232c45b8756a38f47045378ae902aa22242f885f3238e234c40d91c907fe472e3d0846ea393222457c8ae90e820e44872836315d60c8c20f83d8a38f17cc431819f238b182468451c38f4618aa8e0c889237f05648b546fd8dfa46ea456c8ad1035339e6738176a37b128c437c8d310de16c28ddc7450e92196a8d7c795235e46e63cb8af8a36f45ac21591b58b861e3289fc585227d20e641d8838a36704fc0d1488995da222453781bf038627cc57b91b18bba18542bf86289113222457b879f2361217e458885ea36322248d7caf7235b18548d5c5dd0c552bce2bf89f2911346ac5748af915da0e4c3a08923124a18742e881c513e6056465b9109019e037457991ad0bb2177c57a8aef0c0a155c3138889111622fc3ab51ad99820e9c0bd51ab95f21e6457651a98dee12a48d3c4f30a8943963a0839121c946862bf862ca33f10d4874519d88320fdc2344cfd831233f28cdc5890c01465e020807b21fe06928c9c56f0a9546462e1918f883a43a22bbc6130aee18a240fc8bb103d463637b8544a31710ac3c685ff036d45ae21590d6a2d31d9c3b2865aa2ab16243b2872ca28f0b7c7e8512d8ed210d43c945a18b0a1682894c61b0ace13cc292459d8b0a1672891c88b1111445621d8d0b8df21e42684c13f029a2bd42c185c90b251bfe37e86ff0cb5341e3b183e70ee9340637786f30cb533f62118165036d339e03d808521fd335e0c481a4996f058c65b41938326033c0da4ccd8d8e09f2660c14b028a00a2651c8cb1191219e433877511762332424c8651196212264ac8bb10cd10b6216816521d131360ac817a968b1a2c3c5488f8bd21dd23ebc88b0fad20be444888b117d1fde0ae874b07051f9e0ac90e883c300fc0f047e18bae18642cf47c780e61ea63f388c30f75194e34c86970b8918d63b484d98e961e3220ac1d50d32451a194c1d5074e0dd42e2869923210c76327865302760ce20efc0071966335c89181df168a335a0efccd70fc233f4225832919ae1f8467e82bf0012337c0038cb30396105465181df19820be41758d0b199a1af413387f7118a200c18e41df86ba086418b88051166077c44744178cf2455220ac3290fc233f415f81ad082e2004461882f0829105e66b82bf06390ca666b87e119fa0afc0048cdf000e32cc1d78ccd06520bac6518c950536040426c843f063a20040d688c3064a20bc20b44d98fc233f40048cdf075e333419482eb19ae001c6598c950536328c0808037057e136418e8803118a1f1c8c644d9800e32cc3f0832919fa002466f83af199a0bac0958cd7192a0a6c65181010c6a085c1168ce70462341c34887a905da10141d38d090d223254626837306ea136468085270a2244544f444d98cde136435a51158f261fae2ff81bc8f53328c67e800919be0ebc66681d7075633cc1d486c705620f5c13f801704260dcc0de91148c6b335c3f08cfd0012337c1d78ccd06520bac6518c950202001c6598037053604ac1d58cf3039618d40f086670cc60cfc6848d0719ce0ac412589f28c6b335c3f08cfd0012337c1d78ccd06520bac6518c950202001c659829b057e1f7c462880306350ca63f08cfd0012337c1d78ccd19ae0afc0038cb3039633041ae82190652328c1798d0b0d0e07dc3f388c30fba32540038cb30432002466f81cb053600dc0f083470cba19a4653916b1a190ca666b80071966330410c800919be1f8467e835d057e072c02a81f50fce1fa446188c50fba1ea48c58329192a00dc04c81e10c6a002a0efc63103961fac0ef81f6a237192439847f58c9e1cc23f0c7e1042e001c6598cd7045a08646738cc106de44a423083a68fc3002466f80071966072c3fa8cc105d20bdc17a8cd7199a342c651828523361fe445987e1068e329c686911b0cba19a48b5488f83961f843f581e1000207d23fac88f199a0afc0038cb3039644b466b918f192a026c08b80af0f921f1445988c30fc21fd40f0863304d144b64478ccd000e32cc1428cd6911f002466f800719660bc466b8d0b0d0e223c3f388c3113e1f748918d0b0012337c0038cb303960d0c19f8cf319ce0efc23083c51a12199c35c86dd03c2140401f912c878b0ac41fe400980124672195c32b0fbd00260048ce7000e32cc1e291a119994416348919e878b465c8c98cfd19ae0b0c1d483c50786335c0038cb3050a0024673822d03960d346538d0d231e44140f087dd11861fd48b451a58ce61ba2882c0071966313488251938012339c0038cb3077a464a8d1c0a70c01441633486671a023424024851d220946861e091928a5b1a54366852d0429467e0318214a33b0024673800719660d346538d0d0d270764349519b8d7a0b7c04e8268a3331bdc07a51978012339c00391931965465609b833383b20cca8c9c34919e546460348210a30f18640d251858c6e1b72243c4750a22121a8c0c1d90e4e0cda421c87f108545e607d80aea2ef0f443ee516d8c82223632786e88f4f19cc39847358cda1cc2390c68d0cb51106256802884cb) (ReplayFast.packedGroup 6 0x2a22930c1c11419497e30d924ea4bb056c908525b8c0a172431391f5110a04fc43d817902ee16f42e0838b23721d5a92cc13f0b25495e2df854ca4ab2bd42c95253a3e61dc2928c6f90f25493e0d081a9249b063c1fe524b8c2a0692924c5c3036d491e0b2874b08720e0a922c5fb0a55490e3a584390f25490621a923f8ed21e3291ec5af0ead48ee0228526a473196c91bc4f90de2151291ac19503792126424858ea4671ee446746c9a3761e2a2a0c6c90a8213fa918c4f70a4948be2518534a45b011424c48c588fe163a0b3c16711892186430858ea457186c57545158902164428a922990aa21a2913c81b21c947b630291eca2f745ec88452258b221aa44418626a3e3182c24091f10b21488e0c481a0a443057c014521f8cf2126a39cc8890b1d1cce39c86410e650cae867832b064148762768534a437198c86751f58c0a1e5c8f6c62710c2164a8f3c18923c318640d051db82be04f28bec695042945ee05d8534a2cf1aa42c847b38f6618ea8a6c1fd070d445e101917c8d97012c36550ef89da14ca875c0490935438636a85288017002c3e44eeb8952137a65ac041008a167a469c05f0b89232e02385a2918b058401448518a2a14cc42c8850918701248a648bb8bb247d245cc60923cd22ce8ed91e09163075c87748af8bbe47b20f3c29703cd22a61c690e0914f15a477541e18cd207820f8c1d703e122760eb88a6890f1994243452d83ae14b2448c2231969222e010917a90ff08ac88b487d839e459a0fac1cd03e920ee0ea90ea83f307340fc41f7839a07da134c1cf04d109ae0e7826a84cf073c133448388ea120a242c475090914d630f85348b1f160c2c746278c3a189a0d7c621035d14e630f85388a67187c29945378c3e14da416c83b1059206641d881890eb222c43a47ad91161eb2005c8b300151efe45987be907f231441f47df918a1f7a42ac8b110a91fce45887f2909f22ec427487b917622e240ac8bb102921c6465887090a7232c42948139196204a439c8d310e520964698824906320c4457487990622272422c831108913c643f84f08f9f21fc3e747c190fe1f0243bc8c3115118ee448863a8bd721ec2f5487590fa17aa439c8770bd521c643c85ea8b6321cc2d8484f90e216c23d6c8750b6113c642784f080171eb400552198d0a07ee0e681faa42f0f2c13d864f04f2485600f833886d71c9c09c836b066d484e0c491e582b206da8ebc5df23c944e62b491d68fc316143f0510583aa44123d8c1d50f61443e0eb910ea1eb076489c50f183b243d266fc1d721e1125e23c8496893b11e424e472d8b121cb21ebc1d707ad04f62c5813c83db074c0f6421383aa084a10ac1d5042909e60eb827884230754108420f83aa083a106c1d5041916962c285a48b3f16142cf45a38b0a168a27fc47d09fd126623c8498893711e424d44b588f612d2140c1d7050109ee0eb827a84ff075c13f427d83ae09f2659c007196500260048cde8673076419c433b83b20cea19bc1d9066d0cd60ec8334a1a3076486851558e8a4552898c1d7226148460148cc1241f055c0bc51a18c2a46822edc6150bb615ec31440f781ee480a906c0450a49482e1f081a4a41304fc0d052078be2068a902c13f2407186c0d05201895215ac2734b458e922d128ffc715026147f634686b4a3f7170c0bd51f9895217128fbcc931aa208ac6d351f582f605fc0a38af090af233c4458856a3e721ac46751f19092130a8f7c0cf01aa00a28f6c57d011e05e42e084e6a3cf17443cb91e6a3d70e543a08756a3d31a7c3ad51e791921dd2886d10d08bd212e45d884aa3cb05640478178a3af1bec8eb51e38aa22e028f0c6f70f161e3c2df874b087a037c8c951df872a1d043ac51dd887213628edc6f701ba1e2c2df9192a3b3216442351d781da43ea2c8c5830b211ece005887f0f65475627b8600a3a7023c2be812ea3a308fc65c51a98a9e156c2b08b6d23522daa8dcc73b0e8217140ae8b50a1e705dc780c17902ba0e9a775c4a92319374e2e0817890d7222c435485991a62162666c1d71999131e34f85d300de128c2ac84c685bf3bac6e982df1e011f9e21a87e69a133bfc11f90f295f307cc1b247ff91621ffa464c75707030e044644af7994620d257ac8890ead2bce1648dd48703232c45b437f86fe170c1c04aef8ec60fa43ba446d8f4211b2576c14d02ba17640bd45938b06164a537c4b1012918d6217863493e714f407a4925811e43f2491c7a523412196577886515ee177431589230f4a2bb2491c86515ee2bbc2ee862923a229bc0df8af291131aa445b486591122bbc8e88a6f124624940e181c115da27cc1d0886502ee021403d8aeba1fe0682432caf915d6176457a860523a229bc8dc81c113e6174431081711a12219446588830c4e153c0984af1810a01ec0144aeba3a229bc0e18aed237222241d081c113e605745778923124a05ec0bf814d232e2bd41f083f70c0a2bac684876310cd2bbe8e88a6f0c422be430186150c32186c57b8af515e217442c1879723a6177c57784810aba163c4308626a3a74744537861515ee070c5768889074205740e089f315f21e5c2e8861b15e2180c310817b02fe3424047886515de232c2ae88830c4d474644491cf831247360b28439036d47261cc8756a38b103c0c291c2a28316148a051c386c6))) (q (q (ReplayFast.packedGroup 6 0x3d3e9848ab09cff39fc7a78faf050a3ab27a7c28b05223a4273fcf671e9e0a7473f535383822afa9a8d0091d5e0d34722534fa05e408c3a890089ae74d3c69c82851ae54d3e14782891d21357e6af8f4f053639fa9a6c67703d120ee34a883aa6971e3c3c8874922d14d263038626a68f19149a2c6570e614d0e32186550e61058e2158162a6831574313533f81d2038c014533d8e3e14f438b533b808e012c2cf5339842a1d2434a8792a66f18642ce53358dee15bc38e52e18c324b82999c18f0349132623f84c8a6631c9c3d3532f866a1cac394878ca65b1cc433c859ea6571be43c8878f0b6a1d242f8859f0b4219e48b453298ca60852993c4fb005147be2a585490b8217f40de41a98c3205440d44cd78c32335a0b1c15f02c513a687f918682c747bc0af81bb0372058c2745325a3761e42991c0d101ae00a2990c18d03164c7e043807d0051067e0cf85f303514c762098e06a6371d8c3ba53198ae604c237ec78d0dfa1e3a98bc5690dee1c722f2c771015a179298ac09126094c4e3208334a62315bc98852b38ed2107c959531181ba04b20d1c61b03454c3e20e846ea61b16dc2e084e4a2ef433c8bb81f8a6174a643c652cf81224b3a0afc19102be06da984c325157d4c1e36d92f8a60b15f40985303883e11ba8edc19123b54c063999012a5ff06141f487630f454bf63998fdca5bf103c0aa92df030a208c3eb81aea5f7063c1fb819ea5f31d5c1c0877aa5ef06240d152f58cc60caa44dc6a500e61f063e0889aa3231da48c8878ca5e7018c10a453789da14da978c1e5237515b62b686f70a8a4bbe2fd878ea443058c91052ed883a0fd423752e981b606e23d1c325081e207496f462b8f4618aa3d6c42701b606ea315d2e90c5616d42db918a8eb31eb43ac52eb857a443c15a52e98be617c4215924908561e32973c847098946f630f91bca53b1be438b46138c264a72972c0ed03714b7e0aa92dea5c7062c199500d864a103c1f4900ca5c3063c1fb81a28a37182c240851aa5bf103c87252dd8f2e182446452db90ea233a96cc741254146de8db85f119ad4b5e13c827f05e61d9c3c943538b264a7c1a952d59b060a3c7af52d385363ba2968c94b0f91248e30a8922a59f1acc2be84e2a59b4b3496892cf1ea60a946ae52d1850a0a6c14c8d62a59f0a341478d76a59b4b3474a8d37052639f2966d2cd1a6a0a7c74152cd85120a1c69e52cb850a0a6c6b752c99fa6360c1498f5ea58f011c962c67b22b94b0e024849ea583182c2c9468d8d1e1a342e252bf8c0a164a95ec1cf050a078292ac60524a94aee800810b1c254ae62e6860b24a916462408590905f1d5c4178626a56f173492a52b5883e1da494a90d10e524ace3d0878ca5631ca486852af801e09f2956c56d0c594aae0c783f703494aa60ed82bca54f09b41ed52a58c360692951c4670c554a862e6860d24a94a7e4358816a53b15d431652078bfe481a464c8c915dd4a6e8b08802a53317fc2f881a0a52f024c1d1815d21f94a560c783d8a52712440a887e0a52318e436e528f8df21e3a946c579025514562e58514a517028c014489d8146227220cc41908d54a26076854ca50f1b34176827ca50b15842b18b74a50711f43005281883e49fe37c90f8a4fb11fc292527ba2d21e2a421c63b1086120a1ecc76907b149e689e848284ef09dc1ed52778c36180293ac42522d21e32939c675093549be25a85c48117022c2ee926f24e31854315526f8f3e022a914c8c70ee1146e2c792290a3549b63b18872a4d7184c2ba86288f5b1eb445f5269877220b641688d0a4cf13dc29552658e4a1cc2927c15b0129022e045814d0c32493a931c3910ead49863b48792a4bf12a42a2525b82b605e22f2c5e50a3148960478176a3ab1bdc3c550ef89da21ca5b9c5790a512dc62da8b6f8b8605e25b6c5fd0a512dae33c849c8117022c5b8879716e5283625190ee8117022c5b88a0d23a92da630285c90aba12049124a0d827e2da45b786050b92164c35488830c4e153c2b185570aba28345b68b6b24b3052c911c61b225213cc073c49d0cea14a2070c0e101ce00a241dc0631075477e34f91dea3ab022c5b48b7116de18142e4925f16d621862ae848110c2189a8d4c6a90b1d43de30d922296b7159487b4b51811a05da544c159032632dc66049438cfa127a4a0c1592211022e5b88a89011e28345b785c9011604fc5b991a923e9022e5b88a89012621940478a0d16de18142e4808b16d615845b987970c4e220c4428ca310f647ac5a88aef16b610b4931408b9282250c0458081245546e62e1817e910f217c4434a89a3721acc2ef8b6f151247542a7925b16e5482e0ac817ea3ab2dac5b785df09ce12a45b98b6d0aa6496a544cb6f0b9218145449259192a23340a591b90d6625044a1861b0ae247548a48b730daa43fc3cb920b0ef546e68dc8864a3ab051427191490916230a8dccb6f0c0a17248ea8b6b1512496435488b716e6177c2e4879724b60e6c2b085530eb628345b6869d24012a262ef817902b22a248dc857d24c146e630285c916e61e5c8dc51d596de177c30285c91282250c30d857116e61e5c8dc92590d5232541cd88b7119a1d6c577869d16b6139c8a4818f0ed216e48ea8cc0a373177c0bb8179071616f42e091b909c21d5c23f8738a4b71e5c92d52638382) (ReplayFast.packedGroup 6 0xfdc19f828504fe0ce47b3477b8c8600548ae839b06c115de3258643195a1ad228dc4790c221954321873707562d44656864b0d6a009c19c8651004609fc49486e90aee4d3c8d684790c221954321873726ae146c3cb89528aef190c00a915d08f2184432a873712ae24dc0ee851b26b10eae328802307560a0c13f8655004e0ce428d813f08f218441f98577131e23d43068593192a23343bd86d50db64fe44c3451b8c860054141915d0ca21e548d6851b12521ba49f7935c8a3711e43088795235a249c14186510c861e5c656892913761ba44e2935d0db6157428d829b1ff124a623c847d0c3615e4292492793aa1e5c4e84577827e11e4308892713aa24a43078609137e15dc4e8492988f2184457788cf224624a449189d0925311e430885d10c4e153c9f489b3026a15744e39259137d249e30687630f4623d62e485cd0b9627642ed89ba90cf172430687970f47219c2c943ab827e11e430887a30756253c49f876307d223d21d5c7a30ca2008c1d58281002a190c1fd93c9056a1fb404694088f47194401183ab0502005432187a307f611cc15a83a50fd91e8e8d6813f08f218444a7893f12a618142e48593192a233457784278f2e255a1d5c13f08f218441d583e107f6066c4a7893f084e1d8c30688f9030a23d48d689530b921e8c2c9847110c60ffc210882526c60ee23d1c185074224ec3d1895691eb18343ca8775119e21ac2c985cd12ad0eae32880230c960074a0583ab04fe4f24a06846908de484c1d083a502de084c3878891126e249c49492ff11e95036177812d024e05bc3898472a8170054321915d0fda4f241d2808d08e650263898130875719540138339056a24fc1f4900f064a0eac210893aa80f41f484885111b594f2600a86510046190c1fd82b9057a0a043f683a5011a4f2423454058c1e1dec1f0819ea7f3186c9fc540387ee063c20f83d8995f195432187368c23186465745d58baa18442ce540188f2195432185d927ff1cc42ce53fda6e64fee4418ca315dd4fe623c847d0a554fde2b98524a7c34d44727833f1c4932b62be93e8912332b49f088911cee08bc66153f588f211ec2ef84e4a7e74c3487e53f183b634a4153828c879b0f3430053ef83ba24cc1d28e7f067e4fbc7b9829d1ea14fbe14282911f7d438e2ef847908f61acc87153ed8b0e11ec9efc74b27bd4fae7e48df7058a3dea4dec9bd0aa615744d849bd937a155c4d64caf8bb232ba9f4c47908f6023c2ef84e0a7cf15bc9f1521b8bbe486a9f2cd751b320a2c6b053e388fa11ec8c653e1995a336474e821d1dfd4f7e0ae85c4a4a707044724eeb933a12044d04b478b92189a509c60d24a6164a3b9c5691dd50ede375869d0e2d0ed61db85e9076917863b985e10ef5281e5038b47017e284a503c0c90182281a8fac5d123e94dde05186cd26ed4f765268c1727b7157c60753d985de01aa9ebc1c114554f56006800f01f12eb60608baca7a7127429253d183b2075c1ee53cf8e5a196a8c2c055230921fe0e6887ea79b191c13e53cb83ae09fc3288028a7930bbc09353c786de4f16348820ea78319c49e053c3929202ca9e0c253008607b29dcc24d27714e061449380a77f1a4410953bd80ba016c17e53bb958e120456041e78cca079a9dcc691276f017410953b58d7609a29d9c695041d4ec6031820c97432e840608a1ea75f1ae436e53ad808202529d5c05d04214ea602e820ca74f1a4410853a581fa014403853a3a5a202ba9d0d143015d4e7e0299392a73b1a54108435b86b607da9cdc4c10d494e6635e8268a72f1a0c352459b8b364b0a9cac05505ca4e4e34381f8a723028c66f4b1f96462c7c2a98b1ca71f1a949bcc8790fe10c5e04e82c526f20c5a9c6c6950f614e2e08b9380a713018c07c538786960d3476343619d7a415c1188fc286bf0d842d7835ea70b028c175827ca70700e4241913d01614e0604d937aa6ff00dc867537d89ae45629bdc6bd058e0c6c9bcd29b04d14ba602a92e8a6ef0bcc13e52e98d0a4616165831b230607e2802c63123093a9e42287c29c7b026c16082689c37386c71e834f1d4d386e1a283431c35109e21392e88aef17742bb4e4b8946155c29a4e419c82392c75a834720093aae1a683411d2139069bb8e41069a3aaa9bbc33f06823882803d007069a0d0475650079d720d1c80353758dea12bc2a244db89b619bc022849ca437023c45781790d5e170424f84e08a37172c28d4e53850638dc7298e5d0566388469580370462486a09ac5cf0aae189a050c135014200a29b9c5cf26e31824313536f8ade1c629b6c165084606ea9b5c5d9010a053c0bc5369829a4782984cd771d2a0aa47e74cbb808a19bc26d849a995f05342cf4cad995e08c4112823d195932be6578237043e32ea657d309195d4d9e75282a51b093e2e75182a51b053a0e37b85810e3d34a66948e831ac60a4469e4e83852e3a0a694cda91d8a0a3c7c0428d851a0a4c1528e8a851b35b41468d46875b087c1128e94807f00ec01f80371a510eae1d58f8b075a41c21d5c3af07563e129b2c2ed041d4d8e192893a9d833b046d2829b1f953a0e1548e82a6c30c945b3535f90da20641ab535d9d1a3b841458ea2a6b7352477082a31d454d667528d4b05463b8a9abd065068239aa6d8cf8d1fbe0a246d853558d9a09ea984c22b1cdd)) (q (ReplayFast.packedGroup 6 0x18442ec90e90cf2053430c940115d71cc432b8aeaa947053430890df285a01142338176a943053430883a502ee024c02290de9287012c4a1549f8d8e0a02a4ec499092e4564022866f04bd526e383878aa35346a442d5499808e1fb2a4bc2ef221d52560239470a92704dc19c5491853636a2a47c20d041e019c329548d89ae32d424d548b81520a02a44c4ad1ecd515e363827ea2ff074c0eb82b4865b0764196917e8b4b1694a2b54878bfe0692955c615255552162e68592a54721ec3ad50078ec61e8a503c1ab01ea417c6f986db140d1fd631f87f49c9b030429a4e43a546067a711d0071c9a388c19f8e42a9071d2c3c852298ec649b491454818e4e1dc22d2c6730cea1692a3ed2990f2549b6310926ca61751f4985547f8b9a174c618547da8fa510c0cf87330e82183c1f0947f0716119c23090a1081e2d9460186db0b9a4be2a3fc7330f420e44832547d8c22176487486790c3250041ac87310c92195c9b4818b031a2bc40bc81770262056c84f83a50afa4cec10986b511224cae97f8b16a6174cac985944b8c1e18845df8bdd030a1d8c57785830b9a231c467887310d6512c2c7848117a551ee0ee839b1d794cae30885d921d219e430c9401285a1cc432b936903160634578817902ee04c4093815b08ce11842b7932b01f151e63a08391119151de363827aa8eb154c9a454738f421b2295ac3f7256951c633b915ca5031e84940546f8f4211caa34c3f328d251926d8d3551b6151b606f812ca8d71094a33546983ba233440a8356a8cf1e8423854658db60fcc2f054638c7a1fb2a30c67b0fd9517e389812c905b0ffc2128bbf16ae2e5c0c28763105a2bbaa2ec3f726071e84981545b8ade1522a2cc73320c91b2637b86c8a8af450424d85a4a8ab1864300545397ea1a7c58b545189523d9a8e5c4252395513e30c932da65a44faa26c69f0c16120439c544b89d613b44538bdaa893028c180544781d600a2364c8a7262e17ec27c86af0d91511620f90f8a8870fec0cf54418ba2181c430530b884a1e843a5930a9b6310446d8543f87e63b1a8eac7a123a920b6131882ca87b1b8432d4e839d061c5aa1dc55d0ac228ba416c82d077511b6212846ca6af1b6c9ab5439883e48faa1bc7a1083e11aaa1aca8923ad50ce94b8ecca863221443d8852a4c71d042e89262a85f19d496148538e82498a282c05d0129130e65186a90c1e17342c7850509851dc633d87308a0b14143b845e59946214c30786db0bc950b60a6819ea85704fc0cf54298bb243a2a13c263077550960a690df284732d40bc5421831e0fe40d2541f87021d52a0ec3ef0ee9506e22f8af70bc105460a481510051506635686b122d14d7e37c843706014a9e2198769031e0fe4953535d831a069292ec27f0c7e4572907c47b0b0e17128fdc5d9028e483a39cc5cd0e71437e30885d9243e43a284fc5b724b9419e826905f0a22367a823c5b50b861d2c86f50439a0e2fd2818d35d20620a741428fa0a0633fe41488f5e9fb74d7c9604fd79b26410c7eb90450a1e1c3c8234fd98c7e191c35a413d82ae04f2780c5b523f53b362ef808f1e02489267fccff213e08dc7664fd7a09a367c28690529f6f063427d80aa9a4f34b4692829d1a4d146e0ae851b02fd110e7db844b08863f247e5850b1f9d3ede7db84511fb23f6c2858fd69f6f41b4833850b20d1374e2d98dd288933edc227844908ae3f1a7dbd4191f6e114481854198896110c7da4577811e15dc9fa541789ce1384a0ac66f093d504e21986f924c150462ef817902f6024c1d3540da81a070ca07c1c513c1503651a81bf155d21264248f66a817502c0df81c515c5502e4f681c314d150162e687569093177c308814d099e05e2261c5830c1621c203cc849098501de03b800100f11d563aa85a70eb54ffe5e892ff17e51ce639c875aa4db061493653f98c2243a49b5921ea7df0574046914d874605fa509c5cd1425240621b874b02ba0e8c8a648ff91fe240401453c982b602040bc5365829a06829b1c5d3264d43a60a6913e886310c487453578c1e17443138883194647d409f9404a69f1d2c3a28336a64f183c2408af4a5d3183c2408d0723e747cc2c752d786260f9422f45918c161642918c22525d147c605192d6a3db17448f651918b9647c271ec2891c7915b63cf856c96e710d48c844f18c362dca23bc47709e12d1e3028b46a31f1a549b241e18c3648c20e5c1cb03c1121e01c84868a5b0bb4296517182b2463a2a5c54b0a9212c499350338e921d148b48d010f1d3d9e2c2917095eb2bd42c745418c0202942a049b380be133c25a485189da21424abc195036924ee0ac817f03262bc2496c4790caa190c30c93fe924f13b472548f58f361e5c4d5477ba0d2111c819441d8be206921d5c3ab08e60fdc20e451b8b6a0e1220ec3ab0a360fec23943ab88f2184432a86430e6e005423e847b0046192c00e877b07f611a40cf83ab233a107420d821511ea1fb415e87050e26151407c812c91eb02348ff825c8ef711e430886550c861cdc00a864b003a45743bd808d16a2095c1d5919d07ee085420d84688ef7190c00a915d1252194437484790c22195439b85770ef6255c4e2893703ba1b6c770477b8c8624a432a87370c8600548ae86510dd2195401380230ef6219449683f30db6424482e8ff91dc2) (q (ReplayFast.packedGroup 6 0x2134264417d8a0e0724607855f0a020e8c5d38beb02fa30843998481293a42c485191e98e1a400e3a58c81885e49820bec6190bb2053486f8cb502f92e9e1d1860f0a0e2bbc467886b15da470461041c98a0e0724526860f200629a42e6925114060e745d38a350e8210240aa91eb23d222d4520881b06ca07cc51392a7142e0fc49834ba78a0e07249288a03200632043a58a69149a1ccc9518a41085e504c5d38a26a547160c3078d07118e49b427584ed114e2992928c1c9200629a42e685830c1e32042ef8507149a18840499297146a1d041c981550eae2bd445a847f10de128435984e4a3d31d041ce83e71a0e231c46688d1103621ec41c83650eaa089422f5003839232040a68619200647a451a5003829a400a8f4d2ff1482410e0c781a09a0719d424b4c818392295c2838a4d1902280c1ce869f1a0651345344d0394ae174c30c814d0eb622dc65194d51482063c0d383e107f2178436d8a169903072452b85d30a0e29346408a6925d2290468194c71469340e48083a3085e289c399840b073240fa640c1c914ae174c2838a4d0a0218642ec814d21be32d40be8a350e820e4c3ab88b719465354a698a4082fb05741d1817c987b177c0a692932792184423c94d888870e6c59141c9888607225d3c40b0fb70c247ee45ab8e824be2221caeb0fb60534399814b027e0e64280947f093216ac5d3860b0b264ae464a873b0e822334a098c3d0c6a10bc5d892610e1a1c1464083f9088532069b1946516f530f69518bd307f20fbc240907c976310bc1d1903f08963f0a5d3c5ab0fb60534399813f07320fbc5d38b3b28d22e2c95383f917620c247e94ba78fb605341f7860f0b5651fc09f8399174e2f743a0875725f222dc36a86db10262e2c1ab83f925512e9e1f783a3120252e492845ab8a021f6c0a5814d093251fc399813f0732141c2d5860b0b261aa464a88b7119a1d54821848121623204825816f1a061304851856f1fca112c228909b1fb641f43bf81db033606741fe9409024e180436880a309fd16aea3f8399180652b430794d51192061446385af0b561f4493681af09d613b405d945b18791f6e2838ecd0a0e411c1cc85010faa51fc3ed941328f2494495194db26c62e9c8f48b7aa6c7182c240858f0e72325434f88cd28ca2192951c399296a505c3a09363174e4a8c5bd541796ae2e5c951c3f1296d49465d88b8b23d30fbc20594b68fb751fc1cc87db0c1647a45fa936309021d0439c944b29b6514a8f4c60b0b060e643108185080a4ba482187631192130c46388730b5e1f4c27584ed035e30b4403c0bb28b51f6ea3f8399186248a460194db29aa2cec466869f25451f5682383990c2218642ec90e927f2437c9b491592236054c0ae815b196a060c2ff818f02ee52bc1d38127017606bc3ea887b0eaa1a7412d821505ea49420e4c5070c1e505c09f814d02963084a4286a9192a22dc466946515d630842e687330a02303c24c848103921f6c4038fe523d20c82a0bcecd0c1e303c2e9941717d6063c9b48c210902163c64a88cd28ca022ca3cc3f9033d505e2e98aef28f223345e4887b29b62c8c8f4c39b23d115ae254856b282d53760ae809307464402766cecd0d6622baa6dc3a316a1536687f9368a9af0e2c1c8892502ba2f22a6ac60f1a0d281e30886190bb2053487494010cf2281aa69c18f26d1534630c85d9284947062e991c0a99f13b406094c0a99b224c3e454cb860a117aa64c6d109fd145e2aa8516a98f1d041c99326a98b21ec91e54c38c2a4ab28f9d1f30bc153062aa8534a4ff10cc93f444188f61102925c18f249552fe3a584370f2552f63a584371a154ab63cf92aca6bf07f49af51118e961e2a458d111116152ee3a083930ead52be20294ae80d701ac01454b987f2508481d86190e6552de36d8305283552d62058409172d223e1a2888e84071d2ca09406b82ce080c03e80d9096201aaa59ccdf2916063430054b190be21a2a57c409177d516e37b945aa95b30842028c02a95719ec93251419dd239ac1a3902ea23344640d0511b8c7a446a801c5d70fc24504247892d0e62195c391929323c2063487f81672911392681d834f1d79386e70d8eb320060d1c72454a98ec649a69348aeea813502415b4507905a141aa53d30d02f152967fc810b1c19528610a84af0d2a1532985c65304254ade1b08edd04363d0a95ac47d09f63302893c257220a097a416c7a52359141e41687330f42141c3079127027e4c2c1c583a1256a512c9148741256d4c2e832943708da0e44a25530582ba0e1a261c621030a1d8c261522998064bfc5ee51278a0e067a58bc05b01dd141e41687330f42449c1d283a108c2400485083fb07ee141ca25840f14822d941888b16a24f1e84416873307f60fdc2839127027e372c30783e12002045c5348a410b9a401a893c1771cd641941c88341069a512c8178ee9008611c480094710842449c90b90cb1e9a3e9c36d82c11695141e643860f07ee0f840d58501261604fc0a58aeb1b9651fc24c90b10a0e14442f09229119e300c4358592a3ab0e1c1bf874706712bae0479304940f4a4c9e4861915d520b6a16814d25c206ac9858501294a183ca5086110bb243a433c83e107f61cc43fa92650e461ba43c691d5085220b42308a0725fe0e5458b54a5829a1764a5192932792) (ReplayFast.packedGroup 6 0x500404f84932689132602c84c9027e05340a288bd23ea46bc2a786a9116e2664640c08f026126662a78999181211dc58e8a07811a04c24ccc54f0c12174443085531332266c605812d026222fe0698af0917b305445e8aeb181922f630485d10aba189c440888510b221ec23b8b21011a04c4093856f0176249c60d4477873611da264cecd00b217442648a070b06182431088bd181222fc5e284b98e820e440aa8853105e2bd445a84b910dd22fe30494db163a0e6c34f8755117e1da4823842f22461e4c09a86f7182522f6a3c808b07e618242e8946510c24d5c36d88cd0aa621ec60588531786536c45e92f90e761bdc6404a07831e4da4a3c808b0c123054a328ecd241a233a264c059140e48a49a08ecd09922f9497f8bc4a6831824a6d943309922f946048b1d264f2bbc92dc69f0736507a264c5830c1217444308be309872bbc26188c7119e220c936886b0c4e140c26452298c1217445f48c1525fe2bbc5e388cf2866483689193411819281e30485d10c2250a42ec8a07243e4fe458d808502ba0e2c098854f0c4e20bc441874119462bbc5db51f38c3615e427885250daa11fc8f952058e8220ba8efc3f72549438630687a29bd3186c2fe920d21fd36c62fe84f0984f17f40d24bb1889a14aa5c8c6d527ca0a5c1518f5094272ff497f8bd70e9610945fe91cb0f420fec6858791170236c45d546bf8af2186c35f4a0da3ea284c2a790e09383154c5f348ed96da4a92475c5d323bd23062bc8130909309b415a40e781ce1492409d1450db91f6e32180288ec3102c5c846898af204b231dc4f30ace14a2248c06301dd01362488cb5267601322d7c5bf0f1512262a88a0c88ef1a7c3aa436589121842193c08f2631031630687550e7222dc23f86a90a4a52142fe9204813f4da42ec814d0c2206340c5849500522bc492d40598732070c0df8de90c4206ac1f7809f0a0e11dc2d7940d2816297c47588ed0e8210240aa85830b9a183430d92a1280a2bd497c8143028222d445b847f0daa19943e8881b10de328c5ad836506c61a2402c941d14ca0c9c2f48761035e03143d945af88ee1ccc283809f07de0e640e18de9087e16bc91485830b9a183431d874125fe2bd497c8bfd08fe1b543acc5790a4d18ee5eb8bbf0af2186ca268aef2552231c275926c8b5f11dc283809f07de0e640e187690b5e15e430d8929031e50840d0813f029618ec3a084092542273c5c5875929761d542e3947f0d3a023c8a4921109ce13dc3eac5b90c011d661f788b71182204c651883906ae178414e845e8c772d5c5ee860d2542521439d886d282620e4a5a94cb172d16be23b8507013e0fbc1cc81c31bd210fc5eb8c370e8210249509405027e230482394791072504c5c0845f060a2eaa23bc507013e070c0df8de9035611dc2d78de9037e070c28384770c2e10fc2bc863b029a1afe901819f0bfa4aa231dcde9037e070c283932708ed16bea0692ff264e290223bc43f1382297c61e814d0fa9031e57a84b90eb1027e1f78399038606fc6f4843f0c4206ac28388490e661f6c5d88a6f2816290447588ed0b0617343068185080a1d8c4648aef0f4616bc39f873d118e233c466814302821f44412887310d621ec0d783bb013e1afc2c787550cc21ecc31d80c708ed29be30d8579184e48f4a2692a909e629baa26c5792076067ca25c16f026129be2bc861b14de4aa2a0bd10d0ea9309e2bc861b0bf617fc95492a497630fbc1cc843f17fa297c61b87630b9a1834a0e87a3119a04fc43d943329b61d54613869f16611f6e3a581ab085e504c93086f70fb62ec451380f514ca102c9b1c0c91c0d2ec631a874b085e498438286f7282647a40d584f114df04c409684f700f603e23edc74b282610bc5d58bb108161f6c598484982ba141c3a58de90b0a17642e28a6f282e212430b85d902ba10fc2bc814d26c613cc954819ea82f070c4e0941694df05743a585850bb2171421792610dee4d8a424caed029a18444249363074605e424a8a6ea82f30f4a6853658c1a341a9b1d429029a184488d89b302f14c9e0c792e98c2e4d92954c3fd25471b9c29452518c1220be2e8882ea3d347a431a523d8df252fa309c79f0c2548762d4923ca1d315f438f4e7f8b5253126f4c1c3039134b62a9921c974f1bdc8014b1b8c22437c0a6804502ed22f61cd8b1a911f0e44516475b89da53020e4c1c90a0f1e7c8d641c9839206fc05644c98b9a182c2c7417d9b0a337407e8de8815b141c2648bc902aa1d040be860f134e26940e4839125fe2fac0568c21280a4ae445a88b70fa2206c651946501164a9c5d180bf082606bc4478362815b1da40c785df0b0a184430c814d21d24a4c33c87f50e6246ec39394130eb61404045915d0dd222c405686db1cfe34b41a38d46899305740be85df0a0e072407d81ab09922fac45e87330e9618d4217941324c22e8c38686f7017e307407a85551c1522f628381c902fa177c0ae84c917d61614308814d21d219e4a6e87310e4e1c8c21794130fee0ca41c444c98c1e2bbc463874b10b21324610858324da13ac27688a7183913262c28f6723f21284a678c1c82fb07242838c0f0abe174c2648b2302fa2f243a0839125fe1d5c9938beb116e30840c785e50c320534045875b87f2069a264c55f0ba60e6c037869f289a1d6c61088bd0c22))))) (q (q (q (ReplayFast.packedGroup 6 0x8525a4c6d104f92d0e2e892dc9683514ca268b4116924bfc5a14b498f2e514ca268b410e82063c1fb9187169251a409f946b87224952a34d2fb28a7070c045544d8f42511e21283a108e1469e21491a6a57f172495f51b58b9246d22c8c5cb0b214f262ef93c8a84b1b44a4544e9835213a292ac5cd24a949d63a59274a4af495c3c8540d89ea1b4a5d7c0c1017e2eba3eac6f70fa94ffe373852aa7a71c543878526a6af1b9c2b88528a68b10cc93053418572203415a5327854634f2947c6090b921e8a6f2c6710a410cb6197832c9a4334840898de4a34f1e8494747d589e615943ea91a6a56f174495f525b8d5e496a941c411176d49f63048aeea4b71aac32d52598af24aa2914c4f70155488e2c39282a4230a4c7b0520d8c121dda902d0ff0c0147ce522855b181547c67478ee3052e352a8efc5630aae29228dcc713293546d6302858ea337082417d51978bae137a072c0e5288d44ee3528483107f20fc44b4485a27612128c6c67d0a5545268f882fa9c972164725448b8aca13cc9ba84a9246e441c371848b16b5441e32d9107233540ce3a584250f213b3627985652319339e2b7918c910f221c09a4c0da646049a600c5fd03412fe625785c4926313b44984bf3829a05da5f3c8870c4d2e768aa8d00966b16d48dc4b29a0661e32593c55d17392c4e33a849e9623063c9e848b19162029c13e476188121d82583c31b230607d257cc8310fe1167e2cf921f0b41284e0e48b30941b113415e49cf808e44d24dac567244501362ef814f009924c609381310176153c29a46bf84464e7a1eac1d903ae0f52326c04728c113261b7878c8987037c37d9192897304fc0bb44938dce0af2246c4a30aa213120c5c15508262be2094c6750ce61672035d1b100d5031e3c6878b0df210f2062c57d09cd02b62a980c90a6d01ae056832700d602b406284930e66062c063860d28fe0eac2bc813109921afc04686450c9a07540e989b512621ad434f92b6818f062c61883ab139e031c0a28579026202345788b3b03c20e6c34f84db20ad02b6062805900d602b40948a1308db0fdca1b4129818a016403580ad07422f5c97f945d17f9031602c806b015a305c09494d70ae6023c2ef89a7134a027c610861b018a1a7427184e7091a122c2dc84ad0956484487f84f722d21802094c05900d602b460b89a5134e027c61085cd0c1a303c09480c7027e46bc3548c95116e2334429847715de2f245918be717d504a60358059181e02b460b838b134e269404f8c210c3615e4062869f140e2c8a035c06b064e04a403584930e66130c0c583ab08da47b409f8579099111b61d584b90c3618242e8854f099204fc0a5846d2446260435fc6bf026126064c0855713111afe0a2861b15e2465c27b83e123e5062e2bc818a898704a403584b909261ccc30485d109861afc3138883110a328c43d8aef17e611dc58a88bf811a230235fc3ab0a9e132425c860924b204c404686bf0aae2cd49938c008d7f2ca4292c39b14dd132630d920302ee031c2fe80850c8a4f4a261c4b909261ccc30485d107160e8435f854f0317512c1d283a10972186c901819f0bfa062c2338525066639ac817844d068e3ba225cc18f23bd11b68d788630b0618243b1926d09d62832063cce7240501ae035945d025101ae57581290c121744236858d0e66130c06384c900d612e45dd876307d222fc3d1813f16a112e62c186090ba2188425c406b8b0618242e8815d00d61d8c1f48aef0f46231c46788cd027e49b4891887b16a205ec2758627026a11dc2d9854f231a2cba035c6090ba201ac31391ed110a04fc43d8b5108ee2c4a035c9850756153c2ab8bf914de0e6c589808d16a204bc0a5814501a601aa537c7a120c913265f784c90ec60fa457787a3119a04fc40a842528862d443fb8b75164e0c8c0ee839b06a1031e304838b07420e9426488bf1776031c90248bfa5fe2bbc92d8b06818f160c30485d10c422eec589874102aa1a7c06344c997de4bfc5e644c38c12174443084c3130626042648a6f288604fc0a291ed0a9e154c0988bf1117e04b2537cb5d28ca233c43591af027e05dc5a88085162244d4a3d499983ba3af2264c38b074213245dc44c38b0618242e884c289931d0497f8853257222dc09f8ca3288651945ae446d825211b42648b1b17f64bfca358bd489930e842648bd525fe2fea236c1290c1217444cc8b1b14de189c4418885194621ec577946510a62d8c5de83fb08d929be2ae946b27fd266630485d107160e8426493ff0aba1afe313882f11061d046518aef1779132630c85d926d250b4a5194250bfe11848da41298ba201640d584c90c36124c35f813f029629bc0c792a512520f844cc91f5235e219c2a786a9192a1d7445b88cd10a6178436a85290a4e13dc2798c0d0bbe023c0948ecd242203e491e89629d9b023c30d815b2292249434e838b018930362a78145029612743228af10261266619384930c12174460689990c4e221443d885308ee2f1c5908be7a3d2281a537c13f0926182402c8a6f23ea46bc64a88cd15de2bac2a78be30aae49645f34a6f89261ccc30485d100b206ac5f483e925fe2bbc5e388cf02ba448c3138999124a0e2c53749998a9e30342ab925918351afe2649203031e1afa45ed12310d6189c2c7854f24f9124e30d86112852) (ReplayFast.packedGroup 6 0x149667e89ed14ba28fc3168a4b14d634a41d08185084a1fdc399832307d21824a548411144a24042928a009a5329a4316882d149533f652e862d19fa292a52eca5d13da0564316916b149529765198a3f25fe29aa52ac76307d6509a316ca5513da18b40c491cd1a521f9c51f462d8c5a27b452ac05914d518b672285db14aa18543cf8613255a49c43168a5d14c616dc2a79007894613b48bd4e4594d61e642ed8a550ba6473c519874110ba21ec8e44e4380d20842694ca3314d20e345358ba58e822d0a59cc5890b892cce3b1832507d249a2596c3ef071a117a58cc15b010243f2580c6e30cb5167e65a859e9277154c9a494c511010f561ea87690e960f6c88b8196908711d442149358ed20ff220dc27d083609fa493c2eb0d221ec2317c66f093917762ee862e909f16dc1b9884e84d7026c35d826a90e31b9c293484f882a084c03385c4900f23d43e9c9a70f3227623d6c7ad176a1e645d147ad8f361e5c5d24629a7b6293202cc79900b10d3e00b800f01290d160b7819e86870d141a78629068639121a2ce251d8e0d1475746299caa0d3e1a78347201d0a36694828d05560a5469a45eb8fe21ff4232c1f9000a09a2220c1650fd652d2211c43b0e0203b48f7436b8dee46ec93d43278bbe1104014808109c1058e306900681c7119459f80e31502070c074cb2501d2513458640e988ca2cfc0718a8103862c94a2e8465167e038c54081c1140a070c592815506d62cf42e485830c12187458c81850ec603a459c81630f2a18941938b3309da21c42f587d329c602ec06491d316022cb42148d0b09461cec427432796320d641b58937126a15e40988733010a01ec192922b232a40720b1c36b167a18240af8b47026a154c59683271665057e30493fa81d31d8c0718a8108ca2cfc0e08a0503862c941b58b3d0c1203a44678aef126e24d43ca86f70ade1c6c38e94730cd647f435a878b0bf64dd2074c1850b0618743eb887529c613ac40340e388ca2cfc0ac80e3140a07148b58b2481c7119459f80e3164a05643d68b0122e22c6449a893701d22c3420683250856058c0af936b06664c02074c1590f5a45c421140e381d2038c59c442388464db2097c0dd0ade04ba232c6152356119454091b1140a06fc3d28b2488cb06242ee86290afe05640db91ab124e119459280e3167206d405d85dd140a0dac59e926b0bb62ccc59684ed0946530442d86a929c9249e0ac81b50bba18a449b893502fe05ec493805b0af64eb2493c15902fe24ec24ac125032206d2211c42302ca47941d08191014247542da87b10706192419c40e9926e24d40c4836b02b250d45448b3d22122cb490186050b9202ec59984812352249a071c941126e24d406e80e901c628140e28b3f0312185466081a086d70dac1b28935126e027c3088495029a1764721817b249e05da721c935126e0dac04f8a052a1a053430c85d9074e535c54081c11c862cfa1b5d4290c2219e40a686190bb2460459f91ad2a1e4484a46817902ba05641b58b0d150243cc970846508ce403458c5181926e24d48c0815d2a1a542c5025181829a18642ec893523020e9ca6b8a810382281461e936927f217fc2e1819f08ce11843c651818c22113459994290cf2053430c85d902f605dc58d8157011e52348c08a050ac23902a87d4290c2219e40a686190bb205dca469120aa1b479c54094d9037e2c92a85c5d9187a027c9fc51e7829a479a970c14d25c154261b38332aa0f291c4f481c314bd3946728834d068e402a728ce51067e391aa82c21d045e3c12a81ccfb097e41fa272c4ab09c9540600c801f01e553fe00780a3268153f61f4928ea9f71e5c92854f9932625dc4ec92ff123953de3cb874124a153d60518280a9e74bfc5cd54f184be0964a77c05d042906f621a8195247e43e42e1937703793a9e33084bf00ee3a9c24154ed901a0ae489a54eb919e448c5a340a182fe05ec02d804101411f6e0e987db0fd953a602181eea847028c13c414f8bb2053ca1154e78e4e0cd2a72d2090b2104be0ac8193036a04bc0c88af0a9c706140aa840f035d4a8e30d84f30aca4a8a245c61b09155126028802d01fa01ca9cdc65f0d0a4e6a993d327057a525c15a5327808e20343f682b90c7e028c1778280854f0a9c9934b4184f6512413f435b84420d6a541cb4b169a2d0454154e18d9e09faa6fd4df1d5e403c1a49008a9bf537c763833f2075537e19e83431d7948160bb817f029616f40ad92049e0f0e3c0f983251e0d53760a5819ea9b30e8457654d7a4264bdc2308c4c85cf07cc17354918a8a152425880ee9c3f005c1084d4184624dfa01fc055059607e201ec03f1c3e349401e8d409c3f00d401c8e1ea6133a4c75b82251ce10a9e153930905325242984c2a71b020a9498442a7854e0aa414e8d76a64f535c9938d3705564c22993c2a1264d535e74f8d47053e3b12a67c65324dd532e00e801b0032003407593230b01531e367827aa98b187c30390eea97339ac832834d1dd152de2c285890e6d062e3a08395031552d63a58792a95f18d43a582810d9e1e2aa56c66b0d69528e1d08924a93b1da43c5549b8cda446c35a546986de51a2a45c011001e0f04156827f0c9e0ce2a42c4bf090551fe1e58cdea8f70abca38546985ea090c106545380c201940b985c4a5bb0ccc19a80190c92)) (q (ReplayFast.packedGroup 6 0x1e8e95585d593161e8c4e386550c862d0c4b78731139a11e42ea89c90ba21e5c93e8609119e2334891887b0c4e153c4d88a6f073624bca00815d22f6185c4de4a6f939a1e5c53749b1939a11e423d838b073e1d54497869d0d3e465c4d84b43a68627341c8874108f217545a189c88f47009c32a83391316273400a864b0c8600742c68caf0f4625bc1c8832520120e9449782130fda3c2c75782191f611e8e4e685cd004e195419c898b0c1a1d8c1f483a127c204fc43387a323f227229f0c58d195e0054321935122ba0fec81d8e550682403a9a8d35127c20d041a38ebca7d3094ca744f558a9e4fa44de4d798bee17126b2cd6505360a3c7aa4d659af20a146b254278d8e4e129fccd9d0ea2370a76ed3f91dba1d4475e829b1b393b7676e829b1b854fe67fa87511f854f6e372943ca71f093ca3053838d7638f29b0c60929d62bba989c5cd10a5476666a89318216328242fcd751a760a146b0484789461204276848d23b214d22d8c4a30b06120443785b1108e217c49852858dce1c6a8f1d3130fd9474e0c492a49f131da41ef421b84363ef2702c74128d510c60ac84308b5717342d54931891a01b449840798c1e01e2050d1f9014137766ee82c5059e3e226eece05058637728e1d33b2589468e3db94ce9423116c7da40798b9612042a884a300f1283e9428a110aba283a0c0c18107bd20760aa881c8da717c43694b8982b605fa5c1cb831f763c4c10c8eb497072e0c74d82211ce92e0e10d822d1df92df640d90e696b319243a6833907052d363a2833492ab00cc8d145af8dde1b4a213c42529061bcc93a41b79e2a08c477c40a18f2a470c2138a3312a206dc4a991e30116028454985af171e519c212841f16ae4b7c5b24427a38606dc3ca879b0f2e022c2138955169a028454a8b591432519c23983ff084a107c1f093f916ce0c943b18185077220a44158c950fae538c05d80c90d12474c5c48b8316fa2c6ca2d94270bde17f4a724b598f2e1e544aa81b70f36022c21380a116b1471635492bea38706dc8f1925701150b5e77d8de305ae3d4a24cc04909312076192818507d2470a0dbd38f036e20748fc938310ca2e3c9ed8b57271e1e5451993611526062c41187d723894d868df938e96b3070454a481d8f2e4e3c8fc91bf036e2a0c54a945d07164f6c5ac938310ca07cc2098b67030a2d9c3b1936107d220741af538fa7b64e0c1d351c58b5e538ca2e8b648b5f02ec05f80c9142e2e1c37b945b232617ec2d7475d82e605ac2e241b7a3f210a49ed93f907161e548d38d0b24fe11bc3ae85ff0b861cec1f081b7290a47143cb938ea38b05545b393612389521654a8797152525564a8879712a9109e2138952a84f2e2c3cb8b8ca83b15a492f53fb8c921ad29fccb590f2e2d5a9edd3db0742022a9edd1f923c54e0e1d29382a71f4bfc5b25383a3f2022c8f1c79b0f322e3a5bacb750aae478a5bacb7b0aa62dd29bcc051097e01cc3e086a6907f0ef419a46a18cc212ec241883f0d414db6a4880f4a6d72bec3cd8afea60b2cd4982487f8bb21672422c685097e19949c7887e83f7014c342822b03f501d642287c300e94466a499118a6c7193c33983fd0e6e18640c786c4a6bf143408a8a50a63b1fd43745301a1be1262977c19f2532119c3c6448989121642956d1cd0bfe490a938cb450d6949ae1d0874b070d24c62518930a4d3023409352578852519a2acc4a30ab214e245cc3e70ec61d041c988b890af13b4a5894c08913218c42c84888eef215c3bb524fa5de495a913c04302ed12560ac8193092a2bc28fec60d0b961e8a84fd09f02fd47e63ca91aca3df186c0c48a890341479604f8c3d21bd472630d9420a357186c613852a89a71714269817e94e327d457f81c1242629c28d4c1d903aa0dfa8d1c6612909462e0ca8769086a0f6a8c0c111015d119634386bd05b21192857c1f926f21a8a68bcd17218a12fc857517b812643f2173c30b05cd45ae03182eb041945260fe935f0df2452288bd1310d8e468c13f4bc1881210145e0500d867e409a73fc6bb013602dc8ad82689c9f162419c4b33881e2cca724c1590369391609f90e09a5301644f048c98ec60fbc1cc83250e8234a42f1941d1192231c2d492269a531d041dc91c31cfe20a267ec14b03412e665788c0c953310ec9094a3787320e3451b4a97814a03ca3b0c76115322a942018a96953310042038a98972744f405b4b4b820a03fc6474a6b897e4e0a469c15b11a51d86202876094d30a5c73e44b589a2017c25a4a63993a044468d4a5d97322a6c2078b92949728fc884843c947f05740ac843c9467141c5a54a258c6a531c9aa878a942b39247274a01884a1d2c3fb90f10f191bc6378925e93db01ec047816d24dd255e2fa91f88653523c1b983288c5b0f0419c462b8cce0aa49bf456d82b2255a292c62d1496149451f841f0c6a28cc399856d214228041f99171142a27b49538413144915b6535862d1496149420f8733147e50e42df863514661da43cb8a69234e15b43158a2514c603d44f680c926392806535862d1496149451f863514660e44399876920ca42641d283f51402400450a8303234e289251fc62d0f42292a050c42b02b247940dd918b0b6a0282292ca5d147e18b45258cfd13da14943ca8733084a520ca5e86f7144a298c07a841126c5) (q (ReplayFast.packedGroup 6 0x86e10d84c71a1208ec11c8cc2898f086c65e8ef9047a3c5210dc21b098e088c1128ce8898f086c669822b1f79086e1108229044e33620dbc1b704364c2411082291d3906de26381b7045a08d477f44c79ce239bc11d8e768437086410f821a890b07a489a863f001e09fa236c2f3272110c618c918303ed0eae25f8661090a2012060c43b25c901e6060945d00f106e60e489c2818301e41d580c10f46269a060c1b900b203021d5c0c111ea06e403581c324a501e60dc80c100f20eac218879508f21e944c985d10c1207044708cad0c2224a4236898288630eac3ca81b9018201ac03c897f037206fc47043ab837201e48d68993075601e42188cad130510c60608079235a264c2e88479086224a4308860908db261c430898e8863030403c91ad0f2e264a1d5c1c111c106e621887e7037201e42838992837310c48df8079086206e44bf856d018217442368479031218444c786050756260c09a888510f64734a5d8960875710c406084c7121106e60ca856d08f211ec21a87690baa180c8cf81b90b6e170c05d9241225a1bac386870909be0eac06085d10a7226f45f3453988da26f429b8539094626b22bbd2410b86467a2b6c797018110c60608431123a1e5c2368431123a03040138015003a008c2b688ff0ba211e4308885d122a50c45a3456d88da01e44828431123a4d0c011801d0ed247a491e842f27da03e447e85df121a155c84e8e0b059e3fba218c0790f4624121d5c76908fa161c0c79276818301e44cb83ab0862248406089d9075601e44cb8769234e070c4d543ab87562764060d1b101810eae2368079132e03044ae856d004600743f3892101f211e4308895d0caa192c321801d038626ac1d583a507421cbc49b821112f607cc6eb456d817603242b68920818323cc06089210aee07044ec457791e6030449081bf105a26aa060c079132e008c00e856d086203ca03cc0c100f215dc4904079818221c44ec8079075211b423c8655004e190c46e87950c22235c397833b12f6103c1f483250382403c80988f308c20eaa46ec1850ec611e430889d50b06172449d89c5125207044794871905a01e20a9c88328e903060a98079004e030443887a111ad21c61d481ab10e2239c97f88dc91cf174423c8611125232b497f897312d625a4302879710c121c641680270f42235ca7c40c180f220b40a9846d004e030443887a111ae4b7c4bb48d787422802438c1c102a521762ad855311ae24a448741538aee11e430889150b9a01e423686550046190c00e815311ae03c439785070f4224743cb92ba82a746c4494891d121e1e5c0a9484d9f820b0478c484b8aa649422edc251293115de8df8078898f271c2e8879d08f218440478f5527ea1a741cc84c7110a21ec3aa44c7a6922d1c4df407980f215dc26385db195a23bc484892a8c2f185c68344c780f215dc011801d195a213426347d382b2249230bc381280916c62ef93de8ab30714479415f9dc637241478fa280f3141c2bb87d300f226ec4db815f121a26ec30481c5239e239c4b489290e820e4c7aa882e82bf070403588e682a7057ca3a407988da1f4c0a980788a6b10dc3a59148898f070c0e288d682a7155c30493fc80f31f4c03c89c31252054a262c43b01b60bfa16fc57910e1054e4e189d908da15dc4778535098a20cc41b885910f6212c2ac84c712660b7c48089770e820e4c0a9940513a10b7e37588ef07521944011864b003a0a044ad80f3061a06fc48e8441042a376416c82de898b23bc4ec8023003a16c44ad80f3080613141c9897702ba06fc884891c8b632a6449544c5a5ae131229ac0bb0182250448e44c5995e254a0a9c617280101e623687d30aee11e4280855102a623bc2c08079098a12fc29a81071fc114d623c8023003a38240788a9901e5131623689d911de154427684a3098a39342d8891c898b174c23c885d109614d426245b182b21544803407988f2184403c89d08a6b12044b741538aa213b44ec85d3094601ac48e8153221202ec29a885d10f6473ca5d897682a727642e9861f0b6e054c0b289770e8216c449689d0925706fc48e48eb838624823e9c5770fa623d44ec47d38f3a1f4a2bbc57711d62426011801d109b056454c884c91d715dc47289ab121223ac0e08d3f134d23ae484857711ca47e44c545778aee46c44d3457794de11b44d58577121223d4035457791d615dc4cd48eb925626ac2ab88f526e6221443d88eb239e2592537cb4311ca11b423c92cf133629bc4d38d65125226726b2c57f08f2195432185010aa24484775872f214529be494899d08f24b3c4cd86070aae29ba220c439088134fe31181c90c262672657c61b08f211f49ff4b439686141c4d34b4388da156c30490e3133629be4d5879727f927360b281ba8fd710e48ee81650fd527262e48860938f11e423e861b27ed0a369f8828c9363359474b8e85051234fa4cfc19b2311262e0e089a692df18444e849118c1e160c24085cb24da218c2c748b9838a1492426c0f322111236426848c8a4711e423e861b0a451e8e3b48615031e488a236c46d0a0e2722236c9cd08da267c02c8911242611b44cf8059122210d48e7898b117225ba2eac195244511b64e687a313921e5c2ea846d071624bc4e389b1027e4a8439d92b293634bec2ea492f88f21842236c46d0ba9) (ReplayFast.packedGroup 6 0xd0a7c5d0011dd208bc68c4f85a87e3e1414c829b1b593e167c58fd29d5b0a147c249ed82ea27b2748ce911a720a748064e91867e4d6a4b2c965205d34e669c8e9105463ab2929c64127f535ce1d28b5092cb25948324d5f9ae6357a928c85f13923baa6a6d3b12752049a4e4c33f1c4d21169288dc70516323c6a68d7b1afe2724422525185120a5c7fc403f844a0b2c41e803e9137014c342889aa4473e0c1698ddaa43700cc9bc454788fa151a869d0d3063d48566658f830d7e3bba900cc931b561afc6a84f8d9f1a3e1c14f8d709f1b0a241438dae9e633e3479882c31ded3e3616082c91f1947e637f82fa9f031f3c4044ec988f611f42a2807896ff093c2394b77814604b24d5c60b13552dd65ba8b8716fe15745bb454788f6151c03c4d6f9ade4d9c14c829f1a9535be6d78ec905363f5237fc6fb00f21bfa6b6d2c91ada36b41448f849adb0a7c1438d6e9393323c6a6822b1afd0a5614a91f91ada0a244e44d6da3f23e0414f8d6ca3f30a84151828b1ac547561658eeea36319c433b933ca32f195c3a3802906621cb28c4d1350086049a2a3c56f0a8d29a68ea8387026e3c024dfc9bf14d1460e1448e389c5f3dd471783411ed145ee7af8d6f1f430a8c7d051638516371a407c27b04f218fc4074eaba8e227124e3d12d291645724e2c9c713893946142829b1ae136067528f61051e3612534cd811ca20aa45344e519a6e0a446ae4e279a920a2474648dd9ca223747134e358d1a1ad2719c6530d1a06da70bce171c6638d41a38fa89c670d3419f8e329c2f3a4c7558e16a293352c75282891d1d131e2638e929d730a8c75c512d8c7e190490a827ea243010c89a50e3866a0ccc327801f04fd42e61448d30a15f13b428a50a38242041c690509da6b20a7414d8dc8925b1094496500f8eca1c8c3c950098ca64eaa5d8c5fd0be62ec2803c047292619043f64fe18be2521a7e0c08502ed3d562fd87870a993d467a8823304723a727a8cfbd045e3ada78cc5df24013a7e0ac81789b0326fc74f8f5d051e36025e0cbc11562100455f4965867e3ba22c3c2a90b0d1d863b089651e3210342098ab29e334a0c5534eeb9f863ec419f8ea29dc70e5c184845e9d631c9c37843d9886a0f62757c2f300b614f409288f5814603ca3d4c0710f524e7a058c0b10f790f3e35e82d904d1087604d821d051e0f3a0d9c1d711ea4f3a030c06103651dde12385d48bd319dc15985208bcf0a2c08382c50b6e4a6c18d45198bce17a43bb85189d4f1d943b386ff26493a5e0ea81d705f534063b287671a024c9246ecebf06823ac2077c47b00f2237407786f70a991676850903f08ce41c2094c1290e2e19bc336859c9d1716fc3c84e858022025273ac15d294539c615a92cd0141395602a8685059642ba727caf102f139362ec932c9c4b20ec7954e0b808e07ba704c8251065376666a8dbf84563f326c9c58b1c9d359617794229a8f0baca114d4189ae48b262ec10105a60c6a627cc5d046208bc6274c5d988e08f462e4d3f844a00fa1adc2c906b534d600b8cde9a130dbc17a93b085ef1a5417b8214998709149d546378c6e38f265ec6bd18d21a0c418c7fd10621bb2657d15b016532b69d087fa98d30b1c9cc4453858e1af413487fb2286114a4b0c51112c12f9e1e886be91431afc166822311412e9612881ee807f1a1401f4b91808a2c4a5a4c663043e1a143524b43800a02ba35fc2cd0d7d2bd62c2873318d12ba62fc85ed034129be028810700e5297680286a2944b19b4a5b40b1929202c250ac53114034e543f787cf0199275625e850d13fa1acc52849c9850e36a214ac9c913aa357414a8d7693ab0aac14b8f52939336047ae82931f9d271e5c893e505123dca4e2cb911f7d26fe4df829b05460a2474549bf937e351c1428d6c937f0a2c14e8d34816f225444b83d11292486400080b6937b19cca5b49bb8b0a51524d6cf4d218e08ac68c40ef803a008c07749ab8b962ba24cbc55f0aba29b24c9c79b1869262e30d80e6930f16fc3c4854492ff1d243a293da92ef25dc6db90a50a1e42aa4bdc4bd26bd14fe2dc853f0c0125de4bb90b90a1a37224bbc50b0a2236fa4b5cd9512d636624b7d1110879256e50a895b270e39524b5c50b1b25256e50a9387069238924acc74b08790f3e35e82d9273e458c13443cd879e0f32390c7470e4123f61bb82f525b9217e42f88fd1d260a2474048fd85360a3c7a843d9832a0f6246cc07912d623844ad856f11b223f44ac496ba98601e247ec1c1237e23f24acc1c512b1213e2e1884e92cb1d8452e48c98f3223224b0c0331d4d1e9630687a492bb00b49d2493b855a12122d7c7670b5d24b60ae926a92571d2c51249218f2e49f248ac3911749243614d8d40907f181c4e445b7851616da378c367107d13e627c86f09213092c9e349058e461cd247ac2f128fd23ce021938e815302a4a6448e781522d22470d3e300f123769f3807891af0c34183808a917b0bac3d88647270921c62e488bc90c31b34a59485d8afa486a3d2c5cd15e9145630585148f471834577464b8bfa4ba2315c21500ce1eda301c61b0c32127a2eac2f9271916de162809d2769161e2c392d10c55161e01b850f020602ca2b6c3c3027643d229cc5390ada3a6c1128ed28adb087c10c8fe88a733cec77e82311ce9131e75c82a31a75)))) (q (q (ReplayFast.packedGroup 6 0x74c1238b2928321e2c88885c30b7616fc8dd84f50a5618041e6804b031243fc9ec843caa5300b40395527848611ca6d6cdad0e2d549621b9482aa4716cc2da948b8d3649ea248c0a3092136b6a878dad212b382c0cf4dadaa1e0944239871b291615fc9af950f048e19c4680951f03a650643c591bb0e8a1cc46d690951e52028416682710f59018605182ef00c1522ea87867129165486a4c819e800f324c08d8006a917543ca458d00aa3f0ae414a80a0a917094433886b30d5a11cca45551d822636a2a45c1d3291536b66d682a32121522e38d91ad29161fd422e9035022e36b2a8dc225197d546611e82231e45545e3a2878aaa2b1e643cd8b3eaa27332c67c8cbf05820c644028801112611968a88464aa2349943c552238f321e6c5365035949e1e5c5264ce599ca33d411c903499cb08f411d8ce4926304744984dffa4460b1c1628dfeaa1f533c680550d85d211baa81d503196208f47615503846208bc67a490985d22422a7cc123210553ae1248472a7270b349c954e9896e126a3e0c4bf0f8112461758490a99300c4a6454e58242041c6fc54cf854e0af405054c9823a117419554c5820e0c6aa45c581100e0daa066c05102120332132c26525a24dfa132c03704c951263198e3c88a7026c2295231820248c2948c2832269461602d948a8bd71aec16092910bd51ed608782cb230a0c6c3da9004816300b404c80b12891530e12185d4a9830b040fc54b388da18d441d4a6fa2a231a23e0c0330cc229bc3e09396a9630b0434286a510f217aaa51c2830d9532f61638cbca4f319dc36382af0dd12e4e01c811b0a1a49e405c448380722e4c2415491808e067aa46c28328e1522e0928094a90f026c6344c278bde309a9d7c0b9228a4eba535c65f0a2229aa43ec87d0f89521633886b4a8d751ac846547f896e160243ed15110f951ae69f8f2aa8d31aa44d55467982e30842408c0ea847508c4f7517587a245d2a2dc63f2931515633093969a6b0e641cb8b3e85ef34d417b54478b9a4432a1fc6f71eaa1e2aa1ed503211950ce36794f481b7036c0964ba1a8662e8405f80c9149150ce4f28ac501862a6a509ca1301c550c651080c914b5508e5368a5f8392297a680d42d1a014b2656e92c915c94b7e96f8aba9c4b0b0416282c71c4950069ae8280a7ff072461253fd94c2120452c4841a84a21029fdcbed00d62aca9ddd3bb15854fde0988713054d4fd61118e7a9d730a6c75c53f1a24244d40238176919707ac4659134a47307741cd8356a387176436591c310fd132e2658f668b43176491c85a0a20f15a48839450a7db153c38c4eb39f6a0a6c75953e785523fea9f2c16728a14f8e9d5812aa12f07949554e25a12e389470153e1848e1c62062c08f01894f3e03c8baf81ba151a2d4cbaf0b514f1e35e80530d0e0b6457cc1f915f21bb29d2c401080e2e6a939d3a11469483e93982bc848311ec23e8079241e03742a68789037501be34f806f0481039e00780e68b4f169c45a53a19192290257fcaff144e0c341848a02a73f1c34095510d87264434a5d40e789ee039a9cdc7410726185a9ccc76325b62bba30bc60d0c2d2076207881c911f0e64447454b9d92152a2c3c0990b0d4e1e3069386909f0e2ca6f45bd8b7a213a9c8c22b27354a2623d92889c13109470443df8ed20f7a9c7c06328d12436331890c89f315a427c538d8de61bbc37b80790cb5134e2ef84d287ab10bc1ea48718c0a21c230bc7990c2d16ae30685aa903b1d8c40e4e759cea50ca9c3c7991a0d4c76339931c884f1e8421353858e9a441a91cc7271c99441e2df8747247106660cc84f7220d32960808ca4975f10042038a1c95c31d140634aa3975e2a8c0618ae0a45f476c0c9514b8af2452a5fcc74d17f1221e4438e4e92ff1bdc2b7949d12fe1c6a727c4ed245d064e0ac81931c9d4a2632186552511131637c84c49d4f46ec8dc4bfb88f611f45fd46fd9d4e1bf25accb592755133e2678094a6f30ef48ca53678e2204c29afc0790ade3b22917c551245d4c8e40a8836a1db5404876414790b21d6a09ec1470279232e36588ca908f172c2a88846a1df01e4991461f8c3e43ba9a1c3bf07820e0a944c6ff08fa4a2403c4f0f83e63c3a57fc315061a2bfa99ec6a726131f0403b52fb802e0852974ce4307094b960ad807b02fd4b7e55a8481156d390e2e286531c854b5e3e780ca8b4f206c41285a6a59f1e6c57352c989022b52959c83f17ed4aae31e86b129e14646251855123214a6e02d88f4a5070ac4a3b526f9f1a3f528a3cde3228e3d4a91ac43521f12df692084350b8648d21efc435032a0f7a408c01902ae49ba350c6830d4103be23e80ee8b5328ac2018a1a8b4f0d7c16083b486a70c944548353102216a42d38b7c98730e3461c527d8dce1c622b5c5df011e15aa704c3a10fed11ae1d2846a9a031ccc84c4b299a022ca261cc40107c60c9422f8e09077130de2bc86e705be136c38f4b018dbe2c0260ac08904ad2fee2a6807897ab1e6c3cb8c2295b330dc56c927d182a2f54a2e8bfa97ab30e461b8ad924fa30543d08c3715b249f460a92ff288e2f5261bcc390fce2fec2838c37242610e448a8bd4919310044644f19811e3c6293ec059187149de17a87b0815302a41e651a386f60df48d1437386ea0dcc8d1526b808620321a1c1d903a6) (ReplayFast.packedGroup 6 0x35b49af8dab0e3a04942bc92751ac63f4405086e91ce60a2435b89309b57085c33b81d304a6376c7e886b70dc202847398d63051224c67778f831262332a6b1cdab1aa2358c9e38c929fa33f4477d4d6da91652840548e71100e40d4a03871d1ada14ee33b81d30dce1b848dd94850f1614ec8b484ab0b0135b60548e71100e19dc0e98d6d0dbe46ec3c59495240d35b605080a90cee1ba43fa8d6ca80f085c1298711000e3f44a0354a1815239c433b81d3100e49d4a5054cf8c4a5262a50ce71269a02a293ac6e11fc346ec7f0878a9ce739cc93a82892941531e08e8c92a4f715144c384af24f5528677782cd1f05526660785511839522e16b82fd0f5952168dd948a9fa33d4c7e893c719a9520e21482faa5f7287c3cd8a269bb746ec6ed518f864a2872739cefb1ea60b647e843ad9ce63bec1d68fcc85ef0ba417b5147a5f646b27dac2ff05c507c67da9445206607c27dac2ed231d37fe6ff914699cb33947e68fb5047e335274ad5031d2a335411b8fcca43700cc0168da2a12b092c2394fc999aa378c7da8fc91f9a1d4490d43d3a12a3352181c3d30606335226ec24709ba010c2825453820a40d2943c92717f61a440ea91691652444417493c49c3f1a5470f9286a3b31c7c7578716907b0b3441e86be9bb750643c54105820a476257cd45319a924c60298af88d1b1be43d6430386063f2a082c931020a378a18bc107062d05b60ba816d0d190b5e6ed82d6a8a704446bb53c394061e5c5024dd99bb208941118cf48f7b4f0c3de543780a654a2957c1e9226a18fc95752458be249125b6c5f316d950c660b87971831501e6a88cbf022a3c829aed33326b918ee30d863aa5f71a5c97d8278a31f1a548c782112803005c31a8cdea6bb4d7466f507780c623d2476c61b11d9264e3cc89929d533aa483b84c119e14f3604d84829d5312ec25e8cf49c3b38fc75483411c3938fe19f834d1c7d4bc6107820d0c7a00340f652759b56354416c8d62a44708341078017279946b63c5949d298d41be87c94c70f1d0cee8d6878f003e0cea7bcd4a1042a17ec34b878a9eab160404a805f1ea90b767bc82dd1e4e0b547c14f799ef241bc16c8f1e85c717dca4187910b6a523a16ec2e305ba3bba8dbc4af0b0146b693f94e10f1d447e16c87ac97532ea4510855b1755089e17886fc834f1a1435140a98152069c68094cf2a4219ec7e940a9844e1be405443038212378a054c2271a02447c05483032a3d02a6a67951f0dde02a40f2827b074a50da88fc1a71a02089ca6792f1206a533ca8f86f70dde488c761cd7701fe378a003cdad000d39ce7398219044a3b0a739ce7304623c8a845cf7d05823c82794c41f08d937de141827a96e71b2c8d543cd879a2182345cda3020237da2bad221221109f6395833483672c8c0e08a76834f089c680827d299e547c0d381b306071bbc37c861b08de107ca0041b38aea15e437c868b060602820d3c1d30c361c7c29385290ce217ec2fe84f7034e105c0d9468b83a61bdc03c86f30df2186c2ba84f503ca4e348b4858923922182181d035060e1eb213ec2271a020c0c13e847328ba547c0cf846d0c2b05bc093427d8606089c37c950f1a0209f4a8f86150ce219f433d871f0d1611cc37b86f9236e067c0b78931280e3804a1889e88d1727cc5b9846c8c2b1be437b80790dde074c8dd943919be003c3f6427d8dde1be4a8f80a90c82079413e892b04f6007c19b940281531bdc03c86f30dde1be40e991bb24ea02a4a1c861919be007c399833317390c0e11386f30df2543c6808615235a46843d6830301420ae4345952d223e4eac0cf864d1e520894845511f824e46842368635074e339422e952a83671bdc03c86f30dde46ec0d98b288d1746b468082272a1e1854345808f223e089a181c305060654aa8d6cd01044e543c30a86f9235a13d627a87ac8c2b1854978d51f011a1bbc37b86f9223e049c03c81d308da4ddc05194b3033e4ccc2bb81e504ba17b407c91bb28a5447e38581308c2b1bbc37b86f90c2a1c7ca8f922325e2093c9be8245235a40d43d6830d290a37ec6fe8d1f1bda37dc3a8911ea5e31be437b86ef2a3e488c49891ad206902a637b80790de61be49c6916916521624054524b925614b2054c0a910c1488e03c81d326ee4bc48ea46158dee01e437786f903a61c2c338825328324e348dd85892a3e47541e990350c2a492c4305035a44640d28eac0f5248211b26edd1d51bb60b046ea548582020b2c6a851d5858a475284acca1058a332a6d6c12102263692345c68b29091f864dd873287a75394679810f19410cee1e9872b067513d627a83092a2913d681a830b2a55089e113950f0e2e42541288472844f543c38b84f51a02089c8d6867104a2526468088070fc219c412881d30d5645a488883a68fc3481c9384227a35a3ed46d687170ce21c6c40387e10d6a1a4477d93e919aa089ca96d5152a572c8ca8a879716491f8633881d30d5613548b4878b0e8a3f4c32687e10e5d36b638b825303a6201ca0c8b350f152be63438af88173012c29540b59292000e05a8003017117de2dd85f70f1508163b4876722d24c941028201087913d6a8787170ce213d4128952089eb3404a8f871b1b5a159403c87172a1e11cc27a53d994521e5c51344f5a7b2094c27a53d9889a46aa27ac6710c36)) (q (ReplayFast.packedGroup 6 0x5b608280ef206a041423580ef010e02a49ec82f70142492c0b642f78dee01e4381843f0d2a1b04082821703aa0a0c37293db165246ec2138589083e18ac17b92dd1ce20eb41e98b9d04861ccc2c685951f924fac90d83ab06410eb61d68fcc8a771a4412382151ce2005ca4f446b810e0754077853b206a11ac15f810500ba201c34694bd0bee084c31e869716521e2c17485fb0bfe39c40558043005214140ab85df261514ee043853b08d61d425d1c1011b9d2e7e6d381011bf514ee235853b01de021c0ea80a9020a4f0c37c84291d2a2fec33b8b288ea32e7c3a849978dca1b844cb446b810e14ec23582bf0d1a2e8c122871d100e03bc0ea80a91ce21b1c1749325249e1b8c0498580974703bca29499783aa0814753446b885211aa094c5b5025114ee077808701521c0c388853b206a0c0ca9293b88a7702a4381853b0cd6021c94384291f6914ee07780870152093429d8711060640d2498ca59132e298229dd095010d13d62158c1681df13d40778087015214ec498871d0af22e8c67c8e711256488a67cc67725e21ba436191108a7713d45fd80ef010e075405494bd174614ec59482e91ce207b4006804304264a34499c6470dd114ee31e8677042639c400b853a92631a4438893e28ea3543473846a79ce639c227ac0ef010e02a434a870702564eac176926b1ce10cee7e98ead1d8d03be19d80ef010d10aea4c855d0aa6302a19dcba3014210ac04380a909ea091412692cd0e3a1b1c2bc86e90ce60cec49592aa867707f4174833b29bd13d6054842b1746028410b80fb02564a34388857d04be456433b912f1f9237fc49984f512621d4422c90d30cc21a9c35184bf0d0633e227ac4f51b452e8e2158547010e075405486e524e924c681c8d9127023db227ad07b27023dea215cf2701510eb66fd82c51efd0b5ea93808682db549c96640ef8492049a043c08701de1bdc37c816d05ae39c494d80ef01521c0c16b83ad0e0e0c447948087206a0e9412c42d7810e02a4077870711c21bdc37c81d30cee2ca416b80f5085624c481a84f51aee04647e5493183a602a4077870711c219dc59482d70df2021c37b80f503621b046ed80a901de1bdc04386f903a61c1c470867716520b5c0b6824f12621b048dd80f5085647543738eef0d1a50c46d58af98aaa158460e42d781de02a433b870702da010c04386f906222be40f682af05ae4f6257cc0a901de1c1c188867702da010c04386f9049e11cc5d1915c82db02a407787070e060b740b68af904b63ca604393c295f302a40778707010e2be416e8eef83a61c1c470867716521be437b80f5085640d257cc0ef01521c1c16e80870df22be45d192fb1dde0b5a5d1c2af05ae4bea57cc0ef0152074c360870711c219dc8dd80870df250e48fb82af26a9021e7c180ef0dee1be4794805b010e2be473840879f06021c5cfd26b0151021e07786f70df202a43818f29010e096c738807d15f311b4051857701f1021e57c80a91f060244043824f28e202a407789310dee1c1c37382af0d1a50c4a678daa964f2e7c5938ba29f0702a40778f558e0e04c257cc0a901de1c1c57c4f29815203bc793c70702590f362c48765079a1e32113c70100f2075c1134daba1163f2a6b6c04302612be657c8e7108de3ca409643cd8f0e0f3269ec139066533ce8408cf3097e41d257cc473049e04c2508cd3d0396368a188c311142235b249bc2891b4924ce7bf82891b4d0c4657c8d1e81df03bc05486c70622511479382af0dca3d546d5910f1d9210a438883ad08d624cc3cb89369eab02a407786c70622511479386e503ae2fec7f04f27968210a413d431181de02a418882af1ddf14ec5bfc00f28f50c4607780a90622028c6d686e50a750c4618880a901de1b1c0eb8bfb1bb21c745bf85791dde1b947f04eef8142358c3744b7f815203bc0eb86c717f6376412d871d1dde1b9437391bb0f162dfc8b44eef8d8e028429d80a71ac6376e95286e89bb319ac6ed431181520c4437280ef1b5a2fec0eb86c71fc136b64038dab8d8e075c8dd934b293a525a188c0a901de14ec05183112a5a0eb4388812c8a77333493f945686230284054952d206a0eb4188853b0e2235b66f181031f95358e3398f8495f335dc0878da4863f2be418f94c6997f00441994b7f8d3613448db4a11823604046fc493188ba284229dcd771aa2086469e42dd85ba14ec7e58dad19e514ee08a811b19a90c7e08b8af885bb35dc6d68c9282db376477d8dd902d903be0548e710cee24c40778473049e5482077c93101de0b741d2825c85bb3e0c738416daa3232fa077c0a90e2204c40548e71126203bc0b68b7f0e3a010c33b81d303da1b9c37082dd230a14ec98b807885bb2fec59491bb290a1e2c2688f5482db17dc33b81d30e224f0476486e123761e2c8b4816d08e503be4989483087e36ac6b68d631fa203bc0898ccb0512544a077c931290602a47388dab1ada3f448fb871d087e4f6418f82dd014210ac077853a9adb37646b68f271dde3bec16393d8a3ef0b5c08293d89b5724c4a4180a91ce219dc0e987111d92001c5948dab27b210ac16b80f528e649ec2fd92709f0702a4739c6772a410c7e739831f100a224c9008289242935b66ec91f7197e044c77d4007800e33546bb81151f9524c60548e710cee074ca5082172916) (q (ReplayFast.packedGroup 6 0x283694993e4932f1d8ca7e48ad83a64d1c9a84841a6c22b620bec17d132e041c0898d22905b068c3738b6c87f74acc5ff406f87f601bca37482190820a023ffd4df232a256a3f9c07f17110fd62b1937284673b7c82c82331a2505fe2d985c102fd06be303860515b1060e52f89ee80df46fc03783a507f61e84237944307f60fd40b78dac80df060c1d2806f07ea20b40d785e3950229fc539891514e906be0d78b0b05cf4cac59f41af8382178a037c3fb239601bc1fd917f2886085c1fa94dd028a05bc9a08127026236b4a7f916b08da11bc9af871517322244a2d828080df01bc1fd882d0f423a120c5c14d252639c20c1c3fb239501be41683fb115a1e5410b83f508de0ffc5068c0714822af41d08429177e53cc0aa81f3031602fc185882310421f5c3f987ff035e01bc173818317ea1bac8c385df0bee1ccc6f44a0d8f2e3952456c3a1042e0fec1fa8a0d1d1622b49eb8aa49d17301c55e81c917f922b61c587a108de10a44568e8b0ac20704a7b8abe9d17070455b48ad9486278c4568a1c941b1b9c50691aa9d0b0fa40544e7386e62242738d3c921fd2cce0c28b329cab4d4c5214343a68e0d0a65fccbf23c53946669908c9c7f0e941d08b0a96070e845814e2799a6404265cccb91c4e54149fa4cb99c4e32e410c8cc69c4f3374a828ea49c3f147c15e4dffa37648fa6f4d48f1e05376e107820d0c92442a509ca1314fd0fd61fa9302915b17440c588ad23d5373e3a088530826471a5d1c33729bd1a9e373857905be2e8c3448a07089a1a9a6d8c2a31f9527e600c8e8480df0e5418581f300dd27de0db952c891315749b943b789120edc8c84193a3be47ca0c8c19103251f6e02187da8bc727e44fb8915140906460ac819123b606d419a80dd0c921ca42f14dada64e049a6d5c5b50e8a4cb26c3d159241d36069d993c50e2d02c607e80b088a70a2422948518aa22142695c3491c7d346e176924a8f8308f43e040c58bbe031229ac2030a692756a9294ae91370bb470f481185d641da3b6c65925110666010819886a70f8c1a94115822a27522f1c58b102108ae115889a8a33178c28c41818eda0602685c9bd26c5342632a91969a034b2c7134cf9844a3952070c0ed00f2038213bc76d04ed33ce9669457054d021e0438fd499a71e540434cb38b8628fc3c64ca78aba2912652c6e71b61327e2ad8c1299370a0c6469477193342749ac93e71b0932366c08e51229131c66b882a91d1d314e4ed922514f129de0e08a3892fb0704471475183b2075c1ef897c89e713cc53b47018ea21c0403c4bfb8d3e16525d1c57925092e7e2b185611811273621c89cc969710ec924911494ef1bdc53b8987293904a637c84291d2e1e8437c91a70852342c37e85f1025129de37b8e8b1d991c06380952494c7326c64c8347193d24466c289111ff52146240860b10a128469aa906e932f329464b49339a0a325c2888d14922314447f3485189462142421c4ed12211d7e3b185948ea310dc37e46c38c1a50141c0931a8d8310bc1c446a788da0ada346d2030d1a17f4006898a8d1b480c2fe8de90026262a345c26f1f6d191e755885e81ef18348d7858f027e11fc07b462b964a01ac53b4595a83e05b229dc53b1696298a29dc11d0216045c64644c998e2312408a8c52891f028c175938885f30be408b811d192111ae69583471b0d11061a3901a883b32cc65383470011106643589aa87a7123c88343ad8ebe210a1cfd24d26d10cee7f285111b050c7e9198e4e85f3334c0888d7485ef05748a642f58e764a82171c10f0236323216bc1151a3505b63068774820b143c9d740ef80b227aa054cd01010f021c07780a9020a0b5c0b6926b05e90b5e04380ef020a175403182f7274e4ec416b82e306de3394a9642f7810e03bc08280a905d61a9a16bc08701de04140b6c4731a1211ba082c08701de02a40828245049211cc17a4105810e03bc054816d05ea0b5c0b68105010e03bc0548e71221e4c3c24842d782da0414077808701520b5c17ace71284e1b94a598dac85af39c40319427221e028c97680f90ade0b5c125839f10761c7216bc419224d06c63a584c882db05b416b831f206905b60438247015219dc08280ef00c60b5c403816d0e3a15e40d886e90c8e1b0c88882148363075433b8b290dc2265c8dd81b1083a46e2126cea919e505b67aa80a8820b03bc04382eb02da021c07782f505d607540548105049a090c40386fd0ce61b9419d80a0849b03bc04382f905ea04140ea80a9049a097c33587111d921bf2126c08703aa02a433b81f1900e2ca2082c087020a03ba0b6c2451ce1041617a846e81df041423580ef010e05b49d593a90d2a1a640f887ad1bfe17dca5785b1069d07c6043810508d605b49d5869520664ea20b6c10508d603bc04380a9049a07c45fd871d02da40d43d68dff05ee24ac220899685ef02a4126871d0492091410b805d29e23de43408697235a0a0c3738581096e135c7618b9f0d16198435288970fbe28440e58ba283e303bc054870702da0c4481a416d820a53ac0434105820a03bc23582f702da021c81a93d903e237fa1d5c63d12650bde0b6846b01de021c0ea80a90d2a4ecc108801d0e061c1c18193c3206a3a5433b842682db11ac0778087015204140b6903527b240cca228dff0a76451c15783a504bd) (ReplayFast.packedGroup 6 0x1cc47758d5f1392191a142c50700de090423c89750cae1914398828512f111e61d091a8850b075c0e9879720023e9c1428ee888a3075c0e983f980de4b3412043db802a085400b80630ae90c1e953808a851b00540eb928a83734d3414a40dd87f2022a03cd4790115009e00a806f01ce0eaa011c25d1bca095a00ec0151ae602340a2814b18190056497850700f211f400a8807003a008c01389a1133a20fc453899a804f009c011801d00f2037402c890f038a2ebc47440dd804e01e423e80dd283a0054403801d0c121744764854f0c4e221443d888319465354a5d81b9107e263c80189728373260c801896881bb1bdc03c4027803a156403c854701ba23aa011c28d11b2005403c847922524a8c0458023060e0c14472402380f215940118522803b005400e861b134e01e423c92a3051a2d6c04588d9060a008a00ec015100e274400e88ef134e1954321872f00f211e423e81b913861db446c830d114e26dc2408fe48047005440386550c861cbc800871311c1007649493cf0371005603786550c8601e400a8651004e196423d8023003a3b349c687a10dd251149e583da85770aec937444f87fe13643b041b993b206e448e44018802114422b903688033f3c2278fbe87b701bc12080150c8645744df42bb9f1a48446c24295852a0ae615c808a851b01e42b286fb1d9103de22a8cd281430aec146808b880203dc120808b038a286420082410116071407b80a1242610e45048435122a282a1cfc38d064a0f8c98985a7221909068df80a181ee100431180a10482070c0e0808b143217441cf8a0b28060c8c1ed8a09072205546e7928115050f6e07b8401048207040e1808b073e282c20f818f07ee1da41ed92e109e62864050892d2006067c44d813f254a4a5c50791ec873f03dc2008241038228640e1808b122a5134504424188022a541208a85073e2454543439f952a090454287410722100407b89dd29f615842b1855b0915090620080f713ba0714a26808a81ef028407b8619029a18448e18479048253649708d7310ca159c2b5809f073d15ae2008609014224f45998938873f184423c814d187a0e7ca85456781ee05341208d7310ca176430c94d70c2211e48e180a111ee30f4a85809f073f254458d85c307fe4bba120c0f70802022c0e1839f11f103de2b380f70116023c30e818f2632100430484f30482070c2e480a1151a1f4c09f814b257e15ac3548153151d1f4e20081c30c12090404785df0b9202840bc8dd3034205742f787d30c4e221443d894c8fa710042a98ce7151d187620080f70116070c30484f30ace090405083fd150e1d8ca1594fc8483177c0ac87e7239e09048eb87d3286a04fc1c5893d06a624e22b3c4f3080203dc04581c30c4602842b389451516251c4a087e723de03744a78b5c8acf02842798401107e03dc04581c30c12159c30d861d10e2063c9018cfd027e26d495f8a8f0d52220c09a48718c36100404581c301420ff45438c270f4621c4467461d83121f9c1fe92a48acf100431180a1151a25043f380dd129e2d7a07bd44d09e610042e4860901422a44a2e861d166624f449f80f716be20fc5ae856728ea51cc5b045678142221443d8a3281ef13cca2e80a108021824548861d166605542e4858301ee153c2b385730c4e2d845ae8881237a1d045b340f789e6517405084010c122a4430e8b3301ee1aa445b8a33a6262d9a07bc61b09e610042e480f716cd18762c184010c1218740508b4f0f464d843b18185118e233c439886b09d646d42818a3316a52a468df8a9128ba2a1a548d1bf150a100448a8a949467186c4384a1794be049a47cccd7035223e447b91e492a706a48f24951829a35cc30884792852176430c809f187a479458d859f0352119c230949b19fd253e5ba9360929b0284542931315291a3630d80f68917063c54788f7151623e42458a8c81cf186c2bc88c101ce01ec660868c91af2ff4442485b9c8a4bda200c5070802285c4a8895311ae06248f7943512824da45c08b7b017603742798b871c9e51a442d48d79526100450b80a100d62e3a200ca91129a100454c8a3311ae473c5ab808b129e2d9405083e3071a117c4198837103621ec5c780a1243a4392200ca910116253c5b2840116ae473c4a6ca91129a022a548ca91237e2a4a548c94f16ca2e3c97f944d16ad253e4a7917115260fdc0c780a1254a2e040e48b8e929f022c3f3894d837e2a4a443ccb709d113ce2798507171513ce5aa808b117213cc54889410176253c4a680a1286a47bc06e8b7915b206bc4438b8496ab13cc8df8a9089e72e342798def289a2d54207945d16c537be2798609014251745b1818507d22454a548b5506463822279c1ab0c46022ca0580a100d508a62b284f2834f08a40d348d5838a070c46a4d959d1a0b6473c4d1d8e9a19241c38385077a524a27ac4f50202043c6ca44f59bde046c68e4193832613d25acc15d16b229a272ac2ab1ff51d6636587589c330a5c7b04de9a9021e9c4df4dad8af249f2534c15d14d20dfa695cf1b1f86086411182251d7a33ac9f490569a47153c5ffcb47238a220a5fec87b26252eb6021821a9713523c0db4a5f81be43ba1a5ce1b1a560d2c19e8e18941b02fc5d6487f8bb2113499d946110fd1a2e5fe8bf51356300a0b0d45102c24a4c50680e50d15)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5409d8013028a0e3c037824119820fe400e913109fa02949349189137e1ba48d286410672054a00ec13b07f22bac0a6838f004e01bc00e81d90a8e495c11ac06f03b209043d08c9b0e66038c0628edc803b005409d80131982052c0378241003a09ec93480a3137e08d4290427b827605340a2838f00de09044e789bf04f618fc32783390e6e0a1200ec0150276004c660819b029605141c7806f14be00748c480ab029a1ccc0378241050a0d0c9ad43f9802a04ec009814d06632bac073413b802a067c7e0801323ca05dc03d922b00de35cc9f8838f0e664d441fc912d027618b4446806f04820cc49ad413b80de007ca2b834302750fe6037802104810e3e1fb819f07ee08dea6e846908e601bc1c7947121aa4fc414a83f924d108d631e944d002a2d440a2808d00de008c9348c0d25e508ce1198415046a08dc6764415a3a23afa1fcc0a30835009e01383a1042e01bc9f8842508e25364399824107f21c4c15bc2b726b50fe601383a1042e01bc9f88425233a29a4a6c8733048204b445e802083d72b8c0e48c42818b0eaca564027842e01bc0f5802729ba44d2013c1eb018a009c0378241083e11bc1a293f6818b085c03793f1018907ae1fb80278026085c037802707f2118423381eb04ff00545948a110c7a18fc37c8b4104fe005c10941eb83d6009c1fc8013002a01bc12089bf08ce11845948673004107ae01383f908c201bc9098467042e09043659135090a4d340f581e922a64624890800d0c7a46c410993d5057e21148bd43f9842e01bc1fc848503710fe6037824107f211bc214841487f301bc12082a700de1c4c1fc8b7728ad105620a94772599105603782a704810316239838f08d1009e23182171a9a004c0138177024e052c0a28a5e804f005410b806f08c6105432380c527e2004c1208085276e4794324911b004e0cd41424647802a085c00993bf278a003400b80191731118e00a806f042e4fc40db84630bbe3f642ec80130482191c4df866b01ce1ba2323c21727e206dc2ef8fd90bb21ccc871827f0146049c322c17126a1118e037821727e206dc009824115d6118c32285790e222c6c4df873321c60a12322c0151fb201bc120812d026203440428b9904fe162c0ab89bf0cd638d2231c06f042e4fc40098fd904f6118c33586b5223650a4013446380de26fc120438f88c601bc12092cd054e1b1c3898b77083506661c7839b179502864ad94df21a204dc3ff80a1002a004c0ad80290c9e192432081990c9e190432286e88333005430d81988c8b09cc15a40a1802a004c3ff895b29be04dc0ad8029014209cc153808a8c87085c5c4461d8e6645522d3cea51f8a0cfc7d9457598ee318419f8c748ad703fc6f345679a9215966ce833f1b1913ce6af8e1710be0cfc1a084f28ac7460c69745599eea0cfc7b44547811a281c388825e89e738541448d2488fb0a5c6c1447ba0ba399c1a0902688f316ec4cf43df9cd20d04814435d9a723ebc14d8d8a868701bc896916f066301bc15b8240827701bc89690e3048204ec09b833123c21cdc9ad42f58e664d4215bc2b705360aa47fc42b79b8e0a746c142859dd63a4475c8d9c83b317a4913947082a749446af40259a164692010cd0125aa3a8a00dc2b70115004e142801313520a14009835d0036473c3a8891512c5006e1ae8797050a004c483835d00d625f2009c35d08fa054c1f08013003600841cc813f00b2053448982f50ac9008609f83e103ae07640a6802507be0082012c7631192219c23c8970804311ec702898c8037006c1ae81c3123d006e0eb81d907be004c09f815307c211f41ae89950ec64a3c0a689d2802711f41ae82850cae075c0ec81c50026473c1ef815906865044010801b11e226544e989b926224d842ab89ca80430d740ec81d700260f7c14291cf02b2504432b8343038a11f446d847b12e2259c98893610aae25b200dc35d03b2075c00983df050a473c0ac9411115a0e2c0e289150e82237ca7d93111301004e9a3828502a60d740e183e108fa075c0128013004207540ec801b11aa247c82394291226151c2ac8565068e3da478584f31206232494c85631f6113ce0ea81d91e16075c7b484f328261e1447d82d9205515960128013004207540ec801b1c0a4a3c47f876302ba1b044814559923e075c0e98025002600840ea801b1d1a39e42ac890311924a64751856391fe48f416088fa8ab3075c0e981d509e6504c3c288fb1b2a3b922a3c1d303b24502291d299018d13ce0eb81d9031e3e221a1c6191c99054e1a1813f08a211f41ae81c309e606240a681c50a46263446f85c9257e4c4495286a91312054c4c2452386ba11f42288343038613cc0a6813f0ec653f423c89d3122a25c2279c9030ec604fc0a694fd122513668e4808a891705640a6864b2822534223ec79b06b911ee23c895e86bb075c0ec835d0a0e11ec48c83df08f226444ba88c913ad11ee02c89d688f31d2c0ea81d9087205941c444518ed22c421aec2850a0e26921a5c34b1c390a163d0806f0482195c0eb81d303aa19140ec828508a226c46af847906ba1cc49658f0288a30a14228846103a61144037824103ae004c0ec83f71abe191c1928391132911e60eb81d303aa07644d88d5f06ba39bc73682891a650a16228828508c201bc120865703ae074c009864503b2) (ReplayFast.packedGroup 6 0x26ac09f8c3b11de480a205c507002605741a18c4306122cfc9f7840b29b5008e283830f167e0e8c01145e18a0e06ac86e445b88b6141c1cb8b3f00762f840ae8409002606fc536834327de536c621840b8b8e04fc0b1c3e102c5102628381c30d8a34d40e184090d8a063c06e85e10a0e0f8402c8b3f03ba18d421782030f2a1cec5da832308163b8c99183508e77400c3a5889b1f111b1620480dd0bc205741d1863520061d2c38293430d8a0e644e246c58bc2102421f850723d206ac50390d88bc300ec28381c300b22f82204c1c30811148e0a68e4c8813141c27f43b98f322f82147c1eb15b100ee0e18507051e037427f803b0f2a0a3c1c6840906b206ac21f850707c20c940c280590ec6207422e83b90e7620ac3eb94e30176436406e80c70eca0cd4291812702de3ea21afd265018d00ee1c684090d8a0614192828f07c21d8c40e8c3907721d0c414882b104a205440f87d7118e0d7ca718055059622a41a885e10076086433391768d8b141c14780dd09ff0164603428f838610fc1fe818f00b20e3420483590356141c86c93690e661b145da84ff060a186c97e88bf077a0efc1d3893f1eea0a3c75e46c5831e004c9b48733282610cc823903f028a052c0b78a1689ff01642838c3b0db610fc0d590d907fa063c9b48733188622341c6840907c22ed4182941b0f2a4bf41df8945188203246f393d509fe1b140ce904710ba1e2c4c986eb10a11b16639860089ff0ff40c793690e6617bc2fa80a509fe1b1423e494580261bdc2b7949d130e16fc823919301b24ad249fc8bd0e42528c496493d80260ac48cd846892731e5c0354935a94614aa1dbc4ed0a2a1b541db489b82ba1fdc1c483a3113524be8518d2101fa35f20dec1bd231506060c088b0925b3004295447da2f611f47fc40d58af20354096492b8ce21c62491c69b0275035649180d5089a0b7a06ac92301aa004449585790dce149a495c67703da1ad206ac923019e03542bc81d30052012c16f89298e42149a491c9230af224a438c8253118124a649185790eb2078c494871f27d22302494c1d3019e10543c290d692471ad42bc8d6d2919247e3c9870509091a0e33084bb0d0644ea48ec661097e08aa141c795253a1eb20fec0130835008e0468b5103fa008a0dcc2830371246614189c684ff0a0c13f4161850645b2013c283004d031614180c4804b0a0c01240238506008a045c1610115244e1418cf2921f36b4045475985061d62481d357011523fe84b808a905b20b404548fba5d6022a353c6a7011523e670f808a80df01bc04548f79b0e022a1d5c283075523be652808a91370a0c44d48eb8506346a27ec4fd011523a61418ccc91cf0a0c89048e5986e022a470c2831bc9203e141880e91630a0c45848df8506438a46dc283222d23661418d6491ab0a0c6a348cb8506515a234c469011522f614189ce91770a0c8a942df85be022a456c283263914d61418534913b0a0c495488d850624d20dec2830379222e951808a910f4c9c04548718506239a249c4930115219614192c490932124045485fa812022a422c2832929201e14194768fa75084045476d850649723a8c28327811cde729808a8e5f0a0c9bb472185064d3237ec283258d1bee14192168dd30a0c44e452d850614b2373c28322651b96445808a8dc30a0c89846cb85064492159c2b30115078e0f1808a8d930a0c8ae42b18562022a157c2af01150ab6156808a84e309c4045427584ea022a137c26f011507a614181e883db0a0c0f646c18dc2022a35ac6e70115196e14186e8857b0af404541e583ca022a239c6e501150ad615a808a87fb0a0c1fe426d84da022a139c273011510a621484728cb3334c7c346579c061e146fa44f789ee00a21cfc5cd073d02a61f980a88b8316cc2e085bf25d115662ac8e8c851f0a3c2b2446587a2119232accd3212506e695781b8802b00544a94161802a0582328c015110d039600a80e4831700540c54647802a48ba316c015267d178e00a8dfe832300540c84129802a04a21e9c01507a5167600a8dd8840b00541024547802a548a290c015270913f600a897e89d300545ce4495802a2c02242c015165111ce00a86fc88df00543904469802a4f6a097c015025d118e00a931e884f00542134425802a427a20fc0150929106e00a91ee882b005491043f9802a47921eac01507a90f5e00a9434874300549024327802a0c9a1b5c01506d50e3e00a925a86870054a854331802a4c82196c01506590b9e00a86c885230054a0c4151802a05420b3c01502cd065e00a819684f700542744279802a2a22120c015117508de00a8af0846b005466041d9802a46ea0afc01522d1054e00a90fe8277005432d4029802a00a2073c15f23e20a446384027833e52545b9401d804e0e9400e4027804e027e0098015013e0cc2013c01d0742039c013945d237e04ec53e8b09167a4bfc58a413ba37e517400e801301ce1ccc1d08923004e01bc120813b07e6038c3d09001071601bc120909908c2167413f932f1f4e40bc1d7828b0b562c0a09dc5e302761e5c071413b85ce38fa073c0150bb201bc12080131196254ca149369263a1fd41eb89be803b007411b813a803b005400e807b1632005c09d8013029605340a2838f004e01bc1208b99024e09e40318023139e26fc0738234803b)) (q (ReplayFast.packedGroup 6 0xe9c0d08159019e17bca089375032624c493980eb81d615742a98a5288c710f43b0843a819f1c4c42f812d019e118a3bccea31c720d1c7d8443b8876395a39bd3a3219d18a61b48dda843b43347d38dcb1e9a087468c45a5804627ea268d44926fd11ae12c81b70abd11066c985748787052c11a88d308490bfe39187a680131ad40044213867e414a072d2d10005029672094e705f9022e1e192e280131be400480e50562022c1b4836705f5022e07280a50e521c9c395800901160afc15882b300de0e9c10b878b23721c3c3d587d0840318a46de40a58012039423982b1002601bc23486f123f224f410083a680130394239916f01ca022c15982130e261c1417e813700120ce486883bd1279002600482b104261c14159808b0e260bf407280dd01490bf676b8e61069a4142052d3bd002604dc02080290e5616248ca899f014a0bfc1bb82fc8013039419186c101160acc03784410e221c3c004846b1fde42fc2cd8239045e3ad2235c47322dd1106072832301160acc12f82130e26002438287130f2a039423986c11532022c15882b3002601bc3bc87d122de3fbc117855f04fa48f421b872b127909f630c8333232a00442d2421381ca11cc360820980261be40ec8779297a09f43c540e581ca0824389870708e61b0400981d904250eee00981d92a21084e94c878a81cb082438987110e0e11cc3608a9905620acc009806f04260394102825a81cb01bc15982b115321b04239820901ca1c4ca5e83a681cb084c38987110026141c1dd814d028a052c59a817f285e4fcc2c0848501ca50fa1ddc0130a0e15f409394cb01a208d2109c7130e221c1c9de844102de084c2be856f024a05a417f82fd077605c48d1930a842705bc38987110a0e4eb40a6816902e2134439989650aea54b42d881b71c66084a220c16f00260964102c1d9040a1e2a104c20901160ac43ed881f0f5e11ac41384410f961f743f1870522a2450c39b8e2d290e397a413cfab068e38da3e5c7af0116207c235803704121f6c15884410fc6450c39b8e631cba117408b823125e91cde1a38f6301361f2a220c3e1121a110439b47af8566022c40f82090fb60afc1588d431d0e3a6c710809b104e3b6422e87cb022e1eba413c7050fa1207e104881d829a1cca3edc9050e1e1c0c23995108bc3045c9c0459b8e1e1c0c009859d0a0e54b229cc7d729350826159808b0d820afc158801300de1be48aa84690b3617843e887ab042e14e410483a68fa3350c7438e9b1da63b5404d8cbc8f5736f47f78629822e0c6c402894b121a42d22f0ceeb0ab23b5c2b285e1013600dc08b87ab063517861168231209d166e37c80130a0e1c3c2ce8691217e52f41d38b832a59157e3a1855f00462c849b08b0e8abf29f49b08a748ab73e3c2cd8f9c87131d2c1c4443b9d960d1c80944239dae40741a38e6081b72cc45958b3b108e2cda060cc830c01022e03780c101161ad454c858a81170304045802301b6071454c86b513d103ae35a80df94b6155c52840c18df2153c00980c101be43ec92f80eb0bde17f4076d2b50341037e06f85530ac2022c01180db153227aa06fc0df08e61b0428380db0116037403784fb0df2004c0ec843b14da1e4c9d08765127a28d206fc06f0a9e1be428380c10aaa022c01180dd01be497c89c85fb157a2b9ca5f88c9155d037e54c85e08183022c01180db0a9e141c06f80c10abe155456984231859030606d808b0a0e037c03784fb14ae15440c480c114c9037e01185610aa6157452989e701da2502045c0db0a0e01bc06f808b098b18a42b08ca68117037c03785070df2036c23986c10a9e1b543eb808b149a155460e913927fe2b22045c06f0a9e15842a98607149243ec92f80bb09d601bc89c89e500260f8406e8a390ec6483446387d124da538c2c18a2d0a4a148404540df80de141c06d86b5182e291c5cf855b182644e40e08ac281b7141c03780df098a036c35a8c1681b7037c262854f0a0e008c06d86b515b513162a78c810a9e01bc06f84c50046036c2838ad30aa251b42f044c58a9e141c03784c528da10aa262c0df0df2153c158806f0d821f5c2838c25098a072456447d780261e5438e838f0eca545a06fc7d70aba154c2a7850700de037ca368aeb0855037e06d8023025a04c406f808f159d1f5e2a780db0d6a1f5c575812d159a037c2ab8ad68faf1ad40378023127230623bcc1d926891d0e2838a7f00462c8a362c13113e917862838adf004630722c5c50715b6008c60b44fb8a0e27bc0118a4c88b7502c2928ac70382308221fc3c111bd102e88d821488130e341cc8ab08047070c011440591ca23021ddc0130b1617d42fc80ab046a1f6c2799351137a006a01dd1a309f6267a011c05908b6141c01d8be108120614202801307c205742f083431886008c205843f0e661d8c36283bb0a0e2ed41d48aeb1fba3f0c61a836f1e060b647fe87850dee1a9c620884318751b16283801300762f840ae85e10686310c21f860d08121d8c39980230b06116c0c28405075218841f0882b104e209443a8835118e117c3bc87950d4e360c2848c3a887f10241d4843f07f9102e01185e10a0e00ec5f08409080a004c0ae83430e6610dc7ee40238a0e004c01d8be102ba17841a18c4308120f8422e840b176a008c3b187a3119e21ac5758c3523fa) (ReplayFast.packedGroup 6 0x1a7435a80130a0e01bc06e819b033a05340a2814b285e13942d3871326724ca4525843d0bea18b406080e50982170c09084c88b8703ac52b40e5988a312c0728c488b4f05ac0b98d790f1514e612f816f019d11963eb804d0cc60ac41248f5f1b063ff4781821f08ca1f749bf421d84be033c10e837385620acc29c421d8492087412f804d0d3a033c159806f0e3a15bc2be85f7042e0e9c0b781731ce509263eb8473002613a210ec04d0cc6087435a8473019e0dcc2be90eb04921f8c8a187d701f60ac47af8d83013600dc0574373809a1a742d3871c843b0134118825f0fae1a7406784730d820ac4159801300de169c2e181310e0e15bc2be821d06e609e410243738a0e54b41d38c8902e60dca10ec507043a096ca9645c38b86169c02687d70d3a11cc009812509d21c722e1c0cf0c2a097a2d3c2b3019e0ac442f816f04bd14e60b7885e84bf1f5c026866305620acc77585650ab208c401b937f01361f8c8a19179019e0acc026869d0a72097c12c87d702d205c415985750026194c2ccd15508d114e61598009009a1f5c77585650562156404d866304624dfc3ee915118d21f9443c86b50026141c037952d0fb62594389870522aa11a434086a52176046c2ae89fc8077097c049803a879f1ccc2cb911b137a0f3c10a816b0f6d00ee009805d29de00ec0a8440b8e261c1479e8d5701ca3cd2194cf131df23c440728d4e84cb05bc12d41cb8cc6225444b83d10fbe072c9bf90cf0492354c6b380010d0a5302124c1cb26fe35ea107c55b036d01360678009056601bc132804d041e085c12489bd0652102c7a88ce9045a3362205d11b27550ca623783288493102c10b8c851fea0d84117832902e23442107c265009a0024158850700de083c2058f9d1fea370c82b8539216a1c1c38990c3218e4e04163811326d60924688453984ca01341078dc31fea0ac47ce84730026046c9c084e92185102e19f9022841f099402680cf0d6a0ac4895820f09a20cfc6c490171f5a3d94205809b03961c1c3ee8a6f204113467de90451b2e3dc40e5809b01ca1f7482791510e0e31a482a440ba036362480b80e51f59019e009806700ba097c23786531c861c8c234420f937a099402680cf0026083c205806900ce081c23487230b8a11be2cb87328817002413289bd081616d42e183752651102e13284730012102c1e7c01306de499448f4327a39e102a107c9bd001201bc193820f22360842193c5b50651083e239873100ba018c35a912b00121924392820f06de46e435a8009056204ac1938ddd0a761b12193c4e31fd235fc7f1897b19b1013623986c100120acc009806f0e061c3c3488469009a0c9c2cd85a72002092c2de949b120a1ccca448210864f1a440098326809b004c34884690e1e1c0c23986c100120134193c217041e11bc8aa87250f150136009869108d2162438780cf0d820024159806f0b3601344b2824b042705cc194404d80de1b042cd86910e1e1c4406786b50012004c895821304961ccca4d93ab0422166402691fb002e0c9a109c8270426407a132c0cf0d820ac4159806f079e0994381870f09a2166c3eb8538904f209c19f8d8f01ca4062413d04d01ca367a3ebc733029a033a29cc96502de0872268c4d10e1e1c0c2a780cf0d820acc0378217043208b429c8f1b0d1e3d3229cc2170a7232e40b78f1c8a73153c29c44d189a219a610b870f0e06153c06786c1056601bc3348eeb20021a3e3eb94ad074e17dc347817327bd19a610b854f0a72169c0b78cb889a31c3c38180cf0d6a1b04158806f0b363d847828fff2002119489587dd03963f9a132c3cf019e1ad415884d11f5a35fc7ad833f1fea3ef48958fe30cd2143413282b30ab513461e780cf0d6a0acc2688f091aaa0cfc7a18f1522563ccc072855b82de2242268c3cf019e11cc35a82b10432209c08d80e50ab60b0418d88051002252c8a884d081cb046c28680e50395209e10c80cf0d6a0ac46b582c11b8644ac6d992bd0fba11946e0870510610f3e158882b079e35fc6dc8d550e26209c418c8291b8920ae00482b10a0e01bc38887030e1e20ac4188ef11e7a210c79f48318e1e1c0c38880cf0d6a1b04158806f0432166c85f90bd1f3244ac23290a50fba4af2415c5071dfa3d647f6911f1fe10f3e158882b1fd23bfc7ad870701363fcc16c86870d7a20c41e74843858e1eb2415c2b110563cec77987070e263d047a282c7105120ae1588219104e20a441590b71f3e1c1c04d811726f64312415c7130e0a3e549c590b290530024283806f0f59209e16082cd1f2a1c1c7cd481f897619845c947db95fe2c8a2d2c113015d10762d28109083a1f2e0878103191d0426084892e8b4b298c16bcd2102420b5a2cec5a513b5033e067873308e649943d3806f01ba1ad4004801323c2062ca688a3f19661c1480741938e061c3c2ce40cf81ba004c03782b322aa11a423986c103b213a49a8838b0ef21ad400492990f2646e43c584230f2a1c3c09180cf08c60dbc34d85b3095e12ac89f819307461ebe28387cb00461ebc53f830915411f2e28383e127f62c7c215876315b230245fd8c188f5f008c3d58a7b06122a7a3d5c55d0aa62b3a0c9c06f01d613ea067c2b30ef201bc00984730d82076494c91b90846048c274878b22aa11a49a886b50562141c8ed92ad0312))) (q (q (ReplayFast.packedGroup 6 0x152a0b2c1e30579042608481df0f96059464e410982120b5a105c8cb055d081e6dd82a11af90816364948d1255080602987c70d7d072e71883411ed506d6a5186110e6505ae6c783411a61059685182e28237093c47340e581ca0bbc175837e81cb5094a19899e81b71cbc09640cf8a1e046c00187c90f9a226431c8a5c80770e2c2b3884f019e00ec806833f1f62045c333822d006e115c19540cf867e0e2c7d8829b0ac9029680a8e5906824102004c009007611cc360801301ba0294a4991950e56121438294b4814b004c242870503b251f2033c1651a79002601d806f014a0d9c1d3803b014a0d9c15986b5077a1bc4393806f002611cc36081d90e5646e400480c100ce0ac410b825b019e1c14049808d01b603940b5817b9ffa3d7c16c8f0282d7141c593816b01d624c20b5c1191b05039615982b100ce00ec05286f10e4e004c23986c103b21cac8dc8217019e1c1406d812305660ac4033806f00760ef400480c1014a1bc439383670d6a09f4a84801308e61b040ec872b237200445898217019e1c1412d808d01b6024c283893101ca03ac59340e58e0a0484072816a82433bd41668fa481d728744648a1a81cb0b1c160840a81b71f447f7820121760b1c7cb40cf801200ec1de801308e61b040ec80a50de21cac8dc806f06ce10f469e808b0c9254241b581b5140e5402052c00900760ef406080670566096405240c186ee4b72052c03b2662004c23986c103b20ef46c9806f00ce1ad400482b30a0e03040db80a52a5a52e48008137033a066c8ca90f1239a46e488890bf0a82048c096859c81830ddc6ed40a581821dfc382879500de00ec1de83ff06461ad428383e1014a033c5878b25163a2c8c59080db0722181c9b09441027e2c14a548561255a061462940cf87320e3406792431619036e58789971641033e01183991501029635a8473018200ec1de806f001228fc06d87130f2a019c15882b301d6029423580cf0e85036e9618d0317224402067c6b509a20ca40e58b490aba12ec57e8fb905823dba052c50705660ac43ca806701d600ec1de806f001228fc060877f0e0a1c4c35a9243031225049bc80a5017606840bd8177282217bc2d9806d245a1514268832901b6072c5a485570aba2cba060c03b266250a2033c70f0e0600ec23986c1002607640bf878b009b17c43959118807711cc36080130182076401d87030e1e1a440af878a80770acc00480c10242033c2398249009a26f4033911b0f4e1ccc9328211201e165c01d404d85660ac4026812101ca0924009855922aa0814340846881d703ac75b42059dca0b1c35e86ed11564584634809b1a9105ae1638ee48243048407280c1009a033c15882b30026162457a816f188e314423481130d2a1a4462f8c4f2701048606080cf002605ac23982ff0182033c00483ce81cb081415986b5019e013469b80e51d4a1c4c74d870f1d3a1c14750812118b60304009816ba2aa11a40b581730ca5081615986b5019e013469b80e51d4a1c4c74d870f1d3a1c147508121018211cc00482ff079d04867498eeb22563a6401c850d0d060e6c35040e5809a0acc69b82b11cfa026c06786b501ca1c0c3838e9d1d360484775912b1d32198425d850d0905048607280c1019e11cc3608009002607641e784e881cb1e5402682b30182033c23986c10012004c03780e5024207643c5820502be081c1938ea28243316c10940e585663bac3ca84730d820eea060c04d0d820ac4159806f01821c44106820b170619a4037800901821c0c15982b1009a033c38786c1041a082c072821d0e222e0c06e850706120c2c3128a4d17d604c4783816902422f2210ec5070f59083638787030b36352c7478ea50bc23b9a105c0c10e220134159820b0cd23a6a105c21701821c3c38180cf009a1ad436082b1056601bc106820b1a95083638787030e221a3a105ce8f1dce32e408b809b18d232ec3fd8ed1228600e405740c18566030410581b68183013406082b31a8a3a7408b8e7705623a24160882927023b7c3828eda84170acc2ad80ce82ff0764a4e40e59d7e39ec6a58e8f1d4a3b9c08b82212701030606083590d3a013406784730d82002415882b30026141c037817f02d605bc1d188912a5a082c389870506e607641c492ad103a1dfc0729155033606740a2814b0a9614fc34d8468841739ec6a58e8f1d4a1a14160811722ea07da0bfc0c102ba04860678013070a34743a384688183033c40e80c081d73a0475f8e931a761c1404d8cbd1d750306283806f0566033c34e820f00d20964a96804d08e61b040098eeb12ca1c4c3828ed703b24554234869b096612bc25585b302fe141c03786b5163e54b4020809500461ad423990eb0012004c03780dd266e09e420487ae80d309941d3404d856601bc026869d04be14e4034825b074e1f5c00985990566013434e853900d2096c283806f1122097ca9680cf02e6002410e84650fb61f5c3a680c1095e473c072c59d01ea14ea060c69b0e0a1c1c37a8dcb217e139c08b80ea80d3097c067800902d605cc0608069041a4e74108837506de1a646bc94b480d3030412f80cf02e605ac3eb801300d203941ba820b1af21cb423440e580de0e9a060c7d70026030410385988183097c067816b0746002410a869702e61a646bc8695042e14e410e87d7009a) (ReplayFast.packedGroup 6 0x108c3bc80dd050253d41a78941083a1a6c2ce822f0d7903ae00880eb0c8e06d447085170ca60a8c387847a81d71c3c06f8329056e19b451292650e661fd448283fd0c32504c45840df802201bc23383f70e1e037c1948285053a1b843368a2524ca267a06fc70f08ce01bc00881b511c21a3a008c7a10021013630d892c8023013406f83c1077a1c54384870f24c24d3c00882050651037e1fe804c811745ec23e861522c50136026871522e60872026c04d01ba1c241bc87150012022c06f8925025a04c47ec925327d20cd4a49801b253248f4a7a40df8116013406e870906f2364c06f80eb0e52134c92940eb9b260cd419c874b09a627e206fd0fd02ee494ca49408b8e2a281c00982910e12037412580df0312490c72483350116193ca7a40df8a0e1c2406e801305221a5412580c10d6601348b994290e2a1e5421e84fb01d6047c1a986d3284a0bf460a898b0a920b1c06f40eb8e12037400982910d2a092c060804d0012022c075835304ad092e54c94bf0ad6008c4f1832713c1047e8b994290a4a0024191894109f6092c09f811f03b60ca2125c04d0012092c00d42c781de1312125d3e902ed022e38480dd00260a4434a80c122e650a429286b3009a002419187950d3a022c27d80eb04ae076c25c811f87c20d5494f92be81d74fa42f58b1681171a5406094290a4a0ffc9219195066615ac87b8011146e4c0482580eb27f901368b994290a0e1c2438a80dd0f2a004c34e838b009a0e9c045833506661acc12a824b0522193c008862f0d2a08b41ff86991c922a6409894f5023e159429280eb14b2298441f8a6c81d70f8407594170243048416382c11e951a66a1486ff023f1a647f7811f19b51bfe09884fb0ad6149401189e713d251044f8404d8e1203741b3804d0d291bd64b5850d1fad1b4e6c98137033606748788601297e50921bcc1391a7a0de487894b48d8b054c0d046bd9a923b947708ecf0cca0412350c2ff16e106062dd81808d3732a46704699824604746864697a226006a1bcc3791a791a563c994b5169901c601680708b4b00b42d2468f88f6145c15186538ca63f0a312c1b50c4a11f214ec29d1c2d1a0e3aa8889256d19a684e8669054606d48654669836a372a331c799259d131e5618ac1158e20fc564435d80260efc91f84850b6a11a4399429d853a388c2638d3905460d04693429d85360a746cc833f06b9194e71c83411f6118960da861522c61892323c251117518960da917a8c2b0a247d045fb8ad6473c4f245eb81460ca2113c2270f15060e86c91ed030506061df83c1078e06022e1c3ff296a1d822d9c11d06e5169e5f581c1156513e627c8d7c8ad7141c2b5459ba71a1c5a2b5ca4f149a28b44478741026a1e5c2e889150eae28e445b818f194615ac06e94652406291a2ccc3bf0909165e8d992b68ad704d40cf42e3a9ba0b8a2b2d1cf145a293c51c89151499158e5278135826a05342924135827e46bc64a88cd149a47d481a89211c0a28e4516813509b2291c2a98ba7149104d67028a2d235e3254466892114721aa4441886d103218241f9923913f64a5c5d3813481df03bc2a9942280eb26b468c90b100ea431a2add20722bd13d627a8ba28ab317ec9ba815e81df03bc53340818052020446985d9093915460df81c514fd0e5e2f786d2833306641cb8399071a2c320ccc199164a0e445824541954e07045e4453f8a0e436229ccb9f27b9103e446878e870b0e145e08acb081e2f2a234c641289d0e165e08bec86970d2c70d4327919227c20b6c16d0a4909fe2fc825f91a6054a0ebc15d070a437a09aca49026a29120e8c6cd0e2d041e6518d0680a30b142db810700a24b5c3fd41cf8cca14449e6416182c201bc0e783f7100e0744230846703ae01bca5e83a504fd07460b081cf07ee01bc92b8806839f01bc0e781610d8e358c32d41cf82c21b1c234806e82c30584037825f064d07360e681cf03a23bb2193c19f02c301bc1fb8161064e19dc2f481b50e421b2400883a50672149e71785630a2e0a247d883411f85145e28b8d9c864f01bc19380208a2f34bc1a08d8c854b145c75982a5053e3a4a28bcd751b220a6469d44f99f960a9474d44f592b604dca6f44e5a5a6372a268ccd3213113267be89371f9512ce260822a895f283455080c315bd12ae58c823480eb12fc4aa803300e9102e438840b12690b8e30d82e283db19dc02381ec891b4fe46e5446b8d8e11a633b865a88cb15ac6c1440b96fe23a21e9c0871caa36121e7c845033d0f36388827c87771bfc38b439b814623a21c4ce4b11010e1627c85850bae51445fc874707a60e3c3b9437f885e1cea1bad4ed0569007600e904686e700cc48e436b8aa242ba012c02500110d4e48c82ac865326fc00d4327915a002215ad2cd05690bfe1b692b0810b021403d82e382a606920c8c3d704f231340ac90d70c8e0d9c0cf83bd03210b6600988c285af0a2c2f542bd844a52c2159c74507990ac617991d4854f08bca6442a1871a0d4a07ec869091a21a442a886310b21204305851701fa393a13ec2a7057903265518a6713e20324514426587c6290a040c081247600a212fc295108a4b32124c2df22ae124a116c6b50a4d08863738928843b08746c181231b79087608c81171fdd084e27a8d751bc2040c7dd420d80b60a320efd0fb13f2)) (q (ReplayFast.packedGroup 6 0x308c035845a80bf05742c2814d0c32184457685d906864f7c0a783a302f2017c267411f87fa0574009850715922b2c55986090ba22bbc467912326e2153c0e78ac70b0a50a40a686190c22176408f93df2236053c0bc81d71365073e5658507159217443048aef119e448c9b8854f10d616344cb91b5027e11fc11684c7158639d42b085fa8247086428380110f2a073c2c6860d0e6608841fe82090496084c3c286f90ec23f74091856b00d64fec5648915154d088628383e101ba08845648acb154e0e443a08e050b561e9409f86d50db611fc0268ac284431da40c780dd0c1a160c28383e10c4208844d18c25179207242e683910e82214c0aa858b25b216ac3d288b5116e186c3ea81430db21b5c4378ca3183a128c25383ad0ee9088606e85c9044e14fc1108c19107e519460888cf1e32448ca3a8c1e844315e445f82210c5606641d38998844f01ac14e41cf8a0e073c0c7822726d22b1c6118939053b07042b54227a6d230820e7c507039e2fac5648c2525fe2f220e7c609039e092c113854f023e0a745538bc5127215842b5429d8a0e24549fd85a70ad5092e5f68acb16662f2a113c60907c217443138883110a328c43d931b24c62eda10cc50700221e5490991cf0fce1dfc3c283fd0342084c10481cf18410826283820917d630945e487a307024c4a109c00927d908269b08b4717da235c5db41cf98462fa448a8bc68343062424589ba83170c741404183a246205a0bdc1130f7a01da0adc08d11cd032e1e0835281032b940118c22807b0264065403b8102002400880dd0336006c01d866d2206499411394250fc100ee283806f02f6056c04080dd0012004400985671dd6045c22e9035007a00ec77080610d4e2bac24c94310a223b3a01ecebd00de141c0bd815b1dd6159c08b903508ba002400d905d006e199c195821704323c6c3488927007a1a2433794310a22412a0bdc15b0102004440e896482b7037404094930e5619046c99195033a066c00880130c0204f43809424827b002400d413997aa3082040c011010252e4283806f26a2037ca5e87ad0e96037400980eb0ece0a448788019003e04e49d38281070e1e1c090c12102f503ae0378507002252f406e800922221c2c377801b29ea04b4072c21d2069037e06e800900220cd419986410c9e007c104828100350206336800900220374a5b92650e66241430c878b0df2218400d403da2aa4d44009815f030604ea008c0eb007a002406e80df00221c545758a07289604c409683a71fb24a649f4923d29ea006a008c03d0022004c0308081027a03940ce8b5103de0bd209ec03d0102004c03080110e661c54503813103de1912072c03d0102004c075800925ca054c0d0823501ca4fa42f58715025903968ff803c8103052c7e040618c320fe42ec8cb517e500f607280eb0e6617640a680610e2a186401e92650012004c04085fd03162db42cf83a08103039407587330c22053403080df0e6a1c2480787150c3224143fa803d24ca289400480dd0022004c300813d02b61a5c00d828105de48f41258213083a066404480811975056e308861900264fa443f804b229e1acc980815b09ed047e30c82fc80c3037c07580e50e2a1ccc30c80dd05fa0394075873301be1764308814d0e6a1c248078715007a499400480dd002232ec0bc90f3147e0944125801b00c21072072c0eb01ba037c008879507c21a74072838b0e2a50a408f829d0a4a18140e78135239e0e9c12882550d660b1c3aa86830e7222dc09f8ca308461a6c25e892114750b1e5218a59132e20fc09f90f714c10a76075850701ca0e2c06e879507c21a745208a6d0ec61654a148524839f28e43af8a4e826b008c28383e121b21d7c4f140e5807a03ac06f80110f2a004c34e80e522aa1c543848135039e0a7409d86810d221ab47058eeb0ace3c6c0a581170012037419382c720ba1ae48304327833a43ac24e82fd8c964aa2163c2c720b6095c82442c7859a1bb4455887712922004001831b0dea2e0a14ec0eb026a1c2401e800900221adc3b38fd90306085c12393e9055a0be4a0690eb053a353c6488d9b278e358214ec29d04ae3efc82d85e11ee50a767dc8f6f0bc2412212bc6650a22081636e91450005073e008915501ca00f40098205039e04ea102c01101d64d4428b82ad1c5e194c004847b0e121a4435681ef089a00ac825851103ce114c42641cf81d600449a882ad0e1200242d78397180104d6008915501d6002400984b7071e1acc3b381cf26a211ec156844d0269073e07580111c16060e004857500361b444cf41359c5e145c0e7904a81cb004406f80e527d205dc00880df01ca4fa402381ef048e146c082811f8e2a0872082ca370ad5039628393511dd6159c08b84570ac500f601e867101d60024009814501ca1c54098812d0bd608da072c66d285200f40088671023e3bac2b381170a4a15d40758009003619bc32e80dd01be1e5438a8709045a1ac407281991d7a41748309051006e0412072c145029604fc0098507248e039486c95070306152c0778134823f00f40cd813f0cda037c3ca85070d3a0e2c38a86b1074e4734a14944b043a149427d868321b100f6337866d0ce218fc075800901ba037c00893510e2a1c2435786b1074e006c08f94f5025a00f208fd299247900f601e80090036) (q (ReplayFast.packedGroup 6 0x2dc491f404d801e080c31a81d101ba003c93f804c83e31b342f141dd8026003c28381f083a303740ee83c1077e003c283840f24fe23ac3d6806903a1080e00780dd09ca40020eec3bf0026003c1d386b10909074621d8779059204d20e7c5a90ad5064606e861900de003c0a685d91d3e50a46d5846906bd05e6009800f0b35058e0e88294829f1cbc9cf41438cd20f4a0a0c3ab0cb6057c377878a826b39e471483471e1504be01c809b04d614446574123801e10f43b090a0814b003c052411f8dc61212083c04310c903fe7ac82931af903e630d81a52666063410540cb836a032c347400f8f42003a06dc0db0e31032e065862481df44742b691e0817b330c3d88126810351843b8800d0c920842026c3c9078221c49a88575133d00762dc85891245004657c8c16801f047c00980110f2a003c9098159239e2a648cf877f0f0a0ff40d08009003a013404089150ba2484c1ff83e1017a2e543048aef119e23440e29123107214943138ee30a9e281c58440bd801202f2040c081177a0714515841b07ae2eeca208bb881030e643a093ed29f50136009804d180a0714521841b07ae0fea026c6090012484c1ff804d01022f7c05ed3ed26c1020659681071069013638c854f128202ec009936117660c342928191025e106c1eb85c7187e2104619937109da0e2200ed21307fe004c283801d009a0c340408c07188629b43d1841b07ae233c61d8419186902064a080bb01022f745df8a350c1a04bc20d83d715de2f6c5eb831f17a502061cc93a10e82064420d83d70b8e1d5c45b86a911921a2a026c507176a2e6c4648b96803b141c00e8be1180e310c5968af726c9007628383e10732117c4198835106e206c651887b243a00745ee9365177d007628387412626439c601400f8a0e047c01180110f2a003c5738399003a13ec04083fd062602f455780ef080e2a84a0985b50e8a013409f814d25b22b8a026c50700462b9c3a0839907c2513c57185ab0f4a1b5436d847f009a162a077c3990046141c1f0910d283617342e986db15c62b4c1b2858a817b0ff40c784fb0a0e080c5d3837f01ea12bc1e0832f1bd2379a040c50700462b9c00480dd157a2324557808102462b8c2e6860d26ca073c0b140818a0e008c57388c9155e004c56d808100be07aa040c50700462b9c1cc8adb29aa233443d8755119e21ac46388590c1e1d8c48d891707c2160c2e681630d86163c8e08141028616b439f873d08fe198456985df0ee62b7c30f875b0aaa13b40c380bd01fe14cc3d986b90a310076283802315ce0e6400983e10f2a007406e8aeb157a2b4c3b188c90ba62abc02f8ae302c6165409f869f02f2536c509401d8a0e008c57383990f2a0ff4040801d2005020628383fd031e4da45718ae707c22abc0ee85ab0db62b6a00ec3fd031e4da4399850700462b9c1cc870d0f021be437b86f315420c147e18c7313da04c2007c11f002600740ae808106861ccc00783fd031e47a4801837f029e1c141e09030801f047c00e808102ba004c1a1802300221e5400480dd15d604d400d80f9121e003c07787330022082485340f98e1a11b4096400f95d6243c9b78499260248b494c800d001e049c91e80f88413002439980fb023e008c00887951d9e3f946da890d0462115c22587e32096426c8a183a30f0a000c2af936f0f5504d60048733004600443ca9157055a0b7c0778fe51b6a429c7c8844b013632f484d8785215903be30492c925be0e642e88aef119e2334891887b26e21d542a784bb0e322b3437b87aa8103007401180110f2a020406e818f040610bc5d3837f01ea0f0400981c500be277c39983051bce3f7416d8f5e8103182401180130a0e0ff429f8399038a017c4f1940b15de04d49b088cf0a9e21ac8da847f097608b44f395070bbe1dcc077401d8a0e008c3ca801d010243640adc1c513c224544f140818046503c0c780dd00461024040850726d2436430d84090e82502c904925481031824011850707c2436c2e88741038a4c1ca83401d8046102400883e10f2a082406e818f26d2084c0ee801d01022b7441f946502b62b5200ec6090ba21d0493194fb25f222dc36d86a915b246d4702813f003a22bca098acd153e12ec2038305282d077639983e102f222fc45e83a71b3a3af40ee82a901c616ac53e42138e6600443ca8ab1155a084c5558179117e22f41d3836114e5084ea2094651552056e46785df011e21ac0ad42098046102430483fd00122bac10985d104122aa45528aef119e2334891887b26e211dc2a78a0714e5084e004802308120f841c28abf1e9e341c46388cd104a20541da835104c2076c00d42098e822454a7d8ab50a9e155c38c86f71571075e1fe800882f3186c90185fd031e49620add2bf236a04fc23f94a68247004c02f411f8432004c091805f0e66047c06e818f0406400c8f48ba706fe1c141e09031029e2e8407a8ddf1bce0a2c706414f82b604c208fc0130246017c10c83e10f2a0ff4004811f0c42053c2c1860d03ae05e403593fb15d61d8c98d818526c2304446388730aba13ac2788c1883af1834004850707c22fac61281c90ec64c6c2e6858b21c2073e467813f10d62314026417987fa1e5453b860d0b06188428383e10ec64c6c0c29361118e233c0e088730a9e21ac8da847f0a0608b4a83414f8a0e) (ReplayFast.packedGroup 6 0x38ec7348e2b03171aec0c0915b1c79061e4098181813616920bacd851ff63f7c04d82d5276904d602981f503f60b047fb4123832214041ac81230005029e1fe806981ba02cc03485e9014d01a603480dd003e003c71890b91c7501a609a873300d105be002800f19da0d04671413d801e41341a09018826f003c82c8341204904d630c813f208501a600f800f1f4e01a406e4123a99a07ea04ec09b005a32b41354051813a0142075cd9f19da044c7e240b7800a007c0078cd1052e3452036cb7d107648d2002c06d000a007c0078c5518ae35c46cf80b700864fa46c281291b8a08ec0048dc901ce356c1229461091a038a073c65f0d7608ec1608685033a0b5c9da826709de061c3079398816f0014036800f1b3e007c6a5834d067e372c6988d8f026e43d499880e701b901b6002816f001e01b46e540b3803e003c646813c80db004c39981750b0a513c30c8cb523c21c8c12f405780b62a5a00dc01f00350016002801f027a001400f800f19190016021800528c204a4004800f219600140219461001e400402b8043025200143f6865d022e01b4288800f000a11340219461216101b635d820480af010c0029461003e003c7d34005808604a400493e900da007c0078217049e091407580b71f3e31ac6368fa31ec23bdc32f8685022e115c19088051006226444989490d461a941c887530e9e4864000800500ae1294059886f0a1e144497340b7849e03ac1228217008604a400493e9001e02dc7fb8f051ff61a1435d81230cbe04d436e889f114622941e8889922861a8c1c89219000244da094d48d014d02de09482c10512002404d824f01d6085c9f4800f0a0e060486092310d0a383c0ce826918d218cc86480b70a02062c4bb81250a7a160425b86a5112a21e41e8880b033506763fc9151112620040cdc1f7071a0c6205bc685016e0c642188805072222640d340b787320e3405b81a6831700249f4800f0a024df438f418182520b04144824f01d6091410b93e9001e048c9c187f90ffa4544449863910020c641c681f70c6204d480241298512002412780eb048a085c9f4800f1e8a3d2432f86bb024604d436e8639101604a209ac6bb052e1404287915926fa12dc85b8f3f057a3fc2094c11708ae0c82091d3e9052e003c10b824502463f9c8548f390cbe4e0c16087f922a2226440081a707320c62091c29702371aec332854281d7007c0078fc51eee0a24004801b20be010c9f4905901d61fb4226863d209a079c16082bf27563c72075d05f0cbe1aec10b82451e3a1a1415e82d7096e14048ac906681bf002400f800f21963e9c6e590b10d76045c12b40a7803e003c03ac6691ff638646c240699b9601361449000803f013406e801e807700e4243913d015d007e03a801f0076037c0539368806f00dc39b403b809a002400782ad00761c5c00f861900ea5094159817900d219e43084069a852007e03a9425009a0ab4004806f001e141c399811b0f5a007c034935108823bac01d819b033a267c38b882128661e1c37980170fee085409140698236007c026806f0e6601d415680090026003c06f8017014603ac09483a70522250438b846322fa01a2094c0eb00ea141c026806f0236037c05180170e66007c3d6800f0e9604a4091836f0f220e8c9ce41238246375c16682c91c221e1c70341298e660134156806f0a0e1de40b78465024e40d2091c2d3059e0b2c79787871e9503ae03a8507009a01bc08d80df0146007c3d68733284a003c09181b101d631cc62c82cb18c503ae3998013009a003c88884e90cba028c1568009133e1a5c0758779026a186c38f867f0596350453182a71ba1048e06f80a3284a0134156806f001e2504063847908c5037ea12804d001201bc0078cdf05021c5c4ea85f70d9e0e9c4cf878b04aa2dc200fc04d00ea0ab4004800f1b26062c09185f10252060400f8cdf0e2e275406f4181801e4d3c0e84129809a01d46c9850700de062c09185f1055a0024007803b0e2e337c00f8333269e1e341bb825913ed046e3998075009a0ab4007811b025206740c094b8825304a40c5c0a70315060600785f10302193c3948281003e0746a84878c8303003c19a86f106da1e32094c00f009a3224091d425104218043b286e48237003c02682ad0e66322403a800900de45044b2819b033a2084051894102de048c7c590cb1b963ba470983a30b0e157a03ac00f297a01d40268271001201bc009800f074e4a7414886f90f161ac40ec40cb8e662414a4d83a70c2205742668f6680eb0134156803b009a0024007929c809b04a402681b500ea004c00785070236326406583bf0c6a48fc87c852d0e921d14366813b0cda083c03482592a5904a603a83fd009a003c1ae411b8026003c33985990789013603a804d07f9032e1fe807580ea0fdc94181610026003c371842880eb0fdc00780cb00ea118408d842105e210fc142868f11c21c5a08dc6fb101e0a12065c3f70e661fd40948df680eb003c23883f7056e0e9449d404d8026003c283804d055a528c06585010236238445e85e90c36102c93382bf046a013c03f81ff050601d208dc0cb078e480a065c04d055a11ac08d80cb033a013415688e108d60f241df800f0301046e02682ad08d60f241df800f0c8e046c0ce8181a47e4a740c0411b809a0ab408d83bf001e))))) (q (q (q (ReplayFast.packedGroup 6 0x43f401b9157248900ee00d806f0046473c00583a704a207940bc4037801601bc009800f166a0be43c5819903ca13a2012c023029a43da011c01b0046186406e806f0026003c0a6805f253236ac06340238036008c283800500de0374005800f0e6600dc31e81e50cfa19c4a96871f0e2e0a0c94e803b206a43a43539431008e009405e90a7044a3cda012c507000a50c4012946709021e5c608404786763fe201dc0fb061627cc2324037803601bc399800b006e4fa401d870b006b00d400580130522382c94c403b80de0014283813101c900de002801b00de0774399850701ba002c009800f0e2e4a740bc84e90f0e10f41b380c1006e54b45d687ec806f141c00d800f253a1c5c38f800b003e004c0f1929704ba023403f89f31d06054c9148d08806b002c9f4800f0f16444459a8251074d008e00285070046198a015c01f1e363f0c1608f74804b001428381388037002c0da801f0115002e00d800b004a0ff2005c01f0652002c230800f02c2004c08f4021a0ae087c78d400b8016006e004801a8017008440e800a8043007c010402580560fdc00f8329004a0082015c02b003e004c00783290dbe1b8c24a86f302fd00ae00f85890ed60fdc0c783290a3a190400281dd0c220ef430e400b803e0ca4279933100410016059800500de06d4005800500de007c007804d1f4d002e005800f1b95002e0598005036a01ba002c00b001e001440e8dca800b02cc0158035001604fc0348005003e003c1f0803719a2346405b809b0d26105c6718d05126633743328117090604bc01d83b323f900de08880a7006e002c007864d089a037c8004037814e085c01b881d001500de00f800f1f4e4004028818120ca450c22b8809064100ae01a8005001e34540158ffa806b01a40eb402b8016007c00781130166011c2f481291f46432c20b81810c9a42ac3e487c5042e224c3df915100563d2412390c1097e01da015c053058200aa005c005003e003c053800901ce03ac0058d151f463fec7a481810582088c02987c90f8a224c8a8802b8c6e07e2005c0eb01ce00dc05380b300a2002400f800f013a1134a308771006a00ac393800b0226020477b8f390196026c5358f448103029c00480b301ce03ac01b809d089a00d4028946100561dc4393800b01960202005c01f039a003c7b08e3b12223f9c7828fb3013644dc23a80530266002a04ec0510012007c007821704a2027401a802d02463d844888f0501de44da091c01f001e044c0408ef71e8a3ce404d8a6a8103002400f800f01023e4c2d98f9e810300b41608080806b0024002801f001e33446558cdd198e24cc16080351cfd027612881e300a219ec002801f001e02746688cab19ba331c68986bb058200d432f8e7f057a1404a74409d80a2094410b801f001e00b404e8f611e0a026c8c080ef801e007c7b080090f921f144499151026a05d413583251d623eca04ec251003e003c04e8f4503163e7a04ec113042e014400f800f0cbe03bc77b8c6518ce026c35d8181013a1f143e6914322a218e440493b50dba0c8479885090a261d8ca6a8eb1118e3c341d8887281df00b40f18005045612dc8ac812316d503ae07380a70166002401b8005003e003c64b8d711b9236146ad86bb044603ac1288dc50cbe1a142d982bd05ae343c6db40eb814e02cc0078d85000a325c0738d5b006e014422680cb1b6e16cc6e240e7806e02cc12183a7014e014400794ab0361029625f8f9e8103026c9da8e7f0ff624448a1818080a30024002801f001e3e9c68c8dcb2002432c04d81810f8a45442db938318d2384c7a694c3219900de03483fd0166002401b801f001e0204073816b026e04f40b7811300a202941a08f6b013606043e29151270631a47868777205902960b78009003e003c7188e47032202741238691075e49dc05240518472002409b801f001e03ac1a08e3100a23732075c01f001e3dac6f580518d760144011831681cf00dc04080e70ce203ba073c009000a007c0078fa71a3240046e590cb0136060411c87c90f8a1efc8a8895d270631a47098f4d0eee4332040c00900d2001400f800f010239ac6458fa71a32321c8008dcb218e432c1a0809b030208fc81787c501ce179c8a88f4d1c264ed447e82c321410206a40801f001e05ac075813d047605bc0898081014a111c1908803129206040e5408182de03ac0048137027a08ec00f800f030e0d0471885e7010237320c3c16f01d6002409b813d0476007c0078f6b0bce02046f5416f800a003c0b78caa810303ac09e823b001204dc32f8113010104f60078e3b06823eca09bc00f07bd020600f800f026e0d0471880811c7504de00f800f1ed63ecc040c6bb0102061a075c00f026e3992040c09b005a02bc3e29151276a0afc3e487bf0012003c28085110a1e03ac040871681d70024002800f03220974226813c8103003c040883b03c60dec1be80eb027a01dc25b921e81d7396c731921f0996250a01bc069000a007c007906519da3ddc63c8c7b014e002482f86bb1b3e026c01b8fc501d6060404e87c50f9a450c8a8863910124e0c2db8c69276a3c746f99063057e0b0c2ea87772082085c82c80c10cbe402c19086dd07620ecca6a860f0a124b6a01bc00f0012417c75f866711ba007c7bb8d9f0136001467680ef022219b411980368323) (ReplayFast.packedGroup 6 0x41e4330939710f2202c62e8dfd051a055c03e4003800a00e46d48fcf01161fa44a480571bfa040404c800280af001401c8da901160f444008fcf059a40dc01f805722ca41b202bc0051f9e00c402b408b800a3f3c1668687206e00fc018835b272a41b46fe805785de100408b8a1e807300148488107003d000e002801f015e000c01c850126fa41e201fc0051f9e007c02b8cf7011640dc11d803e8117001400f805719ee0206479909080af00147e78295042e007c11c823d044640dc8448f250ce21a4448485db03d2001483682170b7a015c00f81d30dd601bc040826d04e204ec0458369197d022e807915481030014314855b240e06ec2e14057800a085c0408cf71f9e015c14a4081803e001401882170086016c04a85df18fa3f3c14a828d02ae01f47928225007d01f6175900880ef0bac018849108724412039c1df13fd01ae02a82e51401019e02a82e51429014e002942a807f4fa4844403d8446014c16687a8806300f4035812b00d600f4018803f0baa019c38c406b800a01ac83c803d19ee03ec2bf807d0caa422438684bf0cc23f3c847823d26124e5a035c00500d5019e0028295124e04aa01ec005007e09f40219291000a00c401f805d04fa010c01e9463042100f6002803103aa01cc2be805d04fa107c0218067007a41e40928dfd0afe19543d082951f9e0ba4137906d0052112c0d68157277609042ec815111e6168a039c00500e61c649f4827c80e70014018805d007e4e74176829480630014018907900d700fc226827c807b00149be827c806300147928073000a42240188cf71f9e00f46fe81251b520a5406d881f210500f600282250cc21a1407d8055059634fc67c87ef0fe21f3c43c86a50976420c2bf8cd31b5201ac01e4073800a09f40028f2500624fa467b4031800a00c41118fce8063001401f8067006201cc25b807720f2456413e4077800a03ec1b984bd211201f48414031800a00cc018808080e70014029803f01f601cc3e1887900ee42241b98b49010341e42268ec480ef001407d809b000a1c2484782011f9d00fe002803f04f90146225906c807f001407d8051007e33dc040908900ee090c04e8f248103001401f8cf700a20a546d48fcf042e019c07d86b3048e4564792907900fa420c09584bd0e5e50dc8478be70f7501f6002857f0e2a195203bc005007e33dc02882951f9e019c34e825d00ee37f4095857f0afa19548ac814f010101de39786e911aa1c64216856f091d00fe0028051052a3f3c07d824504a6093c792908900ee00fc6fe872f024a1c6203bc0050801014600282951b523f3c037805119ee0914129824f1e4a42249188dfd23b2100403e4051800a07940b28da91f9e085c03380fb013e0c8440287bf00ee4224359824700a24564792865520f250dc2bf84bd210501de0458076813f00140b28fcf00ce03ec04f903704a2090c8448f2506e641e498a9158813f00140f2821708b20e6484980512112022c99e409d800a42241b994a320f1026e8d086548117001425b84bf093641e2040d0790f82423a03ec0051f9e03ec10b8321100a22640b28067262a23dc83c807d0e2a1c340929089211e33dc25f945480fb00146d49083026214341298c0909764222033c00500ce09f2034c00523a5019e00281d30eb20b7c477804b0cfa1fb430d81a32296019c048807d02a20922033c0050a0203ec3ac8da901aa184c7e780030f921efc31d82df009619f43f68217052a15e4841865519ee4a34028848f21123c94260943680af0014111823d1e4a249c8444051800a085c3848251048e423c81b8f2511420b34029838d160d013600280478a0e1e8432a403b800a0fbc8424037800a3b0400284f905320a7c6a1401d8b76007201acbeb13822f92015c00507e6334a012c4c700d6308c61290d915d6304441f809f1831008e0028cd30ede43644d4801518461e541f983e9080a2bac5f69431033e304427e813f06d6307a00fc00504f9006e00294de801f001407b400b800a5242004c19f000b002c0028009291a010c0da87210cee211400f8013001e121400d83fd077a149c2748647048652742a38b6e8037002c0028677001e004c2428009036a211400f8461084e1b2c2934005803601bc0078005006a1c5a002c01b00460094015803700de141c0028189001e2d2c3d691cf01ba002c00f8013008e03ec8f38131196e250c385917d007613a465f8217009a01447ad8f5d199235744b08f5680a33f947fc811b1b0501360058943009a0b047a38d591e6e3d0c4b08cc4809b007c7c88ef5199e16cc7ce403b8a0e001400d806f004606240078b4b239e011c65b917d0056002c098870b0c82079401d821b2a59011e2838005003601bc37b8023005600dc8e78189001e2d2c06e800b002640d429d950106664554274803b03ca066417c4037a3ce1cca015c01b00de008c0c4800f1696473c06e800b27d21c7c38b86f7006e00ac33d926503421cca01bc0670666442409295008057002c00d8023001e4fa40098507000a01bc8e7804303122d2c38b86f307b61eb48aa84e9007607940cc802a804b006c01191cf0312003c5a580dd0016186c44590f703fa465401287331282455401b93e900ae46340bc40378a0e001400d806f0016037401191cf21ee4654012873322aa00ec0fe8159206a)) (q (ReplayFast.packedGroup 6 0x140b24139800a0d12042c005010904de00283ce804f00140134135800a50f2099c005037904be00281b8825300142494125800a1142050c0050141048e002885a802b001400a411f800a194208dc005184d04660028912822f00147004115800a1ffa089c0051059043e00288fa821b001447c4107800a09da082c00519a5040e002935c8203001416e40f7800a0aea077c005266503ae002837481cf00141ec40e5800a462a06fc0052355037600283d481b7001444340d5800a2122067c00527a1033600282b88197001422440c9800a09ea060c005252902de0028da6816b001463f40b3800a41c2058c00520f902be0028da28153001483f40a7800a33c204fc0051961027600281a4813700147e94099800a40ea04ac0051925022e0028d76810f001466a4081800a0f7203ec0051ea501de0028cca80e70014843406f800a33ea035c7a1000a02a40374067800a019c6d88da480cf0aac103405b9fd60a7c6dd4057800a0ad202ac0052549014686c888f07320e442a0404d800a0b8a01fc0051add00e6363865a805b1d945704007800a067c0d285ed0eb9000e00f81d30df21bbc37b8039008e000c07a872f014653d40f18415233d000e0028507003e1be437786f30dee00e410b80030f421c24386877d0f0a011c0038001062200b46fc908120d2369416782a3143e48c43bd82431e4100b600286f9003e0004016803f1aa2347c6d3804d1a7e093c3f88c9310f24e4201fc0050df2085c37b850719a60004151850f007e0144579865680a300143da82cf1e3d00b600286f9003e1bdc283800104860134287802d20d637ec167803e809b001468f8d91009a3682016c0050002197c00f82430df21bcc66182170dee141c151850f019e00fc0168ded1c02223ca4087f6805b001404c82cf19de00b4260817a807f00144768ba8800f00140008c6f1f9a3f2c7e38d770a1e001c6f18311007e3bec6618cd5098202c201fc2e100aa1a145d481f90c361fa445880b4800f0014000865f1aee3f2c408803f1df63354003802d096501361678447143d000e00280390dee1bcc37786f9003e074c2838cd30002021c01e81e503b2057c0018659009a380c07a9501007e47749208cfb1c4a0ccc08e8a1b231e389a026c005042e16dc2f387f919f6224c122825328d5000e00286ef03a607940ec806f0dee1be41588daf1c060404001903d04a2090c84692311e55000e0028e03020a1fac0018399174100f60028142807300142838cd3007201bc3d081428073001437b86f90a0e334c01c803d0baa00fc026800500a208f4a8d4051800a01441118f2b0e123c8a028c00519f61c2467a404d800a3f5477d8cd50e1236fa01ec00500721bdc37986f9003e00f4384870d0efa1e140268de31f963f1c02b8efb05c204340284057800a1be437986f7009a3f1c6f18cc3273a0c0c672801700a218a416d8f5322be337a026c04d047a089402b8051061215ac02d89cd1741016e0028dd51986328202bc005044a0c0c0858cc31ba901465148a1f00b225044ef404d800a37ec840906b021e0b3c2258a1e807b001401c86f70de61be400f850719a6021c7018051007a3944338870b210e043c5148a1f144e288c187839d0aa640f451085db105900f6002823d044a33ec6618f2a8073001437c850719a600f4043804d1c0600e4028c0050df20b2c1628f2b1f0e3604a00939c809b001428380870dee1be466985d501ea00fc7958cfb009a1e2421c82b10cb2047471289f4809b001437c8cd320e60b24538403d8dee1be43868785007a484c07a403f800a016c47a8294807b001418889fb140a01644a089da8073042c4fa403382ce0e0a018c0052859000e00280f50192380a000c507000a19543d080050002423c32a800300621e148364031800a112c7e74003800a19540018001211e00c43c2906d242627940d68dfd0f0a484c3be856b247a4662017c9e5060a277a001c0051f9e00bc00280031f9e000484780471d5e547467b402f821637f2001c0051b5204648414001800a00bc0008003210600fc00f86eb00621c6438d8751048e33dc3738da927a6045483c402f800a00fc7928fcf005e00cc67b883d00a200e400180010dd600c401e8047800a0a5201ec0a305de2364438843526d900e60028f25005e000c841803f1bfa019c04c8da88067000c000801f0dd61d4438c402f800a3f3c00194f88003001400190831b5204640028001005e3c92000c0051b5200fc7e782cd06362014401889312924e4c0008b42805f3f3c002802f000600fc00f86eb00620a54175803305a241b403b871880674f844fa402f800a36a40019083007e007c37580311bfa0264298810300d63c940178cf71f9e0b4ca628f81019900be0e98043048a01ca001c005009a000c67b8fcf0a9e00fc00f8031023a141c6698047007227ec501844b038641b44ed894119ae4e3c2928f250b9218145a3803d110600bc01991668073001401f854f00060134283804719ee3f3c08e8038808f00146698cf71f9e04740188401149a05dc5f9813f0a4a47b45274039803e094412190891e4a0b3435f837307a241e4400804b0cfa1b2418d4003800a011c0028295000a007c01c80571e4a000c002808080af001400f8da900863f3c01f803118fa091402e850509ba177c25b84d72112) (q (ReplayFast.packedGroup 6 0x2b40e840b380be149204cc09906b2000c11e4099a39e07dc001c00300f900be254803a8007141c00191cf013200ba001c50700060fbc08292730062041c39981cf07de02cc10a819b0a4a0e640898a2b0e824b642d594fb0f4a04fc28590f71479044e2e888c90ec6265c9b08123027e186c107943b1461026600181c30732041c009850707de04148e7805f13c6277c39989210806026446883a310723b8c4ed402f80b227ba001c18f26d214942e6850704461f9c1cc805907de27bc08389df000634a43a085ab25b2101ca7d87a5027e44342a7850b005e044c4f44107820e0fbc0fc41078732004c3ce85d1153234a40e181610e8253ec304814f02b6153c97c818f0866041ca0986d503b21ac437c871882c3070c1f183ed15320c1c4f1414f829e0e640fc80a101321ccc30c887f029a16840b041f9829e10dc91e85f10eca148c39980b30896026a0a7c2070a0e04140f88609047a000c91e81f50be217fc98d88cf00be21ac0a7852480fb141c08a807d03f21f9c132407d8fce290c3b18a6d020a01f447891e702b201a42928a610b920914000920d08e61b0446781d922462d1ca3a893114ce177c4ab88a6848b29b40348a6123ce041436a801f1286149439993610a1602c203ec1f9048a290c08a921312822a6446c807d145109163f38114800718d40019002848709d4139832c80fb0f94131830500f9060643e818080d71c643978046804b01ac012403580d600d2120c06b0a7100be035802e839f01ac0e7402d80d600b2028c06b00a106660358198836701ac0d9423f80d6169a11ec06b0ad508ee0358282847301ac262423380d6113a118c06b088508ae035842a844f01aca18422580d654b2111c06b206908860358bd4843f01ac4b7421980d6256210ac06b147d084e03587ac842301ac52540c780d6031a107c06b2821082e03588b2841301ac591420780d6238a102c06b120d080e03589a4840301ac56141fd80d630620fdc06b182d07e60358a4e83ef01ac51641f580d628e20f8c06b149907a60358a4683cf01ac4f241df80d6307a0eec06b1835075e0358ac483a301ac52441cd80d630720e5c06b17d106f60358c20837701ac61141b980d62c820dac06b17d906c60358be4835b01ac5f541a980d62bea0d3c06b143d06960358aca834701ac56441a180d62a9a0cfc06b158d06760358a9a833701ac21e419780d630920c8c06b1791062e30d818b0bfa01520c5c1890d6a14a20c4c0550be617e42ff81872946015c0c788da830f528c00f4135820a04d2055c029032e09cc0554125811e00ea08fc4e30075045603590d8821b17f42f989030bfa17cc295852922ae0432076c09300750366a2f801e816f04d4389800480071c14001403b824a03b4283819b007602dc0e28114816f141c0cd812500762b5406c8ab501da0f9c3b1805310cd00ee283819b01b203b48f391cf00762fdc08f9311031100ee8f380ed0a0e003c0cd8125030e01a498880b7007630cc0c88c28830f473c8f380ed0a0e066c0e280ed14b2061c517412581da141c0cf40d98a0e03b40cd87e701b2067208ac9e71216005456840ed80d6141c0cd8c1101da2b040e08939148903b6035850703361f9c5f18c11239e24545e140d98fce04940cf800f033600ec5d386f71552036454e94130b7e130c0c540d9807607144f3856f01b20c245038a7881b307144f384070076063c2e880ed01a6036411a81152219067e0e1819a833b070c56a40ed8ade464c2a484b10bde03b20cdc19b17ea06743f38ad2833b01ac0ce419b80d6066c569819d981e016461a419b80d6303c8e78bd3119230d201dc7990a0e047c56986090ba2066c568803b15520e4c3a094bb105e22dc2a787ab0d52067201dc11f0a0e2b4c0cd8ad10ba21e6401d8ab5270e4d84467854f0f5621ac0cec68d159900ee0cd8733023e141c569818f23d2015401d87ab1599066e08f850715a6242c00a818b838a279a08fc5070f3202dc8f391cf0fce047c034818b17a22ee45e681918aa64d820c5c0690f320e4c3a088c910962fba0c4c189038a28ba0c4c187038a28ea0c3c7410726185c45c411f97ea2f4c9cd8c30816f02dc2838c2c816f01ac0c38bf118161e6c05b8acf135e30bc0c4811f085a30ac5e7839300a64b620c4c06b0312302a0c3c06b18161e6c05b8acf185e17440c38189838a294a0c3c06b135e302c08f8c2b270e233443d91cf29762f3a05bc06b0386302a037c70f0e2201ba054c4bf016d01ce137805680df02a403784bd00e505ee075800b00ad05e600581ee802301ac0088561193d05de03583e917d1058e3608162822b0fc403c40218042035600982790011028603583a6804301ac004814d029605d439983a7033205e46ce8021089a203482580df20ba14440bb402180d606641d38ebd0036045405080d521a224946ed9253004105e645e899882ef01ac5558bc500b22f620bac1750a0e2c2a0bac06b160a05d40e18a7282eb01ac58283a707de06648f387330131019e15182ab003e002437e809a80b7019c02d8000804701ac01140e5a46a10d40f880e482df17c42ff809c80d7141c0354005800a093207cc00501f1058e002816282d700140d44167800a13420b2c00509e90586002834a82bf00141524157800a13220a7c0050b2d050e00283cc827b) (ReplayFast.packedGroup 6 0x1e540998769032a033c21a848508e618d4036807900a2089401181050ede02747968f17088a0e540cb407980a208943ca927f042618d40f9809c80a3003c01e87950c6a49fc011820300ce04cc47f80e4807b00843ca8635020a06ac93f82130ed2008c22a820300f2000c05f818f00a200f437b80410b6a16fc3a28b351e021fcc8688089256a0514040820d0a9901463ca863524fe008c29780f5002e01446f840798f2a18d408284550356080c010927f0ede021c01e802b00ee13b41f987d300f24c5430c813f007608ac28a81bc813b0ee40c8403d807a073204cc1c10005008e011800301321e6c0e0809c81330264007809d8f2a01ac93f802300ce48d4073843524821bdc876934e813304143b780990f2a01ac93f82130c6a1da40118003027206ac05f809d0f32080c0c8874102aa104ca69818f0e660fcc26c80770142020404f847303ca1ac4a52849104b502863ca863503220e2c19186a106c6527441186eb0dee1ee400885370399027e3b4808109d209d40bf409d8356008c08a40998f2a01ac31a80a0812b473c050408f8bbe00ea035c00f020a0fa40d687970369019e03581a48047003c3ca8023020a18d4033879707d206d2033c7950046041431a806680470414011800f00ce003c3ca81050026008c0428139014204c445f801515d600242a7807702ee00ec09f8279076e022a011c00f004500f63cc8c40805715e401e40238f2a15dc01587970045022e0eb893903bd00ae3ca80130aee021c01581cc810f49fc27e86f7266a15bc173822900821c6c06285bf246e064a015c1050ede063c09c805500ee00ac3e9813100f218642be813f037a0dac01d40858dee4cd4105856f0e3619ac2ac4077844e1e6c3cc8c3a80d71e5c0d1406787d206b201ec025007a015c00f812903c223a2021c64f0d820eea020d49d03361e4201ec189025100962bc8024807303e407b40258262074c0218055066220340e9805506622ec2002c005000200e40358041007600942838105007a019c38a80a9015d010602081310afa0102035c187000b001409b8056804b04c4020400580ee010400280250afa01ac2bf803b020a00fc8ac806e804b04ac397871c800b01dc0208713000a06240124077a6ce01060018077023a010400140778202021c04a803905360a24000809f00ee11ac035c51f0e221c4c03540838ae200ea035c5710c2604d401d40418222022a01cc08705460252012c12b00d619d401c401780621cca005c17b002e00240058041002605c4041802501961e0c3c2827f013a17b41e180850866400c139812f0332057a042c00b001205a40418017004a032c3c181710026010413f809d0bda17141e1814d02f605141068085117a401c13785c104210216399801f01b21c4c10e8002804b141c0418009001601040a6817b028a08344a0873302e2005c00980250006087423287130e1a007c45e87ed0c82021411f810b07d2045a042c009028a03bc80182730bda0cdc1e1878301810096004800b008205340bd8145041a25040108507011e1a24012408380120534399800b008205ec0a2820d0042005c2838013015a516495d816703320d2419e80031dd240bc11b9007065e1b92010c0210012002c020817b01062502010c00900160104010817b0107051410640218012002c0418507025a05a42b780990f2a005c020816f0026046c0bd808503de20343f68717047618f411286f9020602f425a85ed00f605140b880ab0b8a4f7c119821903323c3c010408582f6020c283812d01321e5400b8009001601040b780130236007c0a1870700f602140a28171046a02ac2f6826f043e08945ac8642810702642838105002e002400580410026000c0bd8455010605a40b883e90ede08fc077826d04e613642f690090956090405b801f036e1c445c140b78c9a2034a5240998a0e00aa00bc1390017002c059816f001205140a5817302f60a34032801705de0bcc3c985bb27be028200dc009031e030417f8006802f02cc0048145029605ec1468065016e005c0c780070d4202640604017821e516ca7a400b801602cc004817b002e006a05bc12f0736007a00dc8d901b5005e0bd800b01de0f2c30c8733002e05e400d401781de186c30c800b02f60f2c0598507001204fc00b80e7085e45ac10d8225142605d407181c31c0a29f200bc13f002e086c217916a802f089410481b901d2381421781748017002c059801700c64c140cc4017816605ec0518013046a0022005c017019602cc00980090192002c11a80a301d5002e17c80030262153c2838009027e002c3998ceb1f863af41178209037208948f680e8802f0be400180b301ae018c00b800d0196004c004842508de3c6c7e18d2b207e0b240d440b3824e14ec00140ad807e07b401e409986e20282041c551036501be03780b6800b138c002803a80fb15f401d405f810600ea001c0030a0e02b402f807d040e07c411e86b500aa00245b6813f0a9e47d4059405f80fa02b430d809903ce081c11e8507044603bc0fa8763030a0fac08381a70822295441288c700be05b2083c535029d02b605681e9020e188c2a9823903a208f425488a70bea16c2056c1e9015a041e28381f0815b01f4307809903ce1e5c2e89349047a2204441874b10b2328c57781f52826400c5d381a70dd6)))) (q (q (ReplayFast.packedGroup 6 0x2c03080b30046018c12e8065002600ac0b1871700a600fc00d8789000d00a601392790e261c1c3998021024200d2011c00b0a0e0184001804300fa02cc00481450296085c0078013046a00f414680970e261c4438380291a2e4dec011402b8012023405b8234800300040b7923c80030004002c00b00c20012000c001004e002409f800b002602bc0158047003e032409e81fd005a031402883e9006e1d8c433801515b1000600980af0002002c004813f0056011c00f80c9027a00b4063807d018a003c01b8b690912220442c8061016602ec727801503b900b600180cb00d2093c0518045006500ae0b7800b0e9646e40308002800302bc015879f006e00b436d8000805b1c4c01c855d005900ae013874b00260134015889d001e01d433b814080030fcc000403980f2002a01bc037034500ce3a58032803300643608046806f009c00781fb0392065a01acd1920023e9c0508dca805b009c016803724f2016a013c0270072062c1164033806600d200dc01b006900861d4802080ab534c01a4053875253d2028d1e90069012e18380348093467c01a40458752337a01fc18f006900ee06180bf03ad00e601c804b0d6a037a01cc039003e011c30d80550bfa06340c780b90ed900e63098713001e00e401f40299f260294668402780aa063430d80ef004e0462011cfe719ba12fc7fb401984ea00d2006c05d001a002c01182590272096a006c0230096017c02e801905f63a5c180826f001a030400f800900920544a1784db012601b2006c02900ba006417d826f060200ec01880810046007c00686b5285d0036025805f0046007c0298545019e003435a849e8077008c00f804b00be00c435a80988053484c00cc01900a2012c02f804509b6127c35a8718803301440228619004601cc025805f002600640148057197653a401d800a80af008c09440518046015c02582ef00a10176011804b00ba011402b82eb00a101760ea804b00be008c301805705d6019c362805d00a304240284067804601cc0ea800b03fe08d202fc6750cde1c62025c04b00ce010e021804b0116012c043807b00be1c4c044802300fe015c05180cd00c601aa03fc00f02f9017e0258089010e008c03f805f05d601aa02fc023009601ec007808700be007a03fc02300ad01ee025807c80d7096c005405f8e2605f2025c0430cea147ca74816b0131010e011801e8067037413980ad085e00ca01dc06b00be07fc01d4019803205243624023809619f40e9860300861ad401181530d8a4da40a2809301060b62011c1d3089a010c011867d009602f403d8031012501ee041807f00f503260f2801e817b023c2ec8092810b1f9c01a406d810a000a01dc03b023e096c036894280f301e4001407b80d600ea034c2af04a61c62029c5ef1801013606285dc806b00d428380d2806b188c01a81c5047e013403481b0809b188c0078035038a08fc8f381cb0ac22d1c44186a900a64afa01ac50701a6003c0578013002a00d455d804d157e002409f91ed0a9e000a026c035015e141c00980151576034c007807b0192013455b9441157d00d628380d3038600d2046c0c1016500d6004814b027e004c00a850701a6003c0e580d5000a02f40d8803516d208d4047806b1a46023205ec009027e00540e5850701a6003c02a8d230d6a2db201ac009027e034c0078bff0a9e00d405e8050800b0fcc00240d5802a072c28380d3001e01ec064804d16d206c2069cc0701a62efc06a81ad001e0fbc02c8abd1532479c5cd93a518060c34a2340d3a39e034a048c08b005e024206ac0af01a72af427f81ac811b00eca0a808c81a303eca3f40cf81f603c2066c0fb01e5000e0988002819704b40014085810a000a03ec07d000501e603c80028193049400140c78ade000a062c57f0005030606b800280f701ec00140bd81a6000a05bc0d1000502be06a8002815b0f2c12140ab801e0a3a054c40d073d029e2e580fc81430a240c0409f8c32148a04ec00f1425026625b8496812712dc24e403b89ce00ea048c4df00750236270803a811715a401d408989aa00ea043c4d7007502162b9803a8103133401d407f8d6600ea03cc091007501de355803a80e31abc01d406d8bae00ea035c4ad0075013e00781ea802b0054001402583460fbc0f281e303b600c4012804f00aa1ad4086404f95c6068c1f78adb093e013c01d80930d664a5c98681150812083c2e6813f1fb5013e57181a307de120439980b0804b00c457181e3001e085c07d8025262a02340e38adb2602002401d87d9028a01bc24087bf007a029c057804f00e1019e2bd803a80c3023400140518256000a021c94322b2074c61e403d808e0a34059402d82ae03fc14f82871ad100ae007803e804701fc02640218b262bbc0e5400f80260084011800f020a0fcc13880cc804300843ca800f24fe52f4035802d005600f409d816f168900f608283f30d8100ae010800f0f2a041401183f30085008e0078795004249fca5e806b03b205bc06340218f2a003c93f94bd00d600b415f802300420594339866d0475008600782bf0ce219dc11d400f8042003c035803d00461e540098009027e0144015806701164c5403b855300760edc030822080a3003c028806b8f2a15dc0354067810a18d4043405180ce026401ec06b007a014433181a280a3) (ReplayFast.packedGroup 4 0x141c00083ef002a48f44808765013a027c18a80178e66026a00ac5071542005c000800d061a0fbc04d400f8062013a006c507006e00040e08031004e0054442887b11061aa41008003033e17240d291c1235e46d409f847f001a214c0d0400d804e023c00a888110b20004100800d033a08140ae800f03ae00ec69684a115d24f7a007c091011600bc0388077246e14840074015804e0004100856100062d1c018819e801b009c00a800d000208042b08607000606942e886270bca220a006c027002a0034308819f000600041008561168e220c65187a30095003637c800c802b0704000400f967204ea003c1c5000100160df80008007141c007400180021e54026800e8003141c0138005001204fc0058007002602bc000801500c2000c399854f00fa010c1f78019015630ec24080b08033070c5ff8ae4800f0014005806100020e64001804300fa153c004813f001602bc02c83ef00de007c0ed802506ae060c9b94001800a004c057800100160024030814b000602cc01580070e16050c5d28715166a0102003c02700160184001854f015e141c0048013004600dc0078015035e01f42e786271106328c35480b300c604fc0358029000e0084005806100061c34059802300c601ac0f2825d00ca0024009801903b200743ae4007808e)) (q (ReplayFast.packedGroup 3 0x141c04a82f7001e2f744648048801f009c4a0814b00260514070862d027e02ec2838003001e2f5c5d580a90109003e2e685070006000495c92c10b5a1d04431814717b5002e076800a801b141c0cb800f002a023c9058c4d01da08c40064015804e479c28381bd040607ec4a080010902002409f814b028a164431680a70399003e1c58009001b009c8f38507037a17340fd860b0406250405d8003000204fc0a581450c5a4ae40e685930b5a215a002c00d000207140138507001a00540028ae7155e2b6c001800107de232400b8aa1061a101c88685cd001d005e000804b0626015400b4015800200340df8027001a) (q (ReplayFast.packedGroup 2 0xbc008937126c217440dd400b800a0fa40424007800e0026002800d001600240b98171002a0e6417c800080170014004802723ce2504283800102960514009862d002a003c00580d10e66087200ac13f001a479c0ac8507188600548e78be0802b009c2838c3b0c160a84024400fa4160e2c00691e702b2) (ReplayFast.packedGroup 1 0x38027001200148f381af242605642838003000202140058733016a059c98d8783119e448c1fa808f0b8a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32510 : (runProg 6 (evenMask 217) (s32510,get4 s32510 0) p32510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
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
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6399 := (m.poolC false [18, 63] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [40] 0 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6711 := (m.poolC false [57, 63] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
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
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h58 h62 h70 h76 h78 h88 h90 h120 h124 h126 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s32510 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,(R (R Z7687 u58 58) u88 88),(R u1 Z3 1)⟩,⟨Z969,Z4793,Z969,Z969⟩,⟨Z1573,Z5732,Z1573,Z1573⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7143 u58 58),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨(R u76 Z176 76),Z3758,Z7782,(R u76 Z176 76)⟩,⟨Z1094,(R Z5205 u124 124),Z1094,Z1094⟩,⟨Z1742,(R Z6646 u58 58),Z1742,Z1742⟩,⟨Z2575,Z7413,Z2575,Z2575⟩⟩,⟨⟨Z356,Z4208,Z356,Z356⟩,⟨(R Z1199 u88 88),(R Z5337 u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1943,Z6863,Z1943,Z1943⟩,⟨(R u127 Z2833 127),(R Z7509 u88 88),(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4518,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1408,Z5483,Z1408,Z1408⟩,⟨Z2097,(R (R Z6978 u70 70) u88 88),Z2097,Z2097⟩,⟨(R u127 Z3242 127),Z7601,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3577,Z7724,(R u65 Z29 65)⟩,⟨Z994,Z4818,Z994,Z994⟩,⟨Z1603,Z5774,Z1603,Z1603⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7196,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3811,(R Z7817 u58 58),(R u65 Z231 65)⟩,⟨Z1110,Z5230,Z1110,Z1110⟩,⟨Z1784,Z6739,Z1784,Z1784⟩,⟨(R Z2649 u56 56),(R Z7431 u88 88),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z372,(R Z4244 u124 124),Z372,Z372⟩,⟨(R Z1227 u56 56),Z5376,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1986,(R Z6895 u70 70),Z1986,Z1986⟩,⟨Z2893,Z7533,Z2893,Z2893⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4568,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u76 Z1445 76),Z5544,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2204,(R Z7001 u70 70),Z2204,Z2204⟩,⟨(R u127 (R u120 Z3299 120) 127),(R Z7628 u58 58),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,Z7747,(R u65 Z63 65)⟩,⟨Z1014,Z4854,Z1014,Z1014⟩,⟨Z1627,(R Z5844 u124 124),Z1627,Z1627⟩,⟨(R u113 Z2508 113),Z7242,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z309,Z3864,Z7845,Z309⟩,⟨Z1149,Z5268,Z1149,Z1149⟩,⟨Z1856,Z6800,Z1856,Z1856⟩,⟨(R u113 Z2708 113),Z7455,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u26 Z469 26),Z4330,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1310 26),Z5419,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2038,(R Z6939 u70 70),Z2038,Z2038⟩,⟨(R u43 Z3009 43),Z7558,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u16 Z786 16),Z4630,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1497,(R Z5660 u124 124),Z1497,Z1497⟩,⟨(R u107 Z2239 107),(R Z7028 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3357,(R Z7649 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3686,(R Z7766 u58 58),(R u65 Z125 65)⟩,⟨Z1042,(R Z4880 u124 124),Z1042,Z1042⟩,⟨Z1652,(R Z6342 u58 58),Z1652,Z1652⟩,⟨(R u49 Z2525 49),(R Z7281 u58 58),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z340,Z4008,Z340,Z340⟩,⟨Z1165,(R Z5295 u124 124),Z1165,Z1165⟩,⟨Z1885,(R Z6837 u58 58),Z1885,Z1885⟩,⟨(R u120 Z2764 120),(R Z7484 u58 58),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u107 Z554 107),Z4472,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1382,Z5457,Z1382,Z1382⟩,⟨Z2064,(R Z6961 u70 70),Z2064,Z2064⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7577 u88 88),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨Z906,Z4772,Z906,Z906⟩,⟨Z1519,(R Z5699 u124 124),Z1519,Z1519⟩,⟨(R u45 Z2300 45),(R Z7108 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3491,(R Z7667 u88 88),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3550,(R Z7695 u58 58),(R u1 Z14 1)⟩,⟨Z980,Z4801,Z980,Z980⟩,⟨Z1578,Z5753,Z1578,Z1578⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7152,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u76 Z181 76),Z3762,Z7787,(R u76 Z181 76)⟩,⟨Z1098,Z5212,Z1098,Z1098⟩,⟨Z1768,(R Z6710 u58 58),Z1768,Z1768⟩,⟨(R u49 Z2591 49),Z7418,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z360,Z4216,Z360,Z360⟩,⟨Z1206,Z5357,Z1206,Z1206⟩,⟨Z1953,Z6870,Z1953,Z1953⟩,⟨(R u120 Z2871 120),Z7517,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4526,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1412,(R Z5491 u124 124),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6987 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u127 Z3255 127),Z7607,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,Z7729,(R u65 Z34 65)⟩,⟨Z998,(R Z4823 u124 124),Z998,Z998⟩,⟨(R u127 Z1607 127),(R Z5793 u124 124),(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z7213 u58 58),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨(R u65 Z239 65),Z3818,Z7826,(R u65 Z239 65)⟩,⟨Z1114,Z5249,Z1114,Z1114⟩,⟨(R u107 Z1815 107),(R Z6762 u58 58),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2654 u56 56),Z7435,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4272,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u26 Z1260 26),Z5384,(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨(R Z1993 u70 70),(R Z6910 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u113 Z2934 113),(R Z7537 u58 58),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z4578 u124 124),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1466,Z5559,Z1466,Z1466⟩,⟨(R u43 Z2214 43),(R Z7005 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3319,(R Z7633 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3653,Z7751,(R u65 Z70 65)⟩,⟨Z1023,Z4861,Z1023,Z1023⟩,⟨(R u16 Z1631 16),(R Z5982 u88 88),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2512 113),Z7248,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z320,Z3874,Z7850,Z320⟩,⟨Z1153,Z5272,Z1153,Z1153⟩,⟨Z1863,(R Z6806 u88 88),Z1863,Z1863⟩,⟨(R u113 Z2718 113),Z7460,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z492 78),Z4337,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1318 26),Z5425,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2046 u111 111),(R (R Z6944 u58 58) u70 70),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7563,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u16 (R (R Z803 u12 12) u14 14) 16),Z4656,(R u16 (R (R Z803 u12 12) u14 14) 16),(R u16 (R (R Z803 u12 12) u14 14) 16)⟩,⟨Z1501,Z5667,Z1501,Z1501⟩,⟨(R u43 Z2243 43),(R Z7033 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3375,(R Z7653 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3712,Z7770,(R u65 Z130 65)⟩,⟨Z1065,Z4889,Z1065,Z1065⟩,⟨(R (R Z1672 u80 80) u88 88),(R Z6442 u58 58),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),Z7289,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z344,Z4020,Z344,Z344⟩,⟨Z1185,Z5315,Z1185,Z1185⟩,⟨Z1889,Z6843,Z1889,Z1889⟩,⟨(R Z2785 u126 126),(R Z7488 u58 58),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u76 Z593 76),Z4480,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1388,Z5464,Z1388,Z1388⟩,⟨(R u120 Z2081 120),(R Z6965 u70 70),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7586 u58 58),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R Z930 u90 90),Z4776,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u62 (R u26 Z1526 26) 62),Z5711,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u45 Z2311 45),(R Z7117 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3500,(R Z7673 u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,Z7704,(R u65 Z21 65)⟩,⟨Z985,Z4805,Z985,Z985⟩,⟨Z1586,(R Z5758 u124 124),Z1586,Z1586⟩,⟨(R u109 Z2356 109),(R Z7170 u58 58),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z186,Z3773,(R Z7792 u58 58),Z186⟩,⟨Z1102,Z5216,Z1102,Z1102⟩,⟨Z1772,(R Z6721 u70 70),Z1772,Z1772⟩,⟨(R u113 Z2605 113),(R Z7423 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z364 16),Z4228,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1213,Z5364,Z1213,Z1213⟩,⟨Z1962,(R Z6876 u58 58),Z1962,Z1962⟩,⟨(R u120 Z2878 120),Z7524,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u109 Z657 109),Z4534,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u26 Z1417 26),Z5521,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨Z2177,(R Z6992 u70 70),Z2177,Z2177⟩,⟨(R u127 (R Z3262 u111 111) 127),(R Z7616 u58 58),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,Z7733,(R u1 Z38 1)⟩,⟨Z1002,Z4841,Z1002,Z1002⟩,⟨Z1612,Z5802,Z1612,Z1612⟩,⟨(R u49 Z2490 49),Z7226,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3830,(R Z7832 u58 58),(R Z269 u14 14)⟩,⟨Z1130,(R Z5255 u124 124),Z1130,Z1130⟩,⟨(R u107 Z1828 107),Z6784,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2667 120),Z7443,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4294,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1296,Z5392,Z1296,Z1296⟩,⟨Z2006,(R Z6916 u70 70),Z2006,Z2006⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7545,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z764,Z4596,Z764,Z764⟩,⟨Z1483,Z5572,Z1483,Z1483⟩,⟨(R u43 Z2225 43),(R Z7015 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3324,(R (R Z7641 u58 58) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3671,(R Z7757 u58 58),(R u1 Z89 1)⟩,⟨Z1030,Z4868,Z1030,Z1030⟩,⟨(R u16 Z1639 16),(R Z6042 u70 70),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2516 113),Z7256,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z329,Z3879,Z329,Z329⟩,⟨Z1157,Z5279,Z1157,Z1157⟩,⟨Z1870,Z6817,Z1870,Z1870⟩,⟨(R u113 Z2726 113),Z7473,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z503 78),Z4350,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R u26 Z1329 26) u58 58),Z5444,(R (R u26 Z1329 26) u58 58),(R (R u26 Z1329 26) u58 58)⟩,⟨Z2050,(R Z6950 u70 70),Z2050,Z2050⟩,⟨Z3070,(R Z7568 u88 88),Z3070,Z3070⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4676,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1509,Z5674,Z1509,Z1509⟩,⟨(R u43 Z2248 43),(R Z7080 u58 58),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3460,(R Z7657 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3719,(R Z7774 u58 58),(R Z162 u12 12)⟩,⟨Z1072,Z5194,Z1072,Z1072⟩,⟨(R (R Z1676 u80 80) u88 88),(R Z6470 u88 88),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),Z7401,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z348,(R Z4038 u124 124),Z348,Z348⟩,⟨Z1189,Z5319,Z1189,Z1189⟩,⟨Z1913,Z6849,Z1913,Z1913⟩,⟨(R u120 Z2816 120),Z7495,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u76 Z606 76),Z4490,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1393,Z5468,Z1393,Z1393⟩,⟨(R u120 Z2087 120),(R Z6970 u70 70),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u62 (R Z3179 u58 58) 62),Z7592,(R u62 (R Z3179 u58 58) 62),(R u62 (R Z3179 u58 58) 62)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4781 u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u62 Z1534 62),Z5718,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u109 Z2316 109),(R Z7135 u58 58),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3506,(R Z7677 u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,Z7717,(R u65 Z25 65)⟩,⟨Z990,(R Z4810 u124 124),Z990,Z990⟩,⟨Z1599,(R Z5765 u124 124),Z1599,Z1599⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7191,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3795,(R Z7796 u58 58),(R u1 Z195 1)⟩,⟨Z1106,Z5224,Z1106,Z1106⟩,⟨Z1779,Z6731,Z1779,Z1779⟩,⟨(R u113 Z2617 113),(R Z7427 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 Z368 16),Z4234,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R Z1223 u56 56),(R Z5370 u124 124),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1967,(R Z6883 u58 58),Z1967,Z1967⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7528,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u109 Z664 109),Z4554,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u26 Z1426 26),Z5532,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨Z2200,(R Z6997 u70 70),Z2200,Z2200⟩,⟨(R u62 Z3277 62),Z7622,(R u62 Z3277 62),(R u62 Z3277 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,Z7738,(R u1 Z42 1)⟩,⟨Z1006,Z4849,Z1006,Z1006⟩,⟨(R u127 Z1617 127),(R Z5825 u124 124),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u49 Z2500 49),(R (R Z7236 u58 58) u88 88),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3860,Z7839,(R Z273 u14 14)⟩,⟨(R (R Z1145 u70 70) u88 88),Z5261,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1838,Z6792,Z1838,Z1838⟩,⟨(R u49 Z2682 49),Z7449,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4322,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1305 u90 90),(R Z5400 u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2021,(R Z6935 u70 70),Z2021,Z2021⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7551,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z4610 u124 124),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1489,Z5654,Z1489,Z1489⟩,⟨(R u107 Z2232 107),(R Z7022 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3337,(R Z7645 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3680,Z7762,(R u1 Z104 1)⟩,⟨(R Z1037 u88 88),(R Z4873 u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1643,(R Z6162 u58 58),Z1643,Z1643⟩,⟨(R u113 Z2520 113),Z7271,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z333,Z3996,Z333,Z333⟩,⟨Z1161,Z5286,Z1161,Z1161⟩,⟨Z1877,(R Z6824 u88 88),Z1877,Z1877⟩,⟨(R u62 Z2752 62),Z7478,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4384,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1360,(R Z5451 u124 124),Z1360,Z1360⟩,⟨Z2056,(R (R Z6957 u58 58) u70 70),Z2056,Z2056⟩,⟨Z3077,(R Z7572 u88 88),Z3077,Z3077⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4700 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1515,(R Z5684 u124 124),Z1515,Z1515⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7095 u88 88),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3471,(R Z7661 u88 88),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3735,Z7778,(R Z167 u12 12)⟩,⟨Z1089,Z5199,Z1089,Z1089⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6565,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2556 113),(R Z7409 u58 58),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z352,Z4196,Z352,Z352⟩,⟨Z1193,(R Z5324 u124 124),Z1193,Z1193⟩,⟨(R u109 Z1930 109),Z6853,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u127 (R u120 Z2822 120) 127),(R Z7502 u88 88),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4502 u124 124),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1398,Z5475,Z1398,Z1398⟩,⟨(R u120 Z2091 120),(R (R Z6974 u70 70) u88 88),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u62 (R Z3183 u58 58) 62),Z7597,(R u62 (R Z3183 u58 58) 62),(R u62 (R Z3183 u58 58) 62)⟩⟩,⟨⟨Z959,Z4788,Z959,Z959⟩,⟨(R u78 Z1553 78),Z5725,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2324 109),Z7139,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3521,(R (R Z7683 u58 58) u88 88),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,Z7688,(R u1 Z4 1)⟩,⟨Z970,Z4794,Z970,Z970⟩,⟨Z1574,Z5738,Z1574,Z1574⟩,⟨Z2329,Z7144,Z2329,Z2329⟩⟩,⟨⟨Z177,Z3759,Z7783,Z177⟩,⟨Z1095,Z5208,Z1095,Z1095⟩,⟨Z1754,(R Z6666 u58 58),Z1754,Z1754⟩,⟨(R u49 Z2576 49),Z7414,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z357,Z4210,Z357,Z357⟩,⟨Z1202,Z5352,Z1202,Z1202⟩,⟨Z1944,(R Z6867 u58 58),Z1944,Z1944⟩,⟨(R u120 Z2867 120),(R (R Z7510 u58 58) u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z618,Z4520,Z618,Z618⟩,⟨Z1409,(R Z5485 u124 124),Z1409,Z1409⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z6980 u58 58) u70 70) u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u127 Z3244 127),Z7602,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,(R Z7725 u58 58),(R u65 Z30 65)⟩,⟨Z995,Z4819,Z995,Z995⟩,⟨Z1604,(R Z5776 u124 124),Z1604,Z1604⟩,⟨Z2435,Z7198,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z232 65),Z3813,(R Z7821 u58 58),(R u65 Z232 65)⟩,⟨Z1111,(R Z5232 u124 124),Z1111,Z1111⟩,⟨(R u43 Z1789 43),Z6742,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2650 u56 56),(R (R Z7432 u58 58) u88 88),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u16 Z373 16),Z4254,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1254,Z5377,Z1254,Z1254⟩,⟨Z1990,(R Z6900 u70 70),Z1990,Z1990⟩,⟨(R u113 Z2921 113),Z7534,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4569,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u76 Z1447 76),Z5546,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2205,(R Z7002 u70 70),Z2205,Z2205⟩,⟨(R u127 Z3300 127),Z7629,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,Z7748,(R u65 Z64 65)⟩,⟨Z1017,(R Z4856 u124 124),Z1017,Z1017⟩,⟨(R u16 Z1628 16),(R Z5854 u124 124),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2509 113),Z7244,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z310,Z3866,(R Z7846 u58 58),Z310⟩,⟨Z1150,Z5269,Z1150,Z1150⟩,⟨Z1858,Z6801,Z1858,Z1858⟩,⟨(R u113 Z2712 113),Z7456,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u26 Z479 26),Z4332,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u26 Z1312 26),Z5420,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2041,(R Z6940 u70 70),Z2041,Z2041⟩,⟨(R u43 Z3019 43),(R Z7559 u58 58),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u16 Z787 16),Z4632,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1498,Z5663,Z1498,Z1498⟩,⟨(R u107 Z2240 107),(R (R Z7029 u58 58) u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3359,(R (R Z7650 u58 58) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3707,Z7767,(R u65 Z126 65)⟩,⟨Z1044,Z4883,Z1044,Z1044⟩,⟨Z1655,(R Z6394 u58 58),Z1655,Z1655⟩,⟨(R u49 Z2526 49),Z7282,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z341,Z4010,Z341,Z341⟩,⟨Z1166,Z5298,Z1166,Z1166⟩,⟨Z1886,Z6838,Z1886,Z1886⟩,⟨(R u120 Z2772 120),Z7485,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u107 Z556 107),Z4474,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1383,Z5458,Z1383,Z1383⟩,⟨Z2067,(R Z6962 u70 70),Z2067,Z2067⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7582,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z921,Z4773,Z921,Z921⟩,⟨(R u26 Z1520 26),Z5708,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2301 45),(R Z7109 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3495,(R Z7668 u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3551,Z7696,(R u1 Z18 1)⟩,⟨Z982,Z4802,Z982,Z982⟩,⟨Z1580,Z5754,Z1580,Z1580⟩,⟨(R u45 Z2334 45),(R Z7161 u58 58),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u76 Z182 76),Z3763,(R Z7789 u58 58),(R u76 Z182 76)⟩,⟨Z1099,Z5213,Z1099,Z1099⟩,⟨Z1769,(R Z6711 u58 58),Z1769,Z1769⟩,⟨(R u113 Z2602 113),Z7419,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z361 16),Z4218,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1207,Z5358,Z1207,Z1207⟩,⟨Z1955,Z6871,Z1955,Z1955⟩,⟨(R u120 Z2872 120),(R Z7520 u58 58),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4528,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1413,Z5494,Z1413,Z1413⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6988 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u127 (R Z3258 u111 111) 127),(R Z7610 u58 58),(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R Z7730 u58 58),Z35⟩,⟨Z999,Z4838,Z999,Z999⟩,⟨(R u127 Z1608 127),Z5796,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R (R Z2484 u80 80) u111 111),Z7214,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨(R Z244 u70 70),Z3820,Z7829,(R Z244 u70 70)⟩,⟨Z1115,Z5250,Z1115,Z1115⟩,⟨(R u107 Z1818 107),Z6763,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2660 120),Z7438,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4276,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1280,Z5385,Z1280,Z1280⟩,⟨(R Z1994 u70 70),(R Z6911 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u113 Z2937 113),Z7538,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z724,(R Z4580 u124 124),Z724,Z724⟩,⟨Z1467,Z5561,Z1467,Z1467⟩,⟨(R u43 Z2217 43),(R Z7006 u70 70),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3320,(R Z7637 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,(R Z7752 u58 58),(R u65 Z71 65)⟩,⟨Z1024,Z4862,Z1024,Z1024⟩,⟨(R u16 Z1633 16),Z6002,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2513 113),Z7251,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z321,Z3875,(R Z7851 u58 58),Z321⟩,⟨Z1154,(R Z5274 u124 124),Z1154,Z1154⟩,⟨Z1864,Z6809,Z1864,Z1864⟩,⟨(R u113 Z2719 113),(R Z7466 u58 58),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z4338,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u26 Z1319 26),Z5426,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2047 u111 111),(R Z6945 u70 70),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7564 u58 58),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4662 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1503,(R Z5669 u124 124),Z1503,Z1503⟩,⟨(R u43 Z2244 43),(R (R Z7036 u58 58) u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3378,(R Z7654 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z139,Z3713,Z7771,Z139⟩,⟨Z1067,(R Z4891 u124 124),Z1067,Z1067⟩,⟨(R Z1673 u88 88),Z6445,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u113 Z2549 113),(R Z7292 u58 58),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z345,Z4029,Z345,Z345⟩,⟨Z1186,Z5316,Z1186,Z1186⟩,⟨Z1890,(R Z6846 u58 58),Z1890,Z1890⟩,⟨Z2787,(R Z7489 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u76 Z594 76),Z4484,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1389,Z5465,Z1389,Z1389⟩,⟨Z2082,(R Z6966 u70 70),Z2082,Z2082⟩,⟨(R u109 Z3150 109),Z7587,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z931 u90 90),Z4777,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u62 Z1528 62),Z5712,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u45 Z2312 45),Z7127,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3501,(R Z7674 u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R Z7710 u58 58),(R u65 Z22 65)⟩,⟨Z986,Z4806,Z986,Z986⟩,⟨Z1589,Z5761,Z1589,Z1589⟩,⟨(R u109 Z2357 109),(R Z7172 u58 58),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u76 Z187 76),Z3774,Z7793,(R u76 Z187 76)⟩,⟨Z1103,Z5217,Z1103,Z1103⟩,⟨Z1774,(R Z6722 u70 70),Z1774,Z1774⟩,⟨(R u113 Z2613 113),(R Z7424 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z365,Z4230,Z365,Z365⟩,⟨Z1215,Z5365,Z1215,Z1215⟩,⟨Z1963,Z6877,Z1963,Z1963⟩,⟨(R u120 Z2880 120),Z7525,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u109 Z659 109),Z4536,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1420,Z5522,Z1420,Z1420⟩,⟨(R Z2178 u58 58),(R Z6994 u70 70),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7617,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,Z7735,(R u1 Z39 1)⟩,⟨Z1003,Z4843,Z1003,Z1003⟩,⟨(R u127 Z1613 127),(R Z5804 u124 124),(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R u49 Z2491 49),(R Z7227 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z270,Z3854,Z7834,Z270⟩,⟨Z1139,Z5258,Z1139,Z1139⟩,⟨(R u107 Z1830 107),Z6787,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u120 Z2673 120),Z7444,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4296,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1301 u90 90),(R Z5394 u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2017,(R Z6932 u70 70),Z2017,Z2017⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7547,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z767,Z4600,Z767,Z767⟩,⟨Z1484,(R Z5574 u124 124),Z1484,Z1484⟩,⟨(R u107 Z2228 107),(R Z7017 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3325,(R Z7642 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,Z7758,(R u1 Z91 1)⟩,⟨Z1031,Z4869,Z1031,Z1031⟩,⟨Z1640,(R (R Z6054 u70 70) u88 88),Z1640,Z1640⟩,⟨(R u113 Z2517 113),Z7259,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z330,Z3881,Z330,Z330⟩,⟨Z1158,Z5280,Z1158,Z1158⟩,⟨Z1873,(R Z6819 u88 88),Z1873,Z1873⟩,⟨Z2731,Z7474,Z2731,Z2731⟩⟩,⟨⟨Z512,Z4352,Z512,Z512⟩,⟨(R (R u26 Z1330 26) u58 58),Z5446,(R (R u26 Z1330 26) u58 58),(R (R u26 Z1330 26) u58 58)⟩,⟨Z2051,(R Z6952 u70 70),Z2051,Z2051⟩,⟨Z3072,(R Z7569 u88 88),Z3072,Z3072⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4682 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1510,Z5675,Z1510,Z1510⟩,⟨(R u43 Z2250 43),(R Z7083 u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3462,(R (R Z7658 u58 58) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z164,Z3721,Z7775,Z164⟩,⟨Z1076,Z5196,Z1076,Z1076⟩,⟨(R (R Z1677 u80 80) u88 88),(R (R Z6486 u58 58) u88 88),(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),Z7402,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z349,(R Z4040 u124 124),Z349,Z349⟩,⟨Z1190,Z5320,Z1190,Z1190⟩,⟨(R u109 Z1918 109),Z6850,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u127 (R u120 Z2818 120) 127),Z7496,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R u76 Z607 76),Z4492,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1394,(R Z5470 u124 124),Z1394,Z1394⟩,⟨Z2088,(R (R Z6971 u70 70) u88 88),Z2088,Z2088⟩,⟨(R u62 (R Z3180 u58 58) 62),Z7593,(R u62 (R Z3180 u58 58) 62),(R u62 (R Z3180 u58 58) 62)⟩⟩,⟨⟨Z941,Z4784,Z941,Z941⟩,⟨(R u62 (R u26 Z1537 26) 62),Z5719,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u109 Z2317 109),Z7136,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3512,(R Z7679 u88 88),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,Z7718,(R u65 Z26 65)⟩,⟨Z991,Z4814,Z991,Z991⟩,⟨Z1600,Z5768,Z1600,Z1600⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7192,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3799,(R Z7801 u58 58),(R u1 Z200 1)⟩,⟨Z1107,Z5225,Z1107,Z1107⟩,⟨Z1780,Z6733,Z1780,Z1780⟩,⟨Z2626,(R Z7428 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z369,Z4235,Z369,Z369⟩,⟨(R Z1224 u56 56),Z5373,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1969,(R (R Z6889 u70 70) u88 88),Z1969,Z1969⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7529 u58 58),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u78 Z703 78),Z4556,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u26 Z1428 26),Z5537,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2201,(R Z6998 u70 70),Z2201,Z2201⟩,⟨(R u62 Z3280 62),Z7624,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R Z7739 u58 58),(R u1 Z43 1)⟩,⟨Z1007,Z4850,Z1007,Z1007⟩,⟨(R u127 Z1618 127),(R Z5829 u124 124),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u49 Z2505 49),(R Z7237 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z300,Z3861,(R Z7840 u58 58),Z300⟩,⟨(R Z1146 u70 70),Z5262,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1849,(R Z6794 u88 88),Z1849,Z1849⟩,⟨(R u49 Z2688 49),Z7450,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4324,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1306,Z5403,Z1306,Z1306⟩,⟨Z2029,(R Z6936 u70 70),Z2029,Z2029⟩,⟨Z2999,Z7552,Z2999,Z2999⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z4612 u124 124),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1490,Z5655,Z1490,Z1490⟩,⟨(R u107 Z2233 107),(R Z7023 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3351,(R Z7646 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3682,Z7763,(R u65 Z115 65)⟩,⟨(R Z1038 u88 88),Z4876,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u16 Z1644 16),(R Z6302 u88 88),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2521 113),Z7277,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z334,Z4002,Z334,Z334⟩,⟨Z1162,Z5287,Z1162,Z1162⟩,⟨Z1879,(R (R Z6827 u58 58) u88 88),Z1879,Z1879⟩,⟨(R u62 Z2754 62),Z7480,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4404,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1365,Z5454,Z1365,Z1365⟩,⟨Z2058,(R Z6958 u70 70),Z2058,Z2058⟩,⟨(R Z3078 u58 58),(R Z7573 u88 88),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z883,Z4768,Z883,Z883⟩,⟨Z1516,Z5688,Z1516,Z1516⟩,⟨(R u107 Z2273 107),Z7098,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3472,(R Z7663 u88 88),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3737,Z7779,(R u76 Z172 76)⟩,⟨Z1090,Z5200,Z1090,Z1090⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6567,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2557 113),Z7410,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z353,Z4198,Z353,Z353⟩,⟨(R Z1196 u88 88),Z5330,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z1931 109),Z6855,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2823 120),(R Z7503 u88 88),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4504 u124 124),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1403,Z5476,Z1403,Z1403⟩,⟨(R u120 Z2092 120),(R (R Z6975 u70 70) u88 88),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u62 (R Z3184 u58 58) 62),Z7598,(R u62 (R Z3184 u58 58) 62),(R u62 (R Z3184 u58 58) 62)⟩⟩,⟨⟨Z960,Z4789,Z960,Z960⟩,⟨(R u78 Z1559 78),Z5726,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2325 109),Z7140,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3524,(R Z7684 u88 88),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3547,Z7691,(R u1 Z8 1)⟩,⟨Z971,(R Z4796 u124 124),Z971,Z971⟩,⟨Z1575,(R Z5740 u124 124),Z1575,Z1575⟩,⟨(R u45 Z2330 45),Z7147,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u76 Z178 76),Z3760,(R Z7785 u58 58),(R u76 Z178 76)⟩,⟨Z1096,Z5210,Z1096,Z1096⟩,⟨Z1755,(R Z6682 u58 58),Z1755,Z1755⟩,⟨(R u49 Z2579 49),Z7415,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 Z358 16),Z4212,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1203,Z5353,Z1203,Z1203⟩,⟨Z1949,Z6868,Z1949,Z1949⟩,⟨(R u120 Z2868 120),(R Z7511 u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u45 Z634 45),Z4522,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1410,Z5488,Z1410,Z1410⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6981 u70 70) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u127 Z3246 127),(R Z7603 u58 58),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,Z7726,(R u65 Z31 65)⟩,⟨Z996,Z4820,Z996,Z996⟩,⟨(R u127 Z1605 127),(R Z5780 u124 124),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u16 Z2455 16),(R Z7200 u58 58),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u65 Z233 65),Z3816,Z7822,(R u65 Z233 65)⟩,⟨Z1112,Z5247,Z1112,Z1112⟩,⟨(R u43 Z1793 43),Z6747,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R Z2651 u56 56),(R Z7433 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z386,Z4256,Z386,Z386⟩,⟨(R u26 Z1255 26),(R Z5379 u124 124),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R Z1991 u70 70),(R Z6902 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u113 Z2924 113),Z7535,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4570,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u76 Z1456 76),(R Z5548 u124 124),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨Z2206,(R Z7003 u70 70),Z2206,Z2206⟩,⟨(R u120 Z3310 120),(R Z7630 u58 58),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,Z7749,(R u65 Z65 65)⟩,⟨Z1018,Z4859,Z1018,Z1018⟩,⟨Z1629,(R Z5954 u70 70),Z1629,Z1629⟩,⟨(R u113 Z2510 113),(R Z7246 u58 58),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z315,Z3868,Z7847,Z315⟩,⟨Z1151,Z5270,Z1151,Z1151⟩,⟨Z1859,(R Z6804 u58 58),Z1859,Z1859⟩,⟨(R u113 Z2713 113),Z7457,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z4334,(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R u26 Z1313 26),Z5423,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2043 u111 111),(R Z6941 u70 70),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7560,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u16 Z797 16),(R Z4640 u124 124),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1499,Z5664,Z1499,Z1499⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7030 u70 70),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3372,(R Z7651 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3708,(R Z7768 u58 58),(R u65 Z127 65)⟩,⟨Z1063,Z4884,Z1063,Z1063⟩,⟨Z1658,Z6397,Z1658,Z1658⟩,⟨(R u49 Z2528 49),Z7286,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z342,Z4012,Z342,Z342⟩,⟨Z1167,(R Z5300 u124 124),Z1167,Z1167⟩,⟨Z1887,Z6839,Z1887,Z1887⟩,⟨(R u120 Z2773 120),(R Z7486 u58 58),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u107 Z557 107),Z4476,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1385,Z5459,Z1385,Z1385⟩,⟨(R u120 Z2078 120),(R Z6963 u70 70),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7583,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨Z922,Z4774,Z922,Z922⟩,⟨Z1521,Z5709,Z1521,Z1521⟩,⟨(R u45 Z2309 45),(R Z7112 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3496,(R (R Z7671 u58 58) u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3555,Z7697,(R u65 Z19 65)⟩,⟨Z983,Z4803,Z983,Z983⟩,⟨Z1583,Z5755,Z1583,Z1583⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7168 u58 58),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u76 Z184 76),Z3765,Z7790,(R u76 Z184 76)⟩,⟨Z1100,Z5214,Z1100,Z1100⟩,⟨Z1770,(R Z6713 u70 70),Z1770,Z1770⟩,⟨(R u113 Z2603 113),(R Z7421 u58 58),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 Z362 16),Z4220,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1209,(R Z5360 u124 124),Z1209,Z1209⟩,⟨Z1956,(R Z6872 u58 58),Z1956,Z1956⟩,⟨(R u120 Z2874 120),Z7521,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4530,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1414 26),(R Z5496 u124 124),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2155,(R (R Z6990 u58 58) u70 70),Z2155,Z2155⟩,⟨(R u127 (R Z3260 u111 111) 127),Z7611,(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,Z7731,(R u1 Z36 1)⟩,⟨Z1000,Z4839,Z1000,Z1000⟩,⟨Z1610,Z5797,Z1610,Z1610⟩,⟨(R (R Z2485 u80 80) u111 111),Z7221,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z263,Z3823,(R Z7830 u58 58),Z263⟩,⟨Z1126,Z5252,Z1126,Z1126⟩,⟨(R u107 Z1819 107),Z6779,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2661 120),Z7440,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z4284,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1292,(R Z5387 u124 124),Z1292,Z1292⟩,⟨(R Z1995 u70 70),(R Z6913 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2942,Z7542,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z732 16),Z4592,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1471,Z5567,Z1471,Z1471⟩,⟨(R u43 Z2222 43),(R (R Z7007 u58 58) u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3321,(R Z7638 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3656,Z7753,(R Z87 u70 70)⟩,⟨Z1025,Z4863,Z1025,Z1025⟩,⟨Z1636,Z6006,Z1636,Z1636⟩,⟨(R u113 Z2514 113),Z7253,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z323,Z3876,(R Z7852 u58 58),Z323⟩,⟨Z1155,Z5277,Z1155,Z1155⟩,⟨Z1866,Z6812,Z1866,Z1866⟩,⟨(R u113 Z2720 113),Z7467,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z4346,(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u26 Z1321 26),(R Z5428 u124 124),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2048 u111 111),(R (R Z6947 u70 70) u88 88),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u107 Z3045 107),(R Z7566 u58 58),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4664 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1506,Z5672,Z1506,Z1506⟩,⟨(R u43 Z2245 43),Z7052,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3380,(R Z7655 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,Z3715,Z7772,Z141⟩,⟨Z1070,(R Z4895 u124 124),Z1070,Z1070⟩,⟨(R Z1674 u80 80),Z6447,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2550 113),Z7398,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z346,Z4031,Z346,Z346⟩,⟨Z1187,Z5317,Z1187,Z1187⟩,⟨(R u45 Z1892 45),Z6847,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2809 u56 56) u63 63),Z7490,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4486,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1390,Z5466,Z1390,Z1390⟩,⟨(R u120 Z2083 120),(R Z6967 u70 70),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u109 Z3151 109),Z7588,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z932,Z4778,Z932,Z932⟩,⟨(R u26 Z1530 26),(R Z5714 u124 124),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2314 109),Z7128,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3503,(R Z7675 u88 88),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,Z7711,(R u65 Z23 65)⟩,⟨Z988,Z4807,Z988,Z988⟩,⟨(R Z1596 u63 63),Z5762,(R Z1596 u63 63),(R Z1596 u63 63)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7189,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z190,Z3793,(R Z7794 u58 58),Z190⟩,⟨Z1104,(R Z5219 u124 124),Z1104,Z1104⟩,⟨Z1775,(R Z6725 u70 70),Z1775,Z1775⟩,⟨(R u113 Z2614 113),(R Z7425 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z366,Z4232,Z366,Z366⟩,⟨Z1218,Z5367,Z1218,Z1218⟩,⟨Z1964,Z6880,Z1964,Z1964⟩,⟨(R u120 Z2883 120),Z7526,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4542 u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1422,Z5526,Z1422,Z1422⟩,⟨Z2195,(R Z6995 u70 70),Z2195,Z2195⟩,⟨Z3264,Z7618,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,Z7736,(R u1 Z40 1)⟩,⟨Z1004,Z4844,Z1004,Z1004⟩,⟨(R u127 Z1614 127),(R Z5808 u124 124),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u49 Z2493 49),(R Z7228 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z271 u14 14),Z3858,(R Z7835 u58 58),(R Z271 u14 14)⟩,⟨(R (R Z1142 u70 70) u88 88),Z5259,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1833,Z6788,Z1833,Z1833⟩,⟨(R Z2678 u124 124),Z7447,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4302 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1302 u90 90),Z5397,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2018,(R Z6933 u70 70),Z2018,Z2018⟩,⟨(R (R Z2996 u90 90) u124 124),Z7549,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4602,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1487,(R Z5578 u124 124),Z1487,Z1487⟩,⟨(R u107 Z2229 107),(R (R Z7020 u58 58) u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3326,(R Z7643 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3675,Z7760,(R u1 Z100 1)⟩,⟨Z1035,Z4870,Z1035,Z1035⟩,⟨(R u16 Z1641 16),(R Z6097 u70 70),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2518 113),(R Z7263 u58 58),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z331,Z3982,Z331,Z331⟩,⟨Z1159,(R Z5282 u124 124),Z1159,Z1159⟩,⟨Z1875,(R Z6820 u88 88),Z1875,Z1875⟩,⟨Z2734,Z7476,Z2734,Z2734⟩⟩,⟨⟨(R u43 Z531 43),(R Z4358 u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R u26 Z1332 26) u58 58),Z5448,(R (R u26 Z1332 26) u58 58),(R (R u26 Z1332 26) u58 58)⟩,⟨Z2053,(R Z6954 u70 70),Z2053,Z2053⟩,⟨(R Z3074 u58 58),(R Z7570 u88 88),(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4684 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1513,Z5681,Z1513,Z1513⟩,⟨(R u107 Z2269 107),Z7086,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3463,(R Z7659 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3722,Z7776,(R Z165 u12 12)⟩,⟨Z1077,Z5197,Z1077,Z1077⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6526 u58 58),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2554 113),Z7405,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z350,Z4192,Z350,Z350⟩,⟨Z1191,Z5321,Z1191,Z1191⟩,⟨(R u109 Z1924 109),Z6851,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2819 120),(R Z7499 u58 58),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u76 Z611 76),Z4494,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1395,Z5473,Z1395,Z1395⟩,⟨(R u120 Z2089 120),(R (R Z6972 u70 70) u88 88),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u62 (R Z3181 u58 58) 62),(R Z7595 u58 58),(R u62 (R Z3181 u58 58) 62),(R u62 (R Z3181 u58 58) 62)⟩⟩,⟨⟨Z957,Z4785,Z957,Z957⟩,⟨Z1547,Z5720,Z1547,Z1547⟩,⟨(R u109 Z2322 109),Z7137,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3517,(R (R Z7680 u58 58) u88 88),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,(R Z7721 u58 58),(R u65 Z27 65)⟩,⟨Z992,Z4815,Z992,Z992⟩,⟨Z1601,Z5769,Z1601,Z1601⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7193,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3800,(R Z7806 u58 58),(R u1 Z206 1)⟩,⟨Z1108,Z5226,Z1108,Z1108⟩,⟨Z1781,(R Z6736 u88 88),Z1781,Z1781⟩,⟨Z2628,(R Z7429 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u16 Z370 16),Z4236,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1225 u56 56),Z5374,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1975,(R Z6891 u70 70),Z1975,Z1975⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7530,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u78 Z716 78),Z4560,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1431,Z5542,Z1431,Z1431⟩,⟨Z2202,(R (R Z6999 u58 58) u70 70),Z2202,Z2202⟩,⟨Z3283,(R Z7625 u58 58),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,Z7740,(R u1 Z44 1)⟩,⟨Z1008,Z4851,Z1008,Z1008⟩,⟨Z1619,Z5838,Z1619,Z1619⟩,⟨(R u113 Z2506 113),Z7238,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z307,Z3862,Z7841,Z307⟩,⟨(R (R Z1147 u70 70) u88 88),Z5263,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1850,Z6796,Z1850,Z1850⟩,⟨(R u49 Z2694 49),(R Z7451 u58 58),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z455,Z4326,Z455,Z455⟩,⟨(R u26 Z1308 26),(R Z5405 u124 124),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2032,(R Z6937 u70 70),Z2032,Z2032⟩,⟨(R u43 Z3002 43),Z7554,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z776 u111 111),Z4624,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1493,Z5657,Z1493,Z1493⟩,⟨(R u107 Z2234 107),(R (R Z7025 u58 58) u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3352,(R Z7647 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,(R Z7764 u58 58),(R u65 Z117 65)⟩,⟨(R Z1040 u88 88),Z4877,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u16 Z1645 16),Z6330,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2522,Z7278,Z2522,Z2522⟩⟩,⟨⟨Z335,Z4004,Z335,Z335⟩,⟨Z1163,(R Z5289 u124 124),Z1163,Z1163⟩,⟨Z1882,(R Z6828 u88 88),Z1882,Z1882⟩,⟨(R Z2757 u56 56),(R Z7481 u58 58),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z4412 u124 124),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1371,Z5455,Z1371,Z1371⟩,⟨Z2060,(R (R Z6959 u70 70) u88 88),Z2060,Z2060⟩,⟨Z3105,(R Z7574 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u26 Z894 26),Z4769,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1517,Z5693,Z1517,Z1517⟩,⟨(R u107 (R u76 Z2275 76) 107),Z7102,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3488,(R (R Z7665 u58 58) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z173,Z3739,(R Z7780 u58 58),Z173⟩,⟨Z1091,Z5202,Z1091,Z1091⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6586,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2558 113),(R Z7411 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z354,Z4200,Z354,Z354⟩,⟨(R Z1197 u88 88),Z5332,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z1936 109),Z6857,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u127 Z2828 127),(R Z7506 u88 88),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u76 Z615 76),Z4514,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1404,(R Z5478 u124 124),Z1404,Z1404⟩,⟨(R u120 Z2094 120),(R (R Z6976 u70 70) u88 88),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u127 Z3239 127),Z7599,(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩,⟨⟨Z967,Z4791,Z967,Z967⟩,⟨(R (R Z1567 u90 90) u126 126),Z5727,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2326 109),Z7141,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3525,(R (R Z7685 u58 58) u88 88),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3548,Z7693,(R u1 Z11 1)⟩,⟨Z972,Z4799,Z972,Z972⟩,⟨Z1577,(R Z5744 u124 124),Z1577,Z1577⟩,⟨(R u45 Z2331 45),(R Z7150 u58 58),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z179,Z3761,Z7786,Z179⟩,⟨Z1097,Z5211,Z1097,Z1097⟩,⟨Z1756,(R Z6709 u58 58),Z1756,Z1756⟩,⟨(R u49 Z2588 49),Z7417,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z359,Z4214,Z359,Z359⟩,⟨Z1204,Z5355,Z1204,Z1204⟩,⟨Z1950,Z6869,Z1950,Z1950⟩,⟨(R u120 Z2869 120),Z7512,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u45 Z638 45),Z4524,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1411,Z5489,Z1411,Z1411⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6986 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u127 Z3252 127),Z7604,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R Z7728 u58 58),(R u65 Z32 65)⟩,⟨Z997,Z4821,Z997,Z997⟩,⟨Z1606,Z5791,Z1606,Z1606⟩,⟨Z2456,Z7201,Z2456,Z2456⟩⟩,⟨⟨(R u65 Z237 65),Z3817,(R Z7825 u58 58),(R u65 Z237 65)⟩,⟨Z1113,Z5248,Z1113,Z1113⟩,⟨(R u43 Z1801 43),Z6758,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R Z2653 u56 56),Z7434,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z4268,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1258 26),Z5382,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R Z1992 u70 70),(R (R Z6905 u70 70) u88 88),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u113 Z2928 113),Z7536,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4572,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5554,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2213 43),(R Z7004 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3318,(R Z7632 u58 58),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3652,Z7750,(R u65 Z69 65)⟩,⟨Z1019,Z4860,Z1019,Z1019⟩,⟨Z1630,Z5970,Z1630,Z1630⟩,⟨(R u113 Z2511 113),Z7247,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z318,Z3873,(R Z7848 u58 58),Z318⟩,⟨Z1152,Z5271,Z1152,Z1152⟩,⟨Z1862,Z6805,Z1862,Z1862⟩,⟨(R u113 Z2714 113),(R Z7459 u58 58),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4336,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u26 Z1315 26),Z5424,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2044 u111 111),(R Z6942 u70 70),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u107 Z3041 107),(R Z7562 u58 58),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u16 (R (R Z799 u12 12) u14 14) 16),Z4652,(R u16 (R (R Z799 u12 12) u14 14) 16),(R u16 (R (R Z799 u12 12) u14 14) 16)⟩,⟨Z1500,Z5666,Z1500,Z1500⟩,⟨Z2242,(R (R Z7032 u58 58) u70 70),Z2242,Z2242⟩,⟨Z3373,(R Z7652 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3710,Z7769,(R u65 Z128 65)⟩,⟨Z1064,(R Z4886 u124 124),Z1064,Z1064⟩,⟨Z1664,Z6399,Z1664,Z1664⟩,⟨(R u49 Z2529 49),(R Z7288 u58 58),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z343,Z4016,Z343,Z343⟩,⟨Z1173,(R Z5304 u124 124),Z1173,Z1173⟩,⟨Z1888,Z6842,Z1888,Z1888⟩,⟨(R u120 Z2776 120),Z7487,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u107 Z558 107),Z4478,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1387,(R Z5461 u124 124),Z1387,Z1387⟩,⟨Z2079,(R Z6964 u70 70),Z2079,Z2079⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7584,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨Z925,Z4775,Z925,Z925⟩,⟨(R u62 Z1523 62),Z5710,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u45 Z2310 45),(R (R Z7116 u58 58) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3498,(R Z7672 u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3559,(R Z7703 u58 58),(R u65 Z20 65)⟩,⟨Z984,Z4804,Z984,Z984⟩,⟨Z1584,Z5756,Z1584,Z1584⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7169,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u76 Z185 76),Z3769,Z7791,(R u76 Z185 76)⟩,⟨Z1101,Z5215,Z1101,Z1101⟩,⟨Z1771,(R (R Z6719 u70 70) u88 88),Z1771,Z1771⟩,⟨(R u113 Z2604 113),Z7422,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z363,Z4224,Z363,Z363⟩,⟨Z1212,Z5363,Z1212,Z1212⟩,⟨Z1959,Z6873,Z1959,Z1959⟩,⟨(R u120 Z2877 120),Z7523,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4532,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u26 Z1415 26),(R Z5500 u124 124),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R Z2176 u58 58),(R Z6991 u70 70),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R u127 (R Z3261 u111 111) 127),Z7613,(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3606,(R Z7732 u58 58),(R u1 Z37 1)⟩,⟨Z1001,Z4840,Z1001,Z1001⟩,⟨(R u127 Z1611 127),(R Z5799 u124 124),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R (R Z2486 u80 80) u111 111),(R Z7225 u58 58),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨(R Z268 u14 14),Z3825,Z7831,(R Z268 u14 14)⟩,⟨Z1128,Z5253,Z1128,Z1128⟩,⟨(R u107 Z1827 107),(R Z6781 u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2666 120),(R Z7442 u58 58),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4288,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1293,Z5390,Z1293,Z1293⟩,⟨Z1996,(R (R Z6915 u58 58) u70 70),Z1996,Z1996⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7544 u58 58),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z750,Z4594,Z750,Z750⟩,⟨Z1477,(R Z5569 u124 124),Z1477,Z1477⟩,⟨(R u43 Z2224 43),(R Z7008 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3322,(R Z7639 u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,Z3668,Z7754,Z88⟩,⟨Z1029,(R Z4865 u124 124),Z1029,Z1029⟩,⟨(R u16 Z1637 16),Z6010,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2515 113),(R Z7255 u58 58),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z328,Z3878,Z328,Z328⟩,⟨Z1156,Z5278,Z1156,Z1156⟩,⟨Z1867,(R Z6816 u58 58),Z1867,Z1867⟩,⟨(R u113 Z2725 113),(R Z7472 u58 58),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4348,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u26 Z1324 26),Z5443,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2049,(R Z6949 u70 70),Z2049,Z2049⟩,⟨Z3061,(R Z7567 u88 88),Z3061,Z3061⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4674,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1507,Z5673,Z1507,Z1507⟩,⟨(R u43 Z2247 43),Z7073,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3388,(R Z7656 u88 88),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z160,Z3716,Z7773,Z160⟩,⟨Z1071,Z5193,Z1071,Z1071⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z6458 u88 88),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),(R Z7399 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z347,Z4032,Z347,Z347⟩,⟨Z1188,Z5318,Z1188,Z1188⟩,⟨(R u45 Z1899 45),Z6848,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u127 (R u120 Z2815 120) 127),Z7492,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4488,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1391,Z5467,Z1391,Z1391⟩,⟨(R u120 Z2085 120),(R (R Z6969 u58 58) u70 70),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u62 Z3173 62),Z7590,(R u62 Z3173 62),(R u62 Z3173 62)⟩⟩,⟨⟨(R Z933 u90 90),Z4779,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u62 (R u26 Z1532 26) 62),Z5717,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u109 Z2315 109),Z7131,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3505,(R (R Z7676 u58 58) u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3569,Z7713,(R u65 Z24 65)⟩,⟨Z989,Z4808,Z989,Z989⟩,⟨(R Z1597 u63 63),Z5763,(R Z1597 u63 63),(R Z1597 u63 63)⟩,⟨(R u109 Z2360 109),(R Z7190 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z194,Z3794,Z7795,Z194⟩,⟨Z1105,Z5223,Z1105,Z1105⟩,⟨Z1778,(R Z6730 u70 70),Z1778,Z1778⟩,⟨(R u113 Z2616 113),(R Z7426 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z367 16),Z4233,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1222,Z5368,Z1222,Z1222⟩,⟨Z1965,Z6882,Z1965,Z1965⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7527,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4544 u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u26 Z1424 26),Z5527,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2197,(R Z6996 u70 70),Z2197,Z2197⟩,⟨(R u62 Z3276 62),(R Z7621 u58 58),(R u62 Z3276 62),(R u62 Z3276 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,Z7737,(R u1 Z41 1)⟩,⟨Z1005,(R Z4846 u124 124),Z1005,Z1005⟩,⟨(R u127 Z1616 127),Z5823,(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R u49 Z2495 49),(R Z7232 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3859,Z7836,(R Z272 u14 14)⟩,⟨(R (R Z1144 u70 70) u88 88),Z5260,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1837,(R Z6791 u58 58),Z1837,Z1837⟩,⟨Z2681,Z7448,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z440 65),(R Z4304 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1304 u90 90),Z5398,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2020,(R (R Z6934 u70 70) u88 88),Z2020,Z2020⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7550 u58 58),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4604,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1488,Z5653,Z1488,Z1488⟩,⟨(R u107 Z2230 107),(R Z7021 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3328,(R Z7644 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3677,(R Z7761 u58 58),(R u1 Z102 1)⟩,⟨(R Z1036 u88 88),Z4871,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u16 Z1642 16),(R Z6099 u70 70),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2519 113),(R Z7270 u58 58),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z332,Z3984,Z332,Z332⟩,⟨Z1160,Z5285,Z1160,Z1160⟩,⟨Z1876,(R Z6823 u88 88),Z1876,Z1876⟩,⟨(R u62 Z2743 62),(R Z7477 u58 58),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z4360 u124 124),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R (R u26 Z1333 26) u58 58),Z5449,(R (R u26 Z1333 26) u58 58),(R (R u26 Z1333 26) u58 58)⟩,⟨Z2054,(R Z6956 u70 70),Z2054,Z2054⟩,⟨(R Z3075 u58 58),(R Z7571 u88 88),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4698 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1514,Z5682,Z1514,Z1514⟩,⟨(R u107 Z2270 107),(R Z7093 u58 58),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3465,(R Z7660 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3733,Z7777,(R Z166 u12 12)⟩,⟨Z1083,Z5198,Z1083,Z1083⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6562 u58 58),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2555 113),Z7406,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z351,Z4194,Z351,Z351⟩,⟨Z1192,Z5322,Z1192,Z1192⟩,⟨(R u109 Z1925 109),Z6852,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u127 (R u120 Z2821 120) 127),Z7500,(R u127 (R u120 Z2821 120) 127),(R u127 (R u120 Z2821 120) 127)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4496,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1397,Z5474,Z1397,Z1397⟩,⟨Z2090,(R (R Z6973 u70 70) u88 88),Z2090,Z2090⟩,⟨(R u62 Z3182 62),Z7596,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z958,Z4787,Z958,Z958⟩,⟨(R u78 Z1548 78),(R Z5722 u124 124),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2323 109),Z7138,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3519,(R Z7681 u88 88),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,Z7722,(R u65 Z28 65)⟩,⟨Z993,Z4816,Z993,Z993⟩,⟨(R u127 Z1602 127),(R Z5771 u124 124),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7195,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3810,Z7811,(R u1 Z207 1)⟩,⟨Z1109,Z5227,Z1109,Z1109⟩,⟨Z1782,Z6737,Z1782,Z1782⟩,⟨Z2648,(R Z7430 u88 88),Z2648,Z2648⟩⟩,⟨⟨(R u16 Z371 16),(R Z4242 u124 124),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1226 u56 56),Z5375,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1981,(R Z6892 u70 70),Z1981,Z1981⟩,⟨(R u120 (R Z2892 u88 88) 120),Z7531,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4564,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1444,Z5543,Z1444,Z1444⟩,⟨Z2203,(R Z7000 u70 70),Z2203,Z2203⟩,⟨(R u127 (R u120 Z3298 120) 127),Z7626,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R Z7746 u58 58),(R u1 Z45 1)⟩,⟨Z1009,Z4853,Z1009,Z1009⟩,⟨Z1625,(R Z5840 u124 124),Z1625,Z1625⟩,⟨(R u113 Z2507 113),Z7239,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z308,Z3863,(R Z7842 u58 58),Z308⟩,⟨Z1148,(R Z5265 u124 124),Z1148,Z1148⟩,⟨Z1853,Z6797,Z1853,Z1853⟩,⟨(R u49 Z2700 49),Z7452,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z459,Z4328,Z459,Z459⟩,⟨(R u26 Z1309 26),(R Z5409 u124 124),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2035,(R Z6938 u70 70),Z2035,Z2035⟩,⟨(R u43 Z3007 43),Z7556,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u16 Z785 16),Z4628,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1494,Z5658,Z1494,Z1494⟩,⟨(R u107 Z2238 107),(R Z7026 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3353,(R Z7648 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,Z7765,(R u65 Z118 65)⟩,⟨(R Z1041 u88 88),Z4878,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1647,Z6338,Z1647,Z1647⟩,⟨(R u49 Z2523 49),Z7280,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z336,Z4006,Z336,Z336⟩,⟨Z1164,Z5293,Z1164,Z1164⟩,⟨Z1884,Z6833,Z1884,Z1884⟩,⟨(R u120 Z2763 120),Z7482,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u107 Z551 107),Z4470,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1381,Z5456,Z1381,Z1381⟩,⟨Z2062,(R Z6960 u70 70),Z2062,Z2062⟩,⟨(R u62 (R u45 Z3111 45) 62),(R (R Z7576 u58 58) u88 88),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨(R u26 Z898 26),Z4770,(R u26 Z898 26),(R u26 Z898 26)⟩,⟨Z1518,(R Z5695 u124 124),Z1518,Z1518⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z7105 u58 58),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3489,(R Z7666 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3756,Z7781,(R u76 Z175 76)⟩,⟨Z1093,Z5203,Z1093,Z1093⟩,⟨Z1731,(R Z6594 u58 58),Z1731,Z1731⟩,⟨Z2574,Z7412,Z2574,Z2574⟩⟩,⟨⟨(R u16 Z355 16),Z4206,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1198 u88 88),Z5335,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1939,Z6862,Z1939,Z1939⟩,⟨(R u127 Z2831 127),(R Z7507 u88 88),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4516,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1407,Z5481,Z1407,Z1407⟩,⟨(R u120 Z2095 120),(R (R Z6977 u70 70) u88 88),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u127 Z3241 127),Z7600,(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩,⟨⟨Z968,Z4792,Z968,Z968⟩,⟨Z1572,(R Z5729 u124 124),Z1572,Z1572⟩,⟨(R u109 Z2327 109),Z7142,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3540,(R Z7686 u88 88),Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32510 ok32510)
