import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s42028 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114783987) (lf 90170691354660) (lf 57349)) (node (lf 3959676955) (lf 12080144436) (lf 3959676955) (lf 3959676955)) (node (lf 31339772813337) (lf 116559775957036) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704738771093) (lf 1098994318964588586) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 79791760605864921497911300) (lf 3375385) (lf 9002812838871671652388) (lf 79791760605864921497911300)) (node (lf 125905424130181) (lf 7527028265980833103888) (lf 125905424130181) (lf 125905424130181)) (node (lf 8523341855) (lf 7822320312737077985344) (lf 8523341855) (lf 8523341855)) (node (lf 1810643) (lf 7674512142180183867400) (lf 1810643) (lf 1810643))) (node (node (lf 5301739535) (lf 3342661) (lf 1098992666072973360) (lf 5301739535)) (node (lf 26941055131685) (lf 9371765728147973521432) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259986953) (lf 1004393985764278284) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876069) (lf 8707502790911056789516) (lf 1876069) (lf 1876069))) (node (node (lf 5704458261) (lf 3539321) (lf 5704458261) (lf 5704458261)) (node (lf 92487031319405306755432466) (lf 6862999535715749363752) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644900102929465358) (lf 116009886548010) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1639370194860933164) (lf 8781713105571002810380) (lf 1639370194860933164) (lf 1639370194860933164)))) (node (node (node (lf 1335443) (lf 8523833451) (lf 1044928582776586282) (lf 1335443)) (node (lf 10551960982613777367054) (lf 954868685058244672) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 3825541145) (lf 7822284277342989189172) (lf 3825541145) (lf 3825541145)) (node (lf 974919) (lf 130856044576816) (lf 974919) (lf 974919))) (node (node (lf 110512261243017) (lf 3178789) (lf 1044926379994775590) (lf 110512261243017)) (node (lf 819747502366670982) (lf 8264961079325340647440) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 4362592313) (lf 113263388508236) (lf 4362592313) (lf 4362592313)) (node (lf 6510321741) (lf 8560027915313891016712) (lf 6510321741) (lf 6510321741))) (node (node (lf 927828394321764486) (lf 3375445) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 59926403915789) (lf 123155503644696) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769540) (lf 1062965519932293132) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676933) (lf 87970325921804) (lf 15906676933) (lf 15906676933))) (node (node (lf 954862087049461892) (lf 900827137522073616) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825639475) (lf 7600896320263237877800) (lf 3825639475) (lf 3825639475)) (node (lf 53331750412365) (lf 950352990869733412) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735119) (lf 78069084061710) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 13221568645) (lf 17114783935) (lf 107762877497400) (lf 13221568645)) (node (lf 106113677910169) (lf 13825065027) (lf 106113677910169) (lf 106113677910169)) (node (lf 138001260109995) (lf 7822257256844736544822) (lf 138001260109995) (lf 138001260109995)) (node (lf 1630359) (lf 129756532932664) (lf 1630359) (lf 1630359))) (node (node (lf 13624254603) (lf 3244337) (lf 1071950177184907306) (lf 13624254603)) (node (lf 31339370061861) (lf 113259361976336) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681115941660810297348) (lf 1004392885984198664) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1826975) (lf 855758700152225800) (lf 1826975) (lf 1826975))) (node (node (lf 10035389090457605750792) (lf 3408225) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4228259879) (lf 8264916051025648255006) (lf 4228259879) (lf 4228259879)) (node (lf 8634004080183119200394) (lf 1004400582968360974) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577847527) (lf 747674507715854348) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671546515) (lf 1144021517937393688) (lf 10671546515) (lf 10671546515)) (node (lf 99517816152213) (lf 112161460944936) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027448521) (lf 950357389050527782) (lf 14027448521) (lf 14027448521)) (node (lf 15906709713) (lf 747685509006147604) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 8560036937906308562980) (lf 11208302727)) (node (lf 417827) (lf 5829855753602429288464) (lf 417827) (lf 417827)) (node (lf 69823350956091) (lf 123157516910646) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564368537) (lf 1099008066416705644) (lf 14564368537) (lf 14564368537))) (node (node (lf 112709673787531) (lf 3178813) (lf 114354578456624) (lf 112709673787531)) (node (lf 127554691580068) (lf 8264898033328603856920) (lf 127554691580068) (lf 127554691580068)) (node (lf 1630279) (lf 936823495659749384) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 8781505937789120135176) (lf 1892581) (lf 1892581))) (node (node (lf 936836693155233928) (lf 3178861) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 11142112670088564097038) (lf 7600923336363444011038) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 114912724033677) (lf 950352989795991572) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638012073) (lf 936825693676109836) (lf 15638012073) (lf 15638012073))) (node (node (lf 88520954912905) (lf 11274616867) (lf 88520954912905) (lf 88520954912905)) (node (lf 93696104730989123407855638) (lf 98967589650476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 122606955397162) (lf 1728595) (lf 1728595)) (node (lf 7852679253) (lf 9002776801278559600660) (lf 7852679253) (lf 7852679253))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577781943) (lf 765703206855852070) (lf 77978150488493595035746308)) (node (lf 12550627475) (lf 12214255651) (lf 12550627475) (lf 12550627475)) (node (lf 4362543159) (lf 139649520484396) (lf 4362543159) (lf 4362543159)) (node (lf 9003002018649834406084) (lf 5570494512) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 110510650499207) (lf 3490073) (lf 1071946878650089508) (lf 110510650499207)) (node (lf 8412526040113757855906) (lf 92368640737296) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691372703) (lf 7600977398250670227520) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827019) (lf 87970057420808) (lf 1827019) (lf 1827019))) (node (node (lf 5301854223) (lf 3408201) (lf 1062947375842525234) (lf 5301854223)) (node (lf 3020251173) (lf 7527136356769936703512) (lf 3020251173) (lf 3020251173)) (node (lf 57729796874249) (lf 122604942131212) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258149) (lf 6051198665889813790732) (lf 7047258149) (lf 7047258149))) (node (node (lf 83418980840614172431630340) (lf 3359103) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 102816485367955) (lf 8264952085320225423400) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405666967695) (lf 116010423418930) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906726093) (lf 747685508603494414) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 872488965) (lf 17114816699) (lf 10737877040) (lf 872488965)) (node (lf 88521357582479) (lf 1144019869408149568) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228341803) (lf 109963242962996) (lf 4228341803) (lf 4228341803)) (node (lf 1777875) (lf 116010422566962) (lf 1777875) (lf 1777875))) (node (node (lf 7379454317793297612932) (lf 3309861) (lf 1044926379994841126) (lf 7379454317793297612932)) (node (lf 1035927981061849222) (lf 7527109330774125920272) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575585) (lf 116562057658446) (lf 12953575585) (lf 12953575585)) (node (lf 761933) (lf 747672308692598792) (lf 761933) (lf 761933))) (node (node (lf 26939175854093) (lf 3539285) (lf 26939175854093) (lf 26939175854093)) (node (lf 130303739125901) (lf 6862945487022662680606) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443769480) (lf 1099000914021089292) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 1062937482385784844) (lf 15369543845) (lf 15369543845))) (node (node (lf 2080579607) (lf 9664225296) (lf 2080579607) (lf 2080579607)) (node (lf 3557187605) (lf 7379562412976084877352) (lf 3557187605) (lf 3557187605)) (node (lf 53331750412305) (lf 122606552809508) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911055) (lf 1044913185855242254) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 11074183301) (lf 2089153) (lf 130852622024760) (lf 11074183301)) (node (lf 123708011454623) (lf 14227767331) (lf 123708011454623) (lf 123708011454623)) (node (lf 1126004372998013082) (lf 7379562420672666271798) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510288981) (lf 1044957721847988286) (lf 6510288981) (lf 6510288981))) (node (node (lf 11476885643) (lf 3277107) (lf 855777391849963562) (lf 11476885643)) (node (lf 57728185999397) (lf 139647641436176) (lf 57728185999397) (lf 57728185999397)) (node (lf 112713432342661) (lf 1004396184519131144) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348696) (lf 1062924286098276360) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 114908697059469) (lf 3514795) (lf 114908697059469) (lf 114908697059469)) (node (lf 7449600049) (lf 7822230222052832739358) (lf 7449600049) (lf 7449600049)) (node (lf 59928820162629) (lf 950373880114577422) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 6567806579146423091212) (lf 15503777959) (lf 15503777959))) (node (node (lf 12282159239) (lf 10603487262) (lf 12282159239) (lf 12282159239)) (node (lf 99517749035156) (lf 9371873823335123632168) (lf 99517749035156) (lf 99517749035156)) (node (lf 14027448465) (lf 1004407181648838694) (lf 14027448465) (lf 14027448465)) (node (lf 1990771) (lf 936836693356052500) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13355835527) (lf 3211529) (lf 8560054952304818077732) (lf 13355835527)) (node (lf 1466531) (lf 83572547584016) (lf 1466531) (lf 1466531)) (node (lf 4362592287) (lf 7822284280641524072506) (lf 4362592287) (lf 4362592287)) (node (lf 1008925627771322520) (lf 630578718380752904) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 112711552868493) (lf 3350935) (lf 134148203675696) (lf 112711552868493)) (node (lf 127554691563656) (lf 6862963498122637312024) (lf 127554691563656) (lf 127554691563656)) (node (lf 98531217785703672605851654) (lf 1062972116733624328) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876131) (lf 8707800026287440527368) (lf 1876131) (lf 1876131))) (node (node (lf 3422740499) (lf 3342701) (lf 3422740499) (lf 3422740499)) (node (lf 3288702993) (lf 7600959365160463040542) (lf 3288702993) (lf 3288702993)) (node (lf 130306960629901) (lf 116008409301012) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449960523) (lf 1098955282677366796) (lf 7449960523) (lf 7449960523))) (node (node (lf 720660063086346376) (lf 810742501865848876) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015642841239) (lf 7084387488397454164012) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728707) (lf 122606955462698) (lf 1728707) (lf 1728707)) (node (lf 134706483601589) (lf 936830091722620948) (lf 134706483601589) (lf 134706483601589))))) (node (node (node (node (lf 1335429) (lf 1693418338862825560) (lf 882796797167697958) (lf 1335429)) (node (lf 221197) (lf 1144021519950659638) (lf 221197) (lf 221197)) (node (lf 35737953542169) (lf 8264961099116549947444) (lf 35737953542169) (lf 35737953542169)) (node (lf 9003002017000365523092) (lf 116011630624816) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 84122371432581) (lf 3440925) (lf 8560172045895129923620) (lf 84122371432581)) (node (lf 1368103) (lf 7379472327789397770256) (lf 1368103) (lf 1368103)) (node (lf 140200551866551) (lf 113262583201856) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056403) (lf 1062937482117349384) (lf 2056403) (lf 2056403))) (node (node (lf 113809185431687) (lf 3391821) (lf 936856480001851448) (lf 113809185431687)) (node (lf 3288703013) (lf 7600959361861928157208) (lf 3288703013) (lf 3288703013)) (node (lf 99135754527527676485877768) (lf 122604942196748) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564549) (lf 666609714423037964) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516071190661) (lf 3473791) (lf 99516071190661) (lf 99516071190661)) (node (lf 133603213631667) (lf 7084369471799921393704) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405532684431) (lf 116011228725310) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906676909) (lf 1071944681774759950) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 2483134469) (lf 2089087) (lf 127554087092272) (lf 2483134469)) (node (lf 105014032031887) (lf 13423108168) (lf 105014032031887) (lf 105014032031887)) (node (lf 8254873651) (lf 8265096207105371308084) (lf 8254873651) (lf 8254873651)) (node (lf 1777815) (lf 1062965522482430002) (lf 1777815) (lf 1777815))) (node (node (lf 1006739467) (lf 3424553) (lf 8781713119864653971494) (lf 1006739467)) (node (lf 22542605918217) (lf 7379562399781945344016) (lf 22542605918217) (lf 22542605918217)) (node (lf 581699) (lf 139652204838996) (lf 581699) (lf 581699)) (node (lf 123160135106764) (lf 8781397851398063046664) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 44533509398543) (lf 3473751) (lf 44533509398543) (lf 44533509398543)) (node (lf 1062944631225090188) (lf 7822176178857304195102) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7181279307) (lf 950349690858405902) (lf 7181279307) (lf 7181279307)) (node (lf 7047274567) (lf 738667308461096972) (lf 7047274567) (lf 7047274567))) (node (node (lf 3691175955) (lf 878296495538143256) (lf 3691175955) (lf 3691175955)) (node (lf 3825639445) (lf 105564391079976) (lf 3825639445) (lf 3825639445)) (node (lf 53331750363153) (lf 1062965521542905892) (lf 53331750363153) (lf 53331750363153)) (node (lf 1144045712696983758) (lf 936826793187803150) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 1105927) (lf 3187075) (lf 936856485370658884) (lf 1105927)) (node (lf 864779649745617040) (lf 15033172003) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 483381) (lf 9371810780636921724982) (lf 483381) (lf 483381)) (node (lf 6510288969) (lf 1062965523690389572) (lf 6510288969) (lf 6510288969))) (node (node (lf 1140957195) (lf 3424567) (lf 8560145027595900534826) (lf 1140957195)) (node (lf 57727649128457) (lf 6715326495137909162008) (lf 57727649128457) (lf 57727649128457)) (node (lf 117111747289221) (lf 116007603994632) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101272225) (lf 9002812823478508863496) (lf 15101272225) (lf 15101272225))) (node (node (lf 88520417976457) (lf 3228003) (lf 88520417976457) (lf 88520417976457)) (node (lf 7449436199) (lf 7600878300367170224158) (lf 7449436199) (lf 7449436199)) (node (lf 100344237589254090412032012) (lf 1062972117136277518) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7047028777) (lf 8560054939110678544396) (lf 7047028777) (lf 7047028777))) (node (node (lf 10330428896601853558792) (lf 1144021518340046878) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 134152566636692) (lf 9371954888128416448552) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101206733) (lf 1004417077253636134) (lf 15101206733) (lf 15101206733)) (node (lf 16577896691) (lf 6567779561946705330196) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1122313) (lf 3391755) (lf 855774093315014692) (lf 1122313)) (node (lf 88255274378863047984037892) (lf 8264852992934283558928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638576148511) (lf 112162668904506) (lf 34638576148511) (lf 34638576148511)) (node (lf 680011) (lf 6051171642093026263048) (lf 680011) (lf 680011))) (node (node (lf 7527046280383705464964) (lf 3473729) (lf 1071961172301299760) (lf 7527046280383705464964)) (node (lf 129205167038635) (lf 6715425574329711493144) (lf 129205167038635) (lf 129205167038635)) (node (lf 15503843527) (lf 950340894631034892) (lf 15503843527) (lf 15503843527)) (node (lf 1892515) (lf 720654015100207116) (lf 1892515) (lf 1892515))) (node (node (lf 12013707411) (lf 3228021) (lf 12013707411) (lf 12013707411)) (node (lf 26941055115281) (lf 113260301500446) (lf 26941055115281) (lf 26941055115281)) (node (lf 8707854109071898132620) (lf 950373880517230612) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726059) (lf 1062926485121597452) (lf 15906726059) (lf 15906726059))) (node (node (lf 972865490711134344) (lf 11543273516) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 135802505322663) (lf 7600959372857044434988) (lf 135802505322663) (lf 135802505322663)) (node (lf 48933972254741) (lf 1004410480452206634) (lf 48933972254741) (lf 48933972254741)) (node (lf 134706416484532) (lf 9002812830075578630164) (lf 134706416484532) (lf 134706416484532))))) (node (node (node (node (lf 1597575) (lf 1693418338057388088) (lf 93469226237994) (lf 1597575)) (node (lf 1302559) (lf 12482797626) (lf 1302559) (lf 1302559)) (node (lf 3825639449) (lf 7379535397975390371892) (lf 3825639449) (lf 3825639449)) (node (lf 680007) (lf 127557509644336) (lf 680007) (lf 680007))) (node (node (lf 110511187370117) (lf 3440927) (lf 765703199339659302) (lf 110511187370117)) (node (lf 100616656707719) (lf 6715425569931664982032) (lf 100616656707719) (lf 100616656707719)) (node (lf 1144019871287689374) (lf 139650862661696) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 2056347) (lf 738665108900970504) (lf 2056347) (lf 2056347))) (node (node (lf 711647915559436422) (lf 3457359) (lf 8560172060188781084734) (lf 711647915559436422)) (node (lf 7315267629) (lf 8265069170114444247064) (lf 7315267629) (lf 7315267629)) (node (lf 114912455598217) (lf 950373879980359692) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443580645) (lf 738678309214519308) (lf 16443580645) (lf 16443580645))) (node (node (lf 810731505810817156) (lf 878285499884830736) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8929043885775664726162) (lf 100066832859176) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8781650092566125265038) (lf 129756533358700) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 765690005200125966) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4630814725) (lf 14093884494345342271550) (lf 97867272749106) (lf 4630814725)) (node (lf 8191210140627843104910) (lf 13691543628) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 138001528610995) (lf 139650057355316) (lf 138001528610995) (lf 138001528610995)) (node (lf 1827015) (lf 114354779979832) (lf 1827015) (lf 1827015))) (node (node (lf 80396297311661228071944203) (lf 3359023) (lf 882798990016774186) (lf 80396297311661228071944203)) (node (lf 57727649128487) (lf 7527172381168909221904) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663171) (lf 1004379691844468744) (lf 1663171) (lf 1663171)) (node (lf 778271) (lf 7674611221371986198536) (lf 778271) (lf 778271))) (node (node (lf 44533509398537) (lf 3391835) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288686631) (lf 6715389548831227346974) (lf 3288686631) (lf 3288686631)) (node (lf 15772262603) (lf 1004396184921784334) (lf 15772262603) (lf 15772262603)) (node (lf 16040927463) (lf 8707601870102859120652) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268893331) (lf 10200834072) (lf 10268893331) (lf 10268893331)) (node (lf 3557072917) (lf 8265042157312772997160) (lf 3557072917) (lf 3557072917)) (node (lf 123709085573325) (lf 950352991003951142) (lf 123709085573325) (lf 123709085573325)) (node (lf 1958121) (lf 9003056021156922195982) (lf 1958121) (lf 1958121)))) (node (node (node (lf 1543626759) (lf 3293443) (lf 1099009161700474990) (lf 1543626759)) (node (lf 1008911880453030032) (lf 1144037461594194016) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 434221) (lf 9371873831031705026614) (lf 434221) (lf 434221)) (node (lf 5973286937) (lf 1062977070374420584) (lf 5973286937) (lf 5973286937))) (node (node (lf 5167489029) (lf 3211577) (lf 9003074050948594499626) (lf 5167489029)) (node (lf 128104447402149) (lf 6715371531134182948888) (lf 128104447402149) (lf 128104447402149)) (node (lf 7822338331541218279556) (lf 1004407179635572744) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876645) (lf 1098953083654176776) (lf 876645) (lf 876645))) (node (node (lf 720655664502898824) (lf 3178857) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4228177935) (lf 7084387480700872769566) (lf 4228177935) (lf 4228177935)) (node (lf 130305886871749) (lf 116009215361044) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108608430249) (lf 801717702841729036) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10330573028832560988168) (lf 864783498371137576) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 65424767508531) (lf 7379508371979579588652) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709085524113) (lf 1062972118746890278) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577880243) (lf 765693303735009300) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 40133852274697) (lf 3457297) (lf 1062939679261065252) (lf 40133852274697)) (node (lf 95119098552453) (lf 6715371526736136437776) (lf 95119098552453) (lf 95119098552453)) (node (lf 69823216705567) (lf 9371954898024021098554) (lf 69823216705567) (lf 69823216705567)) (node (lf 614427) (lf 7010402333927667777544) (lf 614427) (lf 614427))) (node (node (lf 1171471) (lf 3178821) (lf 1062957271447273520) (lf 1171471)) (node (lf 1053936882281627786) (lf 6863008534118911098904) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1646665) (lf 122606285062156) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 639588116658765836) (lf 1990851) (lf 1990851))) (node (node (lf 1677893651) (lf 3424633) (lf 1677893651) (lf 1677893651)) (node (lf 1466419) (lf 9371954882630858309662) (lf 1466419) (lf 1466419)) (node (lf 44535523139599) (lf 1071972719723921428) (lf 44535523139599) (lf 44535523139599)) (node (lf 16846250155) (lf 8707745985290935238668) (lf 16846250155) (lf 16846250155))) (node (node (lf 221203) (lf 878307492533633076) (lf 221203) (lf 221203)) (node (lf 1107986125593821334) (lf 7822347323339725979692) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 102762089264516544363790356) (lf 1044957720505810986) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023543) (lf 9003074038853966594068) (lf 2023543) (lf 2023543)))))) (node (node (node (node (node (lf 155653) (lf 16577880247) (lf 1044925284241702948) (lf 155653)) (node (lf 10671579283) (lf 13087703092) (lf 10671579283) (lf 10671579283)) (node (lf 3825655861) (lf 9371900847131911159852) (lf 3825655861) (lf 3825655861)) (node (lf 134705007206597) (lf 1099000916034355242) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 79791760605869319544422404) (lf 3408153) (lf 855774093315080228) (lf 79791760605869319544422404)) (node (lf 99517413499013) (lf 7600815242275805528080) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691405495) (lf 8265042170506912530496) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810635) (lf 9002677715489687502856) (lf 1810635) (lf 1810635))) (node (node (lf 2080497675) (lf 3293511) (lf 1062977062656868400) (lf 2080497675)) (node (lf 3288703019) (lf 7084387477402337886232) (lf 3288703019) (lf 3288703019)) (node (lf 57729796874309) (lf 950352989259120652) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315726437) (lf 8781289767206029213708) (lf 7315726437) (lf 7315726437))) (node (node (lf 46732801155093) (lf 3187075) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816619602099) (lf 7084360464600666636328) (lf 102816619602099) (lf 102816619602099)) (node (lf 100949364644900102929432590) (lf 122606956314666) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429720636300764741676) (lf 9003074034455920082956) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 1597587) (lf 8523833403) (lf 1062942981286101034) (lf 1597587)) (node (lf 86441664369572064459407374) (lf 1008913531800387648) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94298575369917379513745432) (lf 8265006135112823734324) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 581655) (lf 130856849883184) (lf 581655) (lf 581655))) (node (node (lf 6198790635083801870468) (lf 3195173) (lf 1062940778772693030) (lf 6198790635083801870468)) (node (lf 1035927981128999074) (lf 100065222246416) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 4362592305) (lf 116561923440716) (lf 4362592305) (lf 4362592305)) (node (lf 794717) (lf 8707601867903835865096) (lf 794717) (lf 794717))) (node (node (lf 927828394254614662) (lf 3391829) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7315234829) (lf 9371954879332323426328) (lf 7315234829) (lf 7315234829)) (node (lf 7969930299079227113608) (lf 1071972719187050508) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676901) (lf 882793497290637324) (lf 15906676901) (lf 15906676901))) (node (node (lf 954862087250813060) (lf 918841536031588368) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339638579221) (lf 8264979106917989695528) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523155985) (lf 1004396186398179364) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718443) (lf 855761998687109134) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 10000375941) (lf 17114718399) (lf 114359947362360) (lf 10000375941)) (node (lf 123705863954585) (lf 13826023502) (lf 123705863954585) (lf 123705863954585)) (node (lf 855786745484361882) (lf 8264979114614571089974) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2023575) (lf 130856044576824) (lf 2023575) (lf 2023575))) (node (node (lf 10403045515) (lf 3309873) (lf 1098971775351783466) (lf 10403045515)) (node (lf 26940786647049) (lf 116557896908816) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681115943859833552900) (lf 950350789967396872) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843297) (lf 882780298319101960) (lf 1843297) (lf 1843297))) (node (node (lf 10035389090457605734408) (lf 3440993) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3288653839) (lf 94568603549726) (lf 3288653839) (lf 3288653839)) (node (lf 1679437) (lf 116008006647822) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 7674593209172499939340) (lf 16040911047) (lf 16040911047))) (node (node (lf 12282159251) (lf 810737553727979550) (lf 12282159251) (lf 12282159251)) (node (lf 134702322573477) (lf 9371864816135868874792) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912858284177) (lf 1004400584578973734) (lf 114912858284177) (lf 114912858284177)) (node (lf 1941713) (lf 87970862727188) (lf 1941713) (lf 1941713)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 765702099828031524) (lf 13355786375)) (node (lf 1351843) (lf 6715299469142098378768) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 9371954895824997842998) (lf 4362592311) (lf 4362592311)) (node (lf 15101272265) (lf 5239505895649074839560) (lf 15101272265) (lf 15101272265))) (node (node (lf 112711552835723) (lf 3244349) (lf 127550328602672) (lf 112711552835723)) (node (lf 1044928033423917192) (lf 92369177608216) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302198343) (lf 1004417075240370184) (lf 5302198343) (lf 5302198343)) (node (lf 1925349) (lf 7674728314962298044424) (lf 1925349) (lf 1925349))) (node (node (lf 936836693155217544) (lf 3244397) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11142328850567259275278) (lf 7822284265248361283614) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 130306155323533) (lf 1004396185324437524) (lf 130306155323533) (lf 130306155323533)) (node (lf 1049465172316979368) (lf 1044912086343614476) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 119307817394325) (lf 11275624488) (lf 119307817394325) (lf 119307817394325)) (node (lf 93696104703966975552176150) (lf 9371756731943835041836) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 696403) (lf 950357389318963242) (lf 696403) (lf 696403)) (node (lf 7852564565) (lf 801722100888240148) (lf 7852564565) (lf 7852564565))))) (node (node (node (node (lf 1106053) (lf 1144050111280365750) (lf 91270202916902) (lf 1106053)) (node (lf 12550627467) (lf 12215148598) (lf 12550627467) (lf 12550627467)) (node (lf 31339772715033) (lf 6863008549512073887796) (lf 31339772715033) (lf 31339772715033)) (node (lf 8117540287063797563540) (lf 14160429104) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 92919001325703) (lf 3522841) (lf 1098968476816965668) (lf 92919001325703)) (node (lf 8412490009117514285188) (lf 9371702673355143708688) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200686117047) (lf 112163071557696) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056415) (lf 87970057486344) (lf 2056415) (lf 2056415))) (node (node (lf 87420906365067) (lf 3424585) (lf 1071954575231483954) (lf 87420906365067)) (node (lf 24741897609229) (lf 7600923333064909127704) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485877828) (lf 950357387305697292) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852630117) (lf 6272559594774731063308) (lf 7852630117) (lf 7852630117))) (node (node (lf 99516071190675) (lf 3383707) (lf 99516071190675) (lf 99516071190675)) (node (lf 133603213615283) (lf 98967321215016) (lf 133603213615283) (lf 133603213615283)) (node (lf 131405532717255) (lf 10738098232) (lf 131405532717255) (lf 131405532717255)) (node (lf 15906726061) (lf 765699907113009166) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 2483101701) (lf 16846315707) (lf 104464342564912) (lf 2483101701)) (node (lf 105014166282391) (lf 918844288233209928) (lf 105014166282391) (lf 105014166282391)) (node (lf 8254906427) (lf 112162266251316) (lf 8254906427) (lf 8254906427)) (node (lf 1827033) (lf 950367285460631602) (lf 1827033) (lf 1827033))) (node (node (lf 7379454317793767399558) (lf 3326245) (lf 1098969576328593446) (lf 7379454317793767399558)) (node (lf 1384489) (lf 8264979093723850162192) (lf 1384489) (lf 1384489)) (node (lf 12953567392) (lf 123159127523406) (lf 12953567392) (lf 12953567392)) (node (lf 15101305045) (lf 7010510420318724866056) (lf 15101305045) (lf 15101305045))) (node (node (lf 44531361898509) (lf 3359063) (lf 44531361898509) (lf 44531361898509)) (node (lf 130303739076749) (lf 7084306415907579953182) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443753096) (lf 950340894765252622) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9003074085041038983332) (lf 1098966279404814348) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1677910023) (lf 13087408144) (lf 1677910023) (lf 1677910023)) (node (lf 7852171315) (lf 7527136365566029725736) (lf 7852171315) (lf 7852171315)) (node (lf 53331750395977) (lf 1004407181514620964) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718415) (lf 1062927584633159694) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 13221666949) (lf 17114603713) (lf 134151156957240) (lf 13221666949)) (node (lf 106113677861009) (lf 14228414548) (lf 106113677861009) (lf 106113677861009)) (node (lf 1126002723126591642) (lf 7527136373262611120182) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 5973385289) (lf 1071979319612260414) (lf 5973385289) (lf 5973385289))) (node (node (lf 13624500363) (lf 3309875) (lf 936842186350592042) (lf 13624500363)) (node (lf 57727112224777) (lf 6198817661073102192664) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377215173) (lf 116007603929096) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348688) (lf 1071931485487235080) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 88520417992841) (lf 3539297) (lf 88520417992841) (lf 88520417992841)) (node (lf 7449485327) (lf 8264952079822667284510) (lf 7449485327) (lf 7449485327)) (node (lf 44535388872717) (lf 1004417075643023374) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 765688906225369100) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6715326495144419672198) (lf 10940039198) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134152566751396) (lf 116559507521576) (lf 134152566751396) (lf 134152566751396)) (node (lf 123709085556937) (lf 950367284655325222) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852679219) (lf 1071944682177413140) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 11208417415) (lf 3227913) (lf 8707628904894762926116) (lf 11208417415)) (node (lf 1351717) (lf 6198817656675055681552) (lf 1351717) (lf 1351717)) (node (lf 8523358271) (lf 105565599039546) (lf 8523358271) (lf 8523358271)) (node (lf 761931) (lf 7231754255613330292744) (lf 761931) (lf 761931))) (node (node (lf 112711552835717) (lf 3375425) (lf 936853181466918960) (lf 112711552835717)) (node (lf 1400875) (lf 7822194189957278826520) (lf 1400875) (lf 1400875)) (node (lf 13893181639) (lf 1071979315988381704) (lf 13893181639) (lf 13893181639)) (node (lf 1925351) (lf 8781587002582412951560) (lf 1925351) (lf 1925351))) (node (node (lf 82814444134824463330082835) (lf 3285391) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362477609) (lf 8265042151815214858270) (lf 4362477609) (lf 4362477609)) (node (lf 8707854109071898132676) (lf 950363984912433172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 801717703244398604) (lf 16040960235) (lf 16040960235))) (node (node (lf 7969714099905612644488) (lf 878307491996762156) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 135802505322675) (lf 102266124582956) (lf 135802505322675) (lf 135802505322675)) (node (lf 1990867) (lf 950363986388828202) (lf 1990867) (lf 1990867)) (node (lf 134705544077493) (lf 1062930883168043028) (lf 134705544077493) (lf 134705544077493))))) (node (node (node (node (lf 1597573) (lf 1693418338862825528) (lf 1071947981517602854) (lf 1597573)) (node (lf 172045) (lf 864793393975787578) (lf 172045) (lf 172045)) (node (lf 4362543157) (lf 100067638165556) (lf 4362543157) (lf 4362543157)) (node (lf 729159) (lf 122608700391472) (lf 729159) (lf 729159))) (node (node (lf 92918464454789) (lf 3522845) (lf 8560226089090658467876) (lf 92918464454789)) (node (lf 3691323431) (lf 7600833256674315042832) (lf 3691323431) (lf 3691323431)) (node (lf 140200551866527) (lf 116561118134336) (lf 140200551866527) (lf 140200551866527)) (node (lf 1728667) (lf 1098966279136378888) (lf 1728667) (lf 1728667))) (node (node (lf 113810124972175) (lf 3440973) (lf 1071971067906097208) (lf 113810124972175)) (node (lf 26941055082509) (lf 7822320290746845429784) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485861384) (lf 950363984375562252) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852564517) (lf 7231790286609372577804) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108257235077) (lf 3506559) (lf 117108257235077) (lf 117108257235077)) (node (lf 133603213598867) (lf 7527091329569755938856) (lf 133603213598867) (lf 133603213598867)) (node (lf 8781650092566125297862) (lf 122608298491966) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906480301) (lf 738668407435853838) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 4630618117) (lf 14093884496544902529118) (lf 129753110380592) (lf 4630618117)) (node (lf 105014031999119) (lf 13423370312) (lf 105014031999119) (lf 105014031999119)) (node (lf 94905178124557991190806554) (lf 116560312827956) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1728711) (lf 1071972721737187378) (lf 1728711) (lf 1728711))) (node (node (lf 2885787659) (lf 3457321) (lf 801734195516145706) (lf 2885787659)) (node (lf 57727112241189) (lf 7527136352371890192400) (lf 57727112241189) (lf 57727112241189)) (node (lf 614467) (lf 139653010145376) (lf 614467) (lf 614467)) (node (lf 794719) (lf 765686706665242632) (lf 794719) (lf 794719))) (node (node (lf 26939175837705) (lf 3490135) (lf 26939175837705) (lf 26939175837705)) (node (lf 129753983303820) (lf 8264898036627138740254) (lf 129753983303820) (lf 129753983303820)) (node (lf 5167996939) (lf 1004392886386851854) (lf 5167996939) (lf 5167996939)) (node (lf 7047274535) (lf 7010501415318493364236) (lf 7047274535) (lf 7047274535))) (node (node (lf 2080563207) (lf 810737553325326360) (lf 2080563207) (lf 2080563207)) (node (lf 7852204085) (lf 9371810772940340330536) (lf 7852204085) (lf 7852204085)) (node (lf 12396576851988690042896) (lf 1062972118612672548) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040960233) (lf 1071934784022183950) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 1006706695) (lf 3227907) (lf 1071964474192019524) (lf 1006706695)) (node (lf 1008894837821472912) (lf 15033720928) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 483373) (lf 109963377180726) (lf 483373) (lf 483373)) (node (lf 794713) (lf 1062972120760156228) (lf 794713) (lf 794713))) (node (node (lf 1140957189) (lf 3506487) (lf 8707718980185845383210) (lf 1140957189)) (node (lf 57728185999369) (lf 8264852997332330070040) (lf 57728185999369) (lf 57728185999369)) (node (lf 125907840311429) (lf 122604673761288) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101206689) (lf 855758700152291336) (lf 15101206689) (lf 15101206689))) (node (node (lf 114908697043081) (lf 3260771) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228210703) (lf 8264961087021922041886) (lf 4228210703) (lf 4228210703)) (node (lf 100344827939109294114947084) (lf 1071979316391034894) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282128667113555558440) (lf 8707628891700623392780) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10330573011789929414664) (lf 810740302842593320) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1499191) (lf 139649252048936) (lf 1499191) (lf 1499191)) (node (lf 123709085556881) (lf 1044951123167608870) (lf 123709085556881) (lf 123709085556881)) (node (lf 16846332147) (lf 738671706507608084) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 13745036271623) (lf 3293453) (lf 882795691481890852) (lf 13745036271623)) (node (lf 88255274414891845003001860) (lf 86871082516496) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216705591) (lf 113262180548666) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007699) (lf 6272532570977943535624) (lf 1007699) (lf 1007699))) (node (node (lf 918828891648401546) (lf 3506497) (lf 1098982770468175920) (lf 918828891648401546)) (node (lf 129205167022219) (lf 7084360455804573614104) (lf 129205167022219) (lf 129205167022219)) (node (lf 13893165191) (lf 1004384090159480844) (lf 13893165191) (lf 13893165191)) (node (lf 1990891) (lf 6124958620587021942796) (lf 1990891) (lf 1990891))) (node (node (lf 12013756563) (lf 3252619) (lf 12013756563) (lf 12013756563)) (node (lf 35737416605713) (lf 116558836432926) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854107422429315212) (lf 1044951121959649300) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846282987) (lf 8707718963693170966540) (lf 16846282987) (lf 16846282987))) (node (node (lf 972865490711117960) (lf 13087637548) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 855784546461073558) (lf 8265042159511796252716) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 51132995510293) (lf 950373881993625642) (lf 51132995510293) (lf 51132995510293)) (node (lf 1103514964915290292) (lf 936830091722686484) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1204363) (lf 1693417238545760312) (lf 855777398426681386) (lf 1204363)) (node (lf 10551960965571011592206) (lf 13087752250) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35737953443865) (lf 102266661453876) (lf 35737953443865) (lf 35737953443865)) (node (lf 974931) (lf 127558314950704) (lf 974931) (lf 974931))) (node (node (lf 92919001391241) (lf 3473695) (lf 91263223595046) (lf 92919001391241)) (node (lf 127005875314855) (lf 7084360451406527102992) (lf 127005875314855) (lf 127005875314855)) (node (lf 1144019871287656606) (lf 116561655005256) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 9224371956932425629850) (lf 738665109437841416) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 7600770206283894702214) (lf 3539279) (lf 8560226103384309628990) (lf 7600770206283894702214)) (node (lf 59926672416781) (lf 113259898847256) (lf 59926672416781) (lf 59926672416781)) (node (lf 119310502109321) (lf 1004417075508805644) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241477) (lf 747685508469276684) (lf 15638241477) (lf 15638241477))) (node (node (lf 954846693886673028) (lf 756683904920084496) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8929061900174174208146) (lf 9371765736944066543656) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8781650092016033906830) (lf 130856850292846) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735147) (lf 7231889366900686536718) (lf 8523735147) (lf 8523735147)))) (node (node (node (lf 9463472261) (lf 115457101795695841518534718) (lf 855781796473192498) (lf 9463472261)) (node (lf 8191210140627843072142) (lf 13691805772) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 105015911211163) (lf 7084387493895012302902) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023647) (lf 116012436029496) (lf 2023647) (lf 2023647))) (node (node (lf 9597722763) (lf 3457327) (lf 936842186350526506) (lf 9597722763)) (node (lf 31338833174537) (lf 109960827043856) (lf 31338833174537) (lf 31338833174537)) (node (lf 1613893) (lf 1004380791356112904) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 8707628889501600137224) (lf 1843423) (lf 1843423))) (node (node (lf 10035244958226898321416) (lf 3440987) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 4228259883) (lf 6862963501421172195358) (lf 4228259883) (lf 4228259883)) (node (lf 13758980235) (lf 116008006582286) (lf 13758980235) (lf 13758980235)) (node (lf 16577798375) (lf 9002749775282748817420) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671562903) (lf 10939990040) (lf 10671562903) (lf 10671562903)) (node (lf 7852171301) (lf 109962437656616) (lf 7852171301) (lf 7852171301)) (node (lf 14027448525) (lf 1004396186532397094) (lf 14027448525) (lf 14027448525)) (node (lf 16040927441) (lf 8781713106670514438158) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 747687701318516772) (lf 4764852231)) (node (lf 303139) (lf 1144037463741677664) (lf 303139) (lf 303139)) (node (lf 1423172670513905708) (lf 8265096208204882935862) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 729113) (lf 1071984269629177960) (lf 729113) (lf 729113))) (node (node (lf 5167751181) (lf 3227961) (lf 97860293378096) (lf 5167751181)) (node (lf 128104447402121) (lf 6862945483724127797272) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412634141899923931268) (lf 950367282642059272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942183) (lf 7231979435594699227144) (lf 942183) (lf 942183))) (node (node (lf 7674566190327676371080) (lf 3211625) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7449600039) (lf 8264979101420431556638) (lf 7449600039) (lf 7449600039)) (node (lf 112713566560397) (lf 950349691261059092) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638241481) (lf 76969572433932) (lf 15638241481) (lf 15638241481))) (node (node (lf 10330573028832560971784) (lf 878307491728326696) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 34638441930791) (lf 7527082324569524437036) (lf 34638441930791) (lf 34638441930791)) (node (lf 14027399313) (lf 1071979318001647654) (lf 14027399313) (lf 14027399313)) (node (lf 16846315699) (lf 6567806583544469602324) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 40134926016521) (lf 3522833) (lf 1098968476816900132) (lf 40134926016521)) (node (lf 125905692598437) (lf 6862945479326081286160) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228309023) (lf 139650460008506) (lf 4228309023) (lf 4228309023)) (node (lf 1007643) (lf 7674485120582419595272) (lf 1007643) (lf 1007643))) (node (node (lf 1140973579) (lf 3195205) (lf 1044949469739221040) (lf 1140973579)) (node (lf 8633913990596238000266) (lf 7084369463003828371480) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729259987013) (lf 950349690724188172) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990819) (lf 7010402336126691033100) (lf 1990819) (lf 1990819))) (node (node (lf 5704425491) (lf 3449251) (lf 5704425491) (lf 5704425491)) (node (lf 32439284441139) (lf 139648580960286) (lf 32439284441139) (lf 32439284441139)) (node (lf 61028197556295) (lf 1098994317488193556) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 8560226075896518934540) (lf 15772246187) (lf 15772246187))) (node (node (lf 221195) (lf 918841538447507508) (lf 221195) (lf 221195)) (node (lf 1107989974220062870) (lf 8265069181109560524844) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 102762974726248130400632852) (lf 1062965521945559082) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1040503) (lf 765702107344224292) (lf 1040503) (lf 1040503)))))) (node (node (node (node (node (lf 155655) (lf 17114783975) (lf 1062939682751217700) (lf 155655)) (node (lf 10671579275) (lf 900827140072210486) (lf 10671579275) (lf 10671579275)) (node (lf 35737953558569) (lf 123156845821996) (lf 35737953558569) (lf 35737953558569)) (node (lf 134705007206549) (lf 116010422517808) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 84122371432583) (lf 3424537) (lf 936838887815708708) (lf 84122371432583)) (node (lf 125906229502117) (lf 7822176171160722800656) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691405471) (lf 109964048269376) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056413) (lf 738678308946083848) (lf 2056413) (lf 2056413))) (node (node (lf 2080497671) (lf 3342663) (lf 1071986461069115440) (lf 2080497671)) (node (lf 26941055131661) (lf 102264782405656) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120437257) (lf 1004396184787566604) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852597349) (lf 9002650696090946486284) (lf 7852597349) (lf 7852597349))) (node (node (lf 5704425477) (lf 3219847) (lf 5704425477) (lf 5704425477)) (node (lf 100617462112403) (lf 7379508369780556333096) (lf 100617462112403) (lf 100617462112403)) (node (lf 100949364644899552838074382) (lf 14161281072) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1639370194860736556) (lf 6272559595874242691086) (lf 1639370194860736556) (lf 1639370194860736556)))) (node (node (node (lf 7158066364012550996100) (lf 17114816755) (lf 1071950180540858410) (lf 7158066364012550996100)) (node (lf 88521357615247) (lf 12886237248) (lf 88521357615247) (lf 88521357615247)) (node (lf 1531963) (lf 105565196386356) (lf 1531963) (lf 1531963)) (node (lf 974871) (lf 134154579509296) (lf 974871) (lf 974871))) (node (node (lf 7379382255801213173892) (lf 3227941) (lf 855775192826708006) (lf 7379382255801213173892)) (node (lf 1035920284480454790) (lf 9371765723749927010320) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4362543153) (lf 123158993305676) (lf 4362543153) (lf 4362543153)) (node (lf 6241820749) (lf 6272640657369000624136) (lf 6241820749) (lf 6241820749))) (node (node (lf 1187857) (lf 3424597) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 139648178307096) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560226109437932765320) (lf 1071979316256817164) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 936836692819181580) (lf 16443547845) (lf 16443547845))) (node (node (lf 1237015) (lf 9663963152) (lf 1237015) (lf 1237015)) (node (lf 64325255864371) (lf 102265856147496) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750412361) (lf 116009482977316) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943823) (lf 882783596853985294) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 11074117765) (lf 9408965512754617893054) (lf 127554087092280) (lf 11074117765)) (node (lf 106113677910161) (lf 1144027568137027662) (lf 106113677910161) (lf 106113677910161)) (node (lf 1126004372998078634) (lf 102266795671606) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9076798002143725928598) (lf 130856849883192) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 11476787339) (lf 3162419) (lf 801734195918815274) (lf 11476787339)) (node (lf 57727649128485) (lf 123154966773776) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111747322053) (lf 1004393985495842824) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 936823494652854280) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 79724190736521) (lf 3473761) (lf 79724190736521) (lf 79724190736521)) (node (lf 7449485351) (lf 9371720695450234617886) (lf 7449485351) (lf 7449485351)) (node (lf 59928551710789) (lf 122605076414478) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911015) (lf 8781397853597086302220) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671546503) (lf 878307491057238046) (lf 10671546503) (lf 10671546503)) (node (lf 134702322573461) (lf 8265069178910537269288) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101206735) (lf 116009617260582) (lf 15101206735) (lf 15101206735)) (node (lf 1908945) (lf 801728704534691860) (lf 1908945) (lf 1908945)))) (node (node (node (lf 10134610055) (lf 3383707) (lf 765702100364902436) (lf 10134610055)) (node (lf 1368227) (lf 7084234350616960499728) (lf 1368227) (lf 1368227)) (node (lf 35738356211743) (lf 139650191573046) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272217) (lf 6272523563778688778248) (lf 15101272217) (lf 15101272217))) (node (node (lf 95117487743109) (lf 3277117) (lf 129749620293680) (lf 95117487743109)) (node (lf 1044928033423917192) (lf 9371702677753190219800) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6912811079) (lf 1044957718224109576) (lf 6912811079) (lf 6912811079)) (node (lf 1990885) (lf 8560172030501967134728) (lf 1990885) (lf 1990885))) (node (node (lf 1204243) (lf 3260781) (lf 1204243) (lf 1204243)) (node (lf 3288703017) (lf 105563719991326) (lf 3288703017) (lf 3288703017)) (node (lf 130306960629957) (lf 116008409235476) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976939) (lf 1062926485121531916) (lf 7449976939) (lf 7449976939))) (node (node (lf 119307280490633) (lf 11274838056) (lf 119307280490633) (lf 119307280490633)) (node (lf 93696104730989123407757334) (lf 100067101294636) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942163) (lf 1004400584847409194) (lf 942163) (lf 942163)) (node (lf 7852433461) (lf 81367618945044) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1138821) (lf 7852597305) (lf 91270202982438) (lf 1138821)) (node (lf 837756402512576650) (lf 12214362166) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 3825655849) (lf 7084369478396991160372) (lf 3825655849) (lf 3825655849)) (node (lf 9003002018649834406036) (lf 14965735472) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 110511187370119) (lf 3375389) (lf 8707718976887310499876) (lf 110511187370119)) (node (lf 8412526037914533249156) (lf 6862963493724590800912) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140200686117023) (lf 9371864829330008408128) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826971) (lf 936836692550746120) (lf 1826971) (lf 1826971))) (node (node (lf 113809185431691) (lf 3244363) (lf 1098976173398360114) (lf 113809185431691)) (node (lf 3020251149) (lf 7822284261949826400280) (lf 3020251149) (lf 3020251149)) (node (lf 99135164195684672269221896) (lf 1004400582834143244) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693637) (lf 666609713886167052) (lf 7315693637) (lf 7315693637))) (node (node (lf 117108257235091) (lf 3408255) (lf 117108257235091) (lf 117108257235091)) (node (lf 133602810945683) (lf 9371756729744811786280) (lf 133602810945683) (lf 133602810945683)) (node (lf 113813078204559) (lf 14161281080) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307900154029) (lf 87970460073998) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 4630585349) (lf 16846250171) (lf 107762877497392) (lf 4630585349)) (node (lf 105014166282383) (lf 927851487487967304) (lf 105014166282383) (lf 105014166282383)) (node (lf 3959840811) (lf 7822347327737772490804) (lf 3959840811) (lf 3959840811)) (node (lf 1777863) (lf 950373882530496562) (lf 1777863) (lf 1777863))) (node (node (lf 7379454317793767399556) (lf 3162407) (lf 7674701309857208188966) (lf 7379454317793767399556)) (node (lf 26940786663461) (lf 102264245534736) (lf 26940786663461) (lf 26940786663461)) (node (lf 1597507) (lf 139651802185806) (lf 1597507) (lf 1597507)) (node (lf 15101305037) (lf 7674593206973476683784) (lf 15101305037) (lf 15101305037))) (node (node (lf 26939175854089) (lf 3408215) (lf 26939175854089) (lf 26939175854089)) (node (lf 95119165653132) (lf 7527028273677414498334) (lf 95119165653132) (lf 95119165653132)) (node (lf 1663051) (lf 1004384090293698574) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 6272631652368769122316) (lf 1892455) (lf 1892455))) (node (node (lf 3691192343) (lf 878294296514854936) (lf 3691192343) (lf 3691192343)) (node (lf 64324987412501) (lf 7600923341861002149928) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535388905489) (lf 1004417077119418404) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203773485263) (lf 1071934784022118414) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 13221798021) (lf 1843393) (lf 936853186835775550) (lf 13221798021)) (node (lf 123705863905425) (lf 14227767363) (lf 123705863905425) (lf 123705863905425)) (node (lf 9224227823600260169882) (lf 7822284278442500816950) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 729173) (lf 950373883738456132) (lf 729173) (lf 729173))) (node (node (lf 7453250302387237781643) (lf 3326259) (lf 1062942977796014122) (lf 7453250302387237781643)) (node (lf 31339370061833) (lf 6346391613663047041048) (lf 31339370061833) (lf 31339370061833)) (node (lf 117111478853765) (lf 122604673695752) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457315920) (lf 801715504221143048) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 114908697059465) (lf 3162467) (lf 114908697059465) (lf 114908697059465)) (node (lf 4228210727) (lf 98966650126366) (lf 4228210727) (lf 4228210727)) (node (lf 59928820162573) (lf 1044951121556996110) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 7010528436916257636364) (lf 1908841) (lf 1908841))) (node (node (lf 1253401) (lf 10603749406) (lf 1253401) (lf 1253401)) (node (lf 134152566751380) (lf 9371900844932887904296) (lf 134152566751380) (lf 134152566751380)) (node (lf 14027432137) (lf 1004410480183771174) (lf 14027432137) (lf 14027432137)) (node (lf 7986896947) (lf 1098966279941685268) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 13356032135) (lf 3293449) (lf 801730896981262372) (lf 13356032135)) (node (lf 88253503491431971867082756) (lf 6715326490739862650896) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823350956063) (lf 9371810782835944980538) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007709) (lf 7674476113383164837896) (lf 1007709) (lf 1007709))) (node (node (lf 774698310208405636) (lf 3408193) (lf 1044939574134423600) (lf 774698310208405636)) (node (lf 90068884532266470469812234) (lf 8264916047727113371672) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15503794375) (lf 950337596096102412) (lf 15503794375) (lf 15503794375)) (node (lf 1990887) (lf 9002947931467330224136) (lf 1990887) (lf 1990887))) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 3288670225) (lf 109961766567966) (lf 3288670225) (lf 3288670225)) (node (lf 8117504253868195217548) (lf 1004407180440879124) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846266603) (lf 8707664920497642422284) (lf 16846266603) (lf 16846266603))) (node (node (lf 972865490711134356) (lf 11543085091) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 135801968418983) (lf 9371783753541599313964) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728659) (lf 1004407181917274154) (lf 1728659) (lf 1728659)) (node (lf 134706416615636) (lf 1098959680723877908) (lf 134706416615636) (lf 134706416615636))))) (node (node (node (node (lf 1138823) (lf 1693418338862694456) (lf 93469226172458) (lf 1138823)) (node (lf 761869) (lf 900827140340645946) (lf 761869) (lf 761869)) (node (lf 31339638497305) (lf 9371765743541136310324) (lf 31339638497305) (lf 31339638497305)) (node (lf 974937) (lf 116012436029488) (lf 974937) (lf 974937))) (node (node (lf 110510650499205) (lf 3359007) (lf 8707800041680603316260) (lf 110510650499205)) (node (lf 6912663591) (lf 8264916043329066860560) (lf 6912663591) (lf 6912663591)) (node (lf 140200551833759) (lf 9371900858127027437632) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056395) (lf 6125057697579801018376) (lf 2056395) (lf 2056395))) (node (node (lf 113810124955787) (lf 3457357) (lf 1099005860212703288) (lf 113810124955787)) (node (lf 59926672416805) (lf 109961363914776) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514274869385) (lf 1004407179904008204) (lf 110514274869385) (lf 110514274869385)) (node (lf 6778560549) (lf 8707529812508821061644) (lf 6778560549) (lf 6778560549))) (node (node (lf 117110136316053) (lf 3539327) (lf 117110136316053) (lf 117110136316053)) (node (lf 6863008549520194945170) (lf 7600878305864728363048) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8191291231262545068174) (lf 116011631378500) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307497500845) (lf 7674584203072756809742) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 2483200005) (lf 14093884496544902398014) (lf 130852622024752) (lf 2483200005)) (node (lf 8191075032088930599054) (lf 1144024269602144328) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105015911276715) (lf 9371900851529957670964) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023635) (lf 122608297689144) (lf 2023635) (lf 2023635))) (node (node (lf 5033271307) (lf 3162411) (lf 93462246850602) (lf 5033271307)) (node (lf 31339370061863) (lf 105562780467216) (lf 31339370061863) (lf 31339370061863)) (node (lf 1614019) (lf 14160748592) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 765686707202113544) (lf 778319) (lf 778319))) (node (node (lf 44531361882121) (lf 3539287) (lf 44531361882121) (lf 44531361882121)) (node (lf 1062944631225090188) (lf 92369580261406) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 99740291179273090748661770) (lf 1004393985898496014) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927751) (lf 7231862344203410636812) (lf 7449927751) (lf 7449927751))) (node (node (lf 3691241495) (lf 878301993096364056) (lf 3691241495) (lf 3691241495)) (node (lf 31339638464533) (lf 7527172394363048755240) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396644407632502259728) (lf 1071972720797663268) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1958125) (lf 9002893891570336563214) (lf 1958125) (lf 1958125)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 1098986071956291652) (lf 2617319431)) (node (lf 1008911880453079192) (lf 15033172035) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 532533) (lf 112162400469046) (lf 532533) (lf 532533)) (node (lf 6510288921) (lf 1062965524495695952) (lf 6510288921) (lf 6510288921))) (node (node (lf 3020038157) (lf 3522871) (lf 9002866885365735079978) (lf 3020038157)) (node (lf 89464347826477860678582280) (lf 86871619387416) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 125908377182341) (lf 855758701561626632) (lf 125908377182341) (lf 125908377182341)) (node (lf 8302034753247350751392) (lf 936823494652919816) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 114909770817677) (lf 3309923) (lf 114909770817677) (lf 114909770817677)) (node (lf 7449600043) (lf 100066161770526) (lf 7449600043) (lf 7449600043)) (node (lf 100344827939107644646129676) (lf 1098994317085540366) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257865) (lf 8781415867995595816972) (lf 15638257865) (lf 15638257865))) (node (node (lf 10330573028832560988180) (lf 878301994170105896) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638441930803) (lf 6862999537914772619308) (lf 34638441930803) (lf 34638441930803)) (node (lf 14027432081) (lf 1044957720237375526) (lf 14027432081) (lf 14027432081)) (node (lf 16443662515) (lf 9002749779680795328532) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13745036271621) (lf 3375377) (lf 936838887815643172) (lf 13745036271621)) (node (lf 88255274414894044026257412) (lf 9371657637358869921808) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228341791) (lf 116560715481146) (lf 4228341791) (lf 4228341791)) (node (lf 679963) (lf 639585917098639368) (lf 679963) (lf 679963))) (node (node (lf 918828891447050372) (lf 3522881) (lf 936856480001851440) (lf 918828891447050372)) (node (lf 837764100167843978) (lf 8264952076524132401176) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15503777927) (lf 87970326142988) (lf 15503777927) (lf 15503777927)) (node (lf 1925315) (lf 6272532573176966791180) (lf 1925315) (lf 1925315))) (node (node (lf 7748434236364146507923) (lf 3375481) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416572945) (lf 9371900839435329765406) (lf 35737416572945) (lf 35737416572945)) (node (lf 8707854109071898083468) (lf 1062965520469164052) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943819) (lf 8781505939988143390732) (lf 16040943819) (lf 16040943819))) (node (node (lf 1269787) (lf 819754099167117364) (lf 1269787) (lf 1269787)) (node (lf 1107989974220161190) (lf 109962706092076) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 64327135043605) (lf 1004417077522071594) (lf 64327135043605) (lf 64327135043605)) (node (lf 1103514964915290292) (lf 1098959680723943444) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1335435) (lf 2056315) (lf 882798996190953514) (lf 1335435)) (node (lf 10551960982613777399830) (lf 1144021520219095098) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362543145) (lf 7379562419573154644020) (lf 4362543145) (lf 4362543145)) (node (lf 679959) (lf 129756532932656) (lf 679959) (lf 679959))) (node (node (lf 110511187435657) (lf 3490079) (lf 855775192826642470) (lf 110511187435657)) (node (lf 127004935774343) (lf 98965710602256) (lf 127004935774343) (lf 127004935774343)) (node (lf 1144019321196298398) (lf 123158724870216) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1810525) (lf 7231862342004387381256) (lf 1810525) (lf 1810525))) (node (node (lf 927820697673220230) (lf 3211601) (lf 8707800055974254477374) (lf 927820697673220230)) (node (lf 3020201997) (lf 8265096191712208519192) (lf 3020201997) (lf 3020201997)) (node (lf 128106595131529) (lf 1044951121422778380) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241445) (lf 765699906978791436) (lf 15638241445) (lf 15638241445))) (node (node (lf 954862087250813074) (lf 878294295977984016) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8929061901273685835922) (lf 7084387486198430908456) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1712209) (lf 134154579869812) (lf 1712209) (lf 1712209)) (node (lf 69826438291535) (lf 7674611224670521081870) (lf 69826438291535) (lf 69826438291535)))) (node (node (node (lf 10000343173) (lf 17114816751) (lf 1098976176351641650) (lf 10000343173)) (node (lf 8191210140077751713934) (lf 13825064995) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138001528610987) (lf 7379535399074901999670) (lf 138001528610987) (lf 138001528610987)) (node (lf 1826967) (lf 127557509644344) (lf 1826967) (lf 1826967))) (node (node (lf 10403029131) (lf 3178801) (lf 1044928579018031146) (lf 10403029131)) (node (lf 57728185999399) (lf 8265060158517142978576) (lf 57728185999399) (lf 57728185999399)) (node (lf 46734412161093) (lf 950340894362599432) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 8781415865796572561416) (lf 1827023) (lf 1827023))) (node (node (lf 10035389073414974177288) (lf 3318163) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3288686607) (lf 7600833264370896437278) (lf 3288686607) (lf 3288686607)) (node (lf 15772278987) (lf 122605076348942) (lf 15772278987) (lf 15772278987)) (node (lf 15638257863) (lf 6272640659568023879692) (lf 15638257863) (lf 15638257863))) (node (node (lf 10268893319) (lf 10201096216) (lf 10268893319) (lf 10268893319)) (node (lf 7852171285) (lf 7600977385056530694184) (lf 7852171285) (lf 7852171285)) (node (lf 114912858316945) (lf 116009617195046) (lf 114912858316945) (lf 114912858316945)) (node (lf 1958097) (lf 9003083042754686468110) (lf 1958097) (lf 1958097)))) (node (node (node (lf 9597689991) (lf 3326211) (lf 747687701855387684) (lf 9597689991)) (node (lf 319523) (lf 17046986878) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 116560447045686) (lf 1564735) (lf 1564735)) (node (lf 15101272277) (lf 1099005866588143720) (lf 15101272277) (lf 15101272277))) (node (node (lf 81000834017446539126980612) (lf 3277113) (lf 1062947375842476080) (lf 81000834017446539126980612)) (node (lf 128104447385737) (lf 7084306412609045069848) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670170696942895236) (lf 936823494854443016) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942187) (lf 7674701293364533772296) (lf 942187) (lf 942187))) (node (node (lf 936828446616682632) (lf 3309929) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7449403407) (lf 102265185058846) (lf 7449403407) (lf 7449403407)) (node (lf 130305886871693) (lf 950350790772703252) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638241449) (lf 855760899175481356) (lf 15638241449) (lf 15638241449))) (node (node (lf 88520954929301) (lf 900827139132686376) (lf 88520954929301) (lf 88520954929301)) (node (lf 93694038668630720082395158) (lf 7822230229749414133804) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101206673) (lf 1099000915765919782) (lf 15101206673) (lf 15101206673)) (node (lf 9224480056519836713138) (lf 765693304271880212) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 40134926082057) (lf 3391763) (lf 801730897383931940) (lf 40134926082057)) (node (lf 99517145063557) (lf 7084306408210998558736) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523341879) (lf 7527172407557188288576) (lf 8523341879) (lf 8523341879)) (node (lf 104576584825608356753915930) (lf 720657313366704136) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 2080514063) (lf 3227973) (lf 1062963868517138480) (lf 2080514063)) (node (lf 1053944578863022218) (lf 8264961083723387158552) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 40136939708425) (lf 1004392886252634124) (lf 40136939708425) (lf 40136939708425)) (node (lf 1597603) (lf 7231763265011608305676) (lf 1597603) (lf 1597603))) (node (node (lf 1677893637) (lf 3473785) (lf 1677893637) (lf 1677893637)) (node (lf 92484965266054652776169490) (lf 94569274638376) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100949364644900102929465414) (lf 122606553661476) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224444023324234301610) (lf 8707800028486463782924) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 483355) (lf 12080021539) (lf 483355) (lf 483355)) (node (lf 9076653868811560468630) (lf 113261241024556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007239381) (lf 1071972721200316458) (lf 134705007239381) (lf 134705007239381)) (node (lf 974903) (lf 90170691289124) (lf 974903) (lf 974903)))))) (node (node (node (node (node (lf 155659) (lf 17114783927) (lf 1098968479770247204) (lf 155659)) (node (lf 12550660251) (lf 954870335600754742) (lf 12550660251) (lf 12550660251)) (node (lf 35737953558553) (lf 9371954890327439704108) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704470204565) (lf 122607492284464) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 92918464454791) (lf 3473689) (lf 1044925280483213348) (lf 92918464454791)) (node (lf 6641602578041397330052) (lf 8264898028930557345808) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200686117051) (lf 9371846814931498893376) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810587) (lf 765699906710355976) (lf 1810587) (lf 1810587))) (node (node (lf 43432789794823) (lf 3375433) (lf 1099008059235991600) (lf 43432789794823)) (node (lf 59926672416811) (lf 7379562404179991855128) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729259970569) (lf 116007872364556) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 720657313635139596) (lf 7047258181) (lf 7047258181))) (node (node (lf 5704687637) (lf 3416479) (lf 5704687637) (lf 5704687637)) (node (lf 133602945179827) (lf 7527082322370501181480) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405666967751) (lf 14966587440) (lf 131405666967751) (lf 131405666967751)) (node (lf 1639370194458083372) (lf 666610813397794830) (lf 1639370194458083372) (lf 1639370194458083372)))) (node (node (node (lf 1089541) (lf 17114816747) (lf 97867272699952) (lf 1089541)) (node (lf 105014166282395) (lf 13087801408) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228341811) (lf 9371810779537410097204) (lf 4228341811) (lf 4228341811)) (node (lf 103367511432038938879508502) (lf 134155384815664) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 7379454313395251101828) (lf 3260709) (lf 936839987327336486) (lf 7379454313395251101828)) (node (lf 8486322021408760414342) (lf 7084387473004291375120) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1441187619047669808) (lf 139651667968076) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 761941) (lf 747672308155727880) (lf 761941) (lf 761941))) (node (node (lf 9346855575561) (lf 3473749) (lf 9346855575561) (lf 9346855575561)) (node (lf 130303739125925) (lf 6715371534432717832222) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262138234951729288) (lf 1098994316951322636) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 1044923083876270092) (lf 16443547813) (lf 16443547813))) (node (node (lf 1677910035) (lf 10939924496) (lf 1677910035) (lf 1677910035)) (node (lf 3557187621) (lf 9371783751342576058408) (lf 3557187621) (lf 3557187621)) (node (lf 44535523123217) (lf 122606552743972) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114718439) (lf 936826793187737614) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 13221601413) (lf 2089185) (lf 129753110380600) (lf 13221601413)) (node (lf 123705863954577) (lf 1008922877850550356) (lf 123705863954577) (lf 123705863954577)) (node (lf 1126004372998078618) (lf 9371783759039157452854) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1777753) (lf 134154579509304) (lf 1777753) (lf 1777753))) (node (node (lf 13624270987) (lf 3227955) (lf 9002812842170206535722) (lf 13624270987)) (node (lf 31338833158153) (lf 9371954874934276915216) (lf 31338833158153) (lf 31338833158153)) (node (lf 125907840344261) (lf 950352988990685192) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 1044909887320358920) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 88520417992845) (lf 3490145) (lf 88520417992845) (lf 88520417992845)) (node (lf 4228259855) (lf 6715425577628246376478) (lf 4228259855) (lf 4228259855)) (node (lf 42336231399437) (lf 1004407180038225934) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 765688905688498188) (lf 16577781927) (lf 16577781927))) (node (node (lf 12282224791) (lf 900827138461597726) (lf 12282224791) (lf 12282224791)) (node (lf 134702322458773) (lf 113260972589096) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085573265) (lf 122606687027238) (lf 123709085573265) (lf 123709085573265)) (node (lf 130857723298000) (lf 87970862792724) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 11208351879) (lf 3178761) (lf 7674611236765148987428) (lf 11208351879)) (node (lf 1400995) (lf 8264825971336519286800) (lf 1400995) (lf 1400995)) (node (lf 69823350956087) (lf 7527136375461634375738) (lf 69823350956087) (lf 69823350956087)) (node (lf 14564270233) (lf 630578717843881992) (lf 14564270233) (lf 14564270233))) (node (node (lf 112709673787525) (lf 3326269) (lf 130849266139184) (lf 112709673787525)) (node (lf 127554691580040) (lf 6641602569237720039448) (lf 127554691580040) (lf 127554691580040)) (node (lf 6912794631) (lf 1062965519663857672) (lf 6912794631) (lf 6912794631)) (node (lf 1876163) (lf 8560226073697495678984) (lf 1876163) (lf 1876163))) (node (node (lf 3422724115) (lf 3309933) (lf 3422724115) (lf 3422724115)) (node (lf 4362477613) (lf 9371810767442782191646) (lf 4362477613) (lf 4362477613)) (node (lf 130305886822541) (lf 122605479002132) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742763) (lf 1071933684510490636) (lf 7315742763) (lf 7315742763))) (node (node (lf 119307817394313) (lf 13087604776) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015642841255) (lf 9371765739143089799212) (lf 105015642841255) (lf 105015642841255)) (node (lf 1745107) (lf 116009885696042) (lf 1745107) (lf 1745107)) (node (lf 13724904574675183108148) (lf 855765297221992468) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 1204357) (lf 7852466233) (lf 855775199403425830) (lf 1204357)) (node (lf 221205) (lf 13087719478) (lf 221205) (lf 221205)) (node (lf 3825655833) (lf 7822239241346715402292) (lf 3825655833) (lf 3825655833)) (node (lf 9002984002601856041108) (lf 122608297689136) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 110512261111943) (lf 3391773) (lf 7674728330355460833316) (lf 110512261111943)) (node (lf 8412526040113556504708) (lf 7084324422609508073488) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 105015911309471) (lf 8265069192104676802624) (lf 105015911309471) (lf 105015911309471)) (node (lf 1728715) (lf 1044923083607834632) (lf 1728715) (lf 1728715))) (node (node (lf 87420906365063) (lf 3375437) (lf 1071961172301299768) (lf 87420906365063)) (node (lf 7315234859) (lf 105563317338136) (lf 7315234859) (lf 7315234859)) (node (lf 99135754527523827993837576) (lf 116007872430092) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315693605) (lf 6567707499954620760076) (lf 7315693605) (lf 7315693605))) (node (node (lf 117110136283283) (lf 3441023) (lf 117110136283283) (lf 117110136283283)) (node (lf 102816619585683) (lf 6863008542915004121128) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405532717199) (lf 14966587448) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906676941) (lf 936836692953399310) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1409392645) (lf 1144052310303654074) (lf 114359947362352) (lf 1409392645)) (node (lf 87421577519247) (lf 954873085252239432) (lf 87421577519247) (lf 87421577519247)) (node (lf 3959840795) (lf 113261777895476) (lf 3959840795) (lf 3959840795)) (node (lf 2023641) (lf 1044951123972915250) (lf 2023641) (lf 2023641))) (node (node (lf 1138699) (lf 3227943) (lf 8560226090190170095654) (lf 1138699)) (node (lf 31338833174565) (lf 9371783738148436525072) (lf 31338833174565) (lf 31338833174565)) (node (lf 565315) (lf 123159530176596) (lf 565315) (lf 565315)) (node (lf 14832804045) (lf 8560036922513145774088) (lf 14832804045) (lf 14832804045))) (node (node (lf 44531361898505) (lf 3424599) (lf 44531361898505) (lf 44531361898505)) (node (lf 129753983303844) (lf 7600815249972386922526) (lf 129753983303844) (lf 129753983303844)) (node (lf 5302231115) (lf 122606285078542) (lf 5302231115) (lf 5302231115)) (node (lf 7449944167) (lf 738667307924226060) (lf 7449944167) (lf 7449944167))) (node (node (lf 2080563219) (lf 774708756306296856) (lf 2080563219) (lf 2080563219)) (node (lf 3825639461) (lf 8265006128515753967656) (lf 3825639461) (lf 3825639461)) (node (lf 53331750395921) (lf 1044957720103157796) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773452495) (lf 1098956382188994574) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 7231862348606289805445) (lf 17047486656) (lf 1044939577892864062) (lf 7231862348606289805445)) (node (lf 123708011454609) (lf 14228676692) (lf 123708011454609) (lf 123708011454609)) (node (lf 532539) (lf 105565330604086) (lf 532539) (lf 532539)) (node (lf 5973385241) (lf 1044951125180874820) (lf 5973385241) (lf 5973385241))) (node (node (lf 1155085) (lf 3359031) (lf 1098971775351849002) (lf 1155085)) (node (lf 57728186064937) (lf 6641539518842936737816) (lf 57728186064937) (lf 57728186064937)) (node (lf 125908377247941) (lf 950357387037261832) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101304993) (lf 7674647250169005228040) (lf 15101304993) (lf 15101304993))) (node (node (lf 114909770817679) (lf 3195235) (lf 114909770817679) (lf 114909770817679)) (node (lf 2886000655) (lf 7084369466302363254814) (lf 2886000655) (lf 2886000655)) (node (lf 59928551661581) (lf 1044957718626762766) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047258185) (lf 7231889365801174908940) (lf 7047258185) (lf 7047258185))) (node (node (lf 31337759285257) (lf 13087522846) (lf 31337759285257) (lf 31337759285257)) (node (lf 1098977826827436180) (lf 123156577386536) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 114912724066449) (lf 950373881725190182) (lf 114912724066449) (lf 114912724066449)) (node (lf 8255332403) (lf 738671705970737172) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 7305658333200028598407) (lf 3326217) (lf 90163711967268) (lf 7305658333200028598407)) (node (lf 88255274414894044227608610) (lf 6862900443329807499280) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228341815) (lf 109963645616186) (lf 4228341815) (lf 4228341815)) (node (lf 761883) (lf 720654014831771656) (lf 761883) (lf 761883))) (node (node (lf 918813498284261508) (lf 3440961) (lf 1062953972912341040) (lf 918813498284261508)) (node (lf 102815948431499) (lf 94568200896536) (lf 102815948431499) (lf 102815948431499)) (node (lf 13490512007) (lf 1004380791624548364) (lf 13490512007) (lf 13490512007)) (node (lf 1892547) (lf 5460875833932270125068) (lf 1892547) (lf 1892547))) (node (node (lf 10403094675) (lf 3178869) (lf 10403094675) (lf 10403094675)) (node (lf 4362477585) (lf 112160789856286) (lf 4362477585) (lf 4362477585)) (node (lf 8707800064226900869260) (lf 950367283447365652) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726091) (lf 936825693676175372) (lf 15906726091) (lf 15906726091))) (node (node (lf 972861642219094152) (lf 11544059948) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015642742935) (lf 105564659515436) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 950367284923760682) (lf 1744981) (lf 1744981)) (node (lf 134706416615604) (lf 801722101290909716) (lf 134706416615604) (lf 134706416615604))))) (node (node (node (node (lf 1204359) (lf 13872483031964266987576) (lf 801734202898137130) (lf 1204359)) (node (lf 1279072873453092876) (lf 12483584058) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 3825639465) (lf 7084387492795500675124) (lf 3825639465) (lf 3825639465)) (node (lf 729111) (lf 122609505796144) (lf 729111) (lf 729111))) (node (node (lf 92919001325701) (lf 3408159) (lf 8707908128071660404772) (lf 92919001325701)) (node (lf 88859811120682653817520134) (lf 94567664025616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1144019871287689398) (lf 123158187999296) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1663131) (lf 6272631650169745866760) (lf 1663131) (lf 1663131))) (node (node (lf 113810124955783) (lf 3359055) (lf 7674728344649111994430) (lf 113810124955783)) (node (lf 3288702989) (lf 112160387203096) (lf 3288702989) (lf 3288702989)) (node (lf 128107132035269) (lf 950367282910494732) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906709733) (lf 9002677717688710758412) (lf 15906709733) (lf 15906709733))) (node (node (lf 117110136283269) (lf 1597475) (lf 117110136283269) (lf 117110136283269)) (node (lf 8929061901273753084066) (lf 8264961092519480180776) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8781650092566125297806) (lf 127558315409512) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1067481769849749676) (lf 8707610878401625505806) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 4630683653) (lf 14093884496544365527102) (lf 134151156957232) (lf 4630683653)) (node (lf 8191210140627843104918) (lf 927853686511222860) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911276699) (lf 123157382692916) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728663) (lf 116011630624824) (lf 1728663) (lf 1728663))) (node (node (lf 2885804043) (lf 3244331) (lf 855777391849898026) (lf 2885804043)) (node (lf 26940786663433) (lf 9371810759746200797200) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630403) (lf 950336496316022792) (lf 1630403) (lf 1630403)) (node (lf 1040479) (lf 7010528434717234380808) (lf 1040479) (lf 1040479))) (node (node (lf 44533509398541) (lf 3359067) (lf 44533509398541) (lf 44533509398541)) (node (lf 129753983254668) (lf 9371702681051725103134) (lf 129753983254668) (lf 129753983254668)) (node (lf 13893214411) (lf 950352989393338382) (lf 13893214411) (lf 13893214411)) (node (lf 6912794663) (lf 8560027917512914272268) (lf 6912794663) (lf 6912794663))) (node (node (lf 3691175943) (lf 900827138058944536) (lf 3691175943) (lf 3691175943)) (node (lf 64325255864341) (lf 7600959370658021179432) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912858317001) (lf 1071979317867429924) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040960209) (lf 9002947934765865107470) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 1098992669026058320) (lf 4764803079)) (node (lf 1008911880453079184) (lf 15033983072) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 532525) (lf 113261912113206) (lf 532525) (lf 532525)) (node (lf 729161) (lf 1062977069569114216) (lf 729161) (lf 729161))) (node (node (lf 5167521805) (lf 3178809) (lf 8707908131370195288106) (lf 5167521805)) (node (lf 92919941079177) (lf 6641584554839210524696) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670172896167502018) (lf 950363984107126792) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 843877) (lf 1044909887320424456) (lf 843877) (lf 843877))) (node (node (lf 114909770817673) (lf 3342691) (lf 114909770817673) (lf 114909770817673)) (node (lf 7449436175) (lf 9371765731446508404766) (lf 7449436175) (lf 7449436175)) (node (lf 100344827939109294114897932) (lf 87970863013908) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257833) (lf 9002776796880513089548) (lf 15638257833) (lf 15638257833))) (node (node (lf 84628054252196339615170568) (lf 864783491727163427) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339772796967) (lf 7084360466799689891884) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101206729) (lf 1062965521677123622) (lf 15101206729) (lf 15101206729)) (node (lf 16846348531) (lf 747678905225494548) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 22541666230281) (lf 3440913) (lf 1044925280483147812) (lf 22541666230281)) (node (lf 99517413531813) (lf 6641584550441164013584) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341883) (lf 123157785346106) (lf 8523341883) (lf 8523341883)) (node (lf 1007691) (lf 639585917635510280) (lf 1007691) (lf 1007691))) (node (node (lf 918828891648401540) (lf 3547567) (lf 1044942872669356080) (lf 918828891648401540)) (node (lf 1053944578930204834) (lf 98966247473176) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8486430125394151096454) (lf 116009215295500) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925283) (lf 639588116121894924) (lf 1925283) (lf 1925283))) (node (node (lf 1220629) (lf 3408249) (lf 1220629) (lf 1220629)) (node (lf 11215908654132547092496) (lf 123155906297886) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1695823) (lf 1062972117538930708) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 7674728317161321299980) (lf 16040943787) (lf 16040943787))) (node (node (lf 253979) (lf 864790095440904244) (lf 253979) (lf 253979)) (node (lf 1107989974220161174) (lf 112161729380396) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 102762974726248130400632900) (lf 1044951123436044330) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134705476960436) (lf 9002947938064399990804) (lf 134705476960436) (lf 134705476960436))))) (node (node (node (node (lf 1597579) (lf 8523833459) (lf 936842191719497770) (lf 1597579)) (node (lf 10551960982613777399822) (lf 900825489529700416) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362543129) (lf 7527136372163099492404) (lf 4362543129) (lf 4362543129)) (node (lf 778311) (lf 129757338239024) (lf 778311) (lf 778311))) (node (node (lf 110512261177481) (lf 3522847) (lf 936839987327270950) (lf 110512261177481)) (node (lf 127005875298439) (lf 6863008529720864587792) (lf 127005875298439) (lf 127005875298439)) (node (lf 1581121) (lf 139651399532616) (lf 1581121) (lf 1581121)) (node (lf 6510321749) (lf 7674584199774221926408) (lf 6510321749) (lf 6510321749))) (node (node (lf 927828394321764490) (lf 3293521) (lf 8781587032269226901566) (lf 927828394321764490)) (node (lf 7315234853) (lf 116558433779736) (lf 7315234853) (lf 7315234853)) (node (lf 128107132035209) (lf 1044957718492545036) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443613413) (lf 87970325856268) (lf 16443613413) (lf 16443613413))) (node (node (lf 7822230218758660702340) (lf 864780748316999696) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1482805) (lf 7527109343968265453608) (lf 1482805) (lf 1482805)) (node (lf 44535523156041) (lf 1004393987374891044) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523735143) (lf 9002776797980024717326) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 11074084997) (lf 17114816703) (lf 104464342564920) (lf 11074084997)) (node (lf 88521357598865) (lf 13825761358) (lf 88521357598865) (lf 88521357598865)) (node (lf 102816351084699) (lf 7600896327959819272246) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023623) (lf 127558314950712) (lf 2023623) (lf 2023623))) (node (node (lf 11476770955) (lf 3211569) (lf 1062942977795948586) (lf 11476770955)) (node (lf 57727112241161) (lf 112159850332176) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681079912863791333380) (lf 122606285029384) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2089183) (lf 74770549178376) (lf 2089183) (lf 2089183))) (node (node (lf 10035389090457605750796) (lf 3375457) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7449485355) (lf 7822194193255813709854) (lf 7449485355) (lf 7449485355)) (node (lf 13893197963) (lf 950357387439915022) (lf 13893197963) (lf 13893197963)) (node (lf 15638257831) (lf 747674507178983436) (lf 15638257831) (lf 15638257831))) (node (node (lf 12282175639) (lf 13087473688) (lf 12282175639) (lf 12282175639)) (node (lf 64324987297813) (lf 8265060171711282511912) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085573321) (lf 122606686961702) (lf 123709085573321) (lf 123709085573321)) (node (lf 1941737) (lf 738678309751390228) (lf 1941737) (lf 1941737)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 7674593222366639472676) (lf 10134560903)) (node (lf 352291) (lf 17047249022) (lf 352291) (lf 352291)) (node (lf 4362592315) (lf 9371900852629469298742) (lf 4362592315) (lf 4362592315)) (node (lf 14564368585) (lf 1099008065611399276) (lf 14564368585) (lf 14564368585))) (node (node (lf 95117487743115) (lf 3391803) (lf 104457765847088) (lf 95117487743115)) (node (lf 92919873962120) (lf 7527028270378879615000) (lf 92919873962120) (lf 92919873962120)) (node (lf 8412670172895966150788) (lf 950373879711924232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106994141370981130044981282) (lf 8560145008904202862600) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 936836693155233932) (lf 3342697) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 7449600015) (lf 9371783745845017919518) (lf 7449600015) (lf 7449600015)) (node (lf 130306155323589) (lf 1004393986301149204) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108474212521) (lf 882782497342357516) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 88520954929289) (lf 1008898686447255592) (lf 88520954929289) (lf 88520954929289)) (node (lf 93696104730989123407855654) (lf 8264952087519248678956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8265082710607389065360) (lf 116009885630506) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007157) (lf 8707628896098669903892) (lf 2007157) (lf 2007157)))) (node (node (node (lf 79790579942186610048679940) (lf 3293461) (lf 8781451909986754379812) (lf 79790579942186610048679940)) (node (lf 125906229469349) (lf 7379454313390888255504) (lf 125906229469349) (lf 125906229469349)) (node (lf 69823216672799) (lf 7600959383852160712768) (lf 69823216672799) (lf 69823216672799)) (node (lf 1827037) (lf 666607514862911496) (lf 1827037) (lf 1827037))) (node (node (lf 43432789811215) (lf 3293509) (lf 1071971067906097200) (lf 43432789811215)) (node (lf 1417261) (lf 100065759117336) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 950350790235832332) (lf 57729796874311) (lf 57729796874311)) (node (lf 8929278100447367282850) (lf 7674485122781442850828) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3556974613) (lf 3506553) (lf 3556974613) (lf 3556974613)) (node (lf 92487031319406406334308386) (lf 6715425583125804515368) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100948774286038799349235726) (lf 122606687879206) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941613) (lf 8781587004781436207116) (lf 1941613) (lf 1941613))) (node (node (lf 2080595987) (lf 12080930868) (lf 2080595987) (lf 2080595987)) (node (lf 35737953558581) (lf 8265096202707324796972) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704738771141) (lf 1071979318270083114) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800631) (lf 801730904363253796) (lf 8523800631) (lf 8523800631)))))))
set_option maxRecDepth 524288 in
private def p42028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ddc8a282a9236a1bfc1c891ce93f739b477484b51dc615bc2a789faa39f1be44158025236f082422351b580ce1d1415491450eee10d421e843b09060fbc1f8848f13f2046409186ff004a058c2c887dd02ea19148eb81e30345468e10a829105ce1ee476283451dd5468617f8ec504c60c5c18183191cda3ae477480bf2379338613182f899bb25cc4b148c5896a137e2b384de911715942ac869a842b3b14131821505fe222c1458045062e39b2445c2151d8a1c8c18c8ee890cb260c462486383b22186431888a90af1a542b8480f8eca1cbc3c086df12c2260c4a642159daa08548d18eed101a1efc7734431896a137a10ad1a11cda3b1425291a31dda46041318cdf19c63ba438591b723ca47a425a804d23860ccc10a854309be46e42f7865f236a0f0476787cb0fce25c442a88e308b6109421391dd1dba3ab48ec91cf054a0fc41f7842f80da191210ad1e92386468473682151d9e0f048da4215a3d2470c02684bb096a3b1425291a31dda3ba48db91e50e164684736918119c233741bc87cb079a05dc8f5896312ca215442b897111ca1f9c22d85ef101e109c218842f042a137c76e85f91d1a248449184a910ca218449b89410cfa1b1c29685710d9e325a8f5d1a31dda3ba43858786a3d3468c7768ee90e1646847368ee30a9e47a442b89650f0d47a677184af234239b40198ee90a9e468c776870b1d8a12948db91e52302084c740826300920a341e08ecf23d212fc27c856f11ca116c213880d1dba3a34773876309521cfc5d582b51d5947a68d18eed1dd21c2c8f1c8fd10aa258c3c351b7a34246dc8f151a1808a478c19291a0a3cf150c07751e5a3023b1438e82851dce0b3c5c551e39d8a098c145871d1dce0b3c5be51e180ce0a928efc985117d47767628263068a0d0c8edceeb1cf603148a251d99d8a098c375874505fa3bac062834b1cf5473e15082a3002a1bac17e51a3a342468c1928e6d0e4e098c8db828d078e46d28dbce6d009246d28d1c72704c60a2414583c7008a46da8d0ceb91d8a462419e91a100ce39ea8d0ceb91d8a098c8c4833f054a1d14775496984c6468a42fc85f12d122b64c188aca30346048d051c384c60134394828ca343473c1cf82630e4e0a3402491c31d0122be42a88ae92af1b7c42f8956a30346048d08ecea3af180430386450a4a475625b80690b221d0c27b51a187423b528c0c39f1d8a098c8e18e81009205c48d086f7051e1b9489291d105f246040628edd239b0d1c73d51a19daa470c740839f04c6473489287d5234147368e691d0a3a71db43b7869aa3a33ae4762918906760f9c76e51cda3863a040b8839f04c647348d591cea39b09ec21a8441087e0bbc17891cd0faa473a8e6c39f239a473e77683b31da94736131912502e2012466f8ce3053e12e434d860503410a7e37f8025053e1bfc0128809239707241fd51c99cda0c5c76251c784c61c9c3ea828f001e0e628e2c7d50fdd470e1d88ed4a3830cec76e51bf8016003415286eb05f146f63b882f8a377059c1be48c990ae232246bc8c51306235a8dcc4b5009a1ca426d487f896a013439484dc90b710d48a241898312216c43f51b79cda46d61098e80a367260c45a4575802a0be22b7c5750d0615ba8d8c53b0ae146be333852890e724f443951ad92e623f28d5c7d5073546a6131804d0e520a2a8d3c963114b25cc45251a58ef6032c17d51a38e4e1f541cd800f051d46861d98eec92a321544a886dea33f03148cec77705f1466e355865d0da946664c588948243189c44c897b125d047e08f80150241465e3ea83c30fe5465620e8409083e2b6275ec40d08422bea75bceb71d7a3b041aa8eca9d7b0cfc19d8ee09d6f3acc75e83491d6d3a968ca8ea51d660d0475b5195a32a3aac19d8ea6a32b0d3419c8ec0a3271f5438c87ec9cf3464c8ca8eb7067a39e28cac347067639ca8c9cec11cea0d4c7595191818a1dc417e518f8e8a1dac3d8518d8ff620648c5c4a712f225ec47751899d5a3b1419c8eb8a30f1aec33185d90da9461635d85e70cba19128c1c6bb0b7214dc2ca514d8d7a4532709ce131c221912689cd131a2a19128c0c269086a0e6c37982f6a2ff1de417c517d8c8a1a6c3eb86ff104e202a8bdc44b22f320b441586fea2ef44f411e9175840a00928b9c4ed09de0aa2295c4a50742108a292c52b0c5a14928b8c4b50c0e1c9426f516f8eea1dcc34d516d8cce07ba8b5c66703e145a64a09167930e248a8b2c2050199458e35385f922c3085c492897b1121457e35182170d8e457644789871281456e2978550a2b314fc2cd51578cc616fc27591558ec214a28a9c19503dd454635e84eb0a6e16dc2ca514f8d7616fc8a6c4eb0b31452e27586bb0b7e16528a4c5370ad5451e7538ebf057a3b1a8a2c77705f9450e44a898b1101450635c82011046087c89fc835123b22744a4899283e71dec34d41e983e618c40f4444591f6261448e4443888a1a64221513d8382080c11e513b86de437a899c6b903ee44ca89cc207046d44de0508526a26b196c2078814a267119489751318d66192434f86c8a25f06d410e512d8d4216bc2a8512b8d421acc2d786c58caa1b12894c0bd01821a6a893c35b06923a9a37bc6f70dc60124147512582e20e62891c25b04e13cd679a8031005639aa79acf3500523a72890c04301dd) (q (ReplayFast.packedGroup 6 0x1b2449f898b112a49de23d912ea4eb194c35186c8a4e71acc3fe882308e620d490686c8a33f467c224527187be0f940b48380a4df17748cd526d8d82124c89c460d832a1832935c383079949a62f5869aa4cf17242cc52658c421442931c4bd20a1498638e8288a4b31b0492c525f8d82122492e805d047549763608489242e468c1018024a4b719442d886c6a4b3121489c52238d4647fa479c8eb11e6262c4a48895128e488c10e5257831600928ebc5e723ad49568ff81a91296087444fc8f7113d494e35685d30da9494644c83e1249f25ec468524d8d4619548ff924b83aa49264a1924792f622128fac98b23e949163138881131624aa921c379088d490647588f31316252444a8947043a19bc364523f8756262c46783e0a3cb47944c4497192e625c291ec34507c948ee3d58592a433486444a5239904e209437f52378086066400d80f4a46b1afc4148493108948ce0898594a463179c357860ca45f179c3064609898a1822916d035202a0d44805522ba07e129481552298bce1822913c949128d0e560b88394a287450c0ea40ad838a13bc32240ab8156002c05652258d7203f411052238c2e1b22910c3830885487e1c18446a43b1e8c3d386fea43710041f052138d6e484a90cc98b127d47d635b91f4a42f1b042449215838e08da909c6c9127e262c8fac895131247d2908c205021608d28fcc64f0bc647e246ac8f711a9483e4a3894911e5483649f920b93162622904c38307ed481e35b87ff08ce20d2902c18723f5480e35b87ff08fe20d2900c48f038e44e28ffc6550d9147f627585289247144c4918909930e2422492c97b124947ee35385e30c9217ec8b49130a3f317ec0ea91f79246261c44151f5843a189441a51f39246261c44b51f1837e07b244ec949113947be22e821c911f261c44751ed902a47ae4a3894912fd47a644a91e5931623aa8efc1bf100e0fda8edc895131622328e8c1bb2271466e35d919aa347081411b4271807209c28c4c6af098a182a775c41f0cb60762774c53f22953ae605f919c9d5b1d243a3864490a309943a488509cf7010c07a4ce192fe22264a4888890b702fc07644df90b6137c13482151d5a3b741f38a8f13f63ba417e8e7b1d720d5c775874519c20a8a774c067116a0ba41504ec58ee202fc19482fa9d5b3b14756833b1d713b568ef88a29d5b137c762826906920d1c8ed44df842a3b1413484df1dba0d041a483471d5a3bac73d874523c233863dc82e8916b1cfc67044df884a3b1421a8eb909be0cfc77544df9daa085474f83af1d8a3ae418082c109be22844c188b523121d9c3da8ee8a3133b1410a8e9f1d720c04134825b05da02dc8c491d1234503de064869a81e703cc00680f68aeb1d143bb8575055147763b882f690831cec3ec83eb1082202a776c7250fdd137e10a8e9f04b609bc4fc826d0e1e3bb426f8ee8a3b30464032864491cb25ac47248d99146261446c51d78d5618328e7c0c505f1130e257854f098546d6005811891ff24f447f51a181ea46062ae85690d3545c61598eac97032e0c2278b809d0305c4671c0430331337e2ad869a97d31cec37f4bd789de00925eac4af0bea1302547c2690dd61bcc1548017073927ee134801500360aa4376839c90b73b141348ead068646241a283411cf63bac76e80c510b5137e38f82151d3e009c01c803500623b8c7408e6d096a181c26f49f984b61c4c1dd826e93d7197c32248bd8096181c0d048558f161bfa428c06d054d1f260259170842b27ec75c8be923a23b3c21689fb17d22a3c75c8ec506763b741f883ef067a39ec19f8eeb042a27ac13b827b05b23b9c76a8cdf19c61f243b38ee9065639b440682131dda3a048eb87f68f9327ec5f491d11d9e0f4c10a89eb04ee09ec54782d91dce3b5475c825f23424604428832b1cda02cc17688b710aa231c1bf880d0f921fbc776485197aa27ec75c8ec506763b7410a89eb04ee460442891b5182d21465ea8215151e2fa414c829b13f6474475c8ec5067a39ec19d8edd13d609dc13c827b2302098c24189f910a202ec5eb917a90a327ec75c8ec5042a2a3c16c8ee71dd21c0c5ea825f23420aac73680b305da22d442888bd12c20ddc06b878297ab3b142528ed493d72a3c4f58bd523b23b725f4ca8f13f63ae47628263239d2f564fd8eb906763b124f5cbd51d8a3b5425289fb1d723b3c216833b1dba085413f827d151e27ec75c91a11d8a098c19f833d1dd639ec3a28067055227ac8da8be893d7120c4f5917b2383082c5ebc20900492f567628a8f1daa12944fd8eb9234246041318bd723823b3c2168bd50886120c8e751c19d8a27ec75c91c1151e47664fd8eb91d8a098c1f391cf867e0cf477591a39cf61d14670c06705512a3e8c489fb9d8a3b5425289fb23423b141318ce11dba468c75691cf002a02fc0628e6d02ba39ec0948a8f06963bac3bb874505ee120c15451cfa3463ab410a82d913f6098c17c87710eee1f1a8e6c06705f21bac1544ce199c23b1406291cc99c33b14670877706923baa670cce113f73b5410a91811d8a0c9413b8e6d094a27ec06291ce93f73b1476a84a5064a39b410a8277230227ec8e7ce7b02ba04a454d83471dba46d62548e8c93f73b14193821523463ab416c9181064a09dc4fd8ed5094a09e413d826319be338c3e380670e8a) (ReplayFast.packedGroup 6 0x25cc46d492f930a24ba47dc98511f5228e4c288a2922b25b448a487992da21e2459c96d1165240e4bd8902916325ec458492d92f625e2486c987121905ae4c3816a8173261c05c4911930e2442474c98b125922e64c588b890bb23a442e493591d2257a480c8e9120113a649e84e8923f24f448f486d927a21b246ec96b11b924ce4c189328dbf254c36f4933929a1b7a498c9550dbd24be4a786de8cfb24ec33e492d926e19f2486c9390cf9189e4988626920b24d43134903925e189a43ec9330c4d21c649686268a6b243429a44e9920613a242ec90509d105ae43e816a817321c405c400990ba0022429c85300114ade4118201256d0a5e12e8296a68b06d410ec6b90439494e32a86c78d661b1a304c65f0d5e182241cc6b7107144d63fe9134a3c31aec92951a38d82468a1cac2690729474636091d0916b099445a51cf84ce473a8e3c26523c13ae61338eb8a323099c8c851978e4e465a8d5c269235525a61e18968a2ff0f0c8e3517384ca45ca8acc26722fd451635e91589d9f099c8a2428f84c60a3a146c2630519135e25a84d689bb12d426e47dd8bd61f720bac5ed02e90a2613182888517098c145428784c60a1a153c265054d0aa613282a885eb099c17a46d58d761b52152c26505490a8e13282a28543099415046118bce1842305c5e70c15183e2f3860e8a8312e42a044d9896a136226dc4b509b5165635e859489ef12dc27b42fd84ce0bf217bc26705ed0bee13382fa85f3099c17c45978d7a165a2c9c6bd0b25166635e85988b371af42cd48458d7e211274fc2151d3d137e26f8ece873709a41cd439d84d20e721ccc26907310e5e1348396a24b09a4892423b8d8208ea11ac6c1046944e63609138846f1b0411b42398d8208e24a3c663128d4ab624792ac9d8b099c76251a584ce469289ec6c122794d0e0dc81eaa5ff16b497f423d8d8208f29a0c4ed0c891b1632a86b303b24924362533f8a6e15c2431c86312954cf601d80a2a677125490a5339835a0f9297cc18325f14cde39d8762a66b1af42758644a5ef07b40f8818d252548463609210a3ff123c0e383f699bb17d471249478d761ab42e586d491fb337447e490989c6456c28689091221221635991ff128e250c4a4897b12fe221497b52238d66488a999d295102d4cc6085810f00494cbe1c1929ca5ef196c210807d0ea24bda44ac98b112a49da996c1bb24d91b2635986c8a65707dc93b5329881a1ff440a53278d2e1df2992c24324014c8e8d483c8a6431aec12191d0a63f1b0c427531d832a4a8298dc6b903520872930c26324c14c660bb922ea62f16f42b5531586d60a4c84d490b92f6242a47bd24903a1224e47b8892a5ef4bdc0ec531388c6129a988c81912ea26264c586b7131220d2463c973118d4c3e8f58818a61b208c35b84730ffe20d2985c6a32427208c0fe84792426185c30a913ea613080c8ba530782aa15aa919c6c109d6170c9195305881a4c0e3fe8818a6030db4149900aa5ff1d4403d84bd0a254bf648b8906a557208c35b92aaa5f7039c01245f98bc617e2959c7fb10464aca97cc7e523f14a6e35c929aa5ef189440c48d1913225ec46892bea5eb245c43a52a78d524a9a979c26307954b7e1c192c187964b7c1e652a388da1fec20e86b90352196c96092a2a5e3226492783e490b3002449e8858a593124496452ef8d4607dc92ac6b924a94bb6105919d84ce4672975c7170dfd4ba60d481d4a3df1ae48f752e7813a176c0b051ef8ff218948f783f6a5cb01dc0ec52e387060f2a897c6b908fe44ba970c5e302ee17ea96fc04905154b760678216a4ef1ae493b523b89d648ea96dc667013a058c0b080bb01ea011c021852325b319040f5487b91ee21ea48bc98b122d4b5e01d80eca37b099c8de41db891e487a0e8c1db0c2e074296ac47d257d4b4e94888eaa5a3491c47752cf8bc619340c387e50d4e17ea304c5e70c114b3606b85a3027d46262f39188a5971d4432b807b09c6169c28852c98706477a907c6b3241d467e403919f24694b1e1b5846b094d233e1f288cf131623ac253527f8c9e49fa961c1bb0d8208fc11a81f103da042c96152c588fa4b128a3d0a105a6451a962c29306da4272961c18b25254aee20e92baa583262c47589751102129c40c82d103b14afe14983e4a57b17048a6520fa41e49d295dc36b094d22ee4b688baa57306b41f182bf03b118362f3860ca33f20a42488207233e4ab295bc479227f1adc89f43f58cb60fd295ad29510294ace32986b30d461b2449f898b13124aaa958d2af079a1fa43f586fea55f065c0c78024a55b1b040e3820704794aae23b8834a553190431f83f6a54f035c10b52a58a6e1a6a8f6c65322621f948f652a3912a262410e867b10690fd60ea8ce110290fce1f9864307e949969328810a27f44fc10e52a1837e4a7e33081eca53b1a143438446a4031b04900529b843a47a68f484a68b13162408f52158d0e19fc90a52998922482294bc09d22d54a568b38976a5270244042802491bf261c46f52919316233a947c97710294a3690589749257262c4958626a517200440286fea41f483c25352038cf6480a944c3a7200123d647b88f4a50f264448cc96d12314a162ea8570a50701e40ec528181ae01e4734527983ee1ae493c527f8302075293ec1f724f71ae432992798d46))) (q (ReplayFast.packedGroup 6 0x17ec5f087110fc24e745f581fd104623a410b8835106602d43b48547084e034c0b581a70356214c42c85350f3a24c20b5c0d31256074c0b5805709fa5222a4ad3711809524e2ea815ca92321246045481a9022bbaa47c00d0149523607e896aa3e708748f985faa91705fc20c898aa913035c06884bf290f24040045485808a03b2a41c0c500492536062894ca73b12249ce4895912a24fa976c38310525134403844325da2112a40cc052446250c92393db17c947b620c91eca8ff10040ea52e588424b92a3ec7df125a44d2a3dd3a3127d51e69488880a8ef16ec2cb5475808210c2a39c4b90d3551c639387eca8df01ec0a0546d897615b2a35c69f0d8d51a63d58592a8cf466449f8952a8cb247441c54638e721c6437f522588f64892a30c77b28bf032c17c52098c6218bc2419208a8bb0804a2dc475043d2276469924f113a480e4c79202a8b3011414754578ff62052a2ac7fb25551d7e3ac875f0dfd217642e8008a8a71c7ca28c76b0dfd513e8f59134a89b0e0ca25c829088d512633c8552a88f03fc09e4bff9286491c49f9291035a07540ec817700e20f34173837905220f8a576c20108ea4c6a575caed15d619545ff4aed8c9e192457647af920222aa3d6c7af0f5a1bfaa22c72109b5510e0129441840a045411a512f83ee44baa1fc1f7043950f62e8919aa87713dc3225353836a4d4a9bdc0ff26f550e62fb9437a52a2042a1ac66528671ab4a18c5d10da9246e48d889f043d50be43e897ea7cf4f9c10d542d81fa087aa15c95111c550a637687eea84f02842eb87610cca509429287c927e150963b085d70a5145768ae86c8a84725fc91386c8a8431f4c3f7541f8e360ba2a0ec0bb01d9506e2018814a83324b440a541790522112a0ac1bf03e1504e2758592a82348448a9540f8a5e23a2a06c04709b1502e32181eca8131a5c2b854078e4a1372a02c4e324e94d7e34f86490b5612f49af5403822200929b2d3650bf5500626e87210ae14ffe03382a8a7fb1d4498251498b7645229fdc07b0ea2499292dc0f924b54fe690c86c6a7ef026c0f453f5813607c29f9c3910fb94fc6316864103dd4fbe3948430a7db0f248c983d0a7d724644a253e9837607c29f3c6230afd4f962d09274a7c711c41009344a7c3018417053df911e085a9eec0d727694f6e0d6840f24fd4f6624a8236a7af12ec2a84923897a1a9449185f8a7ab4ad42fd53d38fbe17ea9e8c04709b54e6e9cd8990a79f02ec07853818b824e029e6c29b10121d2a9e5c6d304b14f2602080a4a78f201c24a88449187216446153c5924224a49058893106619ec10b535384024d4a9e1c05d01494f0605293bf802e0662970c7df25c14ef620c81d52777189440a53b9808200ec2b753b78ad6011c26e53b58d52223c48882170cf215429d9c04301d94ec68fb81d0a75f14e437f53a9922e482c9d453ada59e1f9495a53ab90060e1c3ee53a98afa4e9e33b8832a74b19ec41a53a3a332482c901d203225d4e8637f939f8a7a1e942c9539d840e0e0c9568447088620b48e7539b923216029ccc5e30a52149427084bb10e2459c2fb4ce1a6fa33849815397840e08f29cac03d01494e4e00d8198a72300ec2b6538f8dda1fb29abc1c326ad4e36062919ca7174df46709134a713208c9c3c7fb10694e163fd93838f4220e298cc7df2631163e8b7858f0a814c0e2079302a70313ac2ca537f8a7615b29bec1ad081e07629bdc4e30afd24be497895aa6f3010426c53778c6208f29bac5390d354dce05d80f4a2c707248b1537189024bba9b7c1a903ee086a9b6d199127e1b229b5c1810bf14da68b485f6a6cf1a8c36481f7127e466410d51dba3b6086a9b2d16712821b229b1d2870af94d8614882e2a6bf17e48b389410d8d33d61098cf4a6bb0704012535b846a081c24b5359920613f42fc5357870a05d29aac72509b51fde29b85928fe31fdc37287f0a6a7208c238913ea247448c76aced506ed4d46297857ea69f07040ba534d8c2246e41e8524d8d52060493f84bd24994d2e42c8930a6930e1401253478eba0ba297fc50112554bde0a580931309472e14c91caa5ab02fc07a52b9809a1ca414752758a5e15f2939c74d1035499e3a682e8a4bf0e0c1f9525d8096136a92dc5370b2949368fb85f8a48309fc13e8430a47713ac29051dd807a010430551cd839246fe0318644a3771f7c0bb860ea2ef01243075163838600928afc40b2571454e33092f6a283071c92e4ebd838e497a4c5c6b32499261e359924091e71acc47949858d8245da4c1c5e322c525ee359915e92f3192c97f49738ffe4b524b6c65324e525ae23c914092bf170491d49558d7a499a4a9c6b324b509c638a8270929f1acc93a40ad8d8202b24a6c2672399252613391dc89871c34261457584ce15d249ec41d1d7924ee13091ba9273099c8df49378cc2454a10fc6b9043d1b3635986cc86ff09841bf438184c20e021bec26106f90bb612f82ec897f12bc25f44c1895e1302137c25b04dd09d612d82748aff1ad42bf45fb8bc617ea2fbc5e30bed1b2e35986ca906b1adc41a42238d72088a10dc6b90435088635c8220906f1adc41b48338d6e20ca41dc6b71075161635a85848b071ad42c1457d8d6a15f22c0c6b50b0109ce12d827284db096c136487d929221f2429c97310a521ae4b9886a91b7) (q (ReplayFast.packedGroup 6 0x12a411a55dbabb6386c1648da6abb70b041678daeabb3383c6f083551c450f7e23b848116750f761ef862507b9575e16282cb1d7d57561e586070791574e03680670b29574628c91b89fdf57447f783b920f957461d483a71fa5573e332824d23c157363d08836ab97138c2d2857eab931f541cc55c780760514aae55c58f5213c42c955c38d5e14dc2dd878f099e15aaae0c51d0e36010426e54478b46511aadfc6510b4a1b1aadec16f01860092addc6510d99203e381880eab7317243e353a98ca2138c2d287a10d9a4ea449f55b780ce552aadac1c70912091411d46139322264c48c92270afa184c36355b38cc202440c981eaab630bdc17e80bf066d56be192804501e956b60a881570ad956ae149847d21493a86ad5908720c20aec75055abab560abc1638eaeab573b5c15890a8aaff004400e80ec9d2b55fc16282b905a23a52abfd57f05960acc753557faafe3a62ad4d07b063a3da28dad1b501dd569e00780eea0d3569c181831120d1569e83b830921793cdead38f6306223cdaad3c31d062e41daad2c3d12b4705c41ce55a1ab420c3418e906aab433d4c1848f38ab3f003400d819aab3b002c00b819aab371a6caccc22501860462acbc01f002603d2acac29316f9564e0f080a2aae31c8cab8828aa11b564c18883192119564e838831f21dd5646391828aab1f21ec4a5558d848208daac5c0d7028556263938288a21301141434f6ba7f2086a183c301060e0c1483e910929863daaac3d129276556163bb82f6ab0754840b15581812e022c012557f857e416aabec46f0526403aabdc293201955e600d81a0aaef44a4a9080eca6671f9499955758e460a22ab9c043034155c6008801325154ffe3a293feaadf1cec405556d906252c2ab5c6530d9155a633586c6a9331d84a4c55678d421b1aab2c48d2661558e3388902aac3045c08a8024aabf011caaec0bb01dd556e3ef8608aab302fc07755578caa16c403c86cd24924df24aec95d0ea524be4978752aaab099413182e2aaa70124308555180920134305530fa61e1b1aaa7c6e900221bec0cc87ef245d55363ef91eaaa970aa440287451089527e49a8752a8f71314a6d466f836a1ff4329847f0cde4c66a3d86c8a31324b4923931884c3197c30491890fbe05dca4f425d84ba09841f155498cbe5262aa3c89b1232226435c80ff09c6240caa2c6710afd4f7e9ef8896aa87196c0ea53198cb644d498c81d4aa77197435595390faa4494a9d549f8ffa527aaa0c71f0fdd54fe32e86ab2a6f48a4a9b922eaa7b081c129553b8fde1c943055539a45e48a40b8953780960662a9ac6850d0e1122a32c47f28ca44ba8aac5db22a954ce75682a8a48b035c2d6813c99ab1ad40d687fd0cb6138c03c94e119aa4912a98d13d2a5e08f44c2869709e61652a97c641038a1654a96c53f004954ae2cc85970c821a5c11e55298cbe4622a93d199252208841a183e4aa4b084c7ae55238686404aa90c043008e182a9b1c7a109c614bc9b1883aa663540c998951faa0608ec11c81c522e9547604980870049530e02294c2aa3702ec08e55198f5630baa8bd4db1851545632a86c8aa2706b429a55118ea624d4455489583ee2254898550f8d2a15aaa86c485040e111aa85c207047154268cc932aa3d744d48f59222aa0f06a429a550589e604442ca536187ca1d349b054db813e536a42ec73110b9540e10181c1046d4d9634f9364aa03176c0b1534f84064d3a8a1c1f7228553fe0d49488a9fb1d4c040886d12b953ee4a09222a9f306b4a4454f784061a6aa7ac1ad131553ce05f94f1807603baa77c5a129db14bc2c053ad8c9a4eb28a1c17f08f6450aa0cd419113150963319424a9d708241cc523fa47e2202a74c7db07314d760e2935ca9cf060432781f722852c4e3268657162550bea178818a9cb198c2ec8528a667193499985faa9c707dc98d54e18cb601e49be52b5a56a17daa6fc4e310f9450e0da9143268953761969191066d536e3b085db0a4953663fe87fb18c9535ea6b831106120c747a354d7a9ae3cbc1869062a9af0c0c18b8f2ca9ab3da418690c2a9a70124a68c727051d2c763298b1ca99f06a48a1931aa99b012c218528d90724a3440c54cb931e4c32a64c66d0d91531e41c920d0d8d2c76326865b1639531639e873b0c89529e34f85faa94b5294a535169a2d21b1aa52c3ab2949530e391832b051d530636086bf093952fe3fd87fd1549492e925912aa97b06b40ea54a7a94e40f2a5dc7e50d4a4f52a5cc4bd0bf152de3f28a9ca96b1fec3fe8c5ea96720548f586c6a9631fec3fe8b00a95f1fec3fe8c62a95b196c4969247103218940ea54ab888e456422154a9801a0be2a53c3a7200d52961dd8ffea9470ca48de466f8cde19b489f54a185e21bfa46ac8d51329527e0d683f4a93b1f9458f549ba51a4c32a4cc4eb0b8214a2a4bc65312f5525605081bf22d502d605a8c00a8eb51d4290548982fe262aa40c47f25dd51fe0bf947ea65f120c9975225836a489205acbef109a02d28b4c989127d2bae8b492ce926310840d1c07703a106760d1800f03391e7603882e88ed316bc06b897a8a6b06044c541a7a7d6160a0b5c73f055102d65f78aeb29022bbca4886b70d4e178c0c087fb292a2d0c1228c0513da27c454b9131127e25044a1920b111e459c92392cf0bf2) (ReplayFast.packedGroup 6 0x5925e1c39f1c3e1c3c13788a711ca383c35f86c117862e562128b9497870e7c22d4bb987a605925cac49916af12a46c34165817e099c1cf863b0c7a109421a8e0707f20f241be8299008605940124b518f9e05a40ff913e87b7041c346868b08ba2ee42248447070634245a88e0d07b636fcaf08b2d1a7a0d7c7114b518d7a1afc3608b95164e2d445ab87a11c4629e45dfcb2d05c12e5635e86bf0d82120462c81091a7a2e546c34bb99772342405f8ecf1c462ef61ad8dbf2bc20d7c69e4bb9820e0cbc6f083550f6a388a5dac25b0c7218ec31e862b04e209b44fc8e13006a389c2b387c91acd2e7e6748d771cc2394c30395c09597041c5658b9f1b46369c3dc833f1b6d2eb604d82e8973f041c5658da319fa1af43608b9f17722eb408f8bb4975b18f4315824b03e2369c0a28bac9773368c35d86c11afa095c0a38bb59b4e2eb619e8d32973f35f435d86c1173e094c0a882e88f1b1e3437f4b9f9b5e1af431c86bb0d8218ac6be825301d205540a88dad0a5233042848bb9176e16845da4b8f8176046a565c10719fa369c56595e11a662cb41a58db6965b1af435f88c295971af43608acb1a66047c0a38d7c9597367c1a18da691871ddc4614a798d7a1afc3bb87390f61041e13b8107064a57ac53c842515961afc35e8bc90d822cdc0848cef018a57847678d01068a3492565c277020e0c941938a79165a1094af486390c761afc31e86c10c562b2c23c8d1309521262565c6bd0d822cbc56587a10f7a3492565c6bd0d822cbc344867f15952cb621286c10d762ccc35e8bc50d7e2f443d081091a4a33bc545c0c51d9d29e608383252bd209dc35e86390d7e1aec360862b14f22f445e28b3317460bc43d081091a4a33bc3d8811f0e72052c0a78d1f197214a468d8509177129e608395eb064a0c9caf48277151629e2565cd1b0ae216845964a8b8d161a3454584471596120c572c6bf0d76213a565c6bf0d8212a424d4a8b8d7e1b0421a83831a2a2a165e98a7b966a11fc5cc4a7994f22a1465c86bd17421b045948a7b029e04246774a7b8d821af453d812d023e33ba542c6bd0d82055c53d8a8519de0314af94a798d7a2e84344867f1a3615c45cf48e383ee1a8c10b4107820e238c68295e90d761b0453c82530296342419e8cee94f309dcaf4810711c629e41258a8b1a361f0c1994a8b8d7a0ccc5458793159616a42d78bbc95971af435d8bc50b462efa545c7932be129e635e86bb0d82095412b809d02ae344468d8d09094a2ebc5d685a51751238e0838d091a0a57a413b82ff073e1a3434586bf0d822a2c6948d11094a2b2c1e0844b1a1a29e421687cb16522e9c22d88e3118e19bc1bf4acb9a2232e435d863d0c5633cc0f781cf15c21a8c6888d050d1a1a2c31d86bf0c7a1b0456583c10896343453c842d16522e9c56d8b9d0caa12a498c83f7171d2b2e346868b0d7e1aec3608cf304aa073c2548acb15ca2b84224921315b52a2e65c8d050d1a1a2c31e862b07860f1c0f78d110896343467981cf085a2b6a53ccd050d1a1a2c35d844b1bca3432083d5e904ee1a3434586bb020e29e45e18d4b1516112c7038de5885a2e8a6a5c6c10d762ccc35e8bc502a22a1c07f8d3d017657ca5e1ca79020e57a413b86bd0d822f0c6a58a8b02a22cd454480ff178d352e35e868d0d16112c703842d150a2e8453d815501d2385c5cfc5a1173d2a2e666863d0c560f046b38e0d03de2a2a5e1ca792bd21af43608d3d172b051c08f4a8b839e2b8a53cd5e904ee1af46f28df51bf22e545458bc314f21fec4b595d114f605540748147173e352c2d08ba0aba31a3434595d0abeb047c6a54bc3951619bc5ca4a8b8d7a1afc5e48a8b02aa03a40a395f517852e5635e86c1165e29ac0aa80e9028e57d45964a798d7a29e45ca815501d2051c5c995f58b42352a6fcc2770d762f3a6facde5020e09dc6fa8df92bea1fec4b555f584021af435f86bb17a22f242d495f5127e4664214821eabeb1afc35d8bd12bdf194c366546b8c9251aa6fcc2770d762f3c13b833b1bf157461c1844a9bf32e9435e868d0d1619fc315844b07060f041e1922f178e2e645e585a9036a1924a359219044137d613b86c11669379619e8106950b1af43608b2901fe2e82461c7450f61041eaf482770d7a1aec36095ed2bde041c66488c31a7204b4542825702aa03a46f48df5094a2ebc5d685a117552a161258a8891871af431d863d0d8218ac0a380bb0236019c6dd8de903de0f046f283f907ae2e62083d5ef04ee0a0c17f86bd0d8205440f0810701c6230caf98d389187230c053806113370d0c6dd48c38d7a1b044618a6b02122a0a461c1310b9a37d2083c15101de571c00a80af1a72029c0838df5026257c2083c6bb0d82095c24f8d630cfe18acae8851f1be2182c6fc84af006e57d40808a6b13360ddc5428107118557d66f486bd0c761afc35d863d0d822f245978bc5101a19bc7018b9509520f0c1fb48c382f6230aaf9c05d023557c635e86bb150e2a0c2d08a80abdf09dc35e86bb0d82094c0aa80e91bea2f3c5e385a1178157b66f095eb864a3422af4c27719f20c946c18d87067e366c6c3833d067234bc6bf95e78e8a471aaf2c03104d9578635e86c12bc1578e35e86c106760d1c6ff8d532bc30314aefc0670245576eaed8e3f1c1a0b146d455dda27a)))) (q (q (ReplayFast.packedGroup 6 0x391265fc2d1198118ee31d8ae4977b32643d08c9096af1d14151463b977a000c155863b0c7a32fc69e8b2f1c1a33a47118ceb1c360b4c666806116ae0a82675cce91c46000c5978bbd1a7a32fc155863b0c7a1cfc1518b5786ae57b41098d6707822d5c1fb4ce99c1a32fc00182ab0e8a0a940308ccd05a61ee470d4cd383164d5a662c34d19d532fe5de80031a7a38346df82bd1c360d741a78e2314f237825dec0030d7a1b0407c811f1c1a2e9c6df82bb177931662548d7f056a363a5e4c63b0c7a0fea5e2c06705412e9e15586bd0d822e9c69e811f238e1cfc70d8e0d05a62ef6666814b1b0d2e9e1558ba7177a353c39f82a500c235141668cba977b0b3c6a24ba785561af4360811f238e1cfc5cd814b1b2e0b3c6c74b9b974e2e6c6724ba785a20b3471f4ba1890231b25cfc7650f052e6e16782d119a529ae1558e0f1c6a0ad416682cf14d6372259bc68d0d16487a597d5db17362cdc70682af058e2cba5cdd5db0556369c6d482b5059a367c1a68cc0966f0aac15682c10586371c1a68cd2965f0aacaed8dbf069a333253dc061054929ae15182a10e7e018467247c980c20a821edc3c726ad0d3603080058e7e0a92001c00315ca00143e4834d14d60f6c53d84a9019e1ef40af4a7b95ca00141ed8b2f14f6366c1a58d8694f72b94254800487b7000c067800515ca12a43e4834d14d61af43608d8714f6048c1ed806702c635fc3de83451b3529ee6c380c50666360c3da833f1b3529ae35e86c1023e29ac5418109165d0d3635e86c1024a0d3408f8b2e8f9300145728003019e09dc19b832d173e29ec3e48b2f895234ba3e4cb5706961f22595c053010129eeaf080c507b60b7a002cae50006033c0028277066e0cb42558b9f16ce1f360628bbc800b1a2c3468005088e0e0c53d8003042635b41e08449019e1f3419b87b51c952ca6029807e94f71b0453d86bf0d822cdc23d8b9a800b001459486bd0d7e1b045d38d4717422cbc59b87a11c96383c5968b2a974304245d04ba7818a3b3c3e68e4a96531afc594848108ea2e9a594c6bf0d822cdc23b8b28869b1af4360810101fa2cba002c003019e0ccc1a68bc5000a37b25e2c6bd0d7e0cec1a083491b76463c6ff434d8d7a1afc7078de1069a57648c78dbe97871ffc9a94bbf8cfe18ac1e083c3245d2e8635e86bf0d761b045e28b2f17424c2c5e44bbd8d7a1b04af082df029657ca5dcc6bb0d822ed6092825296cf1f345b34b9f8f662efa3e6c7cd06922ef23e6c7cd1c1d2d9e6a98e4b068e388a5b0c65119012cae1a18dc89597047c6974a458ca24c624fcc2a500321bfa4e2c109043d266e23f847316b11f361a583451a8e57846e4470188ea11dc5b341698e8a0a92002c33f0d7a1afc7258339231e3722001c00302d2001435e86c10e02049409689c5023e1ef46a9470185fe000c002839f159600ac13688a3117e0ddc138c49f15c9041e3fd93a8800b05a400181070d7a1b04002832f065a09c405d8165024633240338339198909c635e86bf04e2463c3808d39067234d2380c33d133509c66ff833d1aa5059635e86c102c900160b48003000a0ca46928cb90d7a1afc360918f1a020d0c67780c504e100160b480031596041c17f839f066e02fc12d88a1114e22ac45188ad10ca239442f88bf000a33ac1ed8d530e020d1c72586bd0d820ddc07e810116c21f262548d9a8e0312947224005817e1af43608b2d000a33141a18cbb023e051c65f40059d9e10943bb86bd0d7e1ec43968b2d073e0f6c0028d351bb20d1c3878dc9086a370c380893b06fe357c36e87cb0f0637742a187c91b9a1ef42a48dd08e031afc36083d30936127c22d4005884a0e7c1a183411a8e10d46a08701052e00141be470187ae35121edc6bd0d8209c602e812282d3000c56582ff073e05a438087cd06522cac522425b84b609c4136826f13f200d4384870f07b5291605f839f068a0d2c5228b9f1976354401d870f0eca0ddc13781251156217c8f38782973f1af4360811f2bc205146624b2b86520e7c38082ff0d7a1b041a2834b148a2cac08f8b95824a0dda595c02b04da22ac42f86bd0d763544387876506ee1e0c09289c50a86177c27c87c5114a353a522ca45094a3512522c6bd0d82047c0a395e11afd271635e86c1024a04e4afa47cd80061f340b448a58e121cbca88826e8f9b1af4360833f068a0d2c6dd8d3900ce02ec091470184b60bfc46088a504e209b4137802b006a1c0438487130e1e0f6c194833f1be2358c70185670c0e53321edcb9f1cb105a60018107065a0d141a58d012bc233ba001cacb020e0bfc1cf86bd0d823424001832f1bc22ed4455893502d2388c1ab8d3d0176048c03383511b7d05a635e86bf0d821ecc3b5918f0f62386c3db8dbf0e5a1c243a98e17069e142469e8ccd02cb051408f400387b63424565810705fe0ca41cf8e1f0e1e09bc454886d1142219470786bf0d8205940018b9502d11b6e14c92ae82d32d5c0b441ff80c200920b4c6bf0d822d6459589c51772126a001c39f0d7e1aec360849f093612641e98425086a381c1be8003000a361c12b8255024a05440e6807f199905961cf8e1f0e1e09bc4508865115a383c35e86bf0d822f0c24f849b09320f4c21284351c0e0dfc1be86db0f9a1f3c002816903fe0a5c6df95e11a7a44fc0848bc9148a) (q (ReplayFast.packedGroup 6 0x17401d80a69a8b35146a186449193175c36a481b8bc61a944864813832a4fda36fc8c90dbd185640986151035389e41c928729d9388e0df93f49c3f0f441e487d50739386e4e589cf0049385e0de808d03d5384e32b86a5097a1f9495a4e0f814207a2703c80710020e62701c6630b7e1b526ffc65b030652ea6fcc6870da937d631686d49be31adc905892b0ce64e1a6f6c5c70daa18b431885951bd31a5c11a4de58d4a52e26eec1ad0ffa196c4969247249e36fc0eb83e50e9a01c414882e693f309944fc48a5858a22926edc6a3263137660d6947e9bab196c9724dd18cb64e2a670c65b19c1163e341858e9247192c491499b88ce266a6e6c03d2b25372616495d69b8f0704aee4dc3892251326dfc65b260536ee32d937c89d312c4274463d8e4a18f26dbc1bb2b1936ce05f95ae9627196c5894daf818a0bd26d6c1c727b1257e35f895e898700cc2614da78376369a3e6c65d0f9936ae1e394d288c3208c23093869b5316642cb84f32a592cee1c1827f04fa2cea6d3c24124b127ae2f389ea8afb1694271857c9b471a6c2c7c0c70b1d366e40392989b2f06fc05089369b0f018c28a84f6928b365c1e845578b5e155c4a2946a9b07081c11a44a3847e06ec0f892112525128691584a1094640a26a8cd51140535f637786e719821d8a6a8c7e5149d351e32e86ab245134f625a86f90dce19843059229032a1fba660c5db198134be74a8ea09a5b12d425b86670a4d3456312821c99f309ac18f95a0887710ec34d4cefab620cba66cc1831fe92fc633384b5096e1d8489b4bb98d4e2ee251bc80717e128b651b85a10b5628b251bca370b4a28aa4a2c9151289330625a84b7013a32ee333852297f717245f9c4b9096e51a25f8c1bf0c892ee60c381f723e52e560e383fa968b09dc1744b4196820e841d39088968341fc1d7910a967b107caa14b3b87e60a6414d91c122f2111a572c27707952a563fd91ec9527043429f85949523170491d47cd8d56182a31ec60709b911c6005819887bf11c49774271a4464834986416580061af435f86bb0d82360c1388a9315222d145a08b3d0d4616a4365893f2416059441183df2b9905966c18ae5152612ac31e80030d822a4413886bd167a05945978b7d0d1a1a2c59d84490f9a040469e8cef0266084c65d81e11a592a465498271024a05940018d8303ee2e545488a950d461b2c49f919907be383c68a8129043d2a565498271024a000c6c186bd0d761b0454a8bfa972b2b945498003165e360c5be84ab0c7a0284565c76105d12a561ef811f01fe351a549c27102ca2b9425481250d7a1b0467c8d8702522b2a31ecbb904e305946c18b2f0c7a0f7c138839f1c1e36ac5498d148c7b18f40b28d83165e09c41cf8cf91afa361c549ced52bc92a4635e86bb15222a4c5fd85a717e52a4e2d485b117e12a4635e86bb152a2a4c2d28a9096cf1b2c90c821e9653227c4ca938291b319b433d925484b7196ca4d930282cb000c5978d8316fa1af4360825b02ca02ecaef82de84b7096c00188d91d72361c697834b1b3523666a8825b84b618f62548ae484b72cbc6c18ae50956096c0218cc107be09c4001839f0d761b047078cd91b5600ac13688a9114621b445f8b95283a094c6a381cd025a2ca212dcda315ca12ac0018b2f1b062df4138868b0d1219fc31583c907a209a43ea825b02a2092c0a382e905be02d438c873f0c1612d43dc86ff16ce1df212dc3d107921f546d18ae50956000c5978d8304e20e7c346868b0d7618f4360862b04a607340f78071007603b400d80bf08920e741e983df1c6a36ac21188d904b5368e57284ab00062cbc6c18b7d1b4633043df82e8998307846604da3965e360c1cf867f0c560f4438f8d9f0c1654842b387bf0f6a136c27c83df1b56392c4528e489b3f0f4438f8d9787921f543f64d839afe33f405f94a317d935fe6bf83030622368a6bfcda7061237825f6cbed06220c7c70f4bed9b4e0c646d94b2d9a262cb2462c0470e4223125f3c6f505f12ce66c3831719f10f7e00186bf0d822f9c5a28b39166e0f7a5f3c0030d7e120423a847b17da2cdc5f34d778782111a59cc6bf0d822d1423e8b389a6b0bd417b800d1a6935b660487a117f9359e07e810116e1358e13482670895357e05f94a29aa71df437f4d519b0e34bc19e8d829a9f054c3e34cbf80c2028a596ccbf1659352e25391e51071350600880f49a730114ac84d358dc60a2a699c0bf05e934a638e8d25808a0a2a68fc15104ad346e16f8b7c9a271cfc1514d118f960e02686c49b088d33f66868d09062233f2686c31d062e369a680c01505f133ce38c876299d71c7416e8ce9807e0a2a535c2db14d533961c1849a999b0f9c1e54cc9915221b403f4cc58f8a058265fccbf19ca0b0c6d74cbf858a32fa660c6bb0d8205441294c598a3e029a5d3cba71c1a36fc15e8e1a97930f041fc4ba7974e371c15c8e3e974f0ad41678dd4965b369c66682cb1c3529e623c8c3a94d71cfc31dc061054d000e5d3863b00060aac5968a6b06920d0419d8bc91b8e376c6dd82cf14f237525e4c34916ae578a596c0030c762cb45d386c10d7e126c0018c590c752e9e31d800317922cb65d382ab06960cf46608b2d0e8a37a415282cd00c23322660c2ab1c8a33041668cc49793000c31d8ae518b22f22660ce5b059e) (ReplayFast.packedGroup 6 0x150c82a96b5108e13644908c390082012c8cc846d03d6069410e514bad5e452c0ce845515ee060420f8fc6a297452cb57c4551865506606f8162a29719342f186670a861ae4a0c969b0fca07dc8a58c130ffa102423281b522664a6c44c892d249e240c40c83e509c21d3414882b91716028417193ef0a4d452ea4a8b8b083a211c61c846d229647cc47592c6a297199c2eb86d50d0603e48a58109185d506632696af08aa304c89987fd08125062b57d49508aa30dc5c596af108e30e2b57c41d08da0dacb574af18812104c20f8af0ad87102420f8afead8310741ba84a6a6a316849a856bf8f6a505ab5ec41d08262e2ab5dc7ab2d4d29e623f8a78ad7312f4b5a56b788da5abab5ac64d0d4a17da6a1ce3b1c1604c46a156b381425262b58c62523155abe3fd89890c2e462ab4dd69b186d5ab620e8409172d03c619280f0ad5703f424091f2ad53213c3de96a7900e1244a0b56a58e42135ab51c1bf03dd5a8627585c31c7d5a7e0df969d814245b2a0fd41f20815a6e3f28cae8a17195c35284bd0bee20342855699819e0cb2a1cc64d28715a5e3a687df10215a563fd920b23e6453c41c491b81fe246c9bd569388da0dbc07e84a723e623aa8c5d18b10295a462d1915aad1f45e434d51e986de10240da91e8ad1b0e0c572537b8b5a14bc9bd51d78cba475a2dfc66309d616fc291568b835259b25ebc4b717ad5a2620c840f18195a1e43a8140ad0b38fc0238522ad071974a909626a8eb16fc275866328ea4b62b40c4bd18e959fe47784a6a74b107c32d87fb08da4e928a7c0f90f32453ab3ec5c72a0959ee3b087c6acf3171c8cd56778ffa102440a561b84ee586ab3ac52f103559ce2ed815cace359b456248cf98c22f3c3fe836b0526233ab34d669004933962258ce508914b9623687fb12ea26048cc920b11ea20e49c384a706964b92b37c4f50e9559b61b791e8a4574664905922aacd7170c8a65669a2c60a6404381112ccf13cc0375665813e14a293ac52f122e23a430c9274acc71eacaeb56618dd21bec3f751ab802e0a640e491ab07f9597e03e81d8acbb0114aee54298dc250a2b2dc3b92115596637386f90fdd595e3a282e6acab1bbc37c880b2215594e16f88b505d1594637782a4a7ab19349ea564f8b361ef42ca564d81765922b25c47b18c5592602e8118ac8f0fec1f988030735540604e9500ac8b482c41c53ef809a4fbaa0fc4d909ae46e4020941e8cfb240c33e56438832103c609564180920a32b1fc89d08fe0f829d2c81512ea466490593a5263558f604f82e6ac770124af1563984ee0f42ad2d5a5079558de37186e5105d58d62418398ac6705c41cd5631a7c2023c174562f90120fe2b16d1b91a8d58ae3ec880aac530a84151806b1d59589e32e91d726aa1f32b12c2a500d60fdab11d1630c89588624090deac3f032c17e49eb89de27aab0ec77105f5586e043829905bd586613182670659585e134838f053d52363fd948cac2b10d4197561384ee0cdab08c171088d583e391828cac1b1dc417e560b8c5e18c41fb495d8c6218bc1fc8e4912b958263e9882eac0f13bc0478526ac0b1b8c37987eeac07017405156018dc61bcc3f655d9abb22bd420b8ae0abff0b849be82e8abfb0fac1f48644abf718ac34d55f98faa4e0aafbc71f0e421842aface492525184e29785a10f42184c41c55f38f420404a7655f189de14a2af6c65f293157ae177895cabd31684ab355e38e460a3a078c0bf01e1500e086940291b31fec24088d8abc30bbc22455dd8e4e0a32aedc7c302bd576620c84211711575e2e485968e6f1c7c3f646df87c20f941c087370dbd480e44c9202aba3103c3fe892d249e44d41f087df2b630de41e655af8ff64a62ac9c6bd09d627aa4aec299004913a6274895cab2325cc59a558d893a12aa9f0d3e105d154b632986a10fca4da2a88cc5300f22a8aa69c6190afd52ee23b9168a9470a0c19b549b968a09dc9f0d3e10149436686c90d6a8ff03f41b4813ea89b09dc170541b8dc20aa2925c1ad2495502e32986c9128624b492393bca7b313ac549538b8ffa506a9b4c5ab097a4da436353838e4e1fba6ffc4191bfd4d36917865f26994df603082a8a6af1d442895353a4164aaa9a1c26307914c0e3f285faa5f3196c0ec881900e21d3417348d991b220d2972c67b043d4a660d492b69bff37fc3129298a4e7002c006811885cb107c32d8eeb03aa01c40bb83c907a20f9c3ef927305c94b6633185bf23f947a607e846923d20882969c46d1312185c8c652b5894e4b4c1f0524183521fec920923ba332482c91d4ddd84ee06b43fe892d249e377489a83e102ee1f7c1bc83cea20340dc3699100a5331a9497c5255901213c48c25241883e196c4ba8881102a0ef459e49898ff611b4253929b11d619ec4c4523b88da48ae9c3867b2635487e09f887523e74664905821f0cf64e1a8f6c65b083e20628f3c7570eba48e28f2d079061242fa628c7fd0ff6314289bcc250fca324a86cd0cd101a4362885c4b70bd2191206fc0df01ca0092844c661031a4d0a83fd24105d13da61c48e609dab3da42fa8f0c9d2b1b8c37587629cc306e40ba4e5b8c5218dc0f64e598c5e502a729c1bd00dd392e3df94c305d13926134826507f1391631692d89afb13bc0374d2d813a35f46964e3f8a52148c38d84309c6b))) (q (ReplayFast.packedGroup 6 0x37d458b48a185ca107c48d89c5089e2c141c190432df60f4c15588cf08da1fec1cf926f163e19340fb86a708ae2bbc13b8ae507923ff43ef902702ee2d442fd88651252228444995e5042d410e25282e5a0860b948145043893e233c41889c51236213c98e86652de25254711943309b24104b4984fe923f31bcb408c7089ff2b0c55d84bd157d0b964e2891b119e11b481f923b0706247c27f836703ee087444c892d248e5a4c5348a9704ee0b9248fc1a925ca0d9c82a8aef0b6b1f7c57244ff9236233c418849f109e17748218125073e1fec23683d3247610941c1903916a2232c48f86c31b161fec23686b925ca07dc10e8899113e265441c87a10b6a195c40c84ff120548ee24f88cf106211b4b75903e938b2714a0089c5119e11b43fd923b173206d444e83e5131244bc44f8995068a20e291dd6fb138a233c23687fb06d6129c4c492d311d606d43a8920b18a620e4b4a87a118ad3da6a64938693cf08247b449c5919e11b43fd891b138a107420f8ae3263a06fc5e5864d2df619948f881770322062c0fb866513ce278ca198bc12476225c4c6821f107203e407e81090f322a245e385dd1b5148ee353888f22ce4a9ca5c8a89252e2eea4e2d029094a113c467891b138a5bec33291f1031650541b3836b13c6279c5d28b7d07065a4c54492930bba082c17786d50d0a112a4e2d6fb119e27140d4865b274a4a8c91d87df11024ba40bb927f23ae2f2ab7dc8cf2df320c4b7bc49f109d2d461be8b5106fd500620e840917314f4ea00856c9bbb315458b8ddd17ed233e22788ce938b0dac57148cf919e271420493d3108e3192b7ac09b03e20ba416f81bd02d55bc604b819103d14f4e4e2841f083a233c48d81f7108e31ec5e98b2507065254332931d08d2327c8f88e231962195c0bb8ac90d4e03f410f8457112e30248b393d315c92716467891b03ee27144238c6529b211940da91332dde115c44c8c09125a493c1f083e506f20a44b7a8bd304ee5bc2b7ac2b906ea4c14564864d24de32c2b79c56128195bc657282e10fbe1d3430a56ef88ca06d494d56e183ee4c6ca6781811132377462e567195de2f94a738c00a0930dac5d249c5919e2714332884720520dbc1b58ac91c462f4a4e2c1f7119e11a44238b250352196c98d94cf113206049238cb11dd61974355926f11922b2403c8c9e92df174c8cd4933926625ba467c9c5209231840da846508121ff448d913308ae2264602924f07ca0a44b7088cf2ce209dc04d82deadc331840da846508122c846ee88cea093271465990492cd3113c63b504992364b242488b2108d2107c81f49c5938a412448d81f7129e24fc4a09199111e44cc234821d043e069407c9669083a2e6408480fd18ae2a8c409809b27ee4a5c62e817718a6238c9af80cf18aa16f40ad5669929e24fc8cc81f708d2087c07c91332092483c1b5810901fa2e6462b8aa30b92026c0b05049929e24fc8cc91332dc22bfa4e2c49f138a213c227894f129623d44a09167127e466435181f7123606fc4038e4925924c743298a1b18ea11a410f9049083a2e94a4a8c6f021203f46398aad27ee388c0bb8191031618b4a5c966918e216f45495049894e40fc421834b209127164e296e116492716403894f127e46640fb96e1089e2c1424894170f5611a44e28b1aaddb021406f815eadd7086424c56e98baa15ba0c4c93b02ce0622b73d2c9109d5b961b78140adc716c40a156e188d24bbab6fc7eb099e1842b6ec7e90fb95b6e2ea815eadb30bbc22541898312232ab69c09f02c550c60338118a80b5484077404f899a4774a909551009d261e2cf94049237261c24f884f1236115461586ad2da650c457b56d388aa246c6158987287a30cc61c841f2a4f06a491d888124fd50c63329430a09b18cc34d498788aa413460987fd081211940da8847186e194c4c384a72da630cc8989527127d5b4e22a904d182610244238c3708ca194c0da8987094e246c61582190d5e59b4b698a9ca09b115448d8c2b108e4134a8c56d38baa0dac1b38b8b2da62f82b6bc41f299d413661b8807093e1244b5494170f5641342348c2f205616a42d2836b06ce2a746148b8b17c2027cb6ac0e902c55b4e3c980e90ae2058c0af853b0a6e021c0914df58d5a16e46fa87f6ada309ec39556cf8bb2466ab66c6650da95b2e8e0869aad93133c6a356c78176058aa59c7f10d2a1a14a1084cf0e3e15aa9ddc6532965415630b93ba9237115448d95189ddb182c776922e924b11a410f491b893e246c36186530d421b2449f919920a9246e4928455186e466c32e86ab03ee5b1c9378c391192171454e846d1852246c61756c788aa211c61b4925924a5b1622a9519889e306aa0fc7b90b2d452e0fb84690439249649286a10ca61b2449f91990d86127c82ac4552266304c42786c3209a124440385a12a32505a826c49f09225aa4234904c924b5abc8a589250c9a11546148af7083e06a49264925a296115461b8455185212f44fe8a0103ee1a9432685e3084a1ae482a87e10fc6211c61c87fb08da507c6098409036a480c44e913f124a240c41085f902f61b7aa0fc455185212f433281f70c9a06fca0f841d03e207b45c5809b02ee2a74b5ac0d71305507e22a8c29108e12f42a196b5283e2e2ab5acc3918521d441b592d2a0ab30a425e86650fe2) (q (ReplayFast.packedGroup 6 0x5c963b08520a8ef14dca3b568f8bce1af429b85bb2b8a5a3a952c6bd25494f9e48b91990cf619dc9f3572389a2182ab90c6bd0a6e16ecae291490f1e1e24934571f82122b02b8ec48118f55c6e3a984bf11f6256ab8cc53905f12ffe3a68bfea8b70804a2d45b78a6e16dca09571780e25a8aab4c89b2332246449f95690afd5c5635e95c524d15a3eae1968eae2716ec29b95c50d7a13ac9cf92690f1e131c8a452698dfe45e493457118a5e03fc9f34ca1957e16a465054698a6e16eca34545b81fa516ab87c53712bd5c362788954972710842078b92a15f05dc067915c9dcf3b9c84982b1215d4576351915d11c550dea1b85faae1713c432255098d8e542449f4aeb95d644c2b84c751082e2062309c6a10c255c1e3cf934aae0b114c5f757038372062c0f55419819e5062b80d12901e95bfe0c0935eadfb48bc308865f23715bee3908430add75bac56e841715e55bae20c842117055b562078b909ed301240d0463d809618f2190c321206525fe4ba8f6912fd5a064728964a973182c9aa922e8a1716ac28554238ff64c4440c866d28454c463fd9310a92b104c20e841f15ad279e0c589e6a873199c0c9804e9ed3482c9138f68a86b09a413283fca83305640b180f90b3a15fa9ccd13326af48644a752df8622229295fc7df23ad496e0fb817f299d47860fb821e8f5b1eb4422514b84d2099c2214e178b9e5b52491c1a92295086e172821b189e06d4a1a8c930c9a47845878923192e573c2ee884719163264352847f03ee385c642921f097a2ec404d816101f2088c44b91672dd617e270bc2e50436313c8f08b0f1246325c33285dd286a324cae78c8b0d4a2894513809d273244dc70b81911c7e190494b4e17813a07ac0dc8e16a43f1ff495f88ce92470b9410d8c4f286a2254649421b85ca50d48f08b0f0432086c3328e231762324cae78c8b0d4a06fc5128a270bba211c36a8c990d061fec8f78c85097a1d44a1c9137282a47c40388091010a05dc0c58025124650642cf8c90a3df06fc94b421b85ca478458794351926325c8988943121625048b392cf184a06fc94b8c8526ae322c496888f127e46640fb869f0c9a289c2ea821b0bf605dc9fb91f103d22ec431680710ea2204431091ef0a220e142d2921f1526324210dc5d5037e4b3c6129297190a07dc32687df24b605dc10d93f70ea22ec292dc5d50d3e28942fc88e30976033c2b787930f1e2fbc2298c6b247a4b7a10dc1770bea47c40f4862d00e2144c28785a50c46324492d821aa6af19349af85ab097a05dc9fb81e9176201c49ab5435a4de0b9464b86a30ca61b2449f919903ee525417291e1161e1a8c32986c9128624b44a0888f127e46640fb8661263a06fc7118c251762105cb408c850ea2206431287fb0436087464c845d286a52e2b40c09d03d605dcb4088e2add705dc9fb52bf92ea103495f56e18f260cdab4ac6bd0a6e570cae291790d3654148e054178902087a9ccc09d0bb219342f186650d7206d43fe93992d2a1d34a0b56b584ee5bd295fd291257d5a5604e88110e9a4a5c32094e4ad03033ca80450d89c6167c28654199526571431f82a507f20fec1c18498a82f50e44ba84bb1256138429153598222037a95fc1b508f64afa70bc5db013a385ca0c92daa4771c8438f922891a306d423d88d124ed47861729417192e211c1728c990ff60b94a0b8c972476478432e8c930bc6251c642865b03521ae40fb86a703021204915931b1102248444c935903a559c6021819aa4770b94a0b8c97191607dc32d81a90bba466c64981811bfe3094b38927f03a610840388bb12086058c64280cf247559c635481f71102220c8cc888f0436085c07c80cf02bd50be32d840f0ffa50baafac63f0c5e1d84b32557bac5255eaa64c6af0d35505e17281f7244624fc8cc949505ca4bbca0b94b988ea31aaa4ad277189d505e0fb81a9244624fc8cc821b24164bbc22e82e5282e50d64148807108a1eac0848c90a82f236464c53fda39e057a9ebc5a1021253b2972c80709224b929bdc52f27ad4b9690e9416a52b0b2c7fe523d8136058a90fc1bf03d23964afa4c818b56320283fc4d10ad9410e04f876120fe536a81fc7e92755409e94a88189bbb017401249c585de0cb248dc5db0a45233e32b93fc914317540b142e5893e233c418846d05ca228410c849b20552286b7d82e5138a233c23688a11bba102448d836f1545377624f88cf10620b942368219093640fa48dc1f70cca4fdc04d85dd02ee05840b186d501f2033c34e91f3111a085a464c7bf065d2286b7d82e5138a233c23687fb12365b0c2da81f708ae087444c889b113e24644ca88391142466c32e86ab24de50f44648ddd0b8a409c5348b1526f62c6a813d2471dd64624a8848a18b6a07dc10e8899249e59c4450923d15fd228632d96e08b6b06a40da8afe85cb2714467846d12360b94450931d2de25254b7d866523e2388c0bb943509b2409c1c184a5208607dc22b921f0c9a1a9c07e91f3111a248495385fb0b6a2fda951c0d7247712f44c1521f9936328c07e80d70b5a487a821c4ff2059409e5a8844f18de31d448f8c710cae07dcb5a4b51889e2ab2450c2e5083e271448d88cf08da1fecb7d844f160a0e0c4508a6901fa47cc44681f708ae087c577889f04ee26541e4883902ee1e643d092a71636) (ReplayFast.packedGroup 6 0x3ac01257f18b42559c97a893eafdf452c41488070892472c8e05047a0520c0c18c8317208e40646af8f20ae0b113cb8255f7abee184491785670cbe4f42bf6c73f238d354e2f485eb0d1e1a446a957ebafd63f1c1d98fccafd70ec41de904a9b271c6c26e4d919b26364432257e9884e10b480d57e78ece0bb2bf2c7930add469e8d38274afc707dc4685523afc240d4a918f90afc35f841a5835d20155f867c683451f115f7e07680bd04695f7600a800d014d5f6e1938ceaa10342047e18fbf055a3f02840d08104263c62840c2131e3e0ab478d4ff1a1020ee41dd83a71fe14206bed83a9077a4202bedcfd107563f52becc12b1e3d5f5e00a800d014556862278bea9e5b5684191830f1e590efe3e887d9079d09ce38983bf006a09cabeac2af04e55f4eaaf95c70a455f460e3978d0d3208f2a5ec407297908860da8220af9f092c0dc92daa507196494157cb8cce2f5c012808d0a455ece08985c92f655f1e1a283dcaf2b0174a8d5767840608d2b5acfc7072a40e2b1fc38324be0fdc3a391c6a7634ec46f24ded922e46640fb97108b8f171c6f6560d837a08fc0878234a873027433386af098a54a42e794390a4606345eb80e126fd4b9e3ff963e9c2f0f148924d2d8e321fba4efc53d0b35270e00b801b0239246e00689c291c70cb4b068336919305bc10641b99192092c04e866711c65de48b581e903725f1c07296b50341238e12588e31a5a246c0de81b901be54024e1c0c52ecd246e125929691c72324125809d1c2e1ba40088431013a199c8b5864112352326125809d2f96540497380cf01f223248b581e92f2a06940bb819513be238c4e154a58ffa23424efc6fb04c61ba413487ef29492326125809d2f965b3c13282632f9a277c697826711915f36131826505bd5f2e66097caa61f194c98751db8ca64572471c1f723b6238abe5c09d04964224be380df037a4a5abe4c6a311c6223c4a086ca965b2cb4b1457c784965402be2d1c3051a1c742934f6b83ee194c3518f6aaf87194c9b34b6783ee2d9a8c3c247230d5f06bc9979bab1e04fa822d0452f355efe0f881ed00ba00f4ade57bd807e5eee38e828caf7310b41b057b78bda179c0d057b58ada1f0c2b957b38376484411a816104064a4abd8c3c72c815ebe06282fcaf5b4abc8eb57ab80ba029479cc00d02393cbe79c8f2eab6f01ec2d68214aa97552cadb81c504791836330860c809f197c02742f3890657bc1c1844307e60f241e5829b05324abc3f587e905e61bfaaf7c48316754436af79081075e4432af7c3a1074e422a230d5ef241a1182bd4d2c904a15e2e48b920b2f155e9e32d841f10294afe0bb92beaf4b4e343bb8745233a1ec429f964eaf471dc43b68448af43164c2cb84f302315e7e03082d701515e76837908705724172bcdcffd20020b3c8014f3986220c7c18e8f649e5f3ce418c83231e5d3ce683c83171e714116bcd82c505824112bcdd031059240a2a1dcead28755e663ff83e4af2f1de417b5795837609048b557938d4216bc36552f58d6a1a84a0745818a5e168c080858125ea4b32bc0c16f03314d6e12181bb26b65e02bc8c49f04355e3e2e684c90ad615b43df803b0a4915ee30c857b12195e364038844af17160c2c08621274d37b60898ded048e1a0c34385952f13190411a57878cf619cc0908222a50f20e494385849a971e84235836f1a955e1649f920b129623d4948841f0ff606b423383e510720d1425357838442087c31186250cf219ec2c2928710755e060dd824304755dfe007800b07321bb415352c3864e578a7e9cff507763f4a251d2c30406128abbec771239d5dee0c094ceaef3092c71157778352522abbac6a312d95cde0bb9471a8e20f32b12c241037e45ac04c8ebcac3f1a8c364546f87e61bb4401962486eb0dd4a374ded848e37b22c7c6970b1d529e32494a6abeb0824b9b55778bb657d29f9c80327e537963258de49c6b051471a4dc78406371a547c77b2c3d27ee1f3843513f62a3c17e5189881e462259dc2631675553e2f3957680430084aa753fb8cae4fea9dec65b277909862078260aa8f169caa353638b3e4d8aa97c1c12a5d4936327924c9213167c48457738a721df2bb8d6ab127d5dbe0da9754a8630314a1851f588da47d2addc5b12b755db63e287bf0add5dae3c997698b9a15c268ad199241620dc41c867b1a291fd639387f4aecf0cccb07832caecb24fc36557638e3a5d86024828eaebf12e425a8572ac2f0e44b0b575d9dfe04cc7d3575b8bda17ac1cc5759880a129ababc40b12e55a2603b9688aeab1ffc89f568988160762826c6bd0a6e16ec82687f6a607194c9814afbad122bcc2018afa92ff194c4bf57539d2a1f1a9ecc7411015170e2e193d8ae8f1d6cba340f1808a03c2ba8c27707915d3e9f682e8ae9b11a495d574b8d424db69b6945aae930bac1488360ae8f1d5437f574584ee5752ba1c53b01995d063c985710a72587c19954738bd251cab9fc7ab28ed5cf63c98570ae7707841735471a8e20f22b22d645127d5ce604596a2ae6f0e3c730573597621d4403d92cb0a2232442709468a68709a49a15733811a45b2b98c5370b2d5cbea828024a6071a7c9814b3d83522cf257cc41f15f15cb62f685eb07395cae253836f15390dce1b9837516f95ca62e687c6ae4f16ecb4784b70fed))))) (q (q (q (ReplayFast.packedGroup 6 0x3014c6298cb1812630c5f092ed090e0952976cc050436121e977848708f62f92243c48725d9632e9b88aeeb19348945f258c596862bbcc648bef0352631454b58c9952e2d0c4268c0515de196c0d480fd26cd631e4268beeb18b107cb3658c3aeee2bba8fad5a1318660345a1849f23ea61e460258c3893e30248fa87fb180a0934ae785d930f22fdc5a185c730964c845fe80f908ba138c2978d6d250d60864238c04ae0f0d2c68a51f5929e24fc8cc9821047e2d0c9cc8be5037e56840fb894b11ea25048b389f113da11a422a821f257650fc5f080f9021204145be81af25922ff404d8c09126e47d468a8c01103e20843cc970712aa05dc9f85821929e24fc905849f04362d0c0dd95a1301a47446c18c0908ba044c6b69832ab2b127cb825527836a2274bcc5447ad56302278dc1bf03762f949128b428bb321342ec47358b46511a2eccbf50e6a17641728bee8bb3251c2ec80f317de199435d85d70daa1a04ad08a9716862fdc0dd932501ae60b4b148be52b2a3c6a2ecc9470bb24b6a566c1bb092e08da39acbf5109a251c5f785d7108e466c39a8acd083e30245a1952718012b361728acc8e6b2bbc604865b083e1fec22789ed13e230045f5818124022f9423381ad27b6220492388612522482c6f888ef13020f9441a88390e6a129c8f682b9104224bcc108bf6925f1f8c3f0892ea83314340389418844703fc11146758cea240ac21c1f730864a9abbdc4692ef5630606b8ef0b17f5544a6858bd84ca098c170543b883e5dea217c42f2875427e2f694f683e707cc226508581765e8270bc7d51c2d417e82f90e1214e0ab4842505fa13e41d415a905ea13f0abc160909eaeaf06b4bab545f8d821214103869b28be1122c5dc293201b3a2c3e4900ca5134a2481c58b98dda20241cd83f6a78300f49e058b781764482a84c6a32a114fd612593f4b16b42a4162909ab16712f4484577b83ee193cbbd58b1978a0582c57c6551bb162b632a9689835a5a22b47c6af2d1d5f3e2ed97ceb1570a8c5e282a10dde002ca8f58a9803e008c1069472a8271704a0958a78dda1d8a999c1870d4e4ccac52c4813141554eac49553050d628e1228dacb14307dca6754e795de2f945a194e71801627e6048495168562763d098568b030dbc3d08580b13708c40619899af42047ac4bc5950f6162563309228b1230c3cc484bd5806e2f52c49c6af2aa5624618c9014b11f0294c46c01501d934460b38d10b1173fec1879004b1130c7c1849022b10f0104a224ab98a9604d455c5885861a4082c40d87d310a6202180d8871e3a0c0478c588786260c147fd5885862e620e1818f1cb10361f480a830d1e3d61fe3798796b0fb0bfc079587b819e0cdac3cc24d043561de23496d6a887022c0c59442b0eb46a43075873848e4802c38c19523ad61be0d69188b0db11b468a5801b0021e6441c5857b0ae3792aa9c04d2aa561ae6d68699278d61a612c825703764e5aa73c465080e539ac33c0790b4e04f2c32d35d0c89618e40383faa833138c297941922b5572e04d8158844706d43ff847f04450dd6ac783748cd7194c2d2866b2b96245c48c893f13221b1c33693868cd7194c3fd86770cd645a2c30c7a109c614bc943585f9c1638141eb8dbca89f513cab5414386d2050a9d3d5bf0f4224fc48b920b274e15f2c2ec40908c60dbc907585b84aa086ac2cd56b26a624fab22d6452445615e4908917130d5ffe93684931052190cbff8238b0ab09142555853a5a20742a23c0d71bda21d4a23404f832e013ac28c03b014a613e00a80eea90f1a9c0c08216a72b56749ca54499222223c351944927ba4a9c38584c103f207eca43584d8d52035cb485791849a5e42b83c6490d4647ec8ae85f9006602c43889706b09706ec11f8d82b09313e425e85ad1e4a50348285847812e07bac22c0fd282d5e6ebcd86cab08737b44465841a8b616bc9fc414381aa050aa16c46928595b8e03c96e2b07f03e409d583d8352107c4c4567fa48e59fac1dc4770f42208c41d57b18e4e5ec2c1cc26904ca0fcac1bc2071052124c2245835b06a417c15f8ee6b06b09ac1658ee6b0671fec41c528d88d61e843fd928cb06300b479a582f8d5e13142b545859136246444c86b909c60424ab18584a893035ca24897ab05b02848b553b18836060403e93b091ef23dc364582babde4b8ac14c7e508324f528d2c48309550bee8d2877101ee0beac13c12703a560960bb91d6addf07dcb77581db03a2d32c11c26904ce1132c10c6a527a9551e0dd82348447551c111581f85ca29b2063c0c7023960763f28b728f5b48e43d64a378d7e28da185cffd202a0c2c78f54b7a96e2b0ab8bc0d7254e04ec0bb9716b03719941268e229773193c0d481f7030e533c1d98bb8b033044cada5755890a12241ce565b836a07dcbaa4fd39fa60ef4b2d507d877641f2c0bc3ab221960560b8912509060e6ac09c08d0132604601291c12bc1603e3d29412b01b08fc996580b8376090c6c1539b8f4204049cd8832b01321849415807881a2342ba7c097032209f4ba7580585de00929c7c6e1271d600e1758332af0f06840f753638d72138c084978726c54dd69ba86feb00316e4b9857ff9b462112bfec06d05495fee0de808d22d507560d6840f03a95fe63c786feafef4774a5c57f58d564774b1357f381c6) (q (ReplayFast.packedGroup 6 0x16bc925893f12824c3c36293bb02ee244403a80730fbe183c25d80d7309a05e42a886710a66217449544fb84022bbc1bd8c05081e544a272c20115de103c32d87fd035a2414495886112ea49fcaa19135257e30021bdca97109a2fbc1008aef081e13944c7865b0ffa06b41bd869f0a2613ec482980917e913ee2728913131e0804577865b0ffa06b433185d709f6220434f892a89f70804577840f0cb606b46ea927f03b22df4600807129321d841308ebd0a4913961008aef081e06b4923928324fe2fd460086630d5646221bdca9704022bbc207865b035a13841bd898f248e4a0c6ea81d917ea2df4038942486f713841cf8a97109a2fbc1008aef09ca2fd41bd807100ee50945be437b873e2a5c4268bef09ca2fd42eb866309c20804577865b035a27c44f68eeb19c23744441874d0e0a1cc48b3852109760dea272c20115de103c32d81ad13e227b4941807909ca220c6708dd122ce1d3c27d837b86f6481c336881f10424dac499c9330fcd1a7e339920706f5144e35b837b908e30221b9c1ad06f6486a100c37316861a7c5f78da717d6144c5f28d6d180a0804898893f24164c34a48469f9cb22a5c1b7869f040235b46029131129623d4289931317c91a7e289840917c9144e1008d6d180a144c898894122ce0dcc5a192cf17c206ec34f88959b36213a34fc5132b422fba289c373168606ec6b68c0504021a7c72c8a9713e627bc12096250912485c11d921517ea1a5cbdf89530c5e25044a183fb22ce242c03392cf22822f840c896f103d22df471a804112f25ed45fb4511900611861c883f686e708046b68c051cb22a5c898893f23325cbc1b98be5040235b46028e59152e44c449f96ab18124b245758be086e72254100ce59152e35b46028373168614445fb85af2f2624fc1008ded17f908061008beb1ada301472c8a9706e62d0c2888bf72f262504447893f0b5e1a84600846117ea19842f389f313de144c60493a317ca06fc99a87f9209a4a9c78d825726462f841de83b127753c6e2888bf71ada301472c8a97209a5e4c4a0888f180224fc953817723323c6a826c37303ee2d0a289ce59152e0dcc5a18d6d180a14445fb9793127e4664600866108c22fd427585e7146e6322100cd6d180a396454b8373168614445fb9793127e245c8cc85af0d4230042308bf50cc2179c100921327c65c446048be517fa13ac51b4511980211845fa9529032a2f84288845117d514461b98b43180211845fa8d6d180a54a40c6819302ee1abc26289f313de144428997c88a23396454b8d6d180a27cc4f7859d0b525f2c5fe820b2e410dce600846117ea19840dd83730482369c5f5904d17ee1444a94504d83fa35b46028e59152e5e4c4a0888f254e05dc0f6437397de30041b990ae8a27033c2e6937f2f950dce6b68c051cb22a5c0dd846117ea0654a94916d2d3a2fdc03883730b5e5e4cac7958a88c3396454b8d6d180a56ec6b68c051cb22a5c8268b4308c22f94289985d17dd3af65fe84bb309a2fda289c1bb0cc2369c1208beb03da14460ca942688c314445be904d168606ec6b68c051cb22a5c4a5887b0b6219842898071012e022c75e81ed04822fbc9fd846117d6468c95653fb968606ec72c8a9713e627bcc4f8985234703e4b724ebd968606ec6b68c0513e627bc0c681e1004a480475e91a317d62fbc230989e8a2706ec33081f1126e09048fa45119ada301472c8a971286242c49685b10ca2198403d87510a26144425d862127f65c243ef8be12ee30654307544797d64c34604504d9ada396410c904d288e095ab97d45b17d5511e72c8a97127e2124a2353238cc20e0c997819505e64c8c305504d927e46648268f1aa3eb2fbc857c45517c13c6e72c8a970cc23c6c0f6504d9ada396454b819517c21154bb88bee9cb347d45f790af17ca41348d28beb23ea2fbc6b68c051cb22d0c9859490a15f39645a181b51ada3014b978bf50ca24134b0f9367128603e449688cf16fa4fdc85795caae5f41348fa8bef0cce0274a0a8be513de5cbc60094392f9d5cbe72c8b43112b35b444a8c049cb341340dd98c3037641348fa8bef2e5e3024246823b02262ff46b68c050d4627cc4f795652b66300407c8db70d32169427195bf127e250448b91670b064b3c3cc8be1108a064472c572fa3ea2fbc6d38beb037641349088d6d180a27cc4f786a3318e60640898be5046a4c3434b8203131e264c919892d244e2fd42288651119e2f843638b7d2de21674b9758c79ada301435191f517de369c5f581bb08ee208c8268bfd2b9a264c91395bf31874a5c5fa542788a22f82826c24b23ea2fba6b6d8c7109a630c121904d319e2f844268d6d01e62fdc54b80d73186090c5f798d1168607dc33287fb08da634c5f281b5113a10249d183e1111a0de436992a71ede05dc2d683cd284e2fd2c69c1f72d560dbc07e8875111a5c5ac68ca9717de2df41b9841d1eb5633e42698cd88aa2fba826d04d18115ea620496eea09b2d0c54b8bef23d22f94ad084552f522f826b6d8cb109a1ab42e8884717de2d0c604846d0ff607dc54b95a1285a227c4ca9387107220743cc8d6d0a6e413410597a0b19719941219432b18f47d4c6358c3909a2fbc8fa884d17de1994a198bf7152e035c0798f1f094a3c82bb8cc0510923024976c6532ee2587a243caef1686) (ReplayFast.packedGroup 6 0x491c496893f122e12d45278d8b1d7b283c89a91bb03a9362e4148c050d5e124c103862f0c62197c91a823d0f3203e42c14d579052301434e86530d92250c92386c30bde1ac437e8a2f146b4f6c50746fd896a1bf400f8019255a467c8d1811c945f26fc515c493040e007c00c81bb301a3af2502ca2f140a4f6c4db4583948628b4a76858309c628aa4eec38328e126764ee899c93e7624481949d1af165d924e3c2cf05923a624cbc45d287d25c608494168fcf0604a5e461b86f20f8a30cc01f0032179608e92ac895b42ec52b89d123ea290c51a89bf2446179451d85a10959179625a91a308a627ca256c6a31282223c2288943125a244449f81fd0ca61ad4256852f132e18648ad855308a61c344e397f124ea186c2f28765101e1e04408896312e2521c3f34619927e07f430c92f5138f21246ab46198ca6033c2978943248e24fc48b861d0c32186c2bf80f90426074c038815902ba09142ed8849138d28d64d591f5146a33064248a5e946b1a8c52185a920f927467c48d8b198247d452188491f22490c31287fb13a228d42d281091ed5490e66089c6a2d316949fc49c783fa194c4e389d1146a138c2d28475021255a410f49c78d464c2c9d389c69f2347d46c5824b1f22415624484aa9f2347d44248f910ffa1fec5084f919486362c66091f51f121a8c4248a330b4a415452f4f8b904611cc8b44f89a176295a6c5d0bb14ae290c4d58d8b0b52194c35186c7127e4664a2d89ce9b1726ac8fa88491b1647d4120842514861bd400f86ef0032122408082a905fa04743d88f891f160d447c84d8b9b1647d2886c48d1b6d42ee42691f4a0cf42ec18890669e3712d400984b70032198c78d85d72219490613b82e2a43708fc0dd9296a427199c51b520d835a50ba775c4b5002612e400f8eeaa3eb113c51349dd93ba26b28d1c5d501d25f928c4c6af1a7945062f484b70cc228da886c0a30a4542be2e68793305d41f63fd90559046194ca5d504d8212517281dc5dd048e466a79cc7cd1b56351a796c6c304a93c9e24a97d09dd71ab42e8856b1dd615b278dc4b5096e198c2eb97249dd71e4c07649dd80f201dc4ee4ebd823a08f272cc64926d138d64df807914653756bf4903a934316944d04cf999f23cb26e8d10d20fa0ecc8864d8b803e006412081bb023a08ea6b6c0ff3181355e4118a5e99eb09541724c098cc2182a602c6c1040e51ca600c6ab1a792ff63fd985897ef1984bb84bf58ff64d4a5dcc48117712fae16e97bc97cb6224c454be18d82071c8854b438d221a2c3224b3d81ce02540b1435586aa42ea577c15501e52a5e3c8885493e31c7c37f49ef8e0a141c5ea49ed845a59224c1c13706ed24560ca952892276214793490780163ce2286c4e3097a14bc28692fd0afd241648a855091ab06044c14871832a4a7a42ec6a30e63208c9c3920d2ad5189e35a859f09c6178c35284bd10e224ac3138911120e2464a0c46c5a5e64b0234fc03f015105ae16f816b05d1069eadf84e3034d0dce23987ff06e64c32309c7ff08fa184a338c9911232261a289c1ad0a2517661b784a725a24a0a289c0790cb2101cb3f81d889cb107cbbd44878a5214942648bd6849f05fc353982884030abc87141ab84022fbc0d585128403121c60487fb049e2f941008aef09ca2d0c0d49241256e11b49d28be117d648ac3ef888124d605dc59e44e5835630141278be52b2a2fac9008247152e081c956848f04022bbc20f848718121fec6a58bfd022a52ac1c190ae890f06acc1043df8d2e15aa0d5c20115de06ac5a192ef07be11d45f543df840206ac361848683570804361824f17ca0f7c5f59201091e4ab410381ab04b2042c2728383295513968fa81ab849e2f941ef8beb240208045779223128624b44a086a30caa27c44f6849f273a091405a8be1152e17bca45817f083206ac82a88f70fbe01e403a8bf50c122fdc2d7944887bf08045779223127e482c1ef945518110f7e424844f17dd0deeaf383fa849f0804577824f180a0dec1ef8b42849f093c1bd8b4309ca213410d424f86f62d0c1008aef035a0f4c27285d9049e2fbca7391330cba1aac8c488988bb30dec5a1820115de30141efc48707be2faa272c37b040263121bdc37b17c263342728513909a3012272c20115de0dec5f0840129f10dce46a837286f70804577837b09ca091c1228c0517de113c5f582070a26302441484930ce21ff42ec467186f61394122846317dd1766911893f2522101c0d6924307c1144e1008aef09f75e1491144e586f6080457781ad13e627bc272933108ba144c6029223127e252c948920b11ea13ec5f78407089e129c5f5849318121ffcb2283452f31144e1bd926f0a251396289837b032e176460284e50d5625bcb67968319ea355a2ecc20115de17645f78407035a1954911893f1286252c948892d248e23d40ec807108c6129c1b58b7d0ffa36fc13e93608bb3144c1008aef109a3014911893f032e08045779223128624b492385d917ea197c266954d0c1d17661008aef0caa1acc2078d8b0a6b06b43fe8dbf25fe36ea289c20115de06b460085e309ca3014207853489f727cc4f79331090a5594a2344e586f6171c2ec8bfd09c61ad4272437b84022bbc1bd8c050caa1acc54b81ad13e227b43fe840f2aae2fd427d8c0104c2197c5fb86a12256))) (q (ReplayFast.packedGroup 6 0x17b4b3845b39aca073c66543b58c5257ea158c2b100560ed40e78cc92fa9111625f84450b65442e3578570a17f42fc191830f1e8d42fe7b2830d217d42ee189831b1b6142c68dc97b1245142a62a78e4c964f10742048b26a147164cc4d905ca143153472850618032007c08c505fa432516a55cc5051571417635e86330b1a1a6a82dc0c5023141662d68ee2a0a7321425e8c92a08b005c00d81189ba3605c6e85013986612f46144fd58e321fca7e9cfd307620ebc1d98fd4887710f421d4fcb826a02025f4c80317d13b560b8819a86173b547af430186020c2a7ddc20728953eae07e971e8c3f0dbcb5580fd2d0d15ee30f857a9f2f0914ab2491b8176246a7c8c6532845075632d81d493db03144f64f2d84323cb259ec5cf16793d160df98629e37092cae54f118c9e4daa787c65d2fe939663508e589a230eb46884f0980e260c277fc1452c993bae29e980e97ab1c445ea4ebd807e5e7a696c7d11a59163e347858e9a730cac69c4bf397e603fa5fdcbfb01fd3abe1b7836917dd1b7e31186de9be306b4ae8429fb0720a7a6bbce232de935b632d96d69aaf1abcb934d3d8c9a50da66ac00b2c6133063fd8df08aaf1a842ab4c058cae5c225b3c1b525cd2c4e07496e094f319549744a4f813e4552521d4952dd528d63559682946711b453c49538b5e5f021bac37512a528b601d941c945720ac9f944c3839e020a18ac7070a9e478c26142bd862a0c6c78c42bb8d5e5c8a159c2b30576451c16782cd1d5d0aee1598ea921360b4485442b385660aec15b82b91dad0aee1598ebf057e438a159c2b5057a0aec763420185660804bce82b5057a41da159c2b3316a0b0416490a08567417482d82cf20c1080615682b30401288e360869b0c6e08da50ec267001a007c062951e847336bc11c4a159e223c5c1d28f0e9423199c04c81ea847308e410282f4940f281c858834b1f2d281e1a283431f75281618d8a05068a0d0c7814a059e8a0d2c77949d59e7e3d9c1ae8ef69383428c882835d1f5526de0e39646936b26d4809833f201126d61a28339204926c638587812d02116a4d6c6a316cd2496936864324691be62d0852f29a65fc20c2c0e90f2617548d187c72b8205720a1c1a1004a06f48a940d38d4e034c0c28216820f09dc16f40ff9486041c0fb814301fe253c49f9199144e046e084892481ff041c0a181f701fe046c51389bf083e1be4bbd8a4e8df326fc32d84b50f9a05dcc3b411b843233d451140ff94ae290c08381430432007c00c9879023661e44d598791dd603fc009801f01de1be451d85a301ae1b4c77f46f98026007c07789ab1ada28ea0a1c849109a041c5218a570286297a377c6f50df2007c37786e70906497c99783831a7a110c3f689f913430e0c57282f8933b09dc9f646cd8fda0f2a2f2cf0d06223c222c1c971123a28ba0a1c65303ee587c49f919912e1041e6ab8107139e007c00c8143240226849564143828612b64268a268287290c4e781430b0618c42f28847148612d400986f50df2008c37786e70f6212b42ee919b0fda066c52f87a120a641647e585f5149d12b637786cd148612d400980191e36029425686ab2336362c4d187c5208a57fc4ce8e8a895b26b422e8b1309591796123822b0bca26b441486cf180926b64df8013003226ac5078a5f08ce3c6c0528cd51465160e4e7801f0032160c249926d272e2686123811c8d9b107c20489b48bcb09245134583939e1b04b2a86d1139e1b04b2a865d0cc6191c0a18a4322721174256c6b5137e293c50794d91466297c2f181ad0f42138c481898f3065050e4e786c10376355c0a181070cca4c94b2a4107820e295a0a1c9cf1456355a083c9cf0b0612b40838da71435041e256810702861fec2f24143895a041c5218143142a1a8c9d385e59092287226fc7fd035a24aa083c1430ca6290c00f80190c32091426f85e50d9a250c923811d255a28140838cc08bcb16a44d044df8c32091400f80190bca18641228485040e050c3608a43096a007c00c811d272e18c46c589ad09be3014914860b10521f7c4ea89b729624ea44e044df8026006405286c30d5e4a7451685df06f2137c00c86ef0552004c052905f02d626724d6c9a30d0a4a746bb83c30c1d268e91483c70c1526661e083c30c21186624284aa8287355c7c489bf02861f7c6ab8653148612d430c89990cbe1824914869d13461b1c4a1892d248e3af24d1c5a90b42268a4cccd57137e488c4a192470c3228d452741439aae194c52184b5096e281c32f8d8b14221a8c7c489990c3216a44da86cd0ffa250c4a593bb125a21ec2068811135a1d3429380710dde00641548143289a26c27c4c48530a9284624284ab0cbe121410386530d8212d412286191f2227547c4860a93ab05dc1e283c7088e20a4b2a81a50ca6488c8f5898b12862844210892d248e1fec4ea81d3102201c49334f918cbe194c25a92291f131a743648943125a44d45074d8b896a004c01181992cb2183a503cd57137e362c1228f6b0c32281a6c5c6532402362c503d1eb140d3dae3298d8b83024d922c1c9cf0b06355e2568a1a945f1e8423588388b07160c98f46fdb0d2542a2c1c829180a1a7432986c9127e245c36186c1145e071c95693c7100e1bf407c879922161ac432f8582945f28bc6ab8829180a1a7432986c91286) (q (ReplayFast.packedGroup 6 0x2c7c0f78e5b0482092c6ee8b73158603f469b470b8056368402983c31c02067c1cf8ddf0bd6179c2f693ef118a150c6fd83190e161e1c4b1896511b6239422d8425073a0f4c21182cf059a456c6fb486d9c02379c2f381cf198e21b46f795c1055d21b66c0819f039e331c0a881cd1c0200ac6d0804500a6377c2f385f510da37ec18c81ab04ee028c5e58061056a36e2436c02b1b42067c0e78cc7065621b242acddd05ae316469b44c380a617ac2f39470884f378c6f386350c6e37ac1fb83d5084e311216dc1811609067e0158da1033e00fc2f385ed228e130a0cfc19f093e377c681831700a600ac6d086930d2218dc3148cc70266215413b827d09860f046f1844b11fe4fd40f88a8d05b6109c6f548ff8bce17b40cd48559a06331c6ef831700a600ac6d088ff0666379c26183c71c020abc0158da1050a377c0158da104c61ecc01a85eb0bd2215247fcddf16fa0b346f3419f9bbe340c18b8053005636840cf828317de12946f3419f8bce17b40cf819b0985237615a83d71721229e0a59602833f340c0cf924290ab1cfc42a419f9a063f2c0158da100a6377c18b8de7094a2fbc13b8cc7059a2ec2029c02b1b42179c2f68f690bda17ac348869300a6112c1cc844909060f9c6dc84c31bbe00ac6d08263033e37741a18d36833f00ac6d080451bbe379c25285e70bda331c453819f1ac2073c1d88af2914f179c2f686370c525e1a029c5eb0bda18d431b839b1bc6014c6f584271bce0fdc1d083d51815130e9218d0280a717ac2f6839b114e014c46e8d0280a7378c0158da10c6a18dc02284c31bce0fe41d0805305b25eea453c5eb0bda0e6c6f188ff0bd617b41cd8de311ba340c6f384c3198e00ac6d080451bbe0b346fe97bb114d37f66ef84a5098600ac6d0805305b236e41eb8c0d09523602029ccc7005636846fb8053185237ce2f386330c52149c294856127dd130e6ef802b1b4201141318beb1bba34dc6f384c305ae31661a18db8898700ac6d095dd098524d62fa8c3291ff0e846f348dd8056368492188b58bce17b47b448a79bee01c40158da10c6618a48e18def0a4e141c5c248a5805636840248e010516379c38e82ae90db33ac157458988a606aa160c0412df500ae0158de6806b00d46dc426f8e721622029c5e700a500e62f585e71fa900d61a28dfc805709ac01a8db904ca0ebc6ef84a506220b04015873f0072229c46e826f1a6e0d2c1a38dfd1bd6162419782db1b0116262f585e90e2e514216dc4a917dd09be39f8ddf094a179c45a91c707a60b6c2118cc7039a073c6b08d811992492a057c125025204b40988d03198e37cc01d806105b6316201ccddf05820c441d7826d04de00e43878dfa8057377c1608311094a0ebc01a8db904ca09ac2f38df70e1209bc45188bf00560cbc5f78b7d06ee0ba409280af1a6e377468189831b0237cc05a84a9048237ac2c483491bf902be1a38d81095237aa015c0390056360201cc5e7007200c46f788c51a0500ae01a8db90056331c0308ddf05820ebc1888df70e1209bc454887304ca17a42f385ed10da010449a85192df623140128df30a86340c057813701b921b60158cc71bbe0c446fb84a504d6179c6f7886d1a060cb405a81e1248521b601a8db904ca377401d815122a6358443684f90a0637cc2b1871290db377c16083af06221c2413788a911fe00d46dc82650bd617a496f8bd51bfa38043a29452805737dc6ef82c1062209ac2f3807105d22df4015832d0a0e23146f7405389f2141c2848def2de637ca015c02b075e0b0413688a910da00d46dc88a500a637f4af38d3680a7014c0968080a26b2a5c19849358082179c8f147138d1e18cc369964f0bbd130e70082af901a37da041c0432f6d00d61d782af0bce00d4454886d01061c5438787130e1237bc6fd8e011bee2314ae08d03198e00c402a8935010201fc27c81cf0c7a3582041c2af006a22a443680831bde00e42618d03226a0f5c6f1826924ea37746638055243202ec8aa829104d6377c16f831125062df46c0832f045a158c8da5283998e37bc31986291be6148c282813914fd48660928149010214146f951358986340c01a88a711ba0abc90c8423039a33246b09135039e331c6ee92759a6e0d0c6ef524b865a02d28fac03d1da9130e8fa84c2a487084c6b05219894a377a8fac5e70bda084c6b0803d228f066c7e5c1e11b01346e2f385ed007a451a261c2af0522033c135831d065a346a158c68f0bce1a047e54083915221b40418d0323ea179c26182b1198e570428c91e31bed0ac601882af0bce17b402a8935056201fc6b081cd033547d6020804b198e358402a82b1126b04cc6ef44c38106340c01882af1be6130c020804b198e358402a81350561130e6f98d03115624d4454886d0d1e179c34084c31bee1ccc3a984f91f974f4c26c44c38bce57046c98cc709f201547e54083915624d4454886d055e179c02391f51bee57046c98cc709f200ac02a8083098607346648d60a3eb179c02387330ea613e48f1c80d280e380201ac035055e179c38a870f1bde37ec4628d032bca0c4c6ef4035afaa009c0158035198e35848ddd1531b01456eae08cc6a2ab37ac1a08dde9bbb00ec2f485ed017637728a9c5e70bda451e0f0819aa26b18d431b826904ca4d0c7248de31b720f5c4fa4cc98bce) (ReplayFast.packedGroup 6 0x58b21fec42f07f9228e75683fc8fcb12dc07f8bfb20c21eac2cd41838832060c3f28ff490971a64452884b221a2392425c8ff114622bc46d88291096230247fc8ff114621245b2471b8e361c6491448ff914a22bc41288290d0a20fc47f8807037e0fdcb1987650ca6587c4a0916708a24b3c63a48ff90521144622847b105207dc2288c450ca64d148cc893f2c3d239645188af11b720a445fc45118d5229645f88a511b622bc20c882902fe262c0d4845116b922fe45288af11b605fc41488e5109631dc45f8b7691cb229445788db02fe228c4148c6b16ca22fe32d841908ea6282452c8db115e228c4528849108e325a452c17f104a20a434c868529f6459c2288c6b091a10649818c752446250c92398af117e074462281a5100e628c55683f700f258cc4528c6e91b7228c4248b0e9183114463b48bf8832550a457c8a310923092455c00f014d22a612591ee914b197c77648a388aa20a4a8c4873883e2bda435c74309ed1e0e32e8eec8ecb19847764713817e3cba387c1bb048608da381c0672a6517a619684d7a9ae06aa136c7230e3e3f4a059c27b065a0cbc3ca80ee80a716e429b93b7267d014645290a91ca900c638791a70f0500a60148051016600ac13385eb0bd218cc31a80310ee2014c13684d713f61d2c4f883d089af17ac2f38737079d09b647f80510692084c6bc419f826e448a05ac5eb0bce1fb2029c7bf00630e7c0cf80290062014c435826d1156217c0678337016a22bc26b87030a9a153c46d44d796fa179c38d87030a861d8426b47038e1e1e1a05ac8af033e014c01480cf066e2df4340839f006221ac13688a3117e22ac42f8051016600ac133868f0bd2179c2f686370e1e21cc3b28bef1306448c092870307920f44174806113f612ac05a80972d3a0094a0380c50ae61c4c6a4487384260d2c6bc47658e1e129472187650f0121ae014896480a70c4c01480b3005642ec17f80511b6a5df44354029862e067c4398b7d050a00a42f585e70fda084c0294873862e21b613b81aa8ecf0d1471940b18162395a06ecd751cbe17d472840b19cbe203472040539ae635ec4068d68805300a406788c106ee014c109876680a733ac17f82dd007e033c34088c10d1e0ddc2b9819f00a2084c6bc8d751ade3564386886d0066258c4b391ad10e612fc27c8053150203740a580b11a5500a60148213197900a606788c106ee00a445288a911b71f1472648a9819e0ddc452854f115100a618b80cf11820ddc02882131af235d40148d6f0e1a21b2014c0290266259c439834501ba357405882d90e7e471c69548c1833e02cc0158275064e1d5c18b8b7c833f067c15a8051068a390a457c2131ae922a63e28e54833f067c46d486d8eca153c3c1486b869634c21bbc68f0bce1a049f7887f0a2e15c213ac2670bd617a43b887230dfd067e1098051016600ac133839f0bd217b46bc819f06ee1cfc6b982d1197a00fc0308025018a09d21bbc39f016600ac0cf80511af20aac2618cbd05a235ccbf68275869634aa0cfc2ab04ce17ac2f485e70062356c18982c5058635cc65e97ed0e7e57046958d6f016204a438a8275115221cc06e87670ee24baa03fc7b5066d014602882131ad1014618b819f016600ac3bb82670bd617a402887450dfe09fc142872716ae49acac24051833e02cc015877704ce17ac2f480510dfe09fc142871d0e162df2028c8db10da1ce4396819f016600ac028938d11c9014638580b30056099c2f485ed05060bbc012805111ca01741098cbd094a04cc0148377118222bc4358297081e01fa436c0b310da00aa472c213068634aa385c2b5059e374a0cfc0b30056099c067819f07a20cdc385874511ca0f24059802b086a25824b2c2131ab5258646d834111ff084c6b548e5816600ac13383d1033e033c19b870b0e8a21b6545886d0686236e1098d5c90db084c69547679aea153c6b7419f816600ac3bb826707920f44ac283830aea067c18b8702833f17ac2f494628167067c3de80b28e070b841008b7c806300c40178d5a8167067c10987b51ae2033c18280b305d60ccc6ba87670a9a1ee46ac8d730e061e0c4b091b32fce10a44369704914b152c850486d895235aa0cfc213033d2156116814b04a11c2e2f585e928a5130e16b8a7a884f35ec4068d72867f0cf469542af9c860d446e2419f867e35e2057c33f1c85014e0928129014e0174695403583c23622015cddf0056368434986910bce17b431b862900a6067c02284c30782112c6f384a5006a09dc21380af055e12a40f8819a855f067c0158da1098601148dd40358056368402984c31bce0f1c70082af0056368442a870b1bbe098c16c826f006921566ef8dfb063206aa385c02b1b42014c26183c71149130e261819f00a6377c0158da10e1637ec18c8de7094a2fbc13b80af9bbe00ac6d082630bd217b45d882cf056a0b346fb8db9198e01846ee80df1a6e02bc55a470b833e00ac6d08d390986014c6ef86350c6e379c252870b0786378c42a82d71b720fe41eb8c4e90ab35842618ddf1bce129431b8629198e07bc0e78b0e8e17377c6f384a5033e179c4628def0056368469c84c31ac218dc3148e0110da17d458681ef033e377c0158da104c62152261cd610056368402984c30786380424f8de710da1c2c6f785f5033e098c2f386370c52)))) (q (q (ReplayFast.packedGroup 6 0x2444e9841107fe308427d88512a3a1ed408985c902ba4194a3b85971b5214f4072826d0f2d2146b308c2289f71724089906508220ffc27d8263298654740ae44fb87fe1044089906509f6071c42882e105be1ecca8e89550c7e3922428c11307fe104483285c904ca5474725815c89f70ffc0898bdf0822024483284fb04ca547417487b312aa13cc15444fb85c20b7c3a680712a3a27d467089b287ff044c20889d3048a024483285c90b8e2e345ed8c2110a21eac3d98b5715ce2f741ff84fa90a317240898c21048a41942e39477257a25544288bdd0f7e2b9c1ff8b7f170a2b5c2038fb1214e0d7488943ff9fa60ffcae48fee98430664700804302b92f6e4e98411048a2f6a5bed4d7065a2df25eec26317ba583a5efc7a92e192f76aba803f228d2f6e08985c70f6a3c9c4274b8d8122274c20882450226171c3df87b512aa13cc2788b8d255a0a945738b8317b311445ce4b8d854e2b9c5c88b8315ba2ebc1ff94f895cf0804159803f2c1d10464e98091171a10445ef8245022641942e485c702ba2f8c3dc94770b2e4af44aa86830c5a13cc2788cf32a6e06747e98c2115ce099c06f946095cf401c1978bdd16fa2b9c5ec93b117b52f8e02297ba97bf05445f589e99e5e26be19b81aa88232e344e982450122044c83289e902a23804a8e8beb1e5e0cdc1348de9135e2fbc2088fee93d3274c1228bdf04c6099c803832f319a27a25efc1130b9205745c6875d20ca2f7c16c914728b12f7e08985c902ba2f8c5ef87ab12aa3c9c279816a97c70bfc80394611d72165a5efcb8d022641942e4815d0e9a274c12280910b8e2f7c07287b91b512f7e5f7845517be2f8c573846b083e3e426f4c1512a3a3cbc19b89e8984709a41318ff0971b274c2e487c70f5609145c64c2195e6307c6118c1d2dfe30824e9c1130b92454c048811320ca17246f481990dd21bec3f7826304d23fc44ff4091822641942e485c7047e06ec86782350d2e3eec31680911bd209a437486fb02b6099413193f50f721fbc1008dd113a5056e3d5884e81230244ad9815b2ae639128a9c1610076057a56cd0652a3a05821ffd15308220ffc56c51539722100456e51478226057407280df2a5e599a885cb5710a225525c6c5c7109d2e26a828537214113ee5c68b7f15ae2e0c27d8b88a1c7195447b50cf822617242cb89550d2e5e226f4c113004a54bc6f49504a18f03fc35e9472a0f71a1c225506785260f7279dcf3b062256a279dd07b062e3cea5c3c5e72a425c025c2cb89170a16ac5c3503da0ce0c2481e50c58fa2202a85fc6e5314d42ee12593f6a15303fc83286bd022662a2850c00b002a03d2843c0550e6653f283cc3091d6541ae7868e67039e3d6a7e5c44b0d2e3f2c8e0506589723f2a7afcf5f061a42e281ed067060641d281cd03906120c4480a50399ffa0c0c7fd5023896e12e42c980fea00f401c8118303063241aa811d079061e418a803c311063e47927b8d0071eb60c647b8500786460c5c8725001871246da7ffc4b7097203fc2e48fe29f7f02fc7df4fe38b263f869c694610b293f76a54828a9fb71d5c37f4f339eba0c447994fcf863a3f3a4cbd199132d3f567ea90b5062241927eac309060641ba7e5c4b71f7603fa6a0c01d1a813d5e35a96749bc3535418b83031ead34261a28f3c9a0b3414684830d1bc1341618183171a093d4e85f830306320c5c7a94fc58036003c07a4fbf807603d2631c46f18c53eee2e485949ed3176c96d4be5802e002c0d0432197ca02fc15e4313b122408a15ec321057a40141898f2886433ff41908f1e9e8b044caeb4eed807628b4bef43a5819208d2182c3051fc63fb41d28fe49cdf06fc0f7862f07ed0e8e1d18fdd219e0eb486243a39cde3f841d190c69cdf0edc1d28fda9cbf62fc9144c0b88ee11f46054e55801e05cc8d04e518ca603548ae4e4da98a1d8a721cead298a0802719c01b001e03b270bc00d2af138060f0803d033137f639394589bf718dc31a83f69bef00fc1434def827204b4bae4deb89163d126f3d86b2bce08ea412c19503d10eee41287d110890ee66a4898e87530ea41dd83b92fd6003cae44de38036569a1ddc3a9302a385c372964107750ea61d483a11bc60ebc1d98fff2f6240f21d4d03925120ea41d58fc72f62412a6f1d03907623f121dcd7eb2bba0ee26efc1152289375622194e908910ee66ea900107723f1a6eac3af07623efa1ddcdd507760ecc8004dd5a0960ebc8034dd3966a12045e94db9966612045e84db58dca0a326d0cdd52fd210a480b49b7aa06071c11d89b73172471a6c4c24b012207a26c0c1bd2e6535e61c587dc858f35e416382cd20ed35e687182c3210d17ee0c385fa9aeb120c6b8c24b095535be3c991a301d21754589833310fe2a3c8854d6b8d2e1a1c07385bd022615b4020815a812b197c04a85db2b05358629b93169abb56040f44d5b86de118c95a4d49a48e37c40bb81d49a6f067476a83ca9a630be4a3082f704161a6a695d1291cf5340e9579528998f351c92e91d6997b124c7dd4c59818a0472546ca8d026204e47374a8d9d1204bc7c64a819502465456e4a81a32a5b524fdc38d0fb927c635792a493171abc99f49838fd648ba4b3c65d2a6d259600593be92c31e4c47fc0e90ae1239614d83fa91b7061c0bf8b0c915f00349c948a5a706) (q (ReplayFast.packedGroup 6 0x253c610893e9233469c8db85130012213a289c84712322b0c289836f0cb6107c25388eb11de482c4968cb11492293422a918d30664e1ca2b89338e0a1e6c3cf881f1265144e2358cb0852b0dbc32d841f08c606b43fe8513094e356c8c588eb11de4a44496924707ca47b4a5e9689052a1c148d08d10923304942e39873296a326c6518c5d0cb6107c23181ad196232a43d0928d145e263c4c8892d248e493c48c8815297a36ecbcc8973130e1c140be9086993761cca5a85c7048e251ca1986312272360c22e80f918ba196c0d68cb11952326c35b87a1145e138c9439563131d46ee2e8973ca36f388c8d347cb8d6a196ca7085a709c6220448b954509bd0f869118943248e24b449f920b25221fec32d847d035a103c8f598af1b7e07549c383e119821f2c382817910421b7a8dac11304b1469e0048c92a343527c4664bf997f231a2369c6d30f8d388e2278c7492bb08fc711862d27ee026c0df92112de2062c998895d004a0f9c8adc10f00dd4176b4b82e89883124c37e4c0f997a0de46074c21a52230825eecbdd1881300e29e877c8aa71a8432998408013154c0048c031b4e2dca7f9c2d12609154e7f98ca30012300c2a991a11586456cbc9893f2332212482e51a1980600247f98ca30aa6456cbe78c9b0ca216aca848c5ca2b706fc4248d751586035c2d797932f92250c0bb892d22b630cc1de83b11962194ca2b515b89060e0c4ee915390060fda889c667013a5a8282eccb1225e31726bbd559065d308eb638160980731d46018552971b06446c44953848241522a9c84d195d105613b8d7681b303649a54009909a00220fdc4ed0f6107e6005984e834712049b14075882a068a039c0d712a5002658f80730012308c6574073963e32bc8a9800922b61954911893f12864a4462e9247125a41748894009963e3fcc8a9915b171a328c90082451586035c95680f90d5232bc2d797930caa25044a5891110f604f403a807900e629245268c3302fe1da49ee867903f207ec2a980090e1a24042604b8da40209140e392ad090a4e741c1963f229647fc572827710061fb41e486e71719456e58f884922b632ba8cac6950d2e111a8adcb7326e232c28aad68928f25d5a8a9cc75180632ba858c24520a9417e3d590cea01703e478d4ff3909a150c08d8cae9c03579c11e4c358f2606ec2ea91a301d208fc61a4de98d0a1a542b64c35a52e30d40b1815f2b822a2c3e34c4da0be253a61ac87f066130b609990288237046c5fc8c0390924acc6584bf9889e324a5eec44f18992f2e11f920091e707841e8411b823631d244ac2e90eba479c90e978c89a7519cc22411b89a6328c44a811b11e52cfe3c497f8966303aca5148f391e61b0c64996e72d5d23ce4798c93263e3174231840930ba483c561836706d6603459f8e0116612d2613b810705c207844ce48f399262d2498f980d158661745ee411b912a134c65181f70d4637a46498c03259211a44a788f3257624fc5e59199285a046c8f08ac301f2026c2ea949301d22fe2601cc352d4e1eac4a7893f233207dc08d845518592fe622b8c031fe62fe261ac94f127e46640fb8469285a046c22a91e1158630b461a80f90baa3fcec3687992e6137a66f4939918b937a693e8c4c98bf0ec41de945696eb166c07f489589a6369c5b9889516ea402a5e6c0d52f352dd6241894f1ae237a244acda7112a2dd493e8c5e912b369c44a8b7296c71734b3d48f790fe2c4a44ac6a318ba194c98c44d398ea23dc58f8bcd0d86328c5b186c1038e081c90092ad091e0964089814f028e225407f86c30fe228ac6498ff3056320a440396a730461ed490e96e9098e134c33491d5056219125b1c6c304aa2d8c911893f2332248c5b94ff39fe6115461a4ff3a44624fc905846b08aa4e146164b638caa2d8c0d49367043603f45614b4988aa2d2247bc8f718e9392e2ea8e3891ef2c7c5e68ca30906392c0e39201255a091447b8383265e4e748ff844307e60bc4b1f8803018a019c4d0811d0fda1c9438f914891ef06749008245158619543518c3302fe106447b807919363f942e681391fe5392e58f8e4b201721246584e4ba6e22dca6f4c93f2d562b0a5e6cde9163e2f346518e4b18b93e4607092fa9c97324c2039223129623d42318457094e06ac1b5836f1c962f2a5e6cc75179a317262fc84918bd2f6ebeb92d6979b2c7c7c890b117992cf659e9330979b488c4a1892d0caa2f343fe8bda979b12148a592231286491c4968dbf1b762f34c56829305a2402a5e6c8491799451e2b08336a227121410381ad196220a465e954b06f21ff42078dbf22be4be45e550b1a44641744a1500b95860914c55900aa0bb11f46a44f91963e488c49f91991f212dd64248b749f234cac5b94e4b9586380613b8b129bd32c7c611cc5d2446250c92398af186530861f083791979303e23183e097bb11546074bdba3d6103c6df87df17fd2e369ce848324420bbc8908483070637ec59b920924be081c0e392ad088e3ab48e3917930561c7cb094b85a49262b24fac21b2d162b0a27dc95509f5274e6998f2e936f122499849b387de0fc42174955a372268a428d201136d13eeaa890b12bba5bf20c1c7f1030507ae3328243037607aa208c6ad2549031e03486330d36417406343ff889e2892136d519184902462e4811320ca) (ReplayFast.packedGroup 6 0x1aac01085d307fa0aec238838f0d56197435d85e72a72259c51596c90412070c0f9438f915e1aac32e80211b1650a4b02860723460be41c7447192ca22bc128865d1b161aac01085d30d76179c4d9812308e2259c51596c904124bac404935288e31744355865d0d76179ca1496050c0e52cc27b91a32bfa0be42258fcb0d2e4fb215dc6ab0cba00846c586bb0bce1f348eb87830576133ca14960510064fac9c29163239a4614034949301d246d21fec49f04c2094435588472a760ff48da919523750ff624f849a84c3127c32e8d8b0d5600842e9824707fa54a423883fd08aa24641308c1287fb091c24f865d1b161aac01085d30bb2123c1fe92ac8bb3081c123849f0cba362c35580210ba61744a9d85d927e624244b353f3a966111a2eccaf108ba115448c8a9d1852304c0d685d888e3123c23892ac8ba75a3c34c82070ba609429f6d5210ad946ee07491ba91471d8c10043fd87fa11c6457890908e204721fec6ab0d761f348eb83fd099e50a4b0293ea83e707cc40488a2871f0e3c2218391167d4fae105853b24d10e3e2e886ab0cba5ba42b59521232a0e3c0cc43fd8d56197435d85e723ae1e0c15d88030faa458c1fe4b478812104c5a353dd88c6462a54cc40908262a629dfc92316b94afe49694ad257e1852928c1b524a244ca9ddc7eb2d9119c63d08671145d4ede10397fea7630e249a753afaa4e5bbc1a2924ca73309349375393832e0aea9c2c5e72a520aec27b9622a6ff3e440ae5375831a57d2208c41109e647022e9c5d30d56179c29b84112cfa08247c8907f23814dae1c191fea6d3260c37f53658b9a2254c1751b18baa46c2601c7a505e2300a9b1c6bd10125c2a80dc5a90f422742807c7a125c1225629d9529098a17340c697ca8dfb09dcb0d83f725ee0e1c44a45ff945617fc322418984b220a424982070dfa249493681892a961eac0e2900f18b20ce480d5361892620a4103982317f660dc65e82ef05e20e241c5951d1fb7608c173875d1fb50626249902a805f00bc0c44b75896e12e45ba44d58fd613545fb41f3a2f207cc37f53538d56475c4b3953902da0fe2995c24d2cf14c8e1b58b8aa5e30a44978531781fe172481149618baa2582989c19305754c3e22194eb08914bfe638858118e54bf66158581185d4bee62a858118ad24264e1913c8cb3329c64f8cad0d52035c03c865912114be60398b16a5eb114461c52eba2f24dd2970c5a125c253ba974c36f00e54b9e22a8c1281232a4c0484e619cc20092970d3eb0d9539860c68e60a5bf165407f5177a57245da96dc45518714b460fe88231bcd1436325859f0a1923de8d1894711ed4b060df83830cca1ab43c994330ba24b042dc933f07f2033c4019737042d4b0613b8b492e920cba95bc6ad2375106e20d807730a64b1a108c1f5042260fc11e528993ce612c103810f1ac64a2295ac10f2511105620a809b2de248f49b98160a51309340dd92110b8e03fc94452a381364fa27e3c2471f8d4a7e35a940ea5134a4c012819103d54a0ebb38090a3ef47dc1e549f9870648841f9960b1bf60bc475689f8a4ff199cb59527d85e20cba55ec19105060f224b9d1a11669232e2278c7a90b3095c250450f8bea143a0dbc0db157906c625d8a9081f7468454440d18b5a329205cc293080a119c3ff839f084a468447588ed2522482c447897307ba481c0d881b706f219ec33b881d103e034c93888cb10b2112c07d80d105d602e24a8caa315821ffc51747e78fce3192273c85312a206dc2738902a4eb044cc25526b852649767059629213549363ff9464a49719ec9535249a3ca0fe2921d78b10e906f60de808503e148763c690138ade15c426393ae8aa31a9c2f780d720261542029c6ad00a516e62dc85372ba60a9427887450fed486613b8ae523ef4b841e451ef8b721fda8f2c6451d5a5ff2327c467080f193c203967ea3c710d419a512f892e4cc26f3d5cd1eae26320e4c1c922c64704b6c495d85360b82090c7ff0d6e44bc0da81208fcf329c592895d193d193e32787e692bb06b4203924c847706fc4038e49092a2e5411f823b1bce044c07f895ca36f1eac95e47958c964a8a3c6c7950f1946d622b81aaa343118c1b59758a2e7388c0124ff98dc21d74aff4fd79eba3d9c1ad8f3e9c470644c234dc38b724cfa6bec1c71b3535b6353927f23ee3c425cac807092a2e526add2350926190c9cb4d119f0e3f641a78fd6889b124c103844c993707146be4c5b80765f7407743a59d9e2a2c1d247e589721f92618c44f16b9308622a8a9c963f06ec35f83fb163e4f1c79386911d5a471a58fc49503761d14af382a5047a01b43498a36949b5a6410b4a4998e631bcc2b8c70948f113c58249f588aa2d324c3c455186d246622a8af68a9b510408b802485632c7c15880090a9a09548d38b73083e27d22a6d1a70562211c711854d18ba32c4235845516e630cc0fb8d6d274a05dc3ef926a8a9b107c23187fd19622dccc1e9465068a549a158c2b1163d144e04f942522e60b8a158d1b71232469c2898009130e0ac408d894f127e245c62e9201255a5a9c07c879929de46d465442b1a36e081c48c8493234e144c3608009148e316c0e39201255a5aa4b538dc304b2051c3da819d18625a6c3f8817f1fee3fe478b8a2b0a9a0ac46514987883e118c0d687fd195e))) (q (ReplayFast.packedGroup 6 0x477a226c829089927b64158d78938b051451640b58e3e02d24d0c719016926061e195f892a3052c4f646df8d4e3c42344c661262518862e08eea8b1f1a242c7461f8f4e1e8c3d580ff0dfd185631086de8a6b196c29a45d3a296604a274c5ef3091137e24897ee88cb120cb1f431b8cb6137a18ac31b06290e3e13298aa84c301c4c1a41f383e6466c2ee838f04c22d421c7c38f03e649ba1c7c1f3071e119498e8261184111c64238ac888cb07cc1c7920104c2466c232841f0bba0b94530446583e60e3c9008470871f09840f9849f071e102420f8465303e086c5a38b2710262b42232c41f0812466c32e84650376602c9f48871029a2a62232d19b0bba298a1c7c38f09d24e6413081f30d5630845518a730c1a06543fe97a908ca44cc0da87df113224b492796770c2a0f9432b82b91576383c54444e9871e11c613081f3233617744238a7314d211c4564438f84c207cc8cd865d071e4cb48e8980b29b2117407c94330bba175c2e28abf15922aecc308ac0871f09840f9919b0d56197435d85e7287a4edc2ee85c5154629a4564986f131e2542130c12503e6466c355865d2866175c3e1826112aa0e3c209c6ab0cba0cdc1978411817e50121c7c1ab01e60af2130c1f32336211c2e2865d2866115497e92da83e709849cc838f16a2104413089e704864e641c78a7303ee269c355860d0fd21fac0ca84e90ff6300432e85831582171432c8aa3037e5a8c0f9925523ba45e437f87a50a7a428c6d4438f88260e3c1308411032a1f34355860d0fd61f7c2748c010cba179c32c887d037e5a8c03891dd0ba610744998d9709b603f4b55836f0c3e46d443a83c30f2661ec09d4933889e2e9243ec44f188919662048fca882713a41c7846d04c210440ca86ab0c1a1fac1218c01108e19742f38413081210742ec81bf2d460e0c038861f83ee1fec35d85830c3e46d42ce9343079209dc9248bc70c2f202415d45d9893e126c5cc80fd06de46d413b8fa31fce594c77f952488270e3c13084110d5618343ef85d2871f09841218c3104c210440ca87cd0d5618343ef84e90486104c4e586ab0c1a1fa43f5819518021974204841d16aa2cd40df96a31b2e388cb9c838f2fed104e1b7846b139a272425d87fb2316129c32b88eb11da23bc5b6920b122224b42629387107218545b7866d0cee207c06b8457101e1552208c26127323084b6284e90bb211542098409182612944ff846d03ee1fec1308c010cba179ca1680fd2d56160c44f8875111a30bc4ca9717270e20e4615881d0f324c4c20891ee882713a42ec8261273211b420996ab11d51766130824313e907ce355860d0fd21fac0ca865d0d76179c0df838322965a8c92f81f323ba01848e044e9908e232c13084e9032a1f34355860d0fbe211c1218b7b27322b248da85d3081210746328bd307065d122e9c4692cda0dbc30b96b089d3211c96d44678faa1d921c7c3830d56197435d85e723822604b4792eb136658ba130c46709d20984523841f08e230c2130c46709d209841238a47089e2ab432d841f0ff6211c1c7836f231a46d48c584a70e9a1f7c47791d7248e05dc20d81d1174a01c45a244e988ce211c465446784c2127c4e2841f0cb211c4274825108ce2d5420f8471139a27243fd839f0bde11ac2e988eb11de482c49692bf107220d449997a68ba7272c4e792bb236a176459a44e98cb22714130824709d2123c1c182070ff6107c23591b52442111c17882ef103a4e1c4c78995125a23d4bd384a725761f7c1b789a1151113a612386590ff6271432d841f093e119c5058aa3141e0dbc2358d4b2316129c62b87df11d623b42e991d72416223c62a8177249620d2233c659138a1aac32e986f11de263c02bd2070ce61fec2338839083e129c0d686b70cb64aec517879f068a5e644699291111221f44ba8dbb00ae47b4bd385010e0a13a232cc847138a19645bd849f1cda31940d481f704a2297c52e841f04c211a494d836b236a17645e94e6d8d561974c37889922651966423865918ca091c56489c5084a0a5232cc847048e2b2452f89c504c21aac32e92ad12ce1fac4c193bb1a8e065c653955f0976132c06b8c9f0cb24f0c03c85ad0b8a39b24e2c9c5093e09444df89bb04c2453c204841d15fe2b8c2ec91b4a29f211c59287fb138a2b540fb8583163611b424f8251137e26ec1308fcb15fe46d42ec8ae306d640fe96392d311d61d44c3691f3229e2c522ecc3830bb13f2e23693ae938b26fc13089c50812107457f8ae312ce1facb4691b4938b211c592846b048e29a41b782070ff626fc4dd89b9137a352c2538b1b11d623b4477968f2416223c488892d162e20d441c86a901ae19ec33b881f042e115c0bb87cd23ae12ec3ef8555101e18524c0c38307e60a6c14c91c125d5259e10386ab0cba1aec2f38383038e123c8a581f310e720ac81f45d9ac3609dc1e4818f255e037c4e24261ad8a211c1fe826112324b6c4fa84718cb607dc9d2846d0fbe6094a67426184c21aac32e8847048e11c43ef91d7115e501448c842525b6115454e8c2b01ae0a541b7846b1826123c7ae4471848e211c1fe89190cb64b6ca2b898111ea11ac209c4552e55098613096c487fb104c439438f88d6117c63d42bb8c7e200c9d04261893e098412882bb098a468c8da42bb893e0984128865d1b16) (q (ReplayFast.packedGroup 6 0x1a1409f846b049a573c332845503e606ec2e3870f046a03fc07c81b1264a0844a0a921b094601c45188a39147e143452542119866306c61792d1185506c607c85c7027e20c422a81f3093e125c944846b2b9e1fec6098c33185e30ac204864d0f424a3429786710e9a4a1c61484e1013a539205cc0570cca04fc418845503e6127c05c81b116e629cc5a689cb139e113c5ae89e7042250cc8f88b6f0322035c2c091b516e2171436a84e90d0a1a1c5b68ce52ff66012108c45500ae02e40d88b4d027e1fec2278b5d070607cc5b986a70422107459a91b52d1a09dcba887df02ee07849338d3c842311545a6813f0ff629cc2278b5d0706015c1b781f316e619342358d4b231646345b887df0e9a46d4b4683cd166a07843a892d916d906c633282432866090c99281bf0cca04fc22a81b1083a07c40f68b51007a113c97f8933142e286ca218c1a836306fc2278aad183631c497f91f101ae51040c880ef1e4102e609f846b00ae1fec418845503e6127c05c8b7314e627244e68b4d09362d54326836f089e10248da84a7231623ac3f087e32522482c9c3983310421e7c4ab88cd24e20a441498b351692128205cc665048650cc09f88310d7606ecb2a849f26b6115422781b10172125c5a892ff0e1e17146fc41b183761024a0081ed1416304c5518e230316153497d40b9840e46d409f8831093e4d6c3328243286602e435d81bb2caa1fec22a81f3036208442e281170daa1a0c34295c51ac60aa41b08a9d1546279c2a681912de228440f58a8909fe4de4149901086c3081c12186650b8a1b543428d630d065714990864d286606ec09f846b0ff611541b784a7231623ac47687df241624449c398330cee1e64a0985930c7e0d844f389ed0a9a2a5c0c8828303d60f3cae391e286c330ac2a885ad18510846560836f205106c66a58a2f15462afc4ca867111ea2aecc1680fa817303e409f88310cca1aec0dd9655048611ac22a81f3158631746518a4b18660dbc227840901ae16042538c75195223c44f388790a9a04ec0c88dec80af02e40f982b10d4e193409f87fb08aa11ac02b844f236a08440c0841f27aa1f7c1b08b4d16ba5a3459a836b2576463447588ed0e9a1d44905916716da28bc36f866303622dc21b0d1b5089e04fc23581f305621fecc3985c7048e106c63988f70f4228bc5248995208623d495d8ba48423291cc398ad480af02e40f982b10c9a04fc22a91b506c2101c1b5805716aa04fc0f982b100ae107c0c091b50c9a1fec2e3824711ee106c2388c5718aa4a34338874d0422314a238c46b0ff62e645e38d49131e28ba20dc1f3033a3f1a203c41f027e11ac3fd84a7080e23ac5aa920b0b8e28bc62b43618ff61aec57b8ad515fe171c1238409163623dc9468b170e9a19c458a8663230e1a041088ae32c524c52108c2770a2502e605c81f305621a9c09f87fb08aa113c8da821114e62b545a68b5d0302107c9ea841b0fbe5a3459a4211a36a113c0f982b10d4e04fc3fd845506c229a454e8b510302107c10392ad091e4f5407c87df04225a341b58a8886c304fc23581f305621a9c32687fb08aa0dbc1b08b051836060420f93d5083646343ef89330e9a09dc1708ccd21bd0d861b7813f08d607cc1588455040e4ab424780f904222bdc0ce81811fcd084623583832442111c175881d270e264445d836105220fca05cd1b508ae113c0f982b1027e11c405c8ad5052a2d5205cc13f03e60ac42388455042202e4523829510f902e610380b888e329a45518057a7b62204923920b11de015a05cc13f08d607cc158864d06de220c05c8a09141a2bfc0c0841f0836129c8c688eb11de482c923938730660744410879f00f224ba05cc1f305621f841b7813f08d61a9c32687fb0812193c2538d4b231a26f44dc8b1b11d623b43a680b90b8a482c4889387306619dc41087990f3e203c3e3892f0f262c5c06b84bd0aa908461088a9c827f211c465847109ca127cc3c813f08e213943f381f719621a9c3268455153a4b242348aa30ffa1024899925111a2225c1bc8a8922ce36a622b921903551f9ebc88ac889cb115423884e5264a2dec9648b4c89cb11c409f8455093e211c5648b7b14ba30e46d4935a88e311c4658884709ca2c92238c13f1cda46d42388847196207cc5bd8b2518ca091c203836b083e06b46b688f717a612eca6d87e688e304fc2384e6d88e2211cc398b7a9b53279c95a413f86de211c4658847027e5ea4632845518720e0c0fb8cb10d4e1934234942d236a225c8cc916711d65b0490c8bd2910f14ec9e9440788c6101a441c6a711062bfc0c0841f1dd5220e32687fd08124f72108cc13052a2bda09fc847196219344658b7b0422199499293213016090c63294d908ba03e4204836f094e23bc478892d10f220643a68e6d01ae4b3409f813b195a16742d6807123fa327a108c8cb236a4b6c65886a7164a060420f8da9038e123c9568383253a465407c836f1dd61f7cb468bd3126201dc4418887111e459c43c86df04225b9409d84bb254e1674067856d194d3bae8fc862527a936a62278da89cdb50cc6534e0f82ee37b603881ea9b532c9414a8c649963211c0f98cb09af34dec3e64c01a94211225a3d3c11e1d0dd62d88374964f168cc214ad1a04636a254cc0e12361298e11f92a294c3168c6f64a2d8916) (ReplayFast.packedGroup 6 0xa0614096c488ab09ec19b42818aa203ec0c48027093e115409f84912d4e5aa43f291df30721e9c3d187b907221bfc289809b05d209ec14084df1d724e340ae45138aa204fc2488027093e03ec42c445588da144c22a84692d7a4c8c907455188aa11b44a7893f2332144c8998c128a2703ec4fa44ff893e095cc0f44e5804e0b92253cbc5221511b601396f909ca062428984ff031211b42538469004e261c8da8ac518c209dc04d87fd081206d489992f105bd13fe272818909fe144e01396692592261a27fc4a703ee009cb568bcf294a3182272c0271965129e07d802716ed0b9624f825705c9123e2e4923d26b202e2238c74d0ec2205c32b8c9c88db009cb3480fb004e127c09282570312261c6598b77259247a41728b52836303fc089906481f706c407d441d83160e149a744078f265ca207dc45701f50dbe4e280bb290a0b7a0dbc0d5036d084607986af2a9d0566a22833681f7084407d813f0312113c1b781592d8a08ec5a8415986de253c4a0888f0d465b145a8823f080e4fdcb7881770316026c0dd823f24222fecbe680252c1a043c0fa92dd02b1101e4a7894b11ea31148d08ba486df113cb62846d024a0dbc8da8277092a06ec40383fb0536472c8ef8387286a101a1b7c4950376201c1fd8291163e199c5d2836f129e250c458841d18de1d4403d82d488db617462240fb831203ec09f8207091e20a4c11919f172a5aec07f96a70f6a1ee43d38bcb255a019caf38c592a360cc4261810488371f1417340fb8422062407d813e86eb32f44848e0681f720a424982072a964cb4c06894f129623d44a1892d0ca6106c1ba91b5154603ecb3b810704ee1f7c47943758836127cc068027188203e410388290926608caa591b5197a60dc1c582ef05e2279c4a7894b10f61a8c1b7985d25d2283c62a846d18a616c41ba8141173201c4083446d8cce17342e99747090d106ec068c2108aa6174609440788361ee43d582e901fe025c4c28a8b080d106e5ca829b092a201c8e5827723be0e1c1c2983904764f1cc358f270d2a209cbd78407022a106c31681e70b261f14174441b83762f848b94415904e1a148a08661032a4da2203c0ff2a3644d21fec00d110d08460138189042259a40138361091e4ab40dd8d7d0706279c6038a5914b6582c1fb925f1012471c03392211c4660121b3cc9d119e2f3a108c211004e59a2108c1890422603409f4211804e31842318409042244ec5624361804e261a108c027092632ca0f9d231237106ce40690c8831346d40c481b1906204fa0c4c189004e127c10c8cf4835f03a44504189948e009c24f891916422c9456a894f105235f410384931296552c57f88f508c606248d0936115c504fe01396f6820b20a424882073046201c8ff82e9072209ec9724103988249b449281c50f56316206cc0a122ad015e35386a9194500c62048af8804f07cc24f813f00ae11b40139879056250ec5238455027e015c24f802730f211b40f982b128762bdc0d8803106ce0dac0d580d915c500c602b849f027e009cc3c846d03e60ac4a1d87fb03ee160c58d845515ee06c40188ae3236a036623682b128761fec0fb858316360e0c4dc89bd0d4e1934b4692192ea21f7c490892902ee46649058d1523e6224c10b8d3d287e4e1c3cc879f0f3603e40828103035e207cb358185162a2c5c3a780d8806311b420e903e804f06cc5a881b3004e10741b091b512660dbc22a8057027e5b1413b82ff093e0864418849908da50ec0d881f7089e2c1433280fd285a5aac44f8875111a2654b8b80d320e24e1c63888210f2600c487741b3804e107409f805708da0d84a1d86a70c9a06c40fb87fb08aa06cc5348a9d151219940df89e70706160c7118ac1042224846d44211934e11b468a91f30f3203e42e28ad083670dbc1b091b5004e10740d9813f00ae1934353846d287606c41c182110cca07dc3fd81f30b0603f4a1696ab113621d44468921117648645e392c12e2e2f02108cae32d56248490c41b3827e015c23681f7236a009c0d882190ff611541fe858301fa50b4b558665185e227c43a888d0b8a2654b8b983318561e6429b9477210a4ada013c13f00ae113c01396931559009e09f805708da0d84a1d86a70c9a06c40fb87fb08aa08445348a9d134a26a44d389e70706160c56085c5004e0d9c1b581ab1512486457291670fbe4a3a013c46d13125adc25381af03661f843f188eb1a2a47cc3cc879f0f3603e4081934b004e2b421b0c1f3158607cc09f80570562199422a8c33036211b40fb87fb089e160c1b780fd285a5aac63a8ca91136227c8da8875111a22ec4ca9717270e328c33692c0842304fcb498056836304fc02b846d03e6127c10898790361084609f80570422196443e421183e604fc02b88310432127c24d821108da07dc3fd845506c2282c6098aa30b060dbc4f3942d2d5646d462b889f11d617144ca84a72d8260cca0087990bb209dcba78ad12ca607848154361827e196402b421188da06c6158943b0cb22bfa05cd6ed02c1015e02b80b9049a573c332813f0ff611540f985dd0daa06c45b98b4d16de193420a8b35083a08440df91f1252e05dc5b68751204e3792108c0570172093433285dd0daa06c4ae78455169a105459a836b0d0204fc23588310d76127c24d8b552c520a4c84e41b18d0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26f62f78027030226f2641c65b02fe1064c504c7f83c25fda63cc027192131d60138b6498c74f249c8450d99263214648850d19153176031918283ff39240ff88b09863303c0524c2d906e20e441187ff188930866e187b523dd303e02f80632309079e6c381e69563009c5584c07ac862bdc2018afe98033e442b7493d839a24f25f0d46d0dbd2f7633293e886e732641b98b0e969f3a2494a903086e731ac1b98c4e94673a2c6168f20933728cc4cd45c3960a11e456a40fb8b8603ea4cdc99b169d132e3fe93388577132c15d4bcb8a76038c95b4bc1826e3afa5d6c7b520451a9635298b296e716b49314b51a0ae40dc09c8e92969304c409b8e62826b04d477b4b43927a2a02594c58119212be657c8598963f62447484af98b2e18b434186d495cb06a432a936694cb1b845324a7d8e460cac3cb4a658dd61e5a52dc771064e1c8c7ee459f8b3e16ac2d08c7e94b30514bca4a4b9c660832524c1c12ecd291e25b84b925bd28fe00a948e9473120c17b459f9906167c6474a318fa24e0a517c3251a65284637086e31a020a923c3c00b31191e1617f82f88db31e1436c8786941b02fc19294849417103c57a4a09815227d602f91be93df07dc26949ed85fe03b24e6cab500f632124e4c68707bd0a2614482870dc652a242bc68510ad26f646d8af293731a1ca0449a991ea47621cbd5a5072d26962d08bb693170a8c15086e100160a2a27dc65d09f52626b00938f0f61261e356914892e71f5c40549578142094a0f3c1e703be1912499c015001a02a2497d1b9131621fa491c6af0e35246641796092c6e1f6c1e6945892130bfc17b48f58d826192479d35d047923c63a087b084670314119812291df1b843d848ed8e721c743b148eb8fae2d0a472ca8b0eee2a3cc4b48cd85c21d14aff47658eca0ba2465c03f197d22c68b183f88003000425f48a1864a3ae2443c32b02a603ca3d7c06718b109ce13987af13dd220e39093d08c4f192c313487d8ef25eba43acc6318f121665328b0700f62b72428c771151e03dc17e482781aa036c55f48179e0e3c8c2fa8f2a901f1de441747e7804e1aa464547e584362d923cfc1992f0258423cdc03b311d1d9601d93e08dfb37dc143804903d119c6ac49177050d196612292008c9f1b94c3f45d98cc200222e9c661257262fcc4a458189022ca44b845138d124d9227fc17f0cb61064c5244e5819e402a231c66108c511b6a7882e888cf470401291792bc1118e233922e88af03a4b6d444f88fe5dba03ec44f14fa01f4558444f80f201dc5d4441fa2f23002204c489048a21420c1c19d03050dae401839123fd0aee2e082bb2b250d863d085a30202389a1aac661037e1d9491788030faa0fda172c41727590a0606b8a9a827f100c9d6410590122392013c457004e06aa07dd1632b25009e172894f127e46640828027089e4efc07d4027804e03ec0e6849f020a095409f828109221282082c105050204fc40382e5129e252c47a893f122e03ec0e680271afa12540e39435089e0d543d187b519de09dc142861f070e51ba1aac49f1afa286c9e3986b1e4e209c12c80f92f5e053c089814706c20ccc6398ba50f260dac95d8c710b420d54a77410585ca253c49f919901f6041449189f4820b5b1409f828110964f1c3d580ff0f7203ec0e68027093e04121b0c807038e1254a1a86fc85cb009c24f884f05020d8407d81cd004e127cb348d7d04aa2ddc10d82e4820b1244b538807038e4ab4900837b04b2052c0824281889e0a021acc27b1ff10a0609f80fb0cb6107c0e68027093e0a04351894f127e250c4a59199248e23d42368463141e3114491882916aa124cc1b8207197a0bc4aa5838b06b210247ed825900e244e40d281d886b3282c507841f039a127c5cc84a106d6221495d82592136314c1ac97471f42052c159446388da0a0423180fb129e35244a1446d850204fc973894f127e4a448cc80fb083e1ff40d691332d8a303c4fa4281804e318409f836101f6009cb348281039a127c14a8ac50812095410d8b76881320a424982072a964d82140c463179e352447791a0831314dc2de950526fd03ee8da84ff050206242c0846d129e24fc8cc840908d2478407c81f7043a18944a1892d0ca609dc07d809b20ca5f3408382e90e9a20443ef8ccd027e201c8f393ab0a2503ee20480fb09c9160e1c1921889ff1604236894f127e4664204846923c203e40fb821d285a44cc07d802709fe41948da8189034a0a0404d89372f9a1894311846d129e24fc8cc84092266250c485892d1282459c329849f04ee041c0b58ff905d2002c14e874d0ec2364c408881923461f7c2c18bdd18a6142c62a458384ee2b941c58a9724fa1bfa2c0c4090b02113c2c1846d129e252c47a974d1749160e140846d129e11a449f919903ee08740d28d9b027d1606236894f129623d4204974d127e46648998b988813113c2044551a3462dba26fc80d23f5102607d8b5d09be1024140838305020624236894f1282459c351865301f6115c0d592192ea206545b944098812137a289d1e70eba187c422440985020624236894f128624b432980fb236a2d5413b87fd0812617440c8a730e9a2eb226fc0fb1862137c235846d129e252c47a80fb25762cd226fc28101f6062426f92c916f5137e236894f129623d407d897316a9) (q (ReplayFast.packedGroup 6 0x1d9464f874d0b6201e4932436f86c642c42449839038e097442486c10d460dbc32a9223127e25044a1920b111e459c49688d3040e4dac91092ad24be0e0c2c187f905de03e4033811d088e5d44004881d255e20d441989ab0f320d246ab80731475234e4448105307209dc30e945514362a5c66486ff0ff6584c19787df0eee2044787874d0ec92176a2a8aac86df12241b181c71112097408290b1307209dc4df83e5152e081cb469209255a497cb09841f0e32019ca8d872515221d9212ec3631092217412e836f11773954632436f83564e74807425d90ba06ac1b188bb06de117424286a30e6209721b7c36310ba22ec0d5985508a639b41b48fa304ba081c8a58e55035603547f38a0f18ae314c3b085c106de3d6c7b08f630b5e203462a8f6b1f8d0dbe07991510b6e4ffc1b7425d84ba103c62248bb835612240e3939d307242c4082888908a6286c55680d506d23e8c7f38c7318de188417b86ff04fe401ca6b878f01e521760d5836310921a8c59288bb10ba2bfc10384850ffe11f4c2a8a692ad603541b48fa3127e3d7458d920b01e620d441c85bb103a1e64a958449129a0dba45dc849164a4e741f24889870e454a1b1c3631112361c6d48f89132122261b18da911761174244848d17a6319414988891d262b22444c1ad0d46091426588d3244e222492993db1b760754680859d001201c40bb8c9f2a52058465381130b4232b245dc8bb12192646424922317a62b245c28c64921b1a8c4248bd3159201dc210836d110a402c8718c9f194e05dc0c089e4917709148588849071e31945e9957d18f5187637182850af31e44677436386c61a8c2bc84851b0e35ac30e956b127e4a4481389e10d4655ac4a192470caa4554442893100ee0db450c461d95c629a49628afe8af30d8c205c3e50caa1a8c9118943125a491c3fd8bf5174a2ab41b68421110a24c403b900b102a31bc16d8d9b18e10f963518bfd16090d8e7c4985508ba0d8c8588245244624fc9058c2d0f321e848678a3d148209c462b4363b0aa102c3518b0515c607f48588aff05261ffc411845d0d664e24329907d081a26344c789912622493c45d875107ca2c5430e890d0a5a48cc58d87a10c2615e458b836301d21e4cc014ae9a446250c923893f25221954a7a8eeb22bd2866629900b02ee060462a89e5aa52002212ec85d04ba114c622425d8d4655ac49f92910ff606b44b6825d143209c2205cae9090a4e744248d6b035627945928bd318ca102c1499047048a2b2406a80771e822f6c75449e595d212149ce8d6b0d4612ac122956b127e4a44809902701aa37b44f0c9e513c209c45cc502795125d5c551501395fe2b8c20695aaa023212463d4ae995d206ac424900f88a631ea6d4c84916492ba60d58ae90d46403c1229855208e11742108da8a01f114c5568ba501aa37b61b48dec95d31a8c42e8bfd15d1102e632840b17a5402e895958f1dd93f9eadd958f2dc53f6e8d4899894b312148a582070f265a3cb0980e301d629644794fcb84ee00244a291f524313f1eb4780089f4704042d486a301aa0da4bcd4f2381ae16bc32980731fe604f2788c27d07a13c3e13b832f2c2602fc5b1876129e22d12664c27707a20f2c0bb8171070e2a5cb09832f019e02fcb388cc90086203c547821701de07d4a644f078dda1bccaff87bf19dd3bb62d7958a9dd705dcad84e93899651e4c564e918ca609dc09e897b00e205dc5a2969707a13a2e43e83329cdb39545514e638dfe48e4bc687770ed60cba72ad2230caa1ff48f587df17ff250c496840f17fe36fa63fc66118fd30863568c20949702f45254e498a765c6257dc5ef2939225625c8894948f291ca9844cb881e132a578caf115f513ee35584fa98070bfc757423380ca08ca443c563110d2f764168c02977f2134c3c4b8997121e1a465c24317b9220e16b88ca8c2b159c44144b1977e05921f0c4b10c29050e0a1819884e309c41f04e27803a4faa703d75f2025380604392f687530e7c1d44df98036395244ac68911291a86350900e857f0afc8434df7847e5eca274c54309d125be35092e091ef25bc47b40c78c72031a573c2ab15cd1e0e35587829bdb01dc2108ebf17b63d6a6e1c40d20cd36a63988ba49b37556c0044d87838e119495641c5890a09dc0b59653038935ae5e282a1038b07149cb4d638a6e16f4a8292a5040a080c6b58024920b199c48244fd8bc6060436f892b09fa074a41dc477104620ecc1d8799219e32aa2a6c54d158132fe9858cbe9a9731bc9d38c7290bb114c58245c3960a170c42e4d3d83022b52680c65b0842597a4dcc79301d217544dc4331850603941984bf5a4462fd449f4cf583763bb49d981e8999b009c64c4cbf9bb631124dbc245136d32c690881b1252532a6125931c994711fcb2d4c81837621c25b0cfeb21f217d48834b198c922d82509c6931c024f1a226c26904ce1134509497d84ce520c4c248b382122c6208dcc8102350b5620688cf0ea201ec4be88b305a9323e64288cf1761161e14d849523be0e1c40381bb0d7e179c3308415146e10bc71193c723aa161ca984c1d8b6216bc63e4a9b832a2a6a579c21930b52a6e35796de827f1ff409f4927983e2a6c57992811839060e0e685ef030524160df8191013207ba33cc9270cf22412352c0d506d23c7a325c64b0d49) (ReplayFast.packedGroup 6 0x4f64ff8a032446252c43d968f1856035c2d78073027a0db40388079171657b4614440b87ca1214103814f2446250c923892d12821954010807f0d462b244d389ab153a05fc6ec8aa3038e4ab407c8a9508321fec9de8009103207443ef874d00e228ac2058abf0d422b04aa48abb110a16ac2838a89276a04141748827057e06aa205c9ab134e1824b478abb274e2b0215dc2bb15210f9603f83e525ea31ea1f2c07f0042053c1f292231286491c4968655085605fc2288dd908b2286c50b8c45035612240e3840b152a10649de8009295a07443ef874d00e201e417382e918de0a6413c865f0c1252644c28c7118e603e4350442b8d462ff460d43e5955a0f762288a9c86f7179c4f8414f90922c941bd83e5029e081c010807f2ada29a457f8c07027e0024329894f128624b49c5893f24164a444df89bb08fa20e43d083ab16360f74b47834506ba4be21bdcb2507ca253c4a091670856053c4a7894b10f626fc4dd802114d24ab407c81c7090a081c351901b16365a3c58b80d70b5e01cc09e836906da01c40d58ae3020a0dac20f827b268d0afe13d841e829f2c1422883e4812b2bac0044021857e025403f802110961a8c013814f15e217ec0bf922308a253d48718943187601c41038493295a552c3a682b305ce2e420a7c09500fe008442586c1038e125440393c7286a196490092ad029e044c0a3837b0afa03fc07c8799004e31e43da896f1916179c403856f28f6133c8ea85ff25c915f6360807f0042212c04a82bf278e1e6432c8207255a03e40898807038e12541bd857d244625048b3817f26060ac22bec0271616253c4b7893f12822c2448b9167259e2c342f386af0d3614b42be947b160d196615f8095004e22fa2fdc09511a50afe04a802700fe309204ac84900430afc01080270bf6025432a92231286491c6ec8c4e8bf701fc0108330857f008403f8095057e4ab407c81130662009c64c817f0d46009c63c86a10f4227442d28c8b190a2a54a05955b05610cc60138c24857f008401388bf004201fc04a8331244624fc905802728aa305a04ac8d3004301fc12280210bf6025492c81a52915025604a82be8bf701fc0108095048a024430c8c39244624fc9058c0b185a1e846174095848a024432c95b5242e03e404a845118e631ec22c86a1035626e463840958cb230e4911893f2416515460d402187ca06c40108095164a0914242807f01221a8cab68aff1636184c9d389bb162e2cf458a409588a22c12048c5c9012a19040e08090812b044c9089282804306c41f28b253032196458d8b0500fe091424492150d46208c23b95cd131a264c8b392272b7e10ac58a865f012a00844db442b8d461b0c0048b1d15f617ea1f2c07f15ed0f8e31992a48663009c613845118d90afe9118943248e19546ec8451188909760138bf883b3009c5d8417d804e3212081c027191501fe198825d0d860f94c1b807f04b2040a03fc3e504ba0cc445d983705e20bbc65e838b06f220a46be82070926552c2128027089a20cc9118943248e24b449f92910caa1a8c359812526c22fec03f842b035a07645408dbf03aa36ec6a487fd23d61c140be83e3057e0d04704853483b306b449e81d900e20acc3a6930488572e444428c492e8e08041598283029623ca03fc4932662249414180e500fd0cc641992231286491c496893f25220cc445d825d0c3606b40ea87fd081e47ac6df8dbb02ee1f7c3a680710856009c5748bb08c37009c627442ba48209dc148861b079d0e9683e8ab6866309740138c6b03fa20cc911893f122e250432a81c7117609743618027263e1254403943508560cc412c986b074a18746d083870c3d0cc65138807038e1254a1a861d1322322c19887e90c3e4f1c793881d01f2044c37c8c9086630cc440381c7092a50d430e894d13c220f49d5861e93c34f1c79381471d1525364c88331100e071c24a94350f6a3c9c085810f028e4abc4a64991a34613146b7494d8f161ed49e38f270d0a5ebcb7e832c8663201c0e38495286a61ac3da8330885707f48b3888f1176097436186b3004e0ac40c094870dbe033c2158259156a4cec6d6986b254e1a5c3de87b50ae2322a215c4bb100e12548d18c8b0a9e414c2a3854b0bb6206c40e842b108a1ed488e490d804e515464c48d3804e2c3a198c495038e4844c3593311d9e0cc20acd1b902b122ee1f2825d004e20cc32a9223127e250c948892d248e22ec10384931afa20a465e83792a96313c3fe8dbf1b761d348af807105ce2ec245dc25d004e0dbc5f74833804e097458743e584ba4c7a1b7c02706c7114c635425d86c621241b7825d11762c9212ec36f06c6097424288d304ba12141f2425d86c6097413b836f1ff21a8cc2a88330caa488c736893f1282252c905916710f6234c0e280711f961fec72a8a0f14b231542d780d7201604f41a583471071234e911893f24161fec72a92ab188920ce1b1825d30aa09dc1b78ff90d4626fc1f28a6915fe55b40e286532ad611f4038893f1282252c4bf920b22ce21ec41c93871f9619ec52c8b170b5e035c776834b1d210dbe12e836310921b043518489038e60e4858810511120dbc5928a5f0caa488c54b894122ce20cc2c182f3001120ceb098277065e02fc59292231286242c4968941111e19545648a5f0d46332476787df1e1e))) (q (ReplayFast.packedGroup 6 0x19840ca8653004e2a6c35792310c161f7c3f4861f129e250c6428c4f125a1ff42298811119e2fbc3a68bb10f2609dc8a387c6847701d40bd41838cc2179c0dd86c1100e45045ca858723c9046e03a83e5129d034e03f8075004e2c640c1811b02f608ec649845303fa1da435186c91282223c03a8027190a313c3fe80d2847701d4081411b8236060c03a8027163201fc212802103761a8c0bd86c91286242c2298bef0206324c6428a2712f210ac5d8417b804e2ad2069c0d702ee009c03a8bef0d461b244a1890b1282244435985e301a612f472c897902f644b42ab87df0fc21f8c25985310a661e04b1c89631722275c273411b80ea046c1d2802700ea1a8c58c86c908a62fbc4a1890b03fa0ffc3b481770b5e08ec72c89790fbe58e413843ff804e01d41d286a3030631f464685b120f90e9601386a300ea060c03f8ab1156616ac1d2418380ea009c58c807f03fa109435186c9128624b41ff84a3190a2ad462785b108a6233c5f78bb10f2609dc0c18337019e525c0bb899d2bfd128e35186c91286242c03f842500ea00840dd8027144e321455a85b108a62fbcb9a842b892a222413b81050c3a398a20ec027189e5dd464c43ff80ea009c58c80750d461b241f2c93f2416243211dd07d190d01fe0f88021047e3204010921b00fe07c603a81f080ff01d41ff842500ea0f9403f817704ba009c20e407f804201fc1f28075047608fc82f8bfb0376484401380712526080c11a80f90a1908ee010823f03d106c60138c8f0c3501fe1f281b1004206ec11f9211084a01d403f86870d32080c854929304760644897423b804201d421281b100fe1a5c0138c510ca608fc35193f71c8a08ec21580270d86167c32995670bf6186a215cc7d1896322464685a51f1508ee0898fba8363008411d81b102ee01d408d802707ca1076645935f1909046e3518027023641f464a43e58042109403a8c352e0909c683e8bb2836306ec11f9211083a06c40f49343252507c6212845104d9061613492f2812335dc19b407f847e2b3203ac849012201fc4a78943125a194c03a80211b4e09040dd8c1b188a04fc201938b001219840f6817707565ad2048c07500fe1a8c2288c1312da30e203fc021030a369c63d80211b4e01d412081bb10e200240c28091226224fc9058c4500fe11f461687a118e651040d08ba5085606ac67a86a483430db42069028830b008412081bb10e20024898894122ce24fc9058649012201d46d386a300fe114c0d5861d09561174398818504ee3c1c4a295a323ed06166328bd30bf64c04bfd82a0812300846d382412436061404881a103e231ec35187fb1a9506860c28021024a026c0d041f1804201d490d92b3129e17ec63241858042486c03a81b1024a369c12081bb10e20afc25580091bee128c22e9131127e4a441f281850a9a32c40f28dc7269e03e41bc82711b8607c21f2c24101364fdc0c583e48a9b008412081bb10e2002489880750956117490d86a30bf61cc46324271987e30f43358c4683e32f1c5dd866b17a50686010824103d206ec0f88661001205dc6d381a1296e529c490920b00fd06860108241037607a40f8866100ea2f940b580490342080c11a80f92a06117401197cd001245ac6d38df704e231142288c128857187413b840b9e0e1fb4ad243e584825bc4be681bb242206c4012810f02c23c6c3e285d5085509c609f8c2f187219ac6144185804209040dd81f10cc207a4316916b00ea1a8c0c8818b057e061413894bf13562b2455d93a70a9a102a138c1e9032206c41f24185804209040dd81f10cc20afc0f4818b001205dc323862d22d601d46d386a316ae2f141388b75046a1a5cb27857d0bfe2ab405c81850b3a51ac4a09167123e17e22ffc6a30bf61b1c2ce81611582169455d45fb927e250c905892d261a2f4c4678c9e8afb31142be8aa30b3a02e22bec6a320fa3192236c9b52459050e00580170285102e0dd840a88572d1407a440b846a394c8ba43e5894618b40dd921103d2456c92b42bf84d21ba413186fb0d9909c64c582a303071bb49c795a480ff2174564407592a600860c1827102fe01fc03a83e515e20afc361802104b2009ca7a8451291230ec0d2926c87cb060c3618021004e01d412c9201117d0afe03a931e84e3009c03a8b0e830701fc1988075909201d20a7c04501dd04f613d86fe80eb053c9118943248e195403f83e5040e1214205813d1872297452f817f1bb2116403a8c6503562f4c0e3810506d609c209ec40b07ca12140a792231286491c4968655004201fc351813d02fe376415f964303061feca45881903a200240d2874d00e254449cb954901f2406c62b42bf829e488c0bf8459035612141038943248e24b4010807f0d46071c95680f9203610ac082836b057e15f408a846d1b16197c20c8e3503a111b68a5841f152e5a3c3ae827b08da0cda2bed14b01fe09c215fd14b001206743f88f6b1fa6354415f442b80ea19545e38a9508321fec004881903a21d3403880792a922eea138c419083e07443ae827b0f3904f62428207029e488c4a5887b1286491c4a09167004201fc35189fd140628044ff82711826071c95680f9203630bc08a813d001206743f881810dbe28ac49884bb17160414215841f152e1d74b68442b835603541b4830b2dc64b5ca428acb1851) (q (ReplayFast.packedGroup 6 0x2bdca8386df0842060c25d9517171504fe0c4807300120084c0e813f240a3dac0108d75159d0626424800900e60624010835703ee44c449f9199089a074c3248ddb154511361c1848324be488495491952862593c564897115810d5e0c4802114e50626039884900120624898893f233207dc324844d049635d41ab84ab08ba4d146329199043e03e49a28d150f425f842538c56889b062400491311286491c49f919903ee1a8c2268495094606040ea8c64894749dc58044958c92376c9b88afe889b120c22641899092002401081b1171a092c4f38d75057e12ac22e8b7b0c92008435187fb16aa273c0c4802508f2308c038809b166a1034c5d44798b3a1724a6387a116e106264e780852ff607a45b68177274e4d7c5b8818916dd06c60048479090606c223cc0090d4606c4226c0090c920e0c904925f166e37ec364894122ce11348fb946f13ba567402482a50336070c756447584a6469220ec27d012e417420e4357849607dc1ab444d870647dc24192210b0657bc00f8be686af42ec255817708ba4574272821e8313500c0c442dba2a2444a0d8c0210361074e93b8aa480e721240398009020e2ab4898893f233219243518c7b197e1fec0e9824b115212ac637845d274e478468a8c7301f21e641ab834b0b92165c547901483a71fec4a192471282459c447893f233207dc32480210d66170c16d81a926de521c0e9818301f2033c038967318dd041e0108b5c80e701cc083827190924c2c97a413f969a04fc5aa410790921134039827103fa00245c6824b09561174898930b127e25044a1919922ce242c10e821f034a188c31280f9252e327c23a85d5194e13640834475a262250c485892d0c92057c0b080cf00e2026c8ae8bd30ea2143c408444d80e60976424847504b901ce4248009004201cc5398021049612ac24e80210d4622a45bd8b6d20fa114c2d581ab1ade2dba1bad38f054901ce03981fd0bc6008435186b3226224fc4a0888f22ce2dec56a88230b12521c36f88e90976151c2a84271a6162b2212ed30b25de2c920f8d277188906c669e8ad516aa103ca7a4183835213f20a0c0a11689041e25e850b208101fe2288b4c80e700845348a73159211e49774021804201fc03a86c3004e07c40398495040e041c93a814103061134425849318821eacb5d837b01f248d4aa587f9100a2004329894f1286252c496887b144e313c6128c8b08063c8c40c8bb10e9a0b8409e85af04e104f654b8bdd0279050693a8ab4820f00840dd81f10bce1b0433086a3020e05042d486cb127e245c03a84950d8604940c18c4101f206c42bf84e10c8a01cc24983748363050424a81f1030601cc42582070bce01d436080270a5a14bc34d86af1915050603a8c78820f03fc24a802103e2097403a8027020e603455a4107945206c2039c02103e2198403f80750d86009c0ca8183089a12541038493301a31044148cbd306e03e41c580c5020e1eac1bd9235100a128c0a08c1d00e609c4259801317e6276c07787c32c2512ce4f382072ac2135420f41418b8218844af8bf325161a0c4c1407383e200840c18495129e252c43d84a3040e20a4083837b00ea1b0cc068c4101f2009c60e836d028201cc03d8c7c83e301d401381f11926253c4a0916700ea009c9678c2483e3125401081bb030601d4361980d188203e425181070f5648d431f94690c5e01fc013844d13ce20a410386b1218e558471192c91762253c4a5887b128624b40138c4f1e46322a083c075092a1b0c0108183301a3104c1b8c5900ba12cc3d784a301f207c4083827083e301d424a86c30042060cc068c4100ba60dc06292c913ce128c07c802719222ec44a7894b10f6250c485892d0ca601fc01380750306113401092cb189e321479193050cce07c2259c4a300ea009c2d48c90894701d424a8021030660340bd449580fe01d4215c02718d510760c88f1087ff0dec279930887cb0db493543a581ae009ca968e59097a44b42ab8531136109c6351802717de3abc5e6425d9062060a11fd74723f908ee62f876883e31d3464585cd090d06c60d88ab681a7245406941b1837608fca08418380ea4c7a08dc101203501fe03f81f081a7199c2e686af098a182444a856d296642bc108407f81a601fc01081952a5206ecb4e865300ea009c11d894f1282250c4a58911125a21ec08d841d0206186c0ec93291e461f7c07c8bf7236e12ecc268c90823700840dd807f01a60654b4e85e70cce1b0408d880723ca2e52069c075004e28940f8865300fe07f42128075004206ec013823b129e24fc4a08943129622e4948888f122224b443d845317de034c12e861b083a060c08192a702ee5a745d893291e4617d407c984d236e32420c1c79303062ec43b08277119a2d8a0c1d70f192211bc149836d02025ee46e140d3804e01d44a7845317de24fc905802100fe199c21281bb0d82289c4868807092a2e5421591e50d22284a03fc1f100fe01d401086a3004e034c1348263133e287c32895bb1282459c9a191f7032a2882069c07f084a01d401081bb0d82009c06985e70cc2065408d818304e208ec4a78943129624b443d845317de322c6428a2701ae16bc0d8893704ee388cb1c80711c3e02443f4958b248a006c54b834301de3ab43e18f42847701fc11d42718042034c08d818300ea) (ReplayFast.packedGroup 6 0x142e32c850b179d196632c850b18c119660fb865889a70e9426941a1a34a21340d0866b80e62f3a0d0c073158a068463046598ffa601a32acee929e119260398b768c4758541e545798dc609ec2bc461d80fe16ba306c00d0506039447145ff80fe2f3a2fdc36d1d8d170e5558aaf153e19bc537401d803a004413182672c3203bc3c9832e8b6311f443a45af98ee114461b45a998ee11bc63042c5969e0b1474282d12005167e35190e28afb01dc1b680fd1d1215f47c645898546548a2c3cfc31cfa0adc7e0457f830224c22bed7d72c91155e240964a8aa732842d785ab157515462408a6c8a9b120492d450d8a1a2de45698b5314e2151e32d91548a1b52bc28645338d461132298c7c91659143ea578b770a1b07dc4688c608a171a8c26ac653089b113456493191545134e33084d509a50b165a782c505863a3a1fad4d902fe11f40d681d5247e0fd227ec65b22863182273c02115aa05fca7a8b5489cb3f341098f2a89ab470cbd895dd0c16003cae4929c89a719848e198950c1e4a740c98db52249130e0df86bf100e47946f541c9a29609ec13c8981146250840e483f689670ba43ae84a2894f1efc4ae8a968947452c3e287b90f7e1d5c81186ff083e45e41789326892b0e44a37448b8f7a230cae98168882b452c199833705de0bc413c86ff22c604121eec195268619841c1932f0dde5a8c1e4898305e633a21d2c9e7032a19843068bf707a20f3434284b5050607cc6c0835684bb0f4412e83cc86af452cc08429f8caa06a4431951484e351848ce859a83e70f040f9860e84bb0f04c3a423b8906452c0f882f320ca4c5c0a387b52c2507c61c183f303e20064b2841f1a4420bc4177838310e6074c1e483cb032e063c3f5829e83a748841778b3722960a0c142916313f106c62418383232a48848a5932f0baa25847ff810705e646a4aea41078ad6357c2b6407f83e201fc13881b080ff041c11d81b100fe194c4a781d3127e46649f18c552e962a8a083c23b00e64c741258107036201fc9858ca70aa62b2211dc25d0361074e03981950cc2092c0f681a5129e12ac4cb893e836300845ae81d30362306c329802116ba07dc03f8c7100e6212463d894f2eee250c582892d0cc20d5c11d8aac86af5f3c24a8c6e836300845ae81b103a731143379010836301cc0d8802116ba4c74083824b18f64bb455641b180422d7458292ef10925c72083c1950cc25a8c0df85e70d7e4504403848b1bd647344448ead054a130c6cb83d10fd6074a03fc849074a01fc08392ed18f501fe0108b5d0362008403f41b180e6041c351835703e207dc1d2894f127e46640d89225188906c60ca93432a52049420a81b0874b07c4626810683e300841d28b5c83a71afc9a1848b100e28dc6f596a3239a1d243d684f6820f01cc32983570cc20f7408381f72c3e24fc4a19199125a2ab450b943918de074c60d81f1092b2124bbc8c7b174a1fec60241d380e600840e94107820e0f7603983570ca6008424a930b2c3e24fc8cc93e307ba074c42492f487bb2b244d38aa307ba10566f586610bce28dc3a481bf145a122c35f91890d5e2a6c3068889082a260473182112f1a56142f4449580e60d5c0108a7300fe074e42481d286af00841ab894f127e12545ae920b1092236463d4495960a0d5e1ab9223127e466457683a580421a8c4248bfd16f50d5e0108ad50b86253c592893f2332517407c81092e7e2c6a0e9c24b263a56320c4c017115501ce0048aeb0012192435180730d9224fc0c48021169a5aac4248c38831321240c1c0090c9201cc1ab80210d461b24226893f16f6046c5aa920b0ffe11f441a88390cf61e6401081830012192435180730d9225048b3891116aa062421284a305fe125425481a1166a486413b927f086a2db419783a503a5125617f80210012192435180730d9225044888b550306062421284ab092a2cd413b927f1ff22db44a283a503c22dbcb299476892b0db424a44a38012192435180730d9225044478021024a06ac06a821702ee128c25486a503d203cc77f9476894706ac1b48125092a2cd4ba79525283a51dc0794495881a437a226c6c9127e466491296ab18c90d5e0c181890706120c0df86ef111251c40bb8483244201cc092802124be50c41c1919525524cbc00486490d461b248fd893f12821f7c8cc9167079660ac2fc8a5b141a12ec2b9964f023607dc7d58769043e1204653411b96f6046c5b841b198f6134c63741898362062435180090c9201cc364893f2d5640420d8c18900121924351936d00e506260108b5d0042002432486a30d9224fc905884928aa2dea0c1c1830362002432480730d860084092825303ee44c449f8189234a466424a8849094506c6004864900e6060c8988189127e4664a2d8b048313250c9238941111e24fc8cc81f7030206a49b79827290d060e0c18021001206c4567981d1ed5060e0108b4d00e6002432480210d461b244a08943111e491c0c18b5d15aa06240fe9487166a16243b480cf2c26074e3c98b6e831324c456a4183804234f2039c07303120024a5b9205031201cc54e413f89c2148204ac3171f9d01ce04a8009027e44c449f919903ee0624039818324ee212460a41838c92376c6094073801204fc0c480731092120c6b88c392262250c923894122ce24fc32486b30ff6)))) (q (q (ReplayFast.packedGroup 6 0x31845908cb3038a0d64172840f08fa01c43969083071e338422d8821103e1c24a15411b8006072412984ab08ba046c6308b77164232cc6a49202823707240d080030ca61b1c2998e5515a9000e0e481a1000601fc63b8c611092102c16a8cb2800706840e482771b4e279c424801d0282093c08d8a5718c22ddc6598c9d29b206d435c81f7089e4e8c901924d0cae088c3368673103a25d4446892112061e64655841d09c20cb4254800306ae002404591f7168a0d641c584a2865b279c6d3827709560d641d58195104a0f246ae8435228a3bfc19643ab801225148fb8177086a293208dc1a10392050400e884913ce369c13b80730d46065400183c908aa1174254843510e220946ae832f065a19043da87931dfe451408d8fab0aa626b2127cac514e62a8c3378ac8839321340e485af00fe07261d581c910920fd461b81a1234a54f4129836b090660e40e3810514ae107c13d8b2119664ab454b875d0ff6105419782e919aa093c62c95c72b8600221fac3ab234a0724010825283930eac24181a11b4e469442483f5186e2b1452b8cb316ee072400492cf2d5624821facda70342469424180730d464dd42308455039230e454e8b4d13de30a21d5c3ab1092113461b8c6119662c8420083f4889b0eac42480210d46194c603844d09ce2d321d5c61d109206846d3801d09aa2ddc61b8c6114ae32cc0da847f295e100c901889d249a5e645b3892d05220d641d5847105ce0b841a2808b012e143487444d59b4e212435186a508ba12a435084d516f62d343ff956b12fe194c201893f271640a4948920b0c491a963518da70d4213545bd8b4d0ffe55ac329840308fa24fc86f897f2522482c9c5862590720eacbe343959ba20e547e9457990fe15ac19593d2811f023caf84551a2f2470401284470726107a286d4290fe226048e0917b05de3982269c47d0aa1130e552847b14e9129e25387c3175912de242922105de497c14c92ad023a0a6c1c1975106d65a34997914b040e09dc25382e52c261c94b909120874b13c48a240038956000c2f38661074a1fac3f484a3168a513404584b383be54ca22ac4b7097203fc830964e882b115420a4461837e0414b4f8bf10ec20284b9d82e9053207c20e4c4610966072451544b38cc24dd40df810508c209ec0f884a305325cecb9c4467803a09dc24183832d1a4824ba887df02ee47ec004819505e621ccaea87eb032e03fc2518a912935102e13b8241190215e42054461837e119c3f8937508c20ba404b808b03c20d5c342835488c31d7469684610945119e5158fd303c212ca0a0c761028111961e8817107950ee63fe894328fa2ffa0f8d14b04f609e423341a1909a07c454483b903422f3c039802104a62cd426192ed17a50ee60f88b99077221345e743b98042212459a866f17a50e3e1dc938686eb352444c41d383a656741ba83ca83e321340f842e5890a452c8bc841f0716543215dc48118c907c642481f100ea06841208ac519662c8403b84210cb645541b68ebf18c2122486f847718ee361c9568c37114e05fc01e8fe4847f062c1c2947083e308fc0f88849071d085e659948d16ed07c6269823f1092120c10b81f119662b145bb8c3709020db420b90de842f134c24181a104a608fc4248495037e0024353864d0576000c1c1925f24421bbc4ee846513f22af41fb919503a605dc49491670f221fe4245809107960cdc44989770fbe1c640678811080e085c3a881f716d50aee65987fb05ca30da11fc4d30342094c03f848300e607c426198390cc2179c35181bf129e194c4a1892d047e2dec3fd89cf14e62d3408d8417180a4d8c40c8b6d0e9a0aea11fc94f128624b449f807f090601cc0f884c30cc206fc0fb823f0a1a105c2e0d6210afb46642409707282d1436b558a9c847f194c03f848300e607c4c1c8a5f159230e407e836d082e4d9c7d08625047e301464f44c38cc2179c26144d390920684269807f0a19134e42481a109a61436a578c610c321034bf18a7106da12a486f44d38342212412984a900e6253c3298943125a1434269836d1545134e33085e7260a134c3a687c9173658a2286c4a90a1a1034352450d929e250c496865300e619842f38e0d2c521a94269d30526521d343ef84d304011196241849503e20e0c0e991f7001108fe241849508ca047c48d85c10c42592411f41a18a1a06848d2884d0bfd0686426850d20aa212428681a1234a01fc366857d18ee2c84ad78b768afb2c8c2be8b788d9b2aac5638a672b5e29c2365d1dd2c051436426850d179e212428681a100422a1457192ef1669186623e964b16f11436286861900fe318230cc1a10a1a212403f8c77095611742d78b211a92532c659450d8c3221240d0850d0d8f3184352c6a30d43194c2268b548a1b1ff4206850d2052194c4a78943125a20647f982b92019196655580fd16b50b565e18b768343213416a895303410e3e32c8c76834306841c7884900fe19665bb8ac5291a32ca1c7c1a10d490b5642681a10bfe068403f8c61081a068403f8659071e5304562836d05260b543508c9c8d4b01fc63b438f881a01fc35285a905260e3a352c07f16ed0e3e1c790a48d43199c92e465984320684424958c8a17103493541a1a34a369c424884d0a162cd46d38849109a142c5aa81a10cc2179c2068d8f2af5) (q (ReplayFast.packedGroup 6 0x96e4649180846727cc181831283e701fc42480f2836306c4188831f206506c67fe8319200903ce0798483000607cc12d922103623ffcaf741b18362096a0f9c4830006096c99781b1046601ca0d8c483070637ec9978b372442000c0d580f307920f2c0bb87df23f600240d881970fd607ca12dc2910006096c0d542919aea03ce42480f300064e743618475000603cc1ee807284ef0c3485b40f3800606ac079825b88b2107a079c0030356120c0df851100e61984010800304b612ac07992b927061154307882702ee11648ed8b4c84b7000c03986610ce2120c010825b0cfe1a1434386af2a6a08444138f2f1e661efcbd187971ba62844573425b890601cc010835502ee116454e8e51169908ee78f83111e3108ce08d8fdb2c1507ce0f9882d22b21e5c38941f3ae0234c43b88f2e83a70314a3091590d3506e62f386af01ce5b2a079c1bf020a1984bbc9839000607cc79780f30372074a0f9c6610f861ed43df954120460ba459f80a103c2621c30741b9a31206e20e9c68903a607c6797885b200d074e8c48661037e60e42f38b3f2a8220249b1845507f610bc2b38cfc8373144caa0860883470f0c0f941a193a6401a08dd1a9134502e679b8d3320d101d695c8e5e800701d442680030346212465981a118ee208c08d860d21622ddc24081f70d6e295c52995af27122c844c6824b03724c748b38c9d1ade0024652881b1eae3794b5c852d195605dc3ef85c901720f34a8293488343000c426807503462124659811b21622ddc24081f70ff635d48d281a1164208ec32d922b035244fc15889210cda160a0d1c075109a000c0e985a918ee31843fe811b03462ddc1228849196620ec4c7892d249e07c4590825b09965d5c3a68291289a2f3a0f8c003109a01d4630811b2436102c1b341d3909a01d42338b77034701d442681f718c2046c0d183751641068e001884d00ea318408d824b0372068c64e921f179d068608d84830706465400191a50476488492f8d751092125424589dd262e074a03ac07500fe046c0018849109a068412580730d4608ec2008653075655ac219893f2632103c1dc81ad252256420d0c11b109221348d281f10d46194c1d581a1086507c6001811b095611740dc81a303e201cc3518871104a06943e483a9166a2dec5aa8b6d16de1034149865329b20ada0f8c0e9162617548d1879308ae24bc43f8333046621c20d1c27701360ba4b298cc48237046c4268c37023621340d18b7708ce23020d1c1a3023621344248cb30b5e000c6ba84ff03e1068e08d884d109231840da811b109a000c659847f0ffe295c529838f1906100c590824b013606e40d78c9d194a195c70981a3195e32ac844848e83e3046c0bfc84d1641046e08d817f1092107a0bfc07f02360e3c233884905360e9c4e78ad5139605fc91184190ff6522c1bc859f128652b40d2848303e201c43a68511020a2db4174813d27522dc21d3c84908ce0a6c4268409090660e40f881f70d46119c00187fb2ad60e9cbbb893f162a4664240857d275250fc8f090df1636069407c83af17be144409e907088135ddc1d5429b96f65ddc59241f1890660e400194db2aee1d8404f963d096a472c174827904f60a6c2a8801b03e1046e03f800310920e3c125809b095611746d38d752f9a06bc85d80730cc206349fa81a50752273c5bd8b5516de123c08d43a983ee4d5c10e438f909a000c1c78849075230dc6598b212bb2196c20b854d08122dda20bc84d164230dc2d784fd08ce2dda1d4c849071e2134001824b037212ac5298a57186e32cc5e78c9d082e1fec3a89333195e11dc1d4847288ef06eca084473909a143a1d4c4830b5d02e600d85c9021a02e21c7c00300fe21241d484831aea0e3c20fc021083e2bda1c7c94f1286491c496893f0ca6000c4248021071e105c23987fb180a20643a6847715aa2db40bf85db0b3e01c416582d10a4a470c837447783ee1702239c021164a2dec0bf8a788753212442683a900420eac1bc841e8753000c12584ab1092008432983a9169a304c6ed8c38856f16ac23c90a6855b42ac87482ad056e0ae48458ed917d64452238cae1174656bc59944679f12000a230ca0b182111563579894889b07dc9ef94e2886710049b88b54883f30e49b88b4c880331945bd847b080110762988200882b003c01181711161100659292ef16f50fd62f681c3070a49221d5cb2115fe2c943378ad486eb11ec1ba9276874f273cbbb89be871f2b8cbbb8b3486f31064a7f84e686b33fbc1d783b107423f4219bcecd074e3a6a196c4d309850b9613d82792c2d0b5633091c32aa25774c4a424f8d4e4b3c0c3916084475544a908336842f008455041c980422bf20e2c0751645068636484ab128611746a441419872304ca408b4c8237184c5b84003909a050403f811b164231dc0fe8a5714a6000c0d081c904ee212465987fb104656bc23b92ab16ee26340e38489111e237c44484a72c260cbc06782eb017e521c219800906f20f2436d83f28283046c00181c903424694129846714ae12da08dc1a10392000c08d807f158a31dc4248953042d046e4f3848307064884377983924be2af4af540038006072408d807f18ee318459088491966208c239838e8237000c0d081c904ee0e7c17f849f084a212408d8207090a01d452b8a5114aa) (ReplayFast.packedGroup 6 0xd5e00983568a67004c4be45318026358a0ffc01303fd03ee00980fa8a5b004c4d4451b802622c228ac01311e9144e00988f28a23004c975450f8026185a286c0131c4d142e00989668a03004c3c644ff80263e4227ec013167d139e0098e0089af004c68144d580262fa2269c013152d132e009951c8987004ca0144b980264d7225bc0131f2d12d600995ee85e7004c17944ad80265eb2253c0132e8d128e0099720893b004cb894495802649a2247c0132e2911e6009968e81bf004c06f44778026458a23ac013167511ce00995bc88e3004c8e0446b80264cc2234c0130ebd10ce00992ae885f004c958441d80264a2a200c01324710d9600991788643004c8be42bd80262612150c01322f50a7e00986fe804b004c012425d909a000c0d58459186d0886010884d003e08840f983aa8497004c2ea86af0bce5a52110c1b5003e07cc0de8221081e10ca110c94f1286491c496893f00e6194c3fd86b7102a20643ef860904422db45aa85351b7617542848e38844301cc4a78943125a194c3fd88150fbe182440c893f0d461adca4081a9053e314c28485011c9624aa0dec84d1966008400f81f3080106d6653884d037a329401081b4837b007c58b41b5994a2dbc0f9948118a9064e42684ab003e000c0d58b211966008c5bb95af208e31dc207848318c1008e00181ab090a008a00fc01f03072134042c003035601fc011c45318ed007e0098023010a026cbe6824b0956120c00f8813109242ec426845d1b4e2e340c58009030631843248cb30c9a53640da81931846058401280f928065fec1108cab193a1e842c241938bb617242ea8c9d1956189c65240238046092c8d28023010a07cc1cf981b0b5d008e042839f004502164248193109a02145e789e317a601cc351802128722cd40f98bbb148a2e620c9c193109a02143354193832606f4330824b00061bf45c6819504ba1fac14541bd8496000c0d58321057a0d9473d8d888327092c0018f690cc2021453281931b1207a495094450c76183c38f8ce90f2e1dc43b58b7d26e6548a0c9c0030c9e06540de9125032506f6426808503e62f3a0c9c0130cc2065419a80030326299412581bd109a02142ff91c10542004c225917b0d0a48ea150c40905410d9600181ab064203d415e42a18496000c15095e30dee1bf4234840a85f30c0c86c42f7a20610bc87242c985920c4418f91028593425c18c9076857f0c0c74b423fa2060c8c7b141e580263002060c453188502161648849037e2134155824b00060afc11f81e509562e3465480850d620a2c38e8d350dc21c8cb1b840b214203d415280bd01822e9c1da869b23e218d45e442bf9aea0b2211fc0130baa0b2442482ab0496000c0f284ab171a32a404282bf05161c7469a86e10dc61b94391840b047e1f1c7c88b890f610b26155824b000607942558b8d10920214145871d0dc21b8c39182c90026098c155849d05ee262c6fb840b05661ec46a742c98026092c0f284ab0556021413189e700062e34145871d13160acc9498ba70e461b8c370872723522fdc424884d0592054c3e387b1152618b41cf80030356060c1558c6106ca142a164c39f000606ac7b88183081a31820f2c2ab0496000c37e81e48343000c0d081aa83cb021425541238b921fda042c24b000606ac1508085090606fc4548b2f1a660cbc7ea87bf0f8618548348201207a0b4c16482cf07ce0fc48398da520c63a6483692490a0629ec1d0842d0cc2079437694711831021612582a10246027404286e90de20994451412384960a84001841d065e02fc17c86eb02461f14235412380060be43bd8777049605843e38daf1d2a369ca0997fb024510763df87c331620802150c0030356535c79787710f864ff2042c09d010a000c0a9841d00360a8419782f90eee5d4a150c7bf0542080220ec013010a4a4c7c880bf065e1efc53282a704010e8e0018796860f0aac20e430587460c1c182446b854608021dbce1119ba35921d6c6af2a821842117d50b144608bc89c4307876e0eb41834305860a2852234d1cf1e3503ce54280f31b71119e0018d32883f11c45e84307860e436a1bad0bd062e3d4219ac33506ea09a413196611ba1105e13382632c32135a197c32f200e06aa19ac9ff000606ac37d826704c609a480395411ba1050e342950e81ff004c13394828047026cbe6801f8496000c85d809b0046007c0b5941b2ec1008e00980150285007e173976305bd0066077840a8027119c009801900061bd437387972b2e295c20f84b51e720cd2009c003083e03fc25a8013003e1abc20b846901d9006632980130046007c00c81f3141e008493c8e1a882f107c07f84b50972105a234c5bd175a358220bc6af082d107e01384ad083e119e0138a26885f2034883441f80e6295a20cc5031dbd105e2dd856c866b1bd400f82f90669102e7a98333866606aa204c32925a90cd619a8cf90355100e29c91d30ad50f761ee846917410f765af846b16b10ee69f783d0875f166c7f185c928610ea648e9782874f145428d8644871f031c061806902310de65c0802717b10dd601389f686cf009c4ec435584ce5282189ccfd17da35fc21a8ec4856f0adc09481311edd0ade7d881371df109861308ee722e23a7a14dc6eb26c61502149c3031e1617d47a74291862e0c347ec85f52171))) (q (ReplayFast.packedGroup 6 0x191c3078113031e19a4426884706de480401382b10bc6326463c8b0f189e1adc3fd9387035a264ca6f8c848317062c9fb48d98216183c418872f0baa2364331809f11e6058a46cc72f04c6042c087827d004a23a430788310e46175446c82d702c6091c479c245109e23aec1b836e91d30f1c4c0934e91b3042c0878025040618bc31686290f121b0446c8433269e4ec4308838d11160a7c41787a70e952366317862d0baa4f4c34a87b50e9627ec27e472f8a861cbc0a594330f671ecc4248801804e008464b47b38046213a397c10f0f7e098c397810b0f66044c2ea86c111b22344347855d02c6091c40048d984c61cbc08587b30226175436086810d5a15a40b18801845209144008ead05cd200627e84f70c8a200442748d18d82427c41fc263004a13fc46c47b38baa1b04a6d8761149e121c2b285590c6653da397c5d50e46098c342872f230e027ca6d8a4f0ace13b40b18401048a213a397c5d511be1a543078263107e1ecc37a87571e8a1cbc25c80e10216057241fc5d511be298c34a82630d8220fc320864309720384085815d22ca3af446888e38f6a1d2a468c60f0e461a6434a86850f12098c24a8908907f183c391869504c620fc39787b51e8920fe2ea88df0d321a5434886850d821bb475688d101c2042c066823d087620fc40748df8d2a1a1402288d9809a15b2468c6990d2a1a14131828f004a0b9c468887f27a656b43ce823491a3098c21981a3269d1cbe27e84f711d5092e38385030e5e5c6a0a0c14115ed004e35795c30b9214dca8295c50d7a0d94125801320fd0bfe249835683d30bfc0f440ed85fe03b22ddc2ff0b75193e17f864e919f0bfc88441d385fe074a466c2ff2aa506ae47f81aa82370bfc08d4223844606aa1d7c2ff075d0b9617281aa86ab0d540d545518aa206aa05cc2ff017101d617f807483e30bfc0f846238c4606aa464d76b035515362a681aa8af315e40d5401d803a06aa461d4dd035504f609e81aa8a8315040d548c1966206aa45dc9610355024604881aa91730bfc7ed427185fe09c21abc3570355000e00181aa82b305640d548b185fe2992455c2ff279d22a6b0981aa8f370bfc3cd48a385fe4b5a44ecbcb03550a2617f8288912b0bfc508489385fe3efa444c2ff2afd1e1e17f8786910b0bfc51c487b85fe33a243ac2ff1a4921c617f8a4a90c70bfc72445d385fe174a42ec2ff2765216e17f8918907b0bfc5c3421185fe084222bc457035520ee92081aa835f06bc0d54407880e06aa2c1c583035520d6b1c81aa8827104c0d545018a0206aa419c8f7035520c617f91bc90530bfc7ee4825a56e06aa410c2ff2e01207e17f937290370bfc7e2481985fe350240ac2ff1711204e17f90a090230bfc7f047ff85fe3f8a3fec2ff1a551fe617f95868fef0bfc79c47e385fe37f23f0c2ff29091eb617f8d308f3b0bfc4e247979ade06aa3c9c2ff1c651e4617f8df884730bfc11c42fb85fe0bea059c0b303551e3617f961c89a7134c0d5478ba15e06aa3c0c2ff24c11dae17f8aee8ed30bfcbbe475fa34606aa3a6c2ff25711cc617f945e8e5b0bfca2c472585fe5e5a389c2ff28c11c2658981aa8e0b0bfca6846ff85fe52aa37ed74103551bee17f95e28df30bfcb1d46f785fe252206fc0df03551bd617f8cea8ddf0bfc69446e985fe5612373c2ff27191b6e17f919c8d9b0bfcab846c785fe5072362c2ff2ae91ae617f8dae8d630bfc6d546a585fe1b12350c2ff246d19fe17f91ce8ce70bfc73d457585fe15d2338c2ff1d7119be17f91a88cdb0bfc49c463b85fe25a2313c2ff22fd189617f91588c2f0bfc37b432b865606aa13cc27903550a0e14181aa851f0bfc1474325864a06aa194c329035503ae07581aa864f0c9c0d542f185e206aa071c0e303550a2e17f828a850f0bfc14342f585fe0bd2309c78b0355183e3c981aa8c1b0bfc3cb40f585fe03d213dc27b035517fe3c881aa850b0a140d540e581ca06aa177c2ef035503a607481aa8b87120c91045c18a86008a0f4c6930d1a1a6405e958725ae07a2185c0030356183c18540ed8f0e03b423880bf089116f60158303061236922ddc9a300e916be5c98ade8b532b842078b968b3f000c0d583170646084c7f5442387aa24ec46b84228b373c7c18c8f288b0b16147ac83031e91161618b830d216515f62be85538aa60c5c1818e648afb161418b830d0af9161683583031e96073c785457da16a073c7ec45538aa6399a2abc0030356114c2e14553861a3aca23fc073150e1034550444f861e42da12ec44f04ba440a227c3030632435a185c00905270a4c18b83191ef23e0c2fa8f1485230a446f0429396c20c8c185429185220a4c18542f785ee0c3c1f0d0c3216a203485e425d861e42f2110c62d0c8218fc92441bd8aae2d2a0dcc003036206aa091c777053d008e0da8221109a048c12280230955048e12e884d037a007c5908b772b5e31dc1cf8a5102f231841c1848325524884001925f2f4a007c5908b772b5e31dc1cf8a5102f231841c18483255207dc3fd81230b0232aa0bcd5af03ee06a432d87fb0d6e103c23f844f2746480c44e98a10ce6208440f897502f2240c40a88190e0a0f82009c01303710b9600982e486ab004c1aa4551802648722a6c0130aa104f6009813c87ff004c1ff454180265fca29ac0132ac1) (q (ReplayFast.packedGroup 6 0x227417e40998b8a14dcae2826723064e7c3ff80c5022e5ebc116854c80cb213403286ad004e211c63a8c99156a07dc3fd8481308a227c4ca9387107220743cc9801071e47ba032c027109a0564649884d18ea21340138ab5109a1f9c42380270132322c0328c9901ae07dc3fd96ab308a1204446890f113e4a9c4ca8177270e20e43e686770f3212ec2aa877f0da505662f781590cca21340328027108e193463a8c9919162ad43f381f701ae093cc228c25112e226444d888f22ce242c43c92a702ee13642fb87df077232142d6897928fe20d45d843b98cca0ee454844d989762a448294099909a009c55a85c5233621340138c930b8a056433286d50d0621340328027108e31d464c8c8b03ee035c3fd80fd049e13a44b58c25190a31ac4f392d901324e0402e80fe82b30564013884d04a217148cd8065156a1cec272825123360314939964925b21364334473b89ca0314a18964910761fc489b8b5089cb07bca7981298252139477881371f19139609897d883df2a348178f8f025a3a320acc5c5109a0944013871330fa05643ff8015001a031427580a509ca08ea0acc7130db65e82032c84d00ca05640f792730f7e02420f7c5c503de1ee42cc41ef8f721904316806502b21efc048800d135e53c402185c515f207bc1284669990a322c8298ab51762273482c41598f4e1eca032c0270b8a03c403287130dea1ffc279905b09c9019633480c5023201940ac466981e2009c2e282670b0e19a401f87b9031345340c48ad08cd303c401385c509c9161e16e84e5956a116e09382150cd2116a0acc0f1004e17144238267018a0464b248069273e5ebc0ac94250eae21b409e84e50bd6046403492732c921c7435d852d146213543ec8cc709362f9494e81ef04a21b52272c65d0cca1fc45f2913704a213920acc5c5018a0464034939f2f5e50c493990452c921c7407880270d76099cbdd87a302b213ec85f812306aa626439d938f0d1e14b433286d10562066c40b82130b0e2ec23d1c663094e38fc3d1919a91b31ee42db46758352196c33a931a88b7116c73a48d184f226ba285c4ad0fd6142a45dc3111ce109ce45d812f025a44047f4907521f609cc87a48bb91763e1c7d28faf1f2609cc7d448bb82720c447ca483f907e43f209ace7702623afa093c127026921964328319063e3a62432cec906223a8a41fc31f20e920ce29b878f091d08ee4198317047520ce11d831d1ff91ece79781f130fa011c4c347a78ee21c5c30647a384a21e363f498708eeb1d5c9e64773a23e42b41a290ea8dbb05cc1e6437f8f1a0c9a1becf7d06323d820d7c723035d0bb606286ff0d71001e8d9886506fa0dfc00386dd05d91d1605d806700491ce6016824a8e5f11c422546698cd237bc10a47018e261a6a366ccb719721a6a334cdef169118be32787c30ad9048e39c81228c23184463180a48c23017462e45d5a02e0f5c80c44b7883a5afa249c7db105d11be0f0825888d7149487d8f6321ee2ae4763445f88de11f4636445b826204ac7334127825e049a09ad75d027204d222bc5ab0b422da21eec5ab0b422c42168c3dd08be1c02165c2c705a20b2c83742d185a20b1a094d02f1e4a04a47c7444fa3a61c8430644018bb65b4a1efc175004908de013845a824f37bcbae81271ec1070638e872d0815062e0c590ef0606434a0c5c319089d042e421884e81cf039c0858457048e000c40040e78216175413180e7048a29240af8161046e062a073c1c101ce091ca19863107bd062e2ea810b03ca098c0c582350cde043c4e443df82161754123903b128e1ab411a87b510fe0f7a11bc05f09fd070608582630baa07940e0818b048a091c073c0e7109d062e2ea815f01c2062a0f2c045007e05720e0c10f051606be38e87c68317292456c40e784c6042c0c580e7096e06bc6ad836e835f062c13180e7096e03843d1878511d5062e2ea810b02be09141238800822711241b7410b82161ab42a187b28217062c085800f021e044c00188bb0ebe03a434a85392386102cbd7900109261dca089c18b0216003c08782030bda044c2ea82630d8219bc145856f08061b8438e81470f8e19a4235410f8e460a2c307410b8baa062c131810f09fe042c012804d007e1d7c2b787b5107e14e446f8163048e0914116884f0d9a21120c5c10b021e1754131818b035e009402681e4835f098c0c585d503821f1c3ab871d08020b74085810f001e0a3c07481af045a08da200c10f0216062c436827d04c6009410186c10bda074c436840b028e08ca0e0c18b0226042c08785d504c618440e0886d04fe09f4373802508161e7427387b1053e1074200838d11d21f72273c7572cad07062ea86110316042c08782630c5e1a5c0e082790972009439787570e8a1e9c3ba950309ce0b9a3bac0030ee708b4419884e8e5f062c2ea86110c5e1a5c0e0827b04f2098c2ea861102261ec4085810f01d2210c11bc54d0df90706089810f0baa098c3a6856f03ca1cb40a381c10dc208dc334c8430f6118be2ea88bb0e9a15aa308c10b021e1dd43b988d083171cbc317860f0baa062ca6186fb007e237c0b18247048a08b442787b51089062e3df810b021e098c13e802511d2080c39786290f12183c36088d90ace051c8c094db103a062c47993b110b61844423866891e718c4101823708ba) (ReplayFast.packedGroup 6 0xa3414288250d1e183c2e8856f04521aec43f865d034639348ca833315161b4a146c60f135d04562e88663094e121a089c18d045a089442681250d5a174408983a90d8e045414683fd29ae104c231c2670dd61bcc3b88e0688271b1c33f94d687fb049436393d307fa1a5429c836f0f0a112203ec125004e01f2146c66f021e15ba08ac12507521b1c08a81f1027f1da4a6b4115804e1b44209818d044a08b4089811501f2211c42698cb0ba20ac42f1828d18f22c3c23a86b50cb6314462781ad081e4f6c3e58d6d110205f425d892b0ec204fa209c84d06dd0ea60c68225022a0494483437b88161f84197428d804e0a32089c115024a241c2f3884d0d5a1aec1bd869b0a72044c2f386bb0f590dee09286c70ba219742f3884d0d5a1aec34a856d098a074ca6b80750346110c1b74115831a2134c6581250ba204541bd83a90d8e105c23c836e87531974007939305ab52cca9f4115831a045442681250d5a0b5400883a9008e128c1b743a98a6e1ab42e8933f0ada20c4264887f29ad0b5629b86ad0ba21b1c9e984eb1841063642683a909b214dc09286ad0ba2133c332943300ca104c307889d104a03ac00e9149065e1394bd0887f05aa1ee4268918309e615040c691d708c652cc397850bad8a22fc13644d18bce199435d8591208a14b43a28a312e76475a209c5d100ca136429b95c50d5a104c99f856d29ae21fc2e9878d082e13f2209c5370ba2136403284130ba214dcae286ad0f4a1ed48a48571065e2224394887f09a2174a272c4d90ba214dcae286ad0c1e22748a4832f2f421ca443f87a509a31e3414f44cf8ba21ab442684cf09a24cfa267c84d099e460c31682512865133e05d884d0ba2136429b86ad313249cc3da806504a21b1c267832e89b31744331915109d623642948eff184113463da82511be9133e8cd857888274214a3b43e58a6e1ab430843a9804e0ea4423884d19310ea66b383e50ff60ea21f2c027109a2d921d4c3a9109a31e21d4c4810f420ea441c438f80de00921bcc3c10df10dae3af887f0e110cde7e987cd0fe10ab6426802702b20a3622c8c2482b30a343078159135d06667e98dd1033a05c4a9f41598006066415684c50fe2067401382b1226e0562156c28d0e1202ac0cc85d10006290c013807d082619748cd84cf04a22ec466886bb01d6227419a84b91c9a0a5676b8dc91d35066614a80eb0332211c30785d10d5a15ac29c9149051a1c243e382ad033a351ca1487b08333183c2e886ad0ad61a3c14687090d760ab40cc819d02da19744918e4c855b000c3e6802708250a5630785d10d5a15ac29c868f2292000c521828d0e120cd435d88470cc6251c1c782510eb61ee43aa84a7055a1f343048965238a4cf414a826d06f25b1455a88d300ee0cda14ac003084a0dac52186bb004e2ad4268829507ca3032268c027177a2d02156c003148606743f88fd304da1094515829505460ab4266c027226d0a3635685d123861334307856f0ad645240228be30a721f1c146884711dd13368e188cf0d8a15ba209ca430fe202ac89b807d1db10a565c18ad716fe0a5453b441193861d1203ec07d10b10ee6220880e863f0c7c6d283191b610c7e188831f1c390e3e2928521267a18fc4fa4107817e17443568713020e011c4f6424f991616b4642409980821fc403280270b8a213489b80990c5a18c433286d1273e510417e9201071d0266013884d156a010489b87f100ca17141dc8243033a093c02087f1004e21341dc806504860674506809882b3290c0ac43b9804e213455a8041226e1fc42e29433026e02fca788b50826f3cac82b8137206d0e3e578904a849f309446d8ff71e2e04dc7f64159937a3fd204ccfd31849010603285c50d76099c2f386ab0cba466c121809902b24e7c020824f038e1914287880324761e0c4578785082628c43948d46849f211c0138065109a17143558041156a05649cf865d013210448cd82430bce1aec578953b056e045cacc97af045208b40cb8645088e1ea44b941978b2616641169194808317140ac939f0cba1aac03280990822466c121884d0bce009c42386bb04ce065c12780c5022e5664bd781d3045208b421984ad091e142c322919527621f343f49533078614d4ab784cd008220ec55a838f1d421d445838c870a8e31221c7cba917562b745409280849f171442385990f522394956838e832f171432e86ab04ce260c3f5818f032e351c29a8729049e16621c7c0990b8a466c12186ab109a179c01388470d76099c1c7881111ca093c103886d050a0d946d18ab516860ade15b8f5b1f4204ac870438fa33619742f386bb0b32377c1148645218a045c256424f90221ed44d741598cba1aac0328099082217148cd8243109a009c13386410c7e13cc27584f102b21a543bd858d0a7e2a3c9cb92ad086a0aa412784332dba260c14f424f968e2bc41c7824f124d0e3e173858705bd093e64284fb1ba233cc1c78bb082b313c427986410cba1aac03285c52336179c35d826702b2093c103843b0d3608f41b2859124761c6c369438f8ea23a82127c2fd1d9e1de4acd859682b313ac279864100ca02642e2919b04861aac32e85e70d76099c006801b018a52e42998ad1115e10ec3da86e912aa024204cc5c523361aac1338537020e570cae284d101320ffc3bc83651212))))) (q (q (q (ReplayFast.packedGroup 6 0x17440c6884d319601a403b836f015a4ab40ac82e529ae0b5c3da82ad062e0c347cc90c106ba4262056c5d1031a2134c65806900ee0dbc9568159024a1e1c3cd816b0ba2063442698cb00d201dc1b792ad02b2028c3c486ad0d761e3c092801113da14343ab86150f36357c15585430fee567c9c787b501d608540568e7f1d863b2c7638037049503ae155854301d6041c09790fb2202203416f41079f5a3ea47d387391f4903ae096813906063e72056c303026239ca051c5d1031a213442398cb00d201dc1b792ad02b2081c00881250d5a1aec05181f10ae215ac131887f141a1e1c394874d0bce197410881a308f20d9441684430eae08ac369886b028500460c698cb024a1ab42e8800d01d60044051837b020e15c2008c5d1024a063442698cb00ee03ac101806906de4ab40ac82ab040e004400686ad0d761e3c3c4883105ca010c02280470aba1f3481e84950eae4e3c13980ad02620bc683c8e9885cb049c2a94203801a1e6c9dc803f1062535a0acc125180602ac5a182de81d7183c46080eb02b102b645d8e7480ef01dc034818d109a632c35685d104061ed4056836f255a0b94389856d097613141588027189e2c3c20781ad1ad90b96093812529ae154c44180d5055b0ab418189d4855b3d547a3834b1de902b610187890f1e02b403b8663109a049435685d10d76159c2928521114613b4286836e840702b403b806922a2211c42681250d5a174405186d30ae260bc338898918060bda0fdc02b02270c0c1878e1c815b01dc09286ad0ba21efc3b080a30ae25e3c37781f0814714ec389837a80ef063442698cb00ee0ab444e860f0cc601a409286ad0ba21aec00e88c10226101c3aa875b0406089c05692ad168607ec15b851107160a84192862307921fa4ace80a3093a0b7e7d08ebf025e4382056c6bb0ba21ab40c68847109a632c03486630c1e227403b82ad024a00744608113080e1d54101875b0972125c056878b09ae27ac29c84d4815b1aec35698cb0cc62304101849709720b7c0568841100615443f694711a6e0c94172849d0856436c21690b485cb009c4698421176102b625c83f507f200940cd8387015a25142a883251aa50b7e15283f107ce13bcace86450bd651c2101c4b90a2644f415e86930d2e02b42b5982f0a3a066c64d82a307da200ca384113824a063400e889d108e2134c658077055a183c46084b900d2198c2e887b902264e5c289913d057a3b3c34b848700c260bc0cd820308ea3444158818111a5080e24e842b21be10a485a41138972454433198cb024a1ab435d8227022600945eb848700c20b7c3d88777040645ba16fc6bb0e8219140fd92ad1d9e080e015849d1a760d3c6de41fb9686350a089c0170bda028c8b781fb0a5101de44e860f00d24544331818d108e049435685d10d761d84047801d01d62d8c01284b90bda080c8b787b111e24d02034c18d108e049435685d104520894089860f113a01dc00e80eb00d2198c3b0808f16c600942f689c30f52452499a92a5098e143c4b94069822601dc0c6822d044a08a4034428d8d5a1aec02985790d1e14e40a1c8f10c8901a60a1886d00d1050e0c698cb024a183c07593c3113a26bc16f82f10ec901a60c6884d3196049430780eb2786007435685d104f6050c37e813b15e20414034805313861044b234069908e0634c6581250c1e03ac9e1801d0d5a174435d85e70cba01a48b791d50f62143c8c2413b823a04ea0a1c27b0c1e03ac44e818d319604942e88143051a0c944e188250ade465426e89812a7d050e356844908861a54415882d05ca44943c1857882770ff47698ebf064a0cec75a40eb81d6234208ec8d300f205f2034c5d10c1e1f1c3ae8757024a007444e8847031a2134c6586ad0d760bc4190840b065e354c075886d0276047400b80690a2a34b4a9f8d930286100c22484d506890476092811d0a9a14dc2c9863f07f60d165788345004e117c30d43458ee604e486f413b8c1e049409d4321831a049435685d10d760a3408e800b00d20d142b584dd0bce4614190869b0ef213521a2c68f0a722a3c28a829f0fb24652178c75d05b2019c197828d023904ee75b813b0f5e0a360208052827704ec8938ecb06823ac209dcec11dc20d14755411598f2169c0be40c7804e2ea203bc5d10d5a0634426822d0226183c42398cb07520a34092801d00ee01f406386d101d6033c156889d044a08a407c86bb093a04ec08a93bb1c9a1b4c8b791d52bce1454752804111e1045643b9247031a2134c6581d9004e0ac42bf8b0e818f03ac2f68ccb19ae1d141a08cc280ef1b44092818d0226174442698cb0c1e0ea414682250d5a1aec08a80c70a46156c34d849d00ee332a08ac125031a08941168113109a632c15685d10c1e0ea400e8115051a03ac178874510fa3a9403bc027176201dc587449d86da0762178c12505e218844e14475882610844694413894a2ec2178c1130c1e1744092818d044a08b442398cb055a0ea400e81150d221b44114882f0fae4cd44e14115913a1ab424e82f1105620b44e1811485e32274224844720020bc423a43a9a772229a146c113104a14e42e8860f10ae0634c6582ad113a08b414682630752104c8ca900108eb0e2c08a44138226183c4128539113a0bf419943fd842a2f0473443a982260634c6582ad045a) (q (ReplayFast.packedGroup 6 0x5540a88147207a3f5403e846510921ed43df8ad105d208e4458881301ea0a9405e8d2f04b601fc20f425b800654d42e1844f0b5216bc29285ab134908e642485c0845f124c12d422b826a007c2f48227873e37447408fd2844722cc56942218e2608e450e8625045d08566b38fab14e5084680c830d1e41080e2f6816f111506ce86a81b321a107461e09632837b36546ac85f51b39063631b86330bda0e3a037c62d0c6201ba0c2c72300920a2a08ec003023a04d4ad286f30c9e2424197417d8c9e1cda0a1c7710e4618320a0cf4b06063d6a09dc3031ec503de389872501ee0bd209ac331109a04d2051c771014504d61988143030a05f40c685e9037a54d42218203028204ec0018135024a094c3c9987d2b92159c0e841bd866212a4101418d82fa080c0c2814302760cc4001874d0df6530c00784a90006110ca9a8dd507321a5c317417d840606140a1814102760cc4001832f08161d343f18849095254d40c6818b02fa06f2101c1430662000c0ebc23303ae0c5c18883031ff6530c78e41d7a02a0c341848f1f29863ff20e8c17d186d063619884ab02822ed409a417db12a05f20acc23b0005050e1988003031a1d340ac813b026a0a241b481ad03a21c1414786e10dc61d743c28015017e0aa417381d703c2050a0ebc0030526176418541d18662000c0c68135051205640a0813b024a002c0069273012e01143c2845b0dd60aa420d41ad90620034961418d986e06b41988003026a056409281d1031a05f20e8c331000612a411d41ad82b204ec1988003026a04942558c3702fa179c330818d13d233f441887bf002a0c1c5c5816b09660b820c6cd5f30fa1a240f841858c3a0cc20bec073066105660a08135024a094c198800302b2357c05f87850dc61cb40d841598662000c09a8369028620c400686fb0475050e0018f1f064640ca0a0c021186d04ee198884d066207cc61b4135804e309454e884d109230dc00f802103e60502097c01130f904b631c8220824f1a3c14d41238036105208ec39f0729046e3248c74822b0f4c2d8410787a6186203ac11b00e9041645c88cc8203218c00140eb8fb60ee2059c147316d02b613381228157221400140a38f0a000a03ec185066901e613487d5053d01de2f6879080d35a949f7940d13d1014e342907a80271aac3e68a352c4e46e479782228023004c0138011109a2ad2009c069004e014c0e686ad0ba2213403b8013056206043538481089a033c0fb87fb0b0248ac64889210a6e2f82009c84d004e014c034807703ee28943fd95af18d6004c5944077909a014c0e68077056240ec63a407780d2014c32d86ad109a1adc01385e30bde2d940c091870b8e0dac0be8c7909c601dc627840f035a0c6c90688811242075c28386de80ef61cc1b14069908e213466640638f6a1efc27e93cd0c820412029c84d004e2c3c00895cf156900460c6884d3196009c58785d10022466c423818d109a632c01382b1128e321403c8125199a1fec0c080530c1e018c08a8e8d272a3f22031c6a7030250cc31686ad1bea30848a48799019e12ec9e286de80a7009c0c6884d144a17444238011286618c4c658947190a01e43168629024a1ab435d80d506de081c6c180f900a6074c0568b1f273e20ca029c3e52f55004603b8069031a211c42698cb024a1ab42e880110146183c44e801d0972014c03180ab040e4e5c21e80b3019e01f41f191828167116c4d7407d908e06344268077319601f2055cecf151e51dc2b880cf00fb01f405940638156028c3078063135e033c2e8812500ee211c0c6884d31960f94059c027015b31e4666817d161e619c2d387a1248502ae0c6884d319601dc09285d107ca01f60808c7880c70634c658077024a02ac051827b00c5014e051860f065e04940c6889d002201dc42698cb0ba201f4059886d00a602b4031811d0429018e051886d0da204940c6801d0022227425c860f00ee211cc6585d1014a0b7403193c10da60a346188a3123ad014e092818d01460074307801100ee01a4423884d3196174429b83e52306165c523805307fe1e643d2845d044e11e440e94b30926047413696c523ae234c0bb8c99106e263c923810703a102b6051860f065e17440c6884d319601a403b8011113a049400e807d016602b443684b901d644f415e93972a7e28c48d58c0f15e204ea075c0a30c1e0cbc2e8818d109a632c034807700222274092801d00fa02cc05685e710da1b4420586ad0d76089c09380eb014a1bac37996050a2254e408e826d026a041e1d983a11da103ae2e88847031a2134c6580a30c1e102c197807d10da089c09385e70022227409280b300ee007436884b90d7603ac08387c7298a0a7c27b91851082200c3eb872f092d049e2f386ad0d76005c4b282d519be1f32083c4e70f6103ae16e8c3111e21b4a056c0a310da1b44092818d003a004444e84b90c1e01dc0348847109a632c2e887f1033a02b405282dd00c60a3436940ad815a4ab4578813502720b7a056c11d04da04d41d983b11d0501f605185d1031a2134c65806900ee183c092832f0da202ac03e8215015a04d435d84751cf239d47598ccb069e3a9c2dc89b2815b2d0c09a40a3831a21342e898cb00d201dc1b78207024a1ab40518789015a049c20b883301d620c463c817d147e169c8e440eb8146) (ReplayFast.packedGroup 6 0xfc1408705050e1bec050829305610336349868f0bda02240a680cd00490a062f585e70fea020c45a8003007200fc15285e7060a583c050809f004e0ac41988c1f137a0a046784305810622d40018039007e098c2f385ed08160c14046802505de0c6a182c0030c6618a401c8beb0a420c140ab93ca860b22d401c8beb060a020c1908cf71b3236540de831480730c1c0018038860f18a431983070a4d0cc61988d7b0762391a198c3b3077a35a201cc6290c66148c29387c100710c866b283098426341a01cc6290c66149c01c88b50106179c205830906370c2cb629136861735ec1098d26861317ac38e875506a90c1e3b0878085eb1eec3aa8d528107020c15286330c520bd400188cf0e5a1c74293809f30f90bd602286330c520bd429387612f890bd615282630bd6179c319862917d63774290815301e200acc3e830704f61fcc2f382f5099a0c02183c6330c522fac2908153054a03c401582631bba597417a965d060204d41de833e85eb179c6b283b705e90c162f38d731cba393c1de893486030cf46aa42f59c4a0ef461942f1857e00aa16acd0719fe0d0c67642bf861a0c0c68342a58b9a1a3c31986810c5215ac2b685230a421bd4195427799ee0c5c6c2422f8dee000a0ebc34105e904761868374810f021c001811d01b621240da4141862e3d7a08ec827000503060eb8276810f1ed43df8003023a08bc09d80c1010e0b5415f82a502822134254864f05e204d43f783b31bc10bc60f98003096a20346f086b10c760fccb0582d72d460bc2060c0870952030217ac2f51e790b967af83031e9d0306001822f023a0b5415f814105be21343df864f0c1a1db41728301000616141ea807f01810c06001813b028226044068de0827704ec7a842f18afa2c82172c003088654d4987898107824d3400493ef05210a9616a8003057e0a2c458822f023a000c00582a505ca0bc41a882f586063cfa178c3031ecd0b967aa8d091e8d0b7e0eb8f5c85ab1c8c15fc22f023a17a2156cd07062233ea117c771023a0e8c39187170e3e08ae0018f3b1e6e20340dbc1b7063a0c5c83741b79eb60c44798417181c211940b88dd10269021e08e8003010e1dc4306872302b1064e00184850ded021e4248003010e620403f819282f3000c0db80db0369021e001811d0602000c0bc811d0006193c39182bf051612ac242845d0c1a0ab43e1884904c622c41b298810802058c0af8193036a021c3978389098608ac117902e857f00fc08e80030f86058cc4042ad800604d430b86fb001e4e0c6f084ab2c6a0c1214dc2910011083623880c308e61b741064179803e620208ec00302f261f40a8879d0f6a047469c82d72a4508ae1ee92ef08ad0476001987d02f2054401d889309561efc32788b101ea054c00f881b102601f4244848524225d54aff811d0c62190405487372a82575429041798456000c458987d1a72213402280f5298636cc00f881310921efc3e182e71846091415481f302f106ce0d9830321da43cc40690de8457000c40c88b10c9e0a6cc3e822b216201f214dc77108120a7c021871f01c108ae001987d103635fc2de807d0f86091461184ab02c219cc242823101c2387c115425b85e20c4412d428f879e3fc409a425b857e3a62117c31706063c74443901e83af0c5c1818f4c80fb000c19785e900fa212411781d7116250a42a185690ace09cc011825a84e70654604425b845e075c19787c30bd201f400188b10aba57142b394290f7e40f4424884d0b7a35fc12d85c304a609ca146c2d3138d09ce00187870f26072c144933d058a09ca144c2e10eca197c7564273971e2f3c99e8525151a2a0c2d28a7e84b717a445886ed0dd616f46bf882f10e24602117c32f109201f438f80030b7a17a46bf87f10fda05f43e985690b821fe46cf41d780060cbc424807d0b7a17a46bf81d7045608bc2e0832f000635fc2f485bd00fa21340eb822b045e007c424825b02f332cc1cf8a5116422ddc3fd929902f231dc2e18c6084b70cbc03e884d1092000c6bf85e90b7a075c115822f0e3e183440d881323a617f4302801f0fbe07cc86281cb0c8a138412d87fb0ca607cc359869d0d9201fc1d5893f128654d4a27919908ba19d45aa425b8ca607cc34e88490d92250c03f9535164a319422e8df0845f000cc3e87e90006222427e422b8e3e5504a1091810c9d075e001832f109a01f42de85e91afe1a1c34c822b0ff208bc2b38c0904b6094c0eb425b8e3e1e2403c83c8845f17a4c3e80028457000c19787c3207a1efc424807d0e3e1ed42f48d7f04721834b0281b5045616ac2d080bd0d321a5c343800301ea204c41e81f30076013c31682e90b260a9c6978bb684570cbc03e80030e3e1834b0285e9017a1efc42680f51026206c01d820d05d2170c1538d2f179d01f6197807d0bd2000cc3e87890f1e159c2b488890f7e41a4424884d0b7a35fc7ea822b07a20f2c0bb87f909260d9421c84ab04a607840ee81e308aa0ba4721800909be2f3a115d87d026a089c7e984551c2e2172070c3d11fa604d203ec22b07a208ac426801f000616f42f48d7f065e010c03e84a9079621243da87bf01c222c4327881f045e56941f381f305c2080420f422f890657fc2c440e181c21e241178439086e460203ec4ab0bd2010c115884d003e000c2de8d7f065e))) (q (ReplayFast.packedGroup 6 0x1a440018e251c16381470e83b3064e00ac225842d183631ac11b886d11c22e942028006806f382c01b80050cde1dfc02685e727de098c2f6862903f6016468380398ac202fc0128761011d00de3bf802700061a4400286931c0a00dc1bb83250056112c05b40379c4a00c64068e18800b1a4c34882a500720e7c00283c10062000c4368037015a01447088e050206153c68383250056112c2168c6b174a08dc202800711c101461528039000a0f04018886d006e02b40018051064a00ac0ec8003059e0b342528c8b010638ac7178ccf0a92147c7164051894a1dfc6458bb1059e0b340578d171c9e336c28f8050815f15242a78d191a3a147c65b40ad8006382c71b8e29010600ac1928d0f0a9e040a041c0030d261a44175842d089641246354037807200c44368003000a0f0431a8637006e0fe4041802b064e387472084a517620b3c1668e57069a339a041c6350c6e00e400283c1006e0fe41e9803110da0f1c024839f09f2098c17580cd015a3904195808304de02ba066ce251c22381470e8711085a0cac0038d0711f200cc25f854b0f863852056c6910d2600e400283c105d6112c01b803110da000c25280ad019a38bc1678bb0819b18d431b83f90e7e471c17a40ad894a000c05b4037807200c4001800507821a4c34880ad0056112c01b832b1c3a390471884a5016f10b463540ad807200c44368003000a0f041938e1d1c8238c425280ad11ba375a056c6330c52344c3e48526810718cc31485270a4203340308dcd1b1900de13182a5007200141e0803110da00dc17583330c6618a468987c30a4100de0018037010602b4385841281071a4434982eb0896382c71e8e291b8a10b415c8ba4806f0bac199800304de00dc28f8083015e382a041c0ad0672020c67f40adb0be186a041c6910d260bac22584a5067237046e58dcf085a152c6334037855e000c01b86910d260bac225842d004e2e7461d985f07ae0b3466140379c0a1d9c6e040318062001401b818500b7016469083191a0d00de31a8629000a00dc31985210a4e00c415f802b009217b4b0382d701fe0b5402c80df04e9016618b83231c3900de00280490e3a1d841454031800a012415282630c6618a401881fb01e202fc15a814902a6063429382d90ddd00c600282a50c6618a401885270a42346c0a980f1310100c600287610309001601c82a50d261a4431986350c6e18a404187270786001401b852722da016c02c828710ea00ac22581fb1c16381416c80870b6610b41fc80311605016e01c8003010618dc01b916d000a0f0c349869100b20a1c015844b1c1638142d9842d004e2c0a02cc005064100de00280371aca0164195830880b3020c00280370e4e18cc31a862910f61bd416b85211b7a1edc710874b04ea0d440154037800a00dc70e81fb06460a1c6834037800a00dc0158287064100de27c8039010600141e1839f04c6178412f80ad1bba382c6b28cb51c22381470e8d3b02ce00dc257842d0e1a02dcbf388b7118e46b4429893b0702130425f805b00b20f643e785f30be21514107867c815b0bac20540058072020c1e182630d261a442f680dd015a00ac22580051bba0534089886d01120a0428f80390056044c00183c3054a0bfc2168e2b1c6234fc7168e290a9204c42528ab285ff00e4015811310da000c34886930786112c15282ff094a38dc71d8d431c82152455442ff973a0db45534281829a044c1318ddd05020cf46a6428185020bd619e8d3e8503000c31986350c6e18a42168281067a3512140c4a5059e2e720a6c3030655001634886930072020c1e180ad089600ac06e8029054a179c31a86371a16343c678840b057e10b4252808710da31a45ce818105020b3c58183f91a3a023400240ad81ba00e401480830e4e18cc31a8629050e343c67880ad1a4209d419397db10f6148416b80df8f6e1d2a056cd17006e00e427c85eb0c6618a418c870d10da037c2908d19015a152469184bf11fa2e7a06fc3190006129428f8d1d059e176c2eb8baf19ee008412b40dd807200a434986910d1e18cc31b86810c52149c291916d01ba0a1c6878cf10d9a0b3425281cf0f82348418c800310da2b7206ec6910d2600e404183c3089600ac31b916d00521a3c340830310da03746858d0f19e21b3421682cd039e2b6a06ec02b0606020c31486330a46149c393826306560bd2041c08301ba0a1c0158e2500720c0c195828504c618cc314814d01060374143802b1c4a098c6ee83008107037414382a509f2037c1db8d651c222f5401b890110de020c0fd987d1a72049415a82ab013e05246658b2b1a75020e0018082856b098c2f686330c52148c29086f50111037e06e828700560c0c06f4287854a36ca06fc0dd008a00e413185ed06560c944368285050e022406f851f0bae0ad403081691106018434880030bd617b431a884f108a0f3472d83e704ae0bfc1ce42b58c6618d43de874b1aa5037e348868f0bd618cc3148521094e1ee43be40898112037a143c6330c52053629382f50a45037601c80dd054a021c185814d01050a060148d0f059e0ad468e8a6b19fd05361db80290299037601c85e701ba000c013830b192605342f38027192600a41db40dd8bce0c2c06e80090105037606e8323029b33c42fa8d168107179c0138c928073179c04188b50072) (q (ReplayFast.packedGroup 6 0x21249c780eb0d5e1eb203bc0370faa000c046809509560c4c6af807d091a1214baa808f00ed02560dc808d806e000c04a808730fa204c3b5832f02a2023405f886501ea011c05a80b90592149428480b1177502e601b84a9012a021c001987d1092051c122884d211a1dac38c87b9238a06d4001808d065e068438983830b2e02e42d0810796e211ec62b40b9820e318205ac26905d21d748c991c503420bcc0b54095806e1f540018095065e2fb418f80bf0172110421f87850a7202d205cc09508ce0cba05ac6e30d361abc3f64095806e1f5400185690ace158c04a8ec51afe01f42de82450f260e7405a918108062124b0440b583e63b1403e824500063f5405e88a30f7e092400180b905d20a345e7409580060254089820700f902562b38569006e1c7c25480032f4601e43df884d271e50a405a827302ca0f141c180952a52182c03e8fd520d218c4122879b05120a3401085a881e3357c0d840959d8a11048c040378216021c00180950bce1abc01b84a901e21b0412281410bd2159cafb80430ff248a4363869926ed050601b80f10952042c04380950d5e000c0898141245218c40bf40f1812a042c03e80f10283000c08980870d5e179c2b3855919fa1a6c220822e81e301f4001814d012a042c04386af245218ac001807d0ee2179c3d640378216021c04a86af0bce0504001803700fa1dc407892290c5612ac0a984350fb60bea078c567047500de04386af000600dc0c98220806f1b0404386af0bce09a400185e90aba159c2b195f7245218c482a92592b4612ac37686f30fb612341da8037046214c40b087b126fa548a04ac141109a042c001809501e212ac1138d5f00fa3f542448167030a0e34b3883d081e3056404ac141109a042c04380f11abe02541e88d370096052204ac003036e00240ce8fd3030a07cc57a8181012a17920c2c07308c105fe3b4823c81e30504001807d0bd2091411387932ce203c20b3c48509120e5a0a9c4ab086a02ac1cb41418216021c0a085690aca0526bb6822a8283000c0a085e90292053622087248293042c0a085e90ee2000c67e80290f5905060858d5f010e158c2b38141000635fc03e85bd0806369c88684932301050600f80030d0e044c03e85e9048207a2089c6990d1a1a4c343843f05f5042e19781a1087e11044f480bf00060c7c5f680e100862174339801f1a6e1abc38040f187a204d206eca3301b903a601f86fa81c7208c63540df9116113a06ec7f114d252dc66c8ac2819b13cc23840b78586448a044c5a3011102c614682ca815f009c5d740ad81ae1aa43ca8de5097a19e2047c76d105d023641f831906224252044c6a901ae2c9c5308177121e35e2041c14105c9018633296a280a30114455403986b20f2409a403780861fe43578ed4806b0f2c09a4031ab3e51c2014c2ad062e0c746d24007804e2892002c007134218cc31480290a5200142f393ef0e52098c34785eb0c6a1a04018866f00a20b5c01b8a0d08c615c4471829e8063001c00287290bd6179c8cb86330c5200a4294804d27de098c34986910bda18d431b8003006a37740448a0d0a82038c225808d03fe0044203861f04b2125c66682350942266c6c84029800e179c00293ef0b96173c28c85610c6e00c41e3916d0072000c0144039800a179c9f785610abe016a018c0050bda22f4002874d0006179c9f785cb0b9e14642b0863722da00a612c8d59042633da003c083005200c431a80070d0200e400185e7000a4fbc131868f0bda18dc28c85710a8201841fd80110216101a041c031000e00e46f98034807300142f393ef0cde01440fd80050bce4fbc3478681141a5da2003c029000e001401c874d006e01661c186f6807300142f3860f27dd00c601480070bce00149f782630bd617b431495c1006207441cd96a3007209bc047800310da020c280805900561cfc23a82ae811f001433780370eb209d201cc007005200c40028377145e00e202cce0b0b66234a01cc0050eaa1ca413187b91aa500c600283830ec2470a014c0070bce001431b975b078200c4ae0916d0072000c436808f0bce001443680030c6e57048b6802900b223145a18d0e80b300142f393ef10da145c02c408f9c1616cc5718aff080a2c3a02cc6810d1e06ac0018b4300b1020e192832706ed00e600280310ec219ba01bc5e7005607ec46282be8063001cbad83c1000a18dc018866f2d3a00e470585e7063200dc4628e4080b33634008825880a318cc31485cf2cc900e62f382b10bce5b0c01c8073084e06040bf4039989e103c5874031800e5d6c001886d0062009c627840d176100c62f3800527de17b42f58007073a5d6c1e08425073e08dc473885f1c16150c2f380291a1e231436c80b0800f001c348803100061a4c7148035064a00ac2258027016d00d62f3800527de1a3c34088c8800f179c00293ef00621a3c34088c90bce00149f786910062000c003804d0d2617b42b0832501d200ac22584a5156a31ac228842d04da38b41e68139033600d46674031800e00e418c8030807300143a683cd0cde01342f393ef0bda18cc31488c50abe0afc01582750eb214a4050819a806f0c5c6874031800a19bc02685e727de098c2f6862903f6016401c8d20800f001401b80070cde179c7128e0b1c3a231415f802b04ea1d6401840078d26) (ReplayFast.packedGroup 6 0x1c7c306801100fa018c08782e9004202ba087c6b1005a17a43b8871f0c1a0044237823a80fb1ac401685e90ee201f404e959f0f0901f6358802d0bd21dc438f860d0ed2524a031c257047500b63588d5f1afe16f408a81130e3e18342b380110f6a1efc3e19429271e0f14300811f0d32018c0878805109e5824016807c80c71c7c08a860d0d621e1c08e8062821f063c0ca86f10b7a35fc021843309fe02ec09487491d5a14849f09629038e01f408741299faa16f43a582e10c8204b45a1903900fa12a411e411f8de21c7c08a860d0ad2010c358918122521fe40b7811d004a018e27a86f10dda004438f938f109e180420e864500d6018a08ac71f0de61db43c487fd0c0a1fb2089cd5f0f7e1ac408a8889023a044a08ac71f0c1a15a43588d5f0b7a35fc14f87d30ff2045408ec07d0237091400041158d621c7c306829f0f7e00443da884f07760dbc24895ff0546009c1008bb082270994c5e820106cd043e12b90388217066ca3840d181a2327201acdd1006903de133859315a213cc07f40f185960a52075c7412c55039e63a8ccd004e324c5dc8b0e81bf28ac14f40c380361c4c07b862504121a6a060c5db0a46057402680fe817b438418190ca817302e476e91170a0e446a05cc0b91db6142488c40b98a0a106205ac0b5140a0c8c4ea40b5940e2702058c3190646399a055c319061e3f62051c40b065e011438281c100a90256197840b10ea1bbc3938054811f0c0c75d40819fbe0c0c7f5405585ee0c6417c4033823a04ea016c48508850006424802d0006023c00080bf0fc217046d9402d811e000407880028003000c11980870a86023c2b18567005640e469c82ab095600cc181901f203a00047438139005a141402a900905b240843838739088a40942bb8843231d015601680550baa02044338869115a23ec14b86d7097d000615582dd05ae408480487070a061ccc2ea875312b2256c45688fb00020a5a019c0030466023c69c82ab010e150c2b18567205a40bc3df87b5206240d439c80331d11023e001808f012a0c5c1869014812b620c78f408f800609dc59c808f00fe021c0808095109a1f0c05586af014603140948073158902ae21d84aa812b000c37b807e811f000c03f808d8472021a03fc07f20660c5c794407f8646166a03bc05d05cd018e3df87b52cde13f2015c02b02e600dc002804504d202f40128003010e08e43c3402b800a000c01b808700ee0de42b495f70ace1574a618d3904d201fc1c183851d8a018c004802b0d36474c424885a80c73b1404385692bee159c0018063002a0a643c384cb0119018e35e86bb0d82000c27f8b8f001207cc03184530cb101fe424807e805700ac18183b680ff01fc04380050ac600dca61808f0f6a5cc2047c003102a011413480bb0d8e009407381470712563203fc0370006021c00280451a7201fc05d879d0d8e039caef808d8f7e0b9a03fc0370006021c03b80051abe0de42b495f70012159c3df806300fe1ed40028003006e021c03b83790ad257dc2b3855d0f120234254800303660d1c1a9835f2181023600484ab037a0854360848509261a6a031c06306063ebc7d285f51f0d018e7cd8f9f0bea3e12019c2d708d9001600284a9000600dc019866f009a021c2af808d078201dc42487bf109a1ed403180ab0716023c43f8401012a064c35c81290aad023e05587db011a0e2c2f58003006e021c03b8033000a1efc254856509620bec0478de08157000c01b808700ee02341e08033009a19bc00287bf0f6a018c055809589520252055c435016902560018de10006023e489880d0421018e04387890abe15642b2826900060e1c05583e707d20fac27e8d0505e20b9c3a583a70c5a48c49e94005800600dc019866f011a021c1348005070e018a02cc11b0b6a5f0c5904005806e02342558003006619bc043855f0aca150c42487bf109a1ed43c48059002a006c00284932e5a0e7437687d9045e341406f820501865cc415482e703ce008c1294005806e023401988490f7e21343da80590006021c1e0807704d20e2c27e800500ff17040434005810e1e2413485650abe082c41984ab000615640029743023e36dc047857d00fe071423e81c8811f19bc16b807f011e0f8418b81d6811f0c0c1868fd6800b082c001866f01d60ed4918887f000a13b439889570a51016604384ab000619bc026826900b20e2c1c484fd004a13d414e874b05ce190c04584cb00ba4e5c129405980060dfc02c807f81820b7a02cc07f022a3182019c037010e023405883c1000601dc00482910f86016401987130ad9016602c8002806700dc04683c10006021c03b80b100120a4404a80b5086a023401b83c10006021c03b80b100120a4404a80b504d21c8c3b8829f0f861a0cae28113106212ac001800905221ed43e1884d10921efc0438015001a03140878033048a36dc9cb8b1d0c62190429080a508b652fc534821717fe023a019c2ab0a86008c2a180b9042a00ca05cc0090006046c7d580b90bea3e9418b8efc81733e1c18b8eee80673ed47db8f051f7a3ee4019824a816b0e7400d837e81631abc4cc4095811a0e2c117408fa2622b12046c087006e000c03b86fb31261be43a6829b035a000a03bc6b10faa0f0c3fa874d075900de001803700ee17a44f4802919fa1dc4043871f00f2)))) (q (q (ReplayFast.packedGroup 6 0x2bc0008009000a27a40aa8003063e0cbc00a80bf010a0594004801f000600dc94e9195079219cc2b595d5018659c2002c003006e00e400280348043046c0044015815e021409a80010012007c0018037253a46540878dd106b227a40ce8607260e1a82004c003001200dc01c8035000a27a402181f0801702bc2214009909a02140018015015e002439389810516003400582070dfd002e00a800300121c9c145800b109a02140578981253a21ec358812d000219bc12982731cde4fc49c7866b054e0acc3b187c519750026426812d015e0214131800300420024342929d01da00a2004c84d002a04b405780850002000c3378009020a2fdc91484432a7a094c31882ed0479002600480af109a000c00a866f00420a2c391871d009201340178292809b000438e8723010a005400183c103c2110c506804d112a497a026c0031ee2005423f866b06e2013411f4049802a000c010828b0e461b9437180490052102c018878480931c743918003005f283402a4021808a012401483cc802b02bc0c18003002a2834221812d096a189c022827f04c603b41b28003088600ac3ab8054802b2124426812d04fe0214036882b0d3200a422184b5073e109401080010556000c03e86b10fda17bc12981cd005e1ed43e182ed002a023418b8f7f1eea3c0c098832c811b3eb487890ff065a04ac7b3402f8006127c7b88077011a028419190dd005e3faa050cf5908463c32017c3d5005d0236001831900060c5c78a8f6d07aa14ac46b893a80fb04b413f808504c601b41b2875700521a2c348802100020f3412981e32e76077475640218002000c1248241010a00a4a9e844305da00041248085025a12d401080010492090400187b501563dc2010c001049202149cb86430c8204b4120826304fe01b41b284b5009600543df87c30e960b5c22d821714d2103c88790e7068e3eca00ac015011a012a00ac04b010a00a4221812d00061f0c94e808700fa01b43bc8785002a1a64176882b0142369c01884c52792116c0108ac48143012c0428029088604b413f80030f86098c03683650d320bb43bc8785074a207425a80a108b60b5c06a82151de60d6c77d40a194e62a8c6518ac8809704b413f808504c601b41b280290886000c34c82ed0ef21e141d2812d010a01b40018f710052110c3bc8785253a12d402580b130aa2a6405040b1825a12ac03b80031ee20214014844300da1de43c280150d164a7434880c30d320bb425a80b11b4e02aa058c00303960774196859f1ace040203bc11d0005012e096827f010a098c03683650eae1f1c25580290886000c34c82ed232a4a7413e9397009601dc16b80b4809702140148443000601b434c82ed272e04b47b8827f04c60d943458691095612d405082530bbe012cb4e8ead2e750286001801f036a036c08a808b8226041c05094d916aa3194037c1f70b0101b609684ab005202148ca929d088612d413e827f04c6000ca868447200207d4349868d041611c404586db0f5a20c437586f31ee204e403782e700ce01ac03682710f8e202c2ce86450c8e01dc025801f036a036c089897b02ee04ec050831920d62bfa025c04b04a501dea49857316c6094c49b84dc80df0b64001812d010a00a4223820b088620c47b8929d0d261a343d686f304c609fc255950d200209f4238808b0db6465425a80770f8a1d8408f857109b602c413985bb2a7a01bc0da80f902260f74572845681631d84042812d096a09f4014800300e6042c0bc80d1003e0cb408a408b8996022c129407781ee13cc3e289df075e01da055c0210225013616980b0805300a4015840b025a0f0c1e080850712000c055801f1b4e2fdc330866f009a068c918927f1b02209c10a80ff02033bdc18c8f00815704b404288490056000c7b880af00020e0c089802104a6008c06d811501420aec5aa40a18ca600842078ad51bb62c92014c003025a00ac2058001078202141c1838b04c602ac25d866f009a1ca49f784dd16c61d843bb857505ce04040508253163a0024039802903022c8209dc11506923d9209cc00302723d9c18c8f8082730c8c18b9104825b000c094c459026902ae0018009232e0a4a047c0ab011e3b22055c30f06323aca040c0ab010102c60588ec8823f047c191837c823f43f418b8f7c823b047408a40c7818e0c3c18190e4823b0c8c18b90ee822b3d7418c8f72822731842078b20821f0d640028dd0820311a4b1e40c7a16a0c6486640af89520002031c84d02f5012e33385de805b00440a1402980421a9c2fc892910c22c840ea8c60800b1c7c358802d082e17a467e80290ee2183403180af018e0404002843b09564e3c3f687c30f7e1ed403e83650a1a1f4431e804b040616dc5eb819b03ce46ba002c02d00c6031c002800109524a72063c6b1005a1bdc2f4407d8f8604042b640638d6200b42f487710e3e18340148cfd0f86018c27c863d1bd2043c358802d0f7e06dc79b807d05d20a340ec40638d6200b42f487710f861c7c306802919fa018c31e8de9018e043e30287ac818f018c01686b10f7e3cdc0db807d05d20a34063407d8d6200b42f487c3021e1da4418815f03c2567a031c0af00fa043c01686b10f7e3cdc0db828d00c502be358802d0bd21dc43e1871f0c1a00a467e86070c0a37a43d640638d6200b42f487710f7e) (q (ReplayFast.packedGroup 6 0x2c20b87b50012171435d95c50b26165c31686410c7e18cc00e85ff00660d9428588c310da020a019c5c52b8a002c20b87b50b2e0074269859309e618cc31f86410c5a002442386bb00660c9c01b8083805247941594037800221b413c850b006e11c41c88393089214d424d405387161cba01bc7dd0e5e014caa887f080671ed42e285972b8a002401c80328043009c96c802f0b8a008401b40398556471c69740379e6a3b947358ec31dc63a743a8874f033d008601392d9005e17147848021006e1d443a7850921ea3ddc8478133224500de2e292d9005e009c7848021212243dc161803385d200a2010c5050a0e43ec7bd909302661c5405b401d8022171400492d90016006c30687230e421da4010401b805e1dc430985e9006646e42a985070105002e3da800925b2171400886150016357c010804514fa1dbc40f859680171ed42e2801d0b261a0c004832b0036002c05d8329002200e426980370daa051c0598de3280a07e439b828f02321a5c34a8229045a049c224839c806f00240678036810b0b4405c403780021b4496c803700c6171c03e40378da2199432e802f0b8a004401b40398f6a171400e85930d2e1a3c34180090656006c00583290bfe00e402cc6d105d2016201dc19d00750166162802880770cdc09a4039800202ec00886bb0daa051c0598de3280a00ec322822904a206fc01c8d9f2b92038201dc0010dda0efc3ec82a10a150076004832b0c6618fc320862d05d2007201bc027056213a4016401d8d7600a48f28d2e8017171400492d90f6a16642cb8af90d0614fc005401b84ca555469789e280170cac017800b049a000417480290ea203c416384751d8d002e316832b0bfe0044a0291210072367c8e280e080131714008800900761ed4005801b2b8e378c00e8ad080371714097800b828a054457c40098012006c193803f0f6a17fc01b85c50022002c02c9475014a4f0c279859880b30044355865d00b225545a34059800217148cd82510cba1aac95e94130d962154112869510da1124285400b803600fc20b87b50b8a0044005919b0d56077c0f08c7f23ae3604a0989810d2e14fc1ef400b80361ed400485ff006e00441609475004e171420b803f00b221b4031803d03c2002a02cc0a700ba0622005c011001604d201ec001007e2be402e80a710da44dc3f881368037105c3da80090bfe00dc03185c500221aec2f480270036466c57c947500ba464482d92010132016433281bb2d9a279c34085350e0600f404b90810051016601782c105622dcc016401b8bd2105c3da80090bfe184c01b86d10d9e006c01e91dd1b3e0262016c0011915006e2e2801b00ba2544acc919101fe123c34a90010131006e2e292bd0b32165c2798a8f014a602c03240098b8a00243da86d10d9e105c016801b29ad00b620b85c500221aec391803f01d200b430682f10ede18849cf91d30b2e2554279822502fa0832004c5c50f6a2be40048723027d00262e287b5006e018c008919b02fa04dc30687710066002440680bc806f00042e280110b8e1ed401b872300b218343b78597029601f610d8c7480b300dc39184170f6a184c0138001007e171c42385c50d7602145df821b02961b44b358bdf0b32165c75e829f0c8218fc319853f00fa282424c886d07f6016409a40858002171c63a40378002105c3da85c70b8a17a40138771003617fc01b814b0fc900de2f48027082e171c2e280372cd62f7c2cb86d1049a0a7c0658a8f00fa024c0148a7b040101f6000802f0cae17142cb86950b3213cc31984e10c7e211c00886bb15a228242a6839308ba126c03e813518ea02060008c83161d01f600096dd05621f9c2c1892100ee330463a81a9161d006e3b887850ed2003400d8ad080ef00046664075800205ea039c2652c5211dc8f2406d89320b440c5405980020dca010c0210a4a00ba02ac4770935013e2d281a6809b50e4069404b83fa379a024c20703b5010e000821a806f576c4f440359d2a42fc39f871d053d00c64238022805f009c0008c8480570604056402980020762011c0011001008681e90690a12096a00fc001109d00560008d1e801700040138c8b20a6324c06b81871e2500262ce80630022102ca6b81af0c1a188401380058002093a001cbbd000302bc0018543109a021400280010052110c131800900161c8c3b884b70045002e4268085000a0004014929d0012000c8ca928480072124043800100ee21340428021000a04b4005802908864a7400180f3002a0a2c43d86a5105219b4b0082b3009e3a5200ac00b0012213404280211092021c000807701e60014096802908864a7400f80030dc61b9438e88950f0a0acc01889330cbe01d2005c8490016021c0008009109a001409684ab00ee000c7b8985504fe021425a8029232a110c131804b00da15d4373836505ce1d0c0ab8595109a002400f808a801721340028001010e21243dc804a800300140008db30a86212401180088003002c00180950016000c0518003001600144268085015e110c4c09535001200040a3815502a20084022826324420e241e0838b04fe02040158ad10f8e1d5c00a8365053e5dccb7e402b800600144268085015e110c4c087b900a9002e42680850056002a00ac84d0012007c001801500b201cc1114015818e073c0474005909a) (ReplayFast.packedGroup 6 0x13cc15e806480330064004800f000a17143e387a90f4a003413180110b8e00cc205815d02be1e14389809b013e1b44105848f237216ec13f8020806722840fd81e504c61aec094882104fe0d9200cc009001e00142e287c70022006404988a1006600bc014875104b9024e3d280050b8a102c0ae815f10221e1412684eb12650066004800f000a17143e387a500c60064205845b10221e1427597dc803304bc004c00f000a17143e3800d002200242e3980b255a018c00c802901262d5c15b82b30066316a00cc00d0012081c2e3800f000a17143e387a90f4a098c00886bb04f621b413c8495013214fc00c40018002038a003c001000d024e0008b42811f000464c408d80020dba045c00102b5021e0008c78810b00045794083800231d203ec00120a501ee00087e480f300043f3406d8002142a033c0011e59017e000825480b3000462740558002325a029c001161d01060008c24807b00045b2403b8002126a01cc00118d5002600780050b8a1f1c3d2800d04c600e413d827900121654066848e8013000401d800d001e00142e287c70f52098c01c813d0bd609ec1b2827910da1e9442380110d761a5c29f858b0012009c450803d0fe244dc515849b088e15341c987d9008219143688ad9026e018a020c05f00d60b9a01ec00104c6331c5188079230a01548ca403b800200e400792d9013e380c06c82508073000400780050b8a1f1c3d487a5001a098c4238011007213ac33193810a424fbc39491c3053e21cc1c5849b232900e600780050b8a1f1c006803900760934b66403b8002211c01d87a90f4a098c2e286bb003a1a7c142967d06ca0a7c3478697071600248ca88a10936057c28786d113e900ee00085c503ca1ea43d28263108e05740b088a1049a00741428365053e339402986972cf900e6017800f007200ec3a880288077018c0178013005100e60028011007e5f74077803580ca102a009c07b0bf5003600785c5000a211c00886bb0f8e1e943d480130816239417e8a8f0dd218b431984f309d6003406486d50d365824b1b8cc7006a17142e3824300c6029422d4035800a102c2e2806502ba0934054886d0041004e0008005108e0044517801330fa171c03640138002003c4238011002600cc01791b900521d4401a8c5b0b8e054424c82d1209d00d600085c5108e00d42e38499010900d600080290022018cadb81028067011496c8e031dd205440774013800221b4285400f8b8a00440078013005614fc0198063006a0b740a7845a806b1c743b188ed0e7a1662019c001002600ac29e86970d2a1a3c008800f0e3a171413188470d76171c5ef876305ba07940ae8db310420a7c43680090a1500ae2e2941e80271ee4000800f0b8a004c031802b0066009c062803523361b54b66862d273e1e14bd7806501324804436803d168628ca01ac0330026003c2e286bb00ca02641128117045a00d434a8713151e0a0c8008356806b1c74ae285930ec618cc0e9886c806700ac002840a8057004c008801b808a5572009c0010b8e004c0a3807c802f011407a4013800200142e281110b8e098c007801700221c7442386bb0816006c5f581630da2093400e875700425544663801301fe5084518960500f211cc0918d0d2f5d00860008135108e039a00ec001026a004427d80e680370004086811104c6005c38e801b266e1d8c74a88292b8a5ebc14186950d2e03fc1c4851b1a19006e454827d00b61c4c06180f6801f1c742e28263000a00443108755094e1d8427586631c061ee42c985990a7e006c2058a8f003a052c08880c10b7e003c1c98431085e470a00ec7b90b8a13ac2c980050022188413184a71c06166429f801b08162a3c03280990716065a00dc045028e03ba00bc2d9006900163df8004801716b401540098002112c22483910935001600080110b8a002496c800b00361ed4423801d0d1e1a5434b853f000a1c8c3068327002e1bb42788599006600844368775026a142c452844b0892449424d85c7119608b457880dc804300043a385c509e216645e280210a16112c1f38448804300042e2884725b200bc00891b90b322f14014875100ce105c35d82830042070c669838507ee191439784990da2171c031846b08ea28ca00bc0050022171400492d90016006c391860d064e007429f86970d2a105c3da84d3002e00ce17382b30051005e019886d0506008400b82a707b64eaa019c0010a160a841c88393004209e4bbf4021804a019c5684005803a14fc34a868f0d0600442e2800925b2002c00d88470d7617a43c288510bfe001404c816302ba093436880212a8250a48e28033232900860088cc72d4a00ea002c009006e007434186bb0d1e002c2f4869510a217143da800509e2166401082e9178900862e284f10b321a54347884700920e0c032919502c61b4401040379a5e0b8c0144021800213c4116849b10124d8c1f7874a800b007434186bb0d1e002c2f4869510a214fc00885c500124b6400d8785082e1ed442384d30716465402c86d50066057402096a5000a0082019c001006500160008683108e171435d86d5000a00ce11680331006126a002c0010bd2009c96c802f0b8a00440ae859900c601942798243255a0ac400282a9097a09841718baa80670004347858d007208b4322802909360fbc171401d8002))) (q (ReplayFast.packedGroup 6 0x466493b8059001e009c4238023010607dc02a86a3000e00bc32886c9127e466493b80590012212cbc687990116021c084804e800f001c22e8027001201044238023010607dc02a894f15d624fc8d3919924ee087410f8059034a04244039593010d001e0138009109601044238023010607dc02a86bf000e5ddc4a78aeb00a624fc8d39199122e179c93b8059100e5e340df92130f32564c270808727ca01340164009804e211c011808300aa002402f805315ca03f403d80748013009c00a8059100e00244238023010601540038905259200e44a7893f2332004c00b945d00ea021c07c80fb05b5005642380270046020c0fb927b00a9002642380270046020c0fb80550d4600bc32886c9127e4664004927700b10026013884700aa1a8c01786510d9224fc8cc80230106002403a8013804e516c07e803915ca4b24029400f908e009c011808303ee117410f80fd001201d2006c94723365a12004c009108e5aec043805500461a8c01e81f7001a004a004c009108e021c01185c9007a00640078543002a01b401e805500f6019c00d8661032a46e4b5180e10c0631fa00dc0670cc2065413996a30d06052cb3140158072015401784530b56150c01191a700fa01a4a968e5926be414487a81350fbe05dc109883507a23ddc888802904d600541668e9e801300c401c81fd007a006c016801100aa194c3518009002e45a4017401b807a211c006c6a900aa194c0064019805a004402a80390012114c3cb4017a09a00e2009c2192d765a9c01680870f320424004804f005d003e3d5941309d61a3c9098084801b57a449f8941122e168408493d726a24f9c2bd4009807a1b0c04286bf000e199c04e804d234e1a8c32986c915d6250409a916725925a8c0bb85f9011a12ec3af4005800a0024006800f00c600644f4400f801e00bc092800d001200142e2801113d2198c27597d30ca9003e27c8125001a00240028011001e004c00b8c5b13d1005e04b809080270024002812f13d1003e27c812530a227a2006c017005e003c0138009000a004400686470cca0ac44f480cf0036018c2e38083005a014c03e81f711a90036009800d0c6618fc32080090d761ee401b82e923c90036002800913d2004c2e2800d1022008407285c7003a211c3d488e505de1e9400782670d761ee401b802500561fc439580de80571ee4174838309161a3c8ca83f100e5009601d93ff05521654035868f232a03ac3224021800a00244f48013002207e43dc803705d205a200ec017001e00440344017801e002400285c5002213ac33185bf1c7e011c4f44013801e003400485c50022004c04c8017005e198c2df91fd0eb653344a24017801a005c00785c5004e004c03280330562018c008800a802f003400980650132018c007802704ce171400886830b26165ca09862d09e6031401786cf002e006e158800b805a002c029401783d65c0c0c880248027004c36780208027002400285c500261a542e3802700f600142e2800d0012004c38989e901ca033cadc8a8f0d2e171c007802704ce004412681470b322b4432081710fe2464c800817508ba05dc041805300ae1132009c5930b2e18b436a814713d1003e00480050b8a00448cd865d001e16fc8fe87b9257a27a40a3955e801f002400289e90b8a1aac32e919b001a009c1338011017e548451a80f5016644845ef85c72656003c3dc871b005616645688a8f09e6063c2a6813508ba0204041400f8b8a004400680bf146a448499585c7004e099c0048005108e1f1c01b800f2a0a10cc09a808f01061204040400f817e3b3c00885c5233628d4890932b0b8e02cc5ef865d0d56548407a88470d2a162c0078d4700261fa43f5835480271974355952119c61e7c0b6803b07e24612007c58b017e3b3c0088a3522424cac32e86ab2a42099c004884709b64d54372800f033204d2007c4ad00d6461497193d8801b0024002832e8013003400780090b8a1b3c0b180090d9e003400b802f001e171434195c5000a018c205809900fe21b414280290ec61d44009400d801e00243438683000a171400685950c821b3c11a840b02be0192006c03f001e171400486832b8a1aac1318005108e017400d82dd0f8e003420587a504f621b40628a8b053e02643f8854d0b8e28ac01d401b807e005c05480a7004e2efc2e3803c802f004400486ab27de1a0c2e284eb0cc6504c3dc8520801f004400486ab27de1a0c00793812b8e16fa007c00f002e00662e381510031005e2e280090d060044022800f2b8e165427986410c5a1aacc3e80ef18b602944368e170d9e07b2007c00f0b8e005c0a38018802f003c2e280090d9e0582007c011008a03bc05d85c50012018c36781ee80130044004801d0036003c00285c5002e1f1a019c2432d99005e00e8009000a00cc08b840b002200242c787a90f4a007400b86bb1516010c04c4033800a00d200ec0170012003c1318005108e004435d85c7022256e43d287a90b1e00840a58147049a4b642058a8b0086007413d82790065010e1318285050600ce23884948043171c00cc0430105005e00480110032043400b8009001e00142e2800c8033002400780050b8a0044028800d8f8e1b9c205400980120064097801900c6002400780050b8a1f1c00682630d76102c22d805b10221c4c21d803f0c82) (q (ReplayFast.packedGroup 4 0x6013800700ee1fec0048055000a021c005800d00a6004401682472076469c0c0989d005e461c000845d08fa485402c4001800e01dc013800900aa0044016800b2076469c00280870ff600340298181313a00bc0018839131a263c8b3924f0dbe12eca6d80292eae0164c3980390002012a006c5dd002200b429780050cca0934b66807b0d0e1c3caa3800308ba03e494384e109c600bc04e800d2a01002e03a8027001201540038011005a001404385a301ae01e403b800b0976004cb48400b800e01dc013800900aa00140438011005a01d400580150b461f340bb92a7001e223200ac027001201540038011005a0014043852f00ea168c03b87fb0035002e03a8015004e002402a8007002200b400280870b4614bc03c80770ff6469c2f1800b005e175c00b80531bfe060409a8019003719ec9cd4019804e4a9c4468891253e491c40e800103aa012402c401780661a1c387845d06c10056013800900aa001c008802d01ae00140438077010607dc5308b270e6a0224446890f02ee01c48d39487309a178c3268053097601f433285d700c2148c02c84e10241004e487800f922e57ca005c02700120154008802d000a021c2d180d70c96002c70780ac8013001c361801e800f009c423805500461a8c04181f7000e00bc32886c9127e) (ReplayFast.packedGroup 0 0x13800700ee1fec0048055000a021c000806f0105)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42028 : (runProg 6 (evenMask 217) (s42028,get4 s42028 0) p42028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h60 h62 h64 h78 h87 h88 h92 h120 h124 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s42028 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u107 Z3037 107),(R (R Z7297 u16 16) u92 92),(R u1 Z3 1)⟩,⟨(R u45 Z634 45),(R (R Z4463 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1416,(R (R Z5497 u62 62) u126 126),Z1416,Z1416⟩,⟨Z2197,Z6442,Z2197,Z2197⟩⟩,⟨⟨Z164,Z3432,Z7442,Z164⟩,⟨Z925,Z4791,Z925,Z925⟩,⟨(R u23 Z1592 23),Z5755,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2314 109),Z6758,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u23 Z310 23),Z3641,(R Z7676 u88 88),(R u23 Z310 23)⟩,⟨Z1096,Z5001,Z1096,Z1096⟩,⟨Z1847,Z6048,Z1847,Z1847⟩,⟨Z2522,Z6897,Z2522,Z2522⟩⟩,⟨⟨(R u14 Z472 14),Z3864,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1279,Z5341,Z1279,Z1279⟩,⟨Z2020,(R Z6242 u16 16),Z2020,Z2020⟩,⟨(R (R Z2756 u56 56) u62 62),Z7031,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u45 Z3119 45),(R Z7327 u16 16),(R u65 Z31 65)⟩,⟨(R Z749 u16 16),Z4566,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u60 Z1433 60),Z5611,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u43 Z2222 43),(R Z6482 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z187,Z3488,(R Z7507 u88 88),Z187⟩,⟨(R Z983 u87 87),Z4844,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u30 Z1626 30),(R (R Z5821 u62 62) u126 126),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u45 Z2331 45),Z6788,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z351 u87 87),Z3707,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1114,(R (R Z5049 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1884,Z6086,Z1884,Z1884⟩,⟨(R u113 Z2554 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4016,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 Z1308 30),Z5366,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2051,Z6298,Z2051,Z2051⟩,⟨(R u23 Z2807 23),(R (R Z7108 u88 88) u92 92),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u128 Z3244 128),(R (R Z7355 u16 16) u92 92),(R u65 Z65 65)⟩,⟨Z809,(R (R Z4667 u62 62) u126 126),Z809,Z809⟩,⟨Z1510,Z5657,Z1510,Z1510⟩,⟨(R u107 Z2239 107),(R Z6554 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u65 Z227 65),Z3547,(R Z7575 u88 88),(R u65 Z227 65)⟩,⟨Z1000,(R (R Z4887 u62 62) u126 126),Z1000,Z1000⟩,⟨Z1755,Z5972,Z1755,Z1755⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6821 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z378 u16 16),Z3759,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1153 23),Z5217,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1939,Z6128,Z1939,Z1939⟩,⟨(R u113 Z2612 113),(R Z6949 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4120,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1341,(R (R Z5395 u62 62) u126 126),Z1341,Z1341⟩,⟨(R u120 Z2081 120),Z6358,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2878 120),(R Z7174 u16 16),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3331,Z7406,(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4734,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1576,(R (R Z5700 u62 62) u126 126),Z1576,Z1576⟩,⟨(R u107 Z2272 107),Z6696,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z277,Z3598,(R (R Z7646 u88 88) u92 92),Z277⟩,⟨(R (R Z1037 u88 88) u92 92),Z4947,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1784,Z6007,Z1784,Z1784⟩,⟨(R u113 Z2506 113),Z6860,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z404 u88 88),Z3810,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u23 Z1169 23),Z5270,(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z1982,Z6182,Z1982,Z1982⟩,⟨(R u120 Z2673 120),(R Z6976 u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z602,(R (R Z4305 u62 62) u126 126),Z602,Z602⟩,⟨Z1383,(R (R Z5441 u62 62) u126 126),Z1383,Z1383⟩,⟨Z2102,(R Z6404 u88 88),Z2102,Z2102⟩,⟨(R u60 Z2949 60),Z7225,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u107 Z3045 107),(R Z7307 u16 16),(R u1 Z18 1)⟩,⟨(R u109 Z663 109),(R (R Z4505 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u60 Z1420 60),(R (R Z5508 u62 62) u126 126),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2202,(R (R Z6453 u88 88) u92 92),Z2202,Z2202⟩⟩,⟨⟨Z174,Z3437,(R Z7450 u92 92),Z174⟩,⟨Z931,(R (R Z4797 u62 62) u126 126),Z931,Z931⟩,⟨Z1604,Z5761,Z1604,Z1604⟩,⟨(R u109 Z2319 109),(R (R Z6767 u16 16) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u23 Z320 23),Z3653,(R Z7693 u92 92),(R u23 Z320 23)⟩,⟨(R u30 Z1100 30),Z5013,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1856,(R Z6056 u88 88),Z1856,Z1856⟩,⟨(R u49 Z2526 49),Z6902,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z483,Z3880,Z483,Z483⟩,⟨Z1286,Z5347,Z1286,Z1286⟩,⟨Z2032,(R Z6250 u16 16),Z2032,Z2032⟩,⟨(R u120 Z2763 120),(R Z7054 u16 16),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u109 Z3147 109),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u1 Z36 1)⟩,⟨Z755,Z4586,Z755,Z755⟩,⟨(R u30 Z1468 30),(R (R Z5623 u62 62) u126 126),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2226 107),(R Z6494 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z191,Z3495,(R Z7526 u92 92),Z191⟩,⟨(R Z988 u87 87),Z4851,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u128 Z1661 128),(R (R Z5841 u62 62) u126 126),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6796 u92 92),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z356,Z3715,Z356,Z356⟩,⟨Z1131,Z5197,Z1131,Z1131⟩,⟨Z1888,Z6096,Z1888,Z1888⟩,⟨(R u113 Z2558 113),(R Z6928 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4043 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1313 30),Z5373,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2058,(R Z6312 u92 92),Z2058,Z2058⟩,⟨(R u120 Z2819 120),(R Z7113 u88 88),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u128 (R u120 Z3299 120) 128),(R (R Z7359 u16 16) u92 92),(R u65 Z69 65)⟩,⟨Z813,(R (R Z4685 u62 62) u126 126),Z813,Z813⟩,⟨(R Z1516 u94 94),Z5663,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2243 43),Z6612,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u65 Z237 65),Z3559,(R Z7589 u92 92),(R u65 Z237 65)⟩,⟨Z1004,(R (R Z4903 u62 62) u126 126),Z1004,Z1004⟩,⟨Z1770,Z5980,Z1770,Z1770⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6825 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z383,Z3763,Z383,Z383⟩,⟨(R u23 Z1157 23),Z5241,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1955,Z6146,Z1955,Z1955⟩,⟨(R u113 Z2617 113),Z6960,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4245 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5402,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u120 Z2085 120),Z6372,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z2893,(R Z7182 u16 16),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3352,Z7418,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4749 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u23 Z1580 23),Z5711,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R Z2294 u124 124),(R Z6721 u92 92),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z289,Z3613,(R (R Z7650 u88 88) u92 92),Z289⟩,⟨(R (R Z1041 u88 88) u92 92),Z4955,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1807,Z6016,Z1807,Z1807⟩,⟨(R u113 Z2510 113),Z6870,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3817,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u23 Z1204 23),Z5278,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1989,(R Z6194 u92 92),Z1989,Z1989⟩,⟨(R u49 Z2693 49),(R Z6980 u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z612 u92 92),Z4318,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1398,Z5454,Z1398,Z1398⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6412 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2982,(R Z7232 u88 88),Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u60 Z3073 60) u64 64),(R Z7313 u16 16),(R u65 Z22 65)⟩,⟨(R u30 (R u14 Z679 14) 30),Z4512,(R u30 (R u14 Z679 14) 30),(R u30 (R u14 Z679 14) 30)⟩,⟨Z1425,Z5593,Z1425,Z1425⟩,⟨Z2206,(R Z6466 u88 88),Z2206,Z2206⟩⟩,⟨⟨Z178,Z3454,Z7469,Z178⟩,⟨Z936,Z4804,Z936,Z936⟩,⟨Z1611,(R (R Z5772 u62 62) u126 126),Z1611,Z1611⟩,⟨(R u109 Z2323 109),(R Z6775 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z333,Z3672,(R Z7748 u92 92),Z333⟩,⟨(R u30 Z1106 30),Z5022,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1862,(R Z6064 u92 92),Z1862,Z1862⟩,⟨(R u49 Z2530 49),(R Z6907 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z499,Z3884,Z499,Z499⟩,⟨Z1293,Z5353,Z1293,Z1293⟩,⟨Z2041,(R Z6262 u16 16),Z2041,Z2041⟩,⟨(R u120 Z2773 120),(R Z7065 u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3211,(R (R Z7338 u16 16) u88 88),(R u1 Z41 1)⟩,⟨Z764,(R (R Z4614 u62 62) u126 126),Z764,Z764⟩,⟨(R u30 Z1473 30),Z5638,(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u107 Z2230 107),Z6518,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3510,Z7561,(R u1 Z195 1)⟩,⟨Z992,Z4859,Z992,Z992⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5862 u62 62) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6803,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z363,Z3721,Z363,Z363⟩,⟨(R Z1144 u88 88),Z5202,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z1898 45),Z6110,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2578 49),(R Z6936 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u43 Z528 43),Z4064,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u30 Z1319 30),(R (R Z5380 u62 62) u126 126),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2067,Z6334,Z2067,Z2067⟩,⟨(R Z2839 u87 87),(R Z7131 u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩⟩,⟨⟨⟨Z88,Z3318,(R Z7377 u16 16),Z88⟩,⟨(R Z824 u78 78),(R (R Z4701 u62 62) u126 126),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u30 (R u14 Z1525 14) 30),Z5671,(R u30 (R u14 Z1525 14) 30),(R u30 (R u14 Z1525 14) 30)⟩,⟨(R u43 Z2247 43),Z6638,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u14 Z249 14),Z3575,Z7607,(R u14 Z249 14)⟩,⟨Z1008,Z4925,Z1008,Z1008⟩,⟨Z1775,(R Z5990 u92 92),Z1775,Z1775⟩,⟨(R u128 Z2480 128),Z6837,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z390,Z3769,Z390,Z390⟩,⟨(R u23 Z1161 23),Z5251,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1965,Z6156,Z1965,Z1965⟩,⟨(R u60 Z2648 60),Z6966,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z586 u16 16),Z4252,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5411,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u120 Z2089 120),Z6380,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u113 Z2921 113),Z7191,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z141,Z3363,(R Z7426 u88 88),Z141⟩,⟨Z906,Z4779,Z906,Z906⟩,⟨Z1584,(R (R Z5730 u62 62) u126 126),Z1584,Z1584⟩,⟨(R u45 Z2306 45),Z6733,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z296,Z3617,(R Z7664 u88 88),Z296⟩,⟨Z1077,Z4979,Z1077,Z1077⟩,⟨(R u107 Z1827 107),Z6034,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2514 113),(R Z6885 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3845,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1213,(R (R Z5296 u62 62) u126 126),Z1213,Z1213⟩,⟨Z1993,Z6210,Z1993,Z1993⟩,⟨(R u113 Z2714 113),(R Z6997 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4363 u62 62) u126 126),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1404,Z5474,Z1404,Z1404⟩,⟨Z2170,Z6424,Z2170,Z2170⟩,⟨(R (R Z2995 u124 124) u126 126),Z7246,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u60 Z3077 60) u64 64),(R (R Z7322 u16 16) u92 92),(R u65 Z27 65)⟩,⟨Z724,(R (R Z4547 u62 62) u126 126),Z724,Z724⟩,⟨(R u60 Z1429 60),Z5599,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u43 Z2216 43),(R Z6474 u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z182,Z3463,(R Z7489 u88 88),Z182⟩,⟨Z970,Z4826,Z970,Z970⟩,⟨(R Z1622 u87 87),(R (R Z5788 u62 62) u126 126),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2327 109),(R Z6781 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z347 u87 87),Z3684,Z7798,(R Z347 u87 87)⟩,⟨(R u30 Z1110 30),Z5037,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1876,Z6078,Z1876,Z1876⟩,⟨(R u113 Z2550 113),(R Z6917 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3976,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1304,(R (R Z5361 u62 62) u126 126),Z1304,Z1304⟩,⟨Z2047,(R Z6278 u16 16),Z2047,Z2047⟩,⟨Z2787,(R Z7095 u88 88),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3236 u64 64),(R (R Z7343 u16 16) u92 92),(R u1 Z45 1)⟩,⟨Z774,(R (R Z4642 u62 62) u126 126),Z774,Z774⟩,⟨Z1505,(R (R Z5652 u62 62) u126 126),Z1505,Z1505⟩,⟨(R u107 Z2235 107),(R Z6545 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z218,Z3536,(R Z7571 u88 88),Z218⟩,⟨Z996,Z4868,Z996,Z996⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5956,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6812,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z372,Z3735,Z372,Z372⟩,⟨(R u23 Z1149 23),Z5210,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 Z1924 109),Z6120,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2602 113),Z6942,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4113 u62 62) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u30 Z1324 30),Z5385,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2077,Z6350,Z2077,Z2077⟩,⟨(R u128 (R u120 Z2871 120) 128),Z7165,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3325,(R Z7395 u16 16),(R u1 Z99 1)⟩,⟨(R Z829 u78 78),Z4706,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u30 (R u14 Z1536 14) 30),Z5692,(R u30 (R u14 Z1536 14) 30),(R u30 (R u14 Z1536 14) 30)⟩,⟨(R u43 Z2251 43),Z6676,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u14 Z265 14),Z3582,Z7628,(R u14 Z265 14)⟩,⟨Z1019,Z4940,Z1019,Z1019⟩,⟨Z1779,Z6000,Z1779,Z1779⟩,⟨(R u49 Z2491 49),(R Z6846 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3793,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u23 Z1165 23),Z5258,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1975,(R Z6170 u16 16),Z1975,Z1975⟩,⟨Z2664,(R Z6971 u88 88),Z2664,Z2664⟩⟩,⟨⟨(R Z590 u16 16),Z4274,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1364,Z5434,Z1364,Z1364⟩,⟨Z2093,Z6388,Z2093,Z2093⟩,⟨(R u113 Z2934 113),(R Z7215 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z159,Z3395,(R Z7430 u88 88),Z159⟩,⟨Z921,Z4787,Z921,Z921⟩,⟨Z1588,Z5746,Z1588,Z1588⟩,⟨(R u45 Z2310 45),Z6740,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z300,Z3632,(R Z7669 u88 88),Z300⟩,⟨(R Z1091 u87 87),Z4991,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1837,(R Z6040 u16 16),Z1837,Z1837⟩,⟨(R u113 Z2518 113),(R Z6891 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u14 Z460 14),Z3860,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1254,Z5306,Z1254,Z1254⟩,⟨Z2000,Z6222,Z2000,Z2000⟩,⟨(R u113 Z2725 113),Z7018,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4432,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R Z1410 u92 92),Z5488,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2177,Z6432,Z2177,Z2177⟩,⟨Z2999,Z7288,Z2999,Z2999⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u107 Z3041 107),(R Z7302 u16 16),(R u1 Z5 1)⟩,⟨(R u109 Z657 109),(R (R Z4464 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u60 Z1417 60),Z5498,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2198,Z6444,Z2198,Z2198⟩⟩,⟨⟨Z165,Z3433,(R Z7445 u92 92),Z165⟩,⟨Z926,Z4792,Z926,Z926⟩,⟨Z1599,Z5756,Z1599,Z1599⟩,⟨(R u109 Z2315 109),Z6762,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u23 Z314 23),Z3649,(R Z7678 u88 88),(R u23 Z314 23)⟩,⟨(R u30 Z1097 30),Z5002,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1849,Z6050,Z1849,Z1849⟩,⟨(R u49 Z2523 49),Z6898,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z475,Z3866,Z475,Z475⟩,⟨Z1281,Z5342,Z1281,Z1281⟩,⟨Z2021,(R Z6244 u16 16),Z2021,Z2021⟩,⟨(R Z2757 u56 56),Z7032,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u45 Z3121 45),(R Z7328 u16 16),(R u65 Z32 65)⟩,⟨Z750,Z4572,Z750,Z750⟩,⟨Z1434,Z5612,Z1434,Z1434⟩,⟨(R u43 Z2223 43),(R Z6484 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z188,Z3489,(R Z7508 u88 88),Z188⟩,⟨(R Z984 u87 87),(R (R Z4847 u62 62) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u30 Z1627 30),(R (R Z5826 u62 62) u126 126),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6789,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨(R Z352 u87 87),Z3708,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u30 Z1115 30),Z5050,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1885,Z6090,Z1885,Z1885⟩,⟨(R u113 Z2555 113),(R Z6925 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z511 u78 78),Z4020,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1310,Z5368,Z1310,Z1310⟩,⟨Z2053,Z6300,Z2053,Z2053⟩,⟨(R u120 Z2815 120),(R Z7110 u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 Z3246 128),(R (R Z7356 u16 16) u92 92),(R u65 Z66 65)⟩,⟨Z810,(R (R Z4668 u62 62) u126 126),Z810,Z810⟩,⟨(R Z1513 u94 94),Z5658,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2240 107),(R Z6558 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u65 Z231 65),Z3550,(R Z7576 u88 88),(R u65 Z231 65)⟩,⟨Z1001,(R (R Z4892 u62 62) u126 126),Z1001,Z1001⟩,⟨Z1756,Z5974,Z1756,Z1756⟩,⟨Z2435,(R Z6822 u88 88),Z2435,Z2435⟩⟩,⟨⟨(R Z379 u16 16),Z3760,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u23 Z1154 23),(R (R Z5220 u62 62) u126 126),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1943,(R Z6130 u92 92),Z1943,Z1943⟩,⟨(R u113 Z2613 113),Z6953,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4202,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1342,Z5396,Z1342,Z1342⟩,⟨Z2082,Z6360,Z2082,Z2082⟩,⟨(R u128 (R u120 Z2880 120) 128),(R (R Z7176 u16 16) u88 88),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3339,(R Z7411 u88 88),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4739,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u23 Z1577 23),Z5701,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u107 Z2273 107),Z6713,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z283,Z3601,(R (R Z7647 u88 88) u92 92),Z283⟩,⟨(R Z1038 u88 88),(R (R Z4950 u62 62) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u43 Z1789 43),Z6008,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2507 113),Z6863,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3813,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u23 Z1174 23),Z5271,(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z1985,Z6184,Z1985,Z1985⟩,⟨(R Z2678 u124 124),(R Z6977 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z604,(R (R Z4306 u62 62) u126 126),Z604,Z604⟩,⟨Z1384,Z5442,Z1384,Z1384⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6406,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u60 Z2960 60),(R Z7227 u88 88),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3047 u124 124),(R (R Z7308 u16 16) u88 88),(R u65 Z19 65)⟩,⟨(R u109 Z664 109),(R (R Z4506 u62 62) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1421,Z5587,Z1421,Z1421⟩,⟨Z2203,(R (R Z6454 u88 88) u92 92),Z2203,Z2203⟩⟩,⟨⟨Z175,Z3439,(R Z7451 u92 92),Z175⟩,⟨Z932,Z4798,Z932,Z932⟩,⟨Z1605,(R (R Z5766 u62 62) u126 126),Z1605,Z1605⟩,⟨(R u109 Z2320 109),(R (R Z6769 u16 16) u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z328,Z3654,(R Z7694 u92 92),Z328⟩,⟨Z1101,Z5014,Z1101,Z1101⟩,⟨Z1858,Z6058,Z1858,Z1858⟩,⟨(R u49 Z2527 49),Z6904,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z488,Z3881,Z488,Z488⟩,⟨Z1287,(R (R Z5350 u62 62) u126 126),Z1287,Z1287⟩,⟨Z2034,(R (R Z6253 u16 16) u92 92),Z2034,Z2034⟩,⟨(R u120 Z2764 120),(R Z7055 u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u109 Z3150 109),(R (R Z7335 u16 16) u88 88),(R u1 Z38 1)⟩,⟨Z756,Z4592,Z756,Z756⟩,⟨(R u30 Z1470 30),(R (R Z5630 u62 62) u126 126),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2227 107),Z6506,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z192,Z3496,(R Z7529 u92 92),Z192⟩,⟨Z989,Z4854,Z989,Z989⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R Z5845 u62 62) u126 126),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u109 Z2356 109),Z6798,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z357,Z3716,Z357,Z357⟩,⟨Z1140,Z5198,Z1140,Z1140⟩,⟨Z1889,Z6102,Z1889,Z1889⟩,⟨Z2574,(R Z6930 u16 16),Z2574,Z2574⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4044 u62 62) u126 126),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u30 Z1314 30),Z5374,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2060,Z6320,Z2060,Z2060⟩,⟨(R u120 Z2821 120),(R Z7114 u88 88),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u128 Z3300 128),(R (R Z7360 u16 16) u92 92),(R u65 Z70 65)⟩,⟨Z820,(R (R Z4686 u62 62) u126 126),Z820,Z820⟩,⟨(R Z1517 u94 94),Z5664,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2244 43),Z6620,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3560,(R Z7591 u92 92),(R u65 Z239 65)⟩,⟨Z1005,Z4921,Z1005,Z1005⟩,⟨Z1771,(R Z5982 u88 88),Z1771,Z1771⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6826 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z384,Z3764,Z384,Z384⟩,⟨(R u23 Z1158 23),Z5242,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1956,Z6148,Z1956,Z1956⟩,⟨Z2626,(R Z6961 u92 92),Z2626,Z2626⟩⟩,⟨⟨Z559,(R (R Z4246 u62 62) u126 126),Z559,Z559⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5406 u62 62) u126 126),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2086,Z6374,Z2086,Z2086⟩,⟨(R u49 Z2902 49),(R Z7185 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3353,Z7419,(R u65 Z128 65)⟩,⟨Z883,Z4768,Z883,Z883⟩,⟨(R u23 Z1581 23),(R (R Z5715 u62 62) u126 126),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2299 45),Z6724,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z292,Z3614,(R Z7661 u88 88),Z292⟩,⟨Z1042,Z4960,Z1042,Z1042⟩,⟨(R u107 Z1815 107),Z6020,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2511 113),Z6871,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z429,Z3823,Z429,Z429⟩,⟨(R u23 Z1206 23),Z5280,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1990,Z6202,Z1990,Z1990⟩,⟨(R u113 Z2708 113),(R Z6982 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z613,Z4332,Z613,Z613⟩,⟨Z1399,(R (R Z5462 u62 62) u126 126),Z1399,Z1399⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6418,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2992,(R Z7234 u88 88),Z2992,Z2992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u60 Z3074 60) u64 64),(R Z7317 u16 16),(R u65 Z23 65)⟩,⟨(R u30 (R u14 Z688 14) 30),Z4514,(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨(R u60 Z1426 60),(R (R Z5596 u62 62) u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u43 Z2212 43),(R Z6468 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z179,Z3458,Z7474,Z179⟩,⟨(R u23 Z941 23),Z4806,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1614,(R (R Z5777 u62 62) u126 126),Z1614,Z1614⟩,⟨(R u109 Z2324 109),(R Z6777 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z335,Z3674,(R Z7756 u92 92),Z335⟩,⟨Z1107,Z5023,Z1107,Z1107⟩,⟨Z1863,Z6070,Z1863,Z1863⟩,⟨(R u49 Z2531 49),Z6910,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z500,Z3885,Z500,Z500⟩,⟨Z1299,Z5355,Z1299,Z1299⟩,⟨Z2043,(R Z6264 u16 16),Z2043,Z2043⟩,⟨(R u120 Z2776 120),(R Z7070 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3232 u64 64),(R (R Z7339 u16 16) u88 88),(R u1 Z42 1)⟩,⟨Z767,(R (R Z4616 u62 62) u126 126),Z767,Z767⟩,⟨Z1492,(R (R Z5641 u62 62) u126 126),Z1492,Z1492⟩,⟨(R u107 Z2232 107),Z6522,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3512,(R Z7567 u88 88),(R u1 Z200 1)⟩,⟨Z993,Z4860,Z993,Z993⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5868 u62 62) u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6806 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z365,Z3722,Z365,Z365⟩,⟨(R (R Z1145 u88 88) u94 94),Z5203,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u45 Z1899 45),Z6112,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2579 49),Z6938,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u43 Z530 43),Z4070,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u30 Z1320 30),Z5381,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R Z2072 u56 56),Z6336,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u120 Z2867 120),(R Z7134 u92 92),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3321,(R Z7380 u16 16),(R u1 Z89 1)⟩,⟨(R Z825 u78 78),(R (R Z4702 u62 62) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u30 (R u14 Z1527 14) 30),(R (R Z5678 u62 62) u126 126),(R u30 (R u14 Z1527 14) 30),(R u30 (R u14 Z1527 14) 30)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6640,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩⟩,⟨⟨(R u14 Z258 14),Z3578,Z7608,(R u14 Z258 14)⟩,⟨Z1009,Z4932,Z1009,Z1009⟩,⟨Z1776,(R Z5992 u92 92),Z1776,Z1776⟩,⟨(R u128 Z2481 128),(R Z6840 u92 92),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z392,Z3771,Z392,Z392⟩,⟨(R u23 Z1162 23),Z5253,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1967,Z6160,Z1967,Z1967⟩,⟨(R Z2651 u56 56),Z6967,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z587 u16 16),Z4262,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1360,(R (R Z5417 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2090,Z6382,Z2090,Z2090⟩,⟨(R u113 Z2924 113),(R Z7192 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨Z146,Z3378,(R Z7427 u88 88),Z146⟩,⟨Z907,(R (R Z4782 u62 62) u126 126),Z907,Z907⟩,⟨Z1585,(R (R Z5736 u62 62) u126 126),Z1585,Z1585⟩,⟨(R u45 Z2307 45),Z6735,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3618,(R Z7665 u88 88),(R Z297 u78 78)⟩,⟨Z1088,Z4981,Z1088,Z1088⟩,⟨(R u107 Z1828 107),Z6036,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2515 113),Z6887,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3854,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1215,(R (R Z5301 u62 62) u126 126),Z1215,Z1215⟩,⟨Z1994,Z6214,Z1994,Z1994⟩,⟨(R u113 Z2718 113),Z7012,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4364 u62 62) u126 126),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1407 u92 92),Z5476,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2173,Z6426,Z2173,Z2173⟩,⟨(R Z2996 u124 124),(R Z7251 u92 92),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R u60 Z3078 60) u64 64),(R Z7324 u16 16),(R u65 Z28 65)⟩,⟨(R Z746 u16 16),(R (R Z4548 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1430,(R (R Z5606 u62 62) u126 126),Z1430,Z1430⟩,⟨(R u43 Z2217 43),(R Z6476 u88 88),(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨Z184,Z3464,(R (R Z7502 u88 88) u92 92),Z184⟩,⟨Z971,Z4828,Z971,Z971⟩,⟨(R Z1623 u87 87),(R (R Z5805 u62 62) u126 126),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2328 109),(R Z6783 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z348,Z3688,Z7803,Z348⟩,⟨Z1111,(R (R Z5040 u62 62) u126 126),Z1111,Z1111⟩,⟨Z1878,Z6080,Z1878,Z1878⟩,⟨(R u113 Z2551 113),(R Z6918 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3985,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1305,Z5362,Z1305,Z1305⟩,⟨Z2048,(R Z6284 u16 16),Z2048,Z2048⟩,⟨(R u23 Z2802 23),Z7100,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3237,(R Z7345 u16 16),(R u65 Z62 65)⟩,⟨Z775,(R (R Z4644 u62 62) u126 126),Z775,Z775⟩,⟨Z1506,Z5653,Z1506,Z1506⟩,⟨(R u107 Z2236 107),(R Z6546 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3540,(R Z7572 u88 88),(R u65 Z221 65)⟩,⟨Z997,(R (R Z4874 u62 62) u126 126),Z997,Z997⟩,⟨Z1731,Z5960,Z1731,Z1731⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6814,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z374 u16 16),Z3737,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u23 Z1150 23),Z5211,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u109 Z1925 109),(R Z6122 u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2603 113),Z6944,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4114 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u30 Z1325 30),(R (R Z5388 u62 62) u126 126),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u120 Z2078 120),Z6352,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2872 120),Z7167,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3326,(R Z7399 u88 88),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4708,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u30 Z1541 30) u62 62),Z5693,(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6680,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩⟩,⟨⟨(R u14 Z267 14),Z3583,(R (R Z7633 u88 88) u92 92),(R u14 Z267 14)⟩,⟨Z1025,Z4941,Z1025,Z1025⟩,⟨Z1780,Z6002,Z1780,Z1780⟩,⟨(R u49 Z2496 49),Z6856,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z401,Z3794,Z401,Z401⟩,⟨(R u23 Z1166 23),Z5263,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1976,Z6174,Z1976,Z1976⟩,⟨(R u120 Z2666 120),(R (R Z6972 u88 88) u92 92),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z591 u16 16),Z4276,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1365,Z5435,Z1365,Z1365⟩,⟨(R u120 Z2094 120),Z6392,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u113 Z2937 113),Z7216,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨Z160,Z3399,(R Z7432 u88 88),Z160⟩,⟨Z922,Z4788,Z922,Z922⟩,⟨(R u23 Z1589 23),(R (R Z5752 u62 62) u126 126),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2311 45),Z6742,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u23 Z303 23),Z3633,(R Z7673 u88 88),(R u23 Z303 23)⟩,⟨Z1093,Z4992,Z1093,Z1093⟩,⟨Z1840,Z6042,Z1840,Z1840⟩,⟨(R u113 Z2519 113),Z6893,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u14 Z466 14),Z3861,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1255,(R (R Z5312 u62 62) u126 126),Z1255,Z1255⟩,⟨Z2008,Z6226,Z2008,Z2008⟩,⟨(R u113 Z2726 113),Z7022,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4440,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R Z1411 u92 92),Z5489,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2178,Z6434,Z2178,Z2178⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7294 u16 16),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u107 Z3042 107),(R Z7303 u16 16),(R u1 Z9 1)⟩,⟨(R u109 Z659 109),Z4480,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1418,(R (R Z5501 u62 62) u126 126),Z1418,Z1418⟩,⟨Z2200,(R Z6450 u88 88),Z2200,Z2200⟩⟩,⟨⟨Z172,Z3434,(R Z7447 u92 92),Z172⟩,⟨Z927,Z4793,Z927,Z927⟩,⟨Z1601,(R (R Z5759 u62 62) u126 126),Z1601,Z1601⟩,⟨(R u109 Z2316 109),(R Z6764 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u23 Z317 23),Z3651,(R Z7682 u88 88),(R u23 Z317 23)⟩,⟨Z1098,(R (R Z5010 u62 62) u126 126),Z1098,Z1098⟩,⟨Z1850,Z6052,Z1850,Z1850⟩,⟨(R u49 Z2524 49),Z6899,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u14 Z477 14),Z3868,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1283,Z5343,Z1283,Z1283⟩,⟨Z2022,(R (R Z6246 u16 16) u88 88),Z2022,Z2022⟩,⟨(R (R Z2758 u56 56) u62 62),Z7040,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 Z3143 109),(R Z7329 u16 16),(R u65 Z34 65)⟩,⟨Z752,(R (R Z4582 u62 62) u126 126),Z752,Z752⟩,⟨Z1466,(R (R Z5615 u62 62) u126 126),Z1466,Z1466⟩,⟨(R u43 Z2224 43),(R Z6486 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z189,Z3491,(R Z7523 u92 92),Z189⟩,⟨(R Z985 u87 87),Z4848,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u30 Z1636 30),(R (R Z5830 u62 62) u126 126),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u45 Z2334 45),Z6793,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z353,Z3710,Z353,Z353⟩,⟨Z1127,(R (R Z5056 u62 62) u126 126),Z1127,Z1127⟩,⟨Z1886,Z6092,Z1886,Z1886⟩,⟨(R u113 Z2556 113),(R Z6926 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z512,(R (R Z4041 u62 62) u126 126),Z512,Z512⟩,⟨Z1311,(R (R Z5371 u62 62) u126 126),Z1311,Z1311⟩,⟨Z2054,(R Z6302 u88 88),Z2054,Z2054⟩,⟨(R u120 Z2816 120),(R Z7111 u88 88),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3263,(R (R Z7357 u16 16) u92 92),(R u65 Z67 65)⟩,⟨Z811,Z4672,Z811,Z811⟩,⟨(R Z1514 u94 94),(R (R Z5661 u62 62) u126 126),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2241 107),(R Z6560 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u65 Z232 65),Z3553,(R Z7578 u92 92),(R u65 Z232 65)⟩,⟨Z1002,(R (R Z4896 u62 62) u126 126),Z1002,Z1002⟩,⟨Z1768,Z5976,Z1768,Z1768⟩,⟨(R Z2456 u64 64),(R Z6823 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z380,Z3761,Z380,Z380⟩,⟨(R u23 Z1155 23),Z5221,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1949,(R Z6132 u92 92),Z1949,Z1949⟩,⟨(R u113 Z2614 113),Z6956,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4216,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1343,Z5398,Z1343,Z1343⟩,⟨(R u120 Z2083 120),(R Z6362 u92 92),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u128 (R u120 Z2883 120) 128),(R Z7177 u16 16),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3341,(R Z7413 u92 92),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4741,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1578,(R (R Z5707 u62 62) u126 126),Z1578,Z1578⟩,⟨(R u107 Z2275 107),Z6718,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z285,Z3602,(R (R Z7648 u88 88) u92 92),Z285⟩,⟨(R Z1039 u92 92),Z4951,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u43 Z1792 43),Z6012,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2508 113),Z6864,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z406,Z3814,Z406,Z406⟩,⟨(R u23 Z1202 23),(R (R Z5275 u62 62) u126 126),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z1986,(R Z6186 u88 88),Z1986,Z1986⟩,⟨(R u49 Z2682 49),(R Z6978 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z606,(R (R Z4307 u62 62) u126 126),Z606,Z606⟩,⟨Z1385,(R (R Z5452 u62 62) u126 126),Z1385,Z1385⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6408,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u60 Z2962 60),(R (R Z7228 u88 88) u92 92),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u60 Z3067 60),(R (R Z7310 u16 16) u92 92),(R u65 Z20 65)⟩,⟨(R Z665 u78 78),(R (R Z4507 u62 62) u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u60 Z1422 60),Z5588,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2204,(R (R Z6456 u88 88) u92 92),Z2204,Z2204⟩⟩,⟨⟨Z176,Z3451,Z7464,Z176⟩,⟨Z933,Z4802,Z933,Z933⟩,⟨Z1608,Z5767,Z1608,Z1608⟩,⟨(R u109 Z2321 109),(R Z6773 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z330,Z3665,(R Z7695 u92 92),Z330⟩,⟨(R u30 Z1103 30),Z5015,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1859,Z6060,Z1859,Z1859⟩,⟨(R u49 Z2528 49),(R Z6905 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z489,Z3882,Z489,Z489⟩,⟨Z1290,Z5351,Z1290,Z1290⟩,⟨Z2035,(R (R Z6254 u16 16) u92 92),Z2035,Z2035⟩,⟨Z2770,(R (R Z7056 u16 16) u88 88),Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u109 Z3151 109),(R (R Z7336 u16 16) u88 88),(R u1 Z39 1)⟩,⟨Z758,Z4596,Z758,Z758⟩,⟨(R u30 Z1471 30),Z5632,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2228 107),Z6510,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z193,Z3498,Z7540,Z193⟩,⟨Z990,(R (R Z4857 u62 62) u126 126),Z990,Z990⟩,⟨Z1678,(R (R Z5852 u62 62) u126 126),Z1678,Z1678⟩,⟨(R u109 Z2357 109),Z6800,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z359,Z3718,Z359,Z359⟩,⟨(R (R Z1142 u88 88) u94 94),Z5200,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1890,Z6104,Z1890,Z1890⟩,⟨Z2575,Z6933,Z2575,Z2575⟩⟩,⟨⟨(R u43 Z522 43),Z4060,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1317,Z5375,Z1317,Z1317⟩,⟨Z2062,Z6328,Z2062,Z2062⟩,⟨Z2827,(R Z7115 u88 88),Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 (R u120 Z3310 120) 128),(R Z7371 u16 16),(R u65 Z71 65)⟩,⟨Z821,(R (R Z4687 u62 62) u126 126),Z821,Z821⟩,⟨Z1518,Z5666,Z1518,Z1518⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6630,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩⟩,⟨⟨Z244,Z3561,(R Z7593 u92 92),Z244⟩,⟨Z1006,Z4922,Z1006,Z1006⟩,⟨Z1772,(R Z5984 u88 88),Z1772,Z1772⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6829 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z386,Z3765,Z386,Z386⟩,⟨(R u23 Z1159 23),(R (R Z5245 u62 62) u126 126),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1959,Z6150,Z1959,Z1959⟩,⟨Z2628,Z6963,Z2628,Z2628⟩⟩,⟨⟨Z565,(R (R Z4247 u62 62) u126 126),Z565,Z565⟩,⟨(R (R Z1356 u92 92) u94 94),Z5407,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u120 Z2087 120),Z6376,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u49 Z2908 49),(R Z7186 u16 16),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3357,(R Z7423 u88 88),(R u65 Z130 65)⟩,⟨Z904,Z4772,Z904,Z904⟩,⟨Z1582,Z5716,Z1582,Z1582⟩,⟨(R u45 Z2300 45),Z6725,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3615,(R Z7662 u88 88),(R Z294 u78 78)⟩,⟨Z1067,Z4961,Z1067,Z1067⟩,⟨(R u107 Z1818 107),Z6030,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2512 113),Z6872,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3830,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u23 Z1207 23),(R (R Z5283 u62 62) u126 126),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1991,Z6204,Z1991,Z1991⟩,⟨(R u113 Z2712 113),Z6988,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4361 u62 62) u126 126),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1401,Z5463,Z1401,Z1401⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6420,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7236 u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u60 Z3075 60) u64 64),(R (R Z7320 u16 16) u88 88),(R u65 Z24 65)⟩,⟨(R u30 (R u14 Z691 14) 30),Z4520,(R u30 (R u14 Z691 14) 30),(R u30 (R u14 Z691 14) 30)⟩,⟨Z1427,Z5597,Z1427,Z1427⟩,⟨(R u43 Z2213 43),(R Z6470 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z180,Z3460,Z7475,Z180⟩,⟨(R u23 Z954 23),Z4808,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1617,Z5778,Z1617,Z1617⟩,⟨(R u109 Z2325 109),Z6779,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z341,Z3675,(R Z7761 u92 92),Z341⟩,⟨Z1108,(R (R Z5027 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1867,Z6072,Z1867,Z1867⟩,⟨(R u49 Z2532 49),Z6913,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z501,Z3886,Z501,Z501⟩,⟨Z1301,Z5356,Z1301,Z1301⟩,⟨Z2044,(R Z6266 u16 16),Z2044,Z2044⟩,⟨Z2779,Z7076,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3234 u64 64),(R (R Z7340 u16 16) u88 88),(R u1 Z43 1)⟩,⟨Z772,Z4620,Z772,Z772⟩,⟨Z1503,Z5642,Z1503,Z1503⟩,⟨(R u107 Z2233 107),(R Z6540 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u1 Z201 1),Z3517,(R (R Z7568 u88 88) u92 92),(R u1 Z201 1)⟩,⟨Z994,(R (R Z4866 u62 62) u126 126),Z994,Z994⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5907 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6808 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z366,Z3724,Z366,Z366⟩,⟨(R Z1146 u94 94),(R (R Z5206 u62 62) u126 126),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1913,Z6116,Z1913,Z1913⟩,⟨(R u49 Z2587 49),Z6939,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u43 Z531 43),Z4076,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1321,Z5382,Z1321,Z1321⟩,⟨(R Z2074 u56 56),Z6338,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u128 (R u120 Z2868 120) 128),Z7156,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3322,(R Z7381 u16 16),(R u1 Z91 1)⟩,⟨(R Z826 u78 78),(R (R Z4703 u62 62) u126 126),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u30 (R u14 Z1531 14) 30),(R (R Z5685 u62 62) u126 126),(R u30 (R u14 Z1531 14) 30),(R u30 (R u14 Z1531 14) 30)⟩,⟨(R u43 Z2249 43),Z6658,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u14 Z261 14),Z3579,Z7610,(R u14 Z261 14)⟩,⟨Z1014,(R (R Z4935 u62 62) u126 126),Z1014,Z1014⟩,⟨Z1777,Z5997,Z1777,Z1777⟩,⟨Z2483,(R Z6842 u92 92),Z2483,Z2483⟩⟩,⟨⟨Z394,Z3773,Z394,Z394⟩,⟨(R u23 Z1163 23),(R (R Z5256 u62 62) u126 126),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1968,Z6162,Z1968,Z1968⟩,⟨(R u120 Z2660 120),Z6968,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z588 u16 16),Z4268,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1361,Z5432,Z1361,Z1361⟩,⟨(R u120 Z2091 120),Z6384,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u113 Z2928 113),Z7200,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z152,Z3392,(R Z7428 u88 88),Z152⟩,⟨Z908,Z4783,Z908,Z908⟩,⟨(R u23 Z1586 23),(R (R Z5741 u62 62) u126 126),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 Z2308 45),(R Z6736 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3619,(R Z7667 u88 88),(R Z298 u78 78)⟩,⟨(R Z1089 u87 87),Z4986,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z1830 107),(R Z6037 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2516 113),Z6888,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z455,Z3858,Z455,Z455⟩,⟨Z1218,Z5302,Z1218,Z1218⟩,⟨Z1995,Z6218,Z1995,Z1995⟩,⟨(R u113 Z2719 113),Z7013,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z618,Z4422,Z618,Z618⟩,⟨(R Z1408 u92 92),(R (R Z5479 u62 62) u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2175,Z6428,Z2175,Z2175⟩,⟨(R Z2997 u126 126),(R Z7255 u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3105,(R Z7325 u16 16),(R u65 Z29 65)⟩,⟨(R Z747 u16 16),Z4552,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u60 Z1431 60),Z5608,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u43 Z2218 43),(R Z6478 u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z185,Z3465,(R Z7504 u88 88),Z185⟩,⟨Z972,(R (R Z4836 u62 62) u126 126),Z972,Z972⟩,⟨(R Z1624 u87 87),(R (R Z5809 u62 62) u126 126),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨Z2329,Z6786,Z2329,Z2329⟩⟩,⟨⟨(R Z349 u87 87),Z3690,Z7804,(R Z349 u87 87)⟩,⟨(R u30 Z1112 30),Z5042,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1879,Z6082,Z1879,Z1879⟩,⟨(R u113 Z2552 113),(R Z6919 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3988,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1306,Z5363,Z1306,Z1306⟩,⟨Z2049,(R Z6286 u16 16),Z2049,Z2049⟩,⟨Z2804,Z7101,Z2804,Z2804⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 Z3239 128),(R Z7351 u16 16),(R u65 Z63 65)⟩,⟨Z776,(R (R Z4665 u62 62) u126 126),Z776,Z776⟩,⟨Z1507,Z5654,Z1507,Z1507⟩,⟨(R u107 Z2237 107),(R Z6550 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3545,(R Z7573 u88 88),(R u65 Z225 65)⟩,⟨Z998,Z4878,Z998,Z998⟩,⟨Z1742,Z5962,Z1742,Z1742⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6815,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z375 u16 16),Z3756,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u23 Z1151 23),Z5215,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u109 Z1930 109),(R Z6124 u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2604 113),Z6946,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4115 u62 62) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 Z1326 30),Z5390,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2079,(R Z6354 u88 88),Z2079,Z2079⟩,⟨(R u128 (R u120 Z2874 120) 128),Z7170,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3327,(R Z7401 u92 92),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4730 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1572,(R (R Z5696 u62 62) u126 126),Z1572,Z1572⟩,⟨(R u107 Z2269 107),Z6682,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z270,Z3585,(R Z7639 u88 88),Z270⟩,⟨Z1031,Z4942,Z1031,Z1031⟩,⟨Z1781,Z6005,Z1781,Z1781⟩,⟨(R u49 Z2499 49),Z6857,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3799,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u23 Z1167 23),(R (R Z5266 u62 62) u126 126),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1979,Z6178,Z1979,Z1979⟩,⟨(R u120 Z2667 120),(R Z6974 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z592,Z4280,Z592,Z592⟩,⟨Z1381,Z5437,Z1381,Z1381⟩,⟨(R u120 Z2095 120),Z6396,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z2942,(R Z7217 u92 92),Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z161,Z3403,(R Z7434 u92 92),Z161⟩,⟨Z923,Z4789,Z923,Z923⟩,⟨(R u23 Z1590 23),Z5753,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u45 Z2312 45),(R Z6748 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u23 Z308 23),Z3635,(R Z7674 u88 88),(R u23 Z308 23)⟩,⟨(R Z1094 u87 87),Z4997,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1841,Z6044,Z1841,Z1841⟩,⟨(R u113 Z2520 113),Z6894,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u14 Z470 14),Z3862,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1275,(R (R Z5325 u62 62) u126 126),Z1275,Z1275⟩,⟨Z2017,(R Z6236 u16 16),Z2017,Z2017⟩,⟨Z2731,Z7023,Z2731,Z2731⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R Z4461 u62 62) u126 126),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1412,(R (R Z5492 u62 62) u126 126),Z1412,Z1412⟩,⟨Z2193,Z6438,Z2193,Z2193⟩,⟨(R u60 (R u43 Z3009 43) 60),(R (R Z7295 u16 16) u88 88),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u107 Z3044 107),(R Z7305 u16 16),(R u1 Z12 1)⟩,⟨(R u109 Z660 109),Z4492,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1419,Z5502,Z1419,Z1419⟩,⟨Z2201,(R Z6452 u88 88),Z2201,Z2201⟩⟩,⟨⟨Z173,Z3436,(R Z7448 u92 92),Z173⟩,⟨Z930,Z4794,Z930,Z930⟩,⟨Z1602,Z5760,Z1602,Z1602⟩,⟨(R u109 Z2317 109),(R Z6766 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z318,Z3652,(R Z7683 u88 88),Z318⟩,⟨Z1099,Z5012,Z1099,Z1099⟩,⟨Z1853,(R Z6054 u88 88),Z1853,Z1853⟩,⟨(R u49 Z2525 49),(R Z6901 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u14 Z478 14),Z3875,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1284,Z5344,Z1284,Z1284⟩,⟨Z2028,(R (R Z6248 u16 16) u88 88),Z2028,Z2028⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z7041 u88 88),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨Z35,(R u109 Z3145 109),(R (R Z7332 u16 16) u88 88),Z35⟩,⟨Z753,(R (R Z4584 u62 62) u126 126),Z753,Z753⟩,⟨(R u30 Z1467 30),Z5616,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2225 43),(R Z6488 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z190,Z3493,(R Z7525 u92 92),Z190⟩,⟨Z986,Z4849,Z986,Z986⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5837 u62 62) u126 126),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6794 u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z354,Z3712,Z354,Z354⟩,⟨Z1128,Z5196,Z1128,Z1128⟩,⟨Z1887,Z6094,Z1887,Z1887⟩,⟨(R u113 Z2557 113),(R Z6927 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4042 u62 62) u126 126),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u30 Z1312 30),Z5372,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2056,(R Z6304 u88 88),Z2056,Z2056⟩,⟨(R u120 Z2818 120),(R Z7112 u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u128 (R u120 Z3298 120) 128),(R (R Z7358 u16 16) u92 92),(R u65 Z68 65)⟩,⟨Z812,Z4676,Z812,Z812⟩,⟨(R Z1515 u94 94),Z5662,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨Z2242,(R Z6562 u92 92),Z2242,Z2242⟩⟩,⟨⟨(R u65 Z233 65),Z3557,Z7586,(R u65 Z233 65)⟩,⟨Z1003,Z4897,Z1003,Z1003⟩,⟨Z1769,Z5978,Z1769,Z1769⟩,⟨(R Z2457 u16 16),(R Z6824 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z381,Z3762,Z381,Z381⟩,⟨(R u23 Z1156 23),Z5235,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1950,Z6140,Z1950,Z1950⟩,⟨(R u113 Z2616 113),(R Z6959 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4220,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1353,(R (R Z5401 u62 62) u126 126),Z1353,Z1353⟩,⟨Z2084,(R Z6364 u92 92),Z2084,Z2084⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7178 u16 16) u92 92),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3351,Z7417,(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4746,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1579,Z5709,Z1579,Z1579⟩,⟨(R u107 Z2277 107),(R Z6719 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z286,Z3604,(R (R Z7649 u88 88) u92 92),Z286⟩,⟨(R (R Z1040 u88 88) u92 92),Z4953,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u43 Z1804 43),Z6014,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2509 113),Z6869,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3816,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u23 Z1203 23),Z5276,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1988,(R Z6188 u88 88),Z1988,Z1988⟩,⟨(R u49 Z2688 49),(R Z6979 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z609,(R (R Z4308 u62 62) u126 126),Z609,Z609⟩,⟨Z1397,Z5453,Z1397,Z1397⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6410 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2971 u62 62),(R Z7230 u88 88),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u60 Z3068 60),(R Z7312 u16 16),(R u65 Z21 65)⟩,⟨(R u30 (R u14 Z677 14) 30),(R (R Z4508 u62 62) u126 126),(R u30 (R u14 Z677 14) 30),(R u30 (R u14 Z677 14) 30)⟩,⟨(R u60 Z1423 60),Z5592,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2205,(R Z6464 u88 88),Z2205,Z2205⟩⟩,⟨⟨Z177,Z3452,Z7468,Z177⟩,⟨Z934,Z4803,Z934,Z934⟩,⟨Z1610,Z5769,Z1610,Z1610⟩,⟨(R u109 Z2322 109),(R Z6774 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z331,Z3671,(R Z7745 u92 92),Z331⟩,⟨(R u30 Z1104 30),(R (R Z5019 u62 62) u126 126),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1861,(R Z6062 u92 92),Z1861,Z1861⟩,⟨(R u49 Z2529 49),Z6906,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z495,Z3883,Z495,Z495⟩,⟨Z1292,Z5352,Z1292,Z1292⟩,⟨Z2038,(R (R Z6256 u16 16) u92 92),Z2038,Z2038⟩,⟨(R u120 Z2772 120),(R Z7062 u16 16),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3153 u126 126),(R (R Z7337 u16 16) u88 88),(R u1 Z40 1)⟩,⟨Z761,Z4600,Z761,Z761⟩,⟨(R u30 Z1472 30),(R (R Z5636 u62 62) u126 126),(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u107 Z2229 107),Z6514,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z194,Z3501,Z7552,Z194⟩,⟨Z991,Z4858,Z991,Z991⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5855 u62 62) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2360 109),Z6801,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z360,Z3719,Z360,Z360⟩,⟨(R (R Z1143 u88 88) u94 94),Z5201,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u45 Z1892 45),(R Z6108 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2576 49),(R Z6934 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u43 Z525 43),Z4062,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u30 Z1318 30),Z5377,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2064,Z6332,Z2064,Z2064⟩,⟨Z2830,(R Z7116 u88 88),Z2830,Z2830⟩⟩⟩,⟨⟨⟨Z87,(R u128 (R (R Z3313 u124 124) u126 126) 128),(R Z7372 u16 16),Z87⟩,⟨Z823,(R (R Z4688 u62 62) u126 126),Z823,Z823⟩,⟨(R u30 (R u14 Z1522 14) 30),(R (R Z5670 u62 62) u126 126),(R u30 (R u14 Z1522 14) 30),(R u30 (R u14 Z1522 14) 30)⟩,⟨(R u43 Z2246 43),Z6634,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z247,Z3572,(R Z7595 u92 92),Z247⟩,⟨Z1007,Z4924,Z1007,Z1007⟩,⟨Z1774,Z5986,Z1774,Z1774⟩,⟨(R u128 Z2477 128),Z6833,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z388,Z3767,Z388,Z388⟩,⟨(R u23 Z1160 23),Z5248,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1962,Z6152,Z1962,Z1962⟩,⟨(R u60 Z2642 60),Z6964,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z579,(R (R Z4248 u62 62) u126 126),Z579,Z579⟩,⟨(R Z1358 u94 94),(R (R Z5410 u62 62) u126 126),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2088,Z6378,Z2088,Z2088⟩,⟨(R u49 Z2911 49),(R Z7190 u88 88),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨Z139,Z3359,(R (R Z7424 u88 88) u92 92),Z139⟩,⟨Z905,Z4773,Z905,Z905⟩,⟨(R u23 Z1583 23),(R (R Z5723 u62 62) u126 126),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 Z2301 45),(R Z6732 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3616,(R Z7663 u88 88),(R Z295 u78 78)⟩,⟨Z1076,(R (R Z4964 u62 62) u126 126),Z1076,Z1076⟩,⟨(R u107 Z1819 107),Z6032,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2513 113),Z6884,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3842,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u23 Z1209 23),(R (R Z5290 u62 62) u126 126),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1992,Z6206,Z1992,Z1992⟩,⟨(R u113 Z2713 113),(R Z6995 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4362 u62 62) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1403,(R (R Z5471 u62 62) u126 126),Z1403,Z1403⟩,⟨Z2155,Z6422,Z2155,Z2155⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7238 u92 92),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u60 Z3076 60),(R Z7321 u16 16),(R u65 Z25 65)⟩,⟨(R (R u14 Z693 14) u16 16),(R (R Z4546 u62 62) u126 126),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u60 Z1428 60),Z5598,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u43 Z2214 43),(R Z6472 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z181,Z3462,Z7479,Z181⟩,⟨Z960,(R (R Z4811 u62 62) u126 126),Z960,Z960⟩,⟨(R Z1620 u87 87),(R (R Z5781 u62 62) u126 126),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2326 109),Z6780,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z344,Z3680,Z7797,Z344⟩,⟨(R u30 Z1109 30),(R (R Z5034 u62 62) u126 126),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1875,Z6074,Z1875,Z1875⟩,⟨(R u113 Z2549 113),Z6915,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z505,(R (R Z3966 u62 62) u126 126),Z505,Z505⟩,⟨Z1302,Z5358,Z1302,Z1302⟩,⟨Z2046,(R Z6276 u16 16),Z2046,Z2046⟩,⟨(R Z2785 u126 126),Z7091,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3235 u64 64),(R (R Z7341 u16 16) u88 88),(R u1 Z44 1)⟩,⟨Z773,Z4624,Z773,Z773⟩,⟨Z1504,(R (R Z5645 u62 62) u126 126),Z1504,Z1504⟩,⟨(R u107 Z2234 107),(R Z6542 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3521,(R Z7570 u88 88),(R u1 Z206 1)⟩,⟨Z995,Z4867,Z995,Z995⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5954,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6810,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z369,Z3733,Z369,Z369⟩,⟨(R (R Z1147 u88 88) u94 94),Z5207,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u109 Z1918 109),Z6118,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2591 49),Z6941,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u43 Z532 43),Z4088,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1323,Z5383,Z1323,Z1323⟩,⟨Z2076,Z6340,Z2076,Z2076⟩,⟨(R u120 Z2869 120),Z7161,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3324,(R Z7386 u16 16),(R u1 Z92 1)⟩,⟨(R Z827 u78 78),(R (R Z4704 u62 62) u126 126),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u30 (R u14 Z1533 14) 30),(R (R Z5691 u62 62) u126 126),(R u30 (R u14 Z1533 14) 30),(R u30 (R u14 Z1533 14) 30)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6674,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩⟩,⟨⟨(R u14 Z262 14),Z3581,Z7623,(R u14 Z262 14)⟩,⟨Z1018,Z4939,Z1018,Z1018⟩,⟨Z1778,Z5998,Z1778,Z1778⟩,⟨(R u49 Z2490 49),(R Z6843 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z397,Z3774,Z397,Z397⟩,⟨(R u23 Z1164 23),Z5257,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1969,(R Z6169 u16 16),Z1969,Z1969⟩,⟨(R u120 Z2661 120),Z6969,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z589,Z4273,Z589,Z589⟩,⟨Z1362,Z5433,Z1362,Z1362⟩,⟨(R u120 Z2092 120),Z6386,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u113 Z2930 113),(R Z7203 u88 88),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨Z158,Z3394,(R Z7429 u88 88),Z158⟩,⟨Z920,Z4786,Z920,Z920⟩,⟨(R u23 Z1587 23),(R (R Z5745 u62 62) u126 126),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u45 Z2309 45),(R Z6738 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3620,(R Z7668 u88 88),(R Z299 u78 78)⟩,⟨(R Z1090 u87 87),(R (R Z4989 u62 62) u126 126),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1833,(R Z6038 u16 16),Z1833,Z1833⟩,⟨(R u113 Z2517 113),(R Z6889 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z459,Z3859,Z459,Z459⟩,⟨(R Z1227 u56 56),(R (R Z5305 u62 62) u126 126),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1996,Z6220,Z1996,Z1996⟩,⟨(R u113 Z2720 113),Z7016,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4430,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R Z1409 u92 92),(R (R Z5486 u62 62) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2176,Z6430,Z2176,Z2176⟩,⟨(R (R Z2998 u124 124) u126 126),Z7281,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u45 Z3117 45),(R Z7326 u16 16),(R u65 Z30 65)⟩,⟨(R Z748 u16 16),Z4554,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u60 Z1432 60),Z5609,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u43 Z2219 43),(R Z6480 u88 88),(R u43 Z2219 43),(R u43 Z2219 43)⟩⟩,⟨⟨Z186,Z3467,(R Z7506 u88 88),Z186⟩,⟨Z982,Z4838,Z982,Z982⟩,⟨Z1625,(R (R Z5816 u62 62) u126 126),Z1625,Z1625⟩,⟨(R u45 Z2330 45),Z6787,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z350 u87 87),Z3694,Z7805,(R Z350 u87 87)⟩,⟨(R u30 Z1113 30),(R (R Z5045 u62 62) u126 126),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1882,Z6084,Z1882,Z1882⟩,⟨(R u113 Z2553 113),(R (R Z6920 u16 16) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z509,Z4010,Z509,Z509⟩,⟨Z1307,Z5365,Z1307,Z1307⟩,⟨Z2050,Z6296,Z2050,Z2050⟩,⟨(R u23 Z2805 23),Z7105,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u128 Z3241 128),(R (R Z7354 u16 16) u92 92),(R u65 Z64 65)⟩,⟨Z808,(R (R Z4666 u62 62) u126 126),Z808,Z808⟩,⟨Z1509,Z5656,Z1509,Z1509⟩,⟨(R u107 Z2238 107),(R Z6552 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u65 Z226 65),Z3546,(R Z7574 u88 88),(R u65 Z226 65)⟩,⟨Z999,(R (R Z4881 u62 62) u126 126),Z999,Z999⟩,⟨Z1754,(R Z5968 u16 16),Z1754,Z1754⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6819 u88 88) u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z377 u16 16),Z3758,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1152 23),Z5216,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u109 Z1931 109),Z6126,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2605 113),(R Z6947 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4116 u62 62) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1327,Z5392,Z1327,Z1327⟩,⟨Z2080,(R Z6356 u88 88),Z2080,Z2080⟩,⟨(R u128 (R u120 Z2877 120) 128),(R Z7173 u16 16),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3328,Z7405,(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4732 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u23 Z1574 23),Z5697,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u107 Z2270 107),Z6694,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z276,Z3591,(R (R Z7644 u88 88) u92 92),Z276⟩,⟨(R (R Z1036 u88 88) u92 92),Z4944,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1782,Z6006,Z1782,Z1782⟩,⟨(R u49 Z2505 49),Z6858,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3800,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u23 Z1168 23),Z5267,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1981,Z6180,Z1981,Z1981⟩,⟨Z2670,(R Z6975 u88 88),Z2670,Z2670⟩⟩,⟨⟨Z596,Z4294,Z596,Z596⟩,⟨Z1382,Z5438,Z1382,Z1382⟩,⟨Z2097,(R Z6402 u88 88),Z2097,Z2097⟩,⟨Z2946,Z7223,Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z162,Z3418,Z7441,Z162⟩,⟨Z924,Z4790,Z924,Z924⟩,⟨Z1591,Z5754,Z1591,Z1591⟩,⟨(R u109 Z2313 109),(R Z6752 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z309,Z3639,(R Z7675 u88 88),Z309⟩,⟨Z1095,(R (R Z5000 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1843,Z6046,Z1843,Z1843⟩,⟨(R u113 Z2521 113),Z6895,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u14 Z471 14),Z3863,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1276,Z5340,Z1276,Z1276⟩,⟨Z2018,(R Z6240 u16 16),Z2018,Z2018⟩,⟨Z2734,Z7024,Z2734,Z2734⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4462 u62 62) u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1414,Z5494,Z1414,Z1414⟩,⟨Z2195,Z6440,Z2195,Z2195⟩,⟨(R u43 Z3018 43),(R Z7296 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42028 ok42028)
