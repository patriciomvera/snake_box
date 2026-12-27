import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s13530 : Store4 := (node (node (node (node (node (lf 1204359) (lf 1941701) (lf 3375425) (lf 140753327874156)) (node (lf 1288063580369010702) (lf 9076798002143725928598) (lf 107212987285534) (lf 140748897353770)) (node (lf 16107577512) (lf 16577798375) (lf 711652306961285144) (lf 16107577512)) (node (lf 4228309023) (lf 974903) (lf 1080977167783411756) (lf 4228309023))) (node (node (lf 40134926082057) (lf 1712209) (lf 3424599) (lf 130851414065166)) (node (lf 1368103) (lf 16711950553) (lf 107215269134380) (lf 1368103)) (node (lf 101717107957927) (lf 9150666052578913616040) (lf 819741997224263710) (lf 101717107957927)) (node (lf 106115624272048) (lf 9445854497302812360888) (lf 8855446061760190873654) (lf 106115624272048))) (node (node (lf 113260302033030) (lf 15101206729) (lf 3482023) (lf 114361021104176)) (node (lf 101716705222823) (lf 1843423) (lf 927848738507571264) (lf 101716705222823)) (node (lf 66524816023577) (lf 7449731119) (lf 954855485616783400) (lf 66524816023577)) (node (lf 5302198343) (lf 17249018097) (lf 2097363) (lf 5302198343))) (node (node (lf 10671546515) (lf 974937) (lf 3539327) (lf 2097212)) (node (lf 35737416622125) (lf 1925349) (lf 109955994976272) (lf 35737416622125)) (node (lf 1116998273120665752) (lf 141303419347121) (lf 1008906378532012076) (lf 1116998273120665752)) (node (lf 114912455614601) (lf 3424537) (lf 1004417077924724784) (lf 114912455614601)))) (node (node (node (lf 4630814725) (lf 12322785372643846045710) (lf 3547567) (lf 17180983304)) (node (lf 122058542669974) (lf 8120901717) (lf 900827138461597726) (lf 936845484885508144)) (node (lf 12282388627) (lf 66528037642281) (lf 864774695634173976) (lf 12282388627)) (node (lf 106115691372703) (lf 16577880247) (lf 1117009263874179116) (lf 106115691372703))) (node (node (lf 109961364447366) (lf 53331750412305) (lf 3375457) (lf 97867541135396)) (node (lf 26940786663461) (lf 16711884953) (lf 116561319460908) (lf 26940786663461)) (node (lf 3825655833) (lf 15772246187) (lf 954849988058644510) (lf 3825655833)) (node (lf 581699) (lf 9445854496202495295672) (lf 14161313828) (lf 581699))) (node (node (lf 1466515) (lf 1080987069898670280) (lf 3424633) (lf 101167015591986)) (node (lf 26941055131685) (lf 1585320401323098192) (lf 1117005970372755534) (lf 26941055131685)) (node (lf 136902151184567) (lf 1080995317913796814) (lf 100059182383148) (lf 136902151184567)) (node (lf 15503794375) (lf 17248952513) (lf 1004399484933111844) (lf 15503794375))) (node (node (lf 12282159239) (lf 974871) (lf 107215269134352) (lf 7674593222366639472676)) (node (lf 62126769446959) (lf 1990891) (lf 131948911886352) (lf 62126769446959)) (node (lf 1458346) (lf 2007157) (lf 927847081589604396) (lf 1458346)) (node (lf 8560262138234951729288) (lf 3359007) (lf 140751649767472) (lf 8560262138234951729288)))) (node (node (node (lf 10134610055) (lf 114912858300559) (lf 3424585) (lf 6494001586253917896712)) (node (lf 1400995) (lf 6510288921) (lf 1080971123556745246) (lf 140749300006960)) (node (lf 7852154917) (lf 136904835915945) (lf 1080947480969183256) (lf 7852154917)) (node (lf 35738222010417) (lf 13872496543863466033208) (lf 1080963973643681838) (lf 35738222010417))) (node (node (lf 43432789811215) (lf 62127843385361) (lf 3490145) (lf 134151425392676)) (node (lf 57727649128487) (lf 761883) (lf 109964249595950) (lf 57727649128487)) (node (lf 66524279136281) (lf 1941739) (lf 1116979577059917854) (lf 66524279136281)) (node (lf 1613893) (lf 2097388) (lf 14966718512) (lf 1613893))) (node (node (lf 14228324498) (lf 1990867) (lf 3539321) (lf 104465953177656)) (node (lf 59926403964965) (lf 193520556769360) (lf 86864371630096) (lf 59926403964965)) (node (lf 106115288604825) (lf 1974385) (lf 116553870065708) (lf 106115288604825)) (node (lf 1646665) (lf 141303956119745) (lf 1062965521542905892) (lf 1646665))) (node (node (lf 1261056275853262856) (lf 1777863) (lf 131954482479120) (lf 7674638258362913259556)) (node (lf 62126769446957) (lf 8929278100447367282850) (lf 954863182198259728) (lf 62126769446957)) (node (lf 35738356211759) (lf 16443662549) (lf 1116998268757737516) (lf 35738356211759)) (node (lf 1925323) (lf 3522847) (lf 116012436029500) (lf 1925323)))) (node (node (node (lf 1122313) (lf 8781650092566125297862) (lf 3457359) (lf 8560081958509419560968)) (node (lf 11275640994) (lf 15101272277) (lf 107214597963820) (lf 11275640994)) (node (lf 7852236837) (lf 132506789159081) (lf 9150404799263056248856) (lf 7852236837)) (node (lf 1441187618913452080) (lf 136905775456441) (lf 9150449851752004452406) (lf 1441187618913452080))) (node (node (lf 10604372102) (lf 16174948559) (lf 3178861) (lf 129753781469226)) (node (lf 31338833158153) (lf 614427) (lf 136352529055790) (lf 31338833158153)) (node (lf 3825541145) (lf 1957999) (lf 819747494782402600) (lf 3825541145)) (node (lf 125908377215173) (lf 210014909153342) (lf 15839420524) (lf 125908377215173))) (node (node (lf 3691241495) (lf 12544308438262711230546) (lf 3383707) (lf 13153894460)) (node (lf 59927477755949) (lf 140752589668560) (lf 1080956277062172688) (lf 59927477755949)) (node (lf 1116998273120780456) (lf 13577312605488242360368) (lf 864791188308672556) (lf 1116998273120780456)) (node (lf 99135164195684672269221896) (lf 3457297) (lf 1004403883784994864) (lf 99135164195684672269221896))) (node (node (lf 972878684850667656) (lf 2023635) (lf 927848735823216664) (lf 140748494700580)) (node (lf 62126769446929) (lf 16443547845) (lf 954876376337989648) (lf 62126769446929)) (node (lf 4362592303) (lf 1117027414004498644) (lf 1080973869248479276) (lf 4362592303)) (node (lf 1941707) (lf 3424567) (lf 1071979320820219984) (lf 1941707))))) (node (node (node (node (lf 1597575) (lf 129756332376260) (lf 3440961) (lf 140753462091886)) (node (lf 1288063580368977934) (lf 1777753) (lf 819744752982736926) (lf 828759092486406192)) (node (lf 16107700401) (lf 15503777959) (lf 756688303235072024) (lf 16107700401)) (node (lf 4228243487) (lf 16712130803) (lf 1117005965339246636) (lf 4228243487))) (node (node (lf 92919001325703) (lf 53331750412361) (lf 3473751) (lf 17181032462)) (node (lf 100616656707719) (lf 15101272217) (lf 109962102112300) (lf 100616656707719)) (node (lf 9076653869361651826838) (lf 7449976939) (lf 864777994169057310) (lf 9076653869361651826838)) (node (lf 1153027620231119024) (lf 9445854497302812229816) (lf 9150666024534118629430) (lf 1153027620231119024))) (node (node (lf 10035389090457605750792) (lf 16174948553) (lf 3506545) (lf 129754184122416)) (node (lf 97318121824393) (lf 1827023) (lf 954876383787122766) (lf 97318121824393)) (node (lf 66524279021593) (lf 132507192090831) (lf 1008898681950535720) (lf 66524279021593)) (node (lf 6912811079) (lf 17249018081) (lf 2097375) (lf 6912811079))) (node (node (lf 12282159251) (lf 729111) (lf 107212584452112) (lf 134154378182736)) (node (lf 26941189365777) (lf 1876163) (lf 113254932512784) (lf 26941189365777)) (node (lf 12752142506) (lf 132506789224625) (lf 1080963973643681836) (lf 12752142506)) (node (lf 8560262142083443769540) (lf 3473689) (lf 1044957720908464176) (lf 8560262142083443769540)))) (node (node (node (lf 4764852231) (lf 12322920481182758551566) (lf 3342661) (lf 6125057697579801018376)) (node (lf 303139) (lf 5973385241) (lf 927848736225869854) (lf 1044931877553012784)) (node (lf 1089971177395601554) (lf 62129453998121) (lf 900803493190008856) (lf 1089971177395601554)) (node (lf 12819292319) (lf 2039929) (lf 1080987063388209196) (lf 12819292319))) (node (node (lf 109962438312073) (lf 62127843434513) (lf 3408225) (lf 101166076067876)) (node (lf 22542605918217) (lf 761939) (lf 123156241842220) (lf 22542605918217)) (node (lf 8120639543) (lf 1941613) (lf 1008893184392396830) (lf 8120639543)) (node (lf 1614019) (lf 17248985325) (lf 14966620196) (lf 1614019))) (node (node (lf 1253523) (lf 696403) (lf 3449251) (lf 11945869362)) (node (lf 33538393350187) (lf 1585320401323098192) (lf 1117015865977405536) (lf 33538393350187)) (node (lf 101717107875993) (lf 131957436268750) (lf 105557411610668) (lf 101717107875993)) (node (lf 13490512007) (lf 17248821441) (lf 116009483075620) (lf 13490512007))) (node (node (lf 1253401) (lf 12618104419557378146326) (lf 113262784528400) (lf 8560036937906308562980)) (node (lf 62125695688721) (lf 1925315) (lf 136347495268368) (lf 62125695688721)) (node (lf 4362575917) (lf 7852679253) (lf 954868679756480556) (lf 4362575917)) (node (lf 8560262142083443769480) (lf 3440927) (lf 140752455073840) (lf 8560262142083443769480)))) (node (node (node (lf 11208351879) (lf 131405666967751) (lf 3457353) (lf 8560036922513145774088)) (node (lf 1466531) (lf 8120901705) (lf 1116999920575774750) (lf 8560226095687728234544)) (node (lf 4094107685) (lf 136904835899561) (lf 1116976278525018136) (lf 4094107685)) (node (lf 1441187619047702584) (lf 13872496543862660726840) (lf 1117005965339246638) (lf 1441187619047702584))) (node (node (lf 43433863553039) (lf 62128917192721) (lf 3514795) (lf 17181212708)) (node (lf 57727112241161) (lf 1007699) (lf 113262784528430) (lf 57727112241161)) (node (lf 4362543145) (lf 16175177957) (lf 8855256897381701435422) (lf 4362543145)) (node (lf 55531042054213) (lf 1999084) (lf 1728572) (lf 55531042054213))) (node (node (lf 1237015) (lf 1728659) (lf 3187075) (lf 134152767569976)) (node (lf 59927477723179) (lf 1153045214564909264) (lf 954849988058529808) (lf 59927477723179)) (node (lf 136902151184553) (lf 62129856946281) (lf 123151745138732) (lf 136902151184553)) (node (lf 57729796874311) (lf 1157561459784024256) (lf 1004399485067329574) (lf 57729796874311))) (node (node (lf 1261056277933662230) (lf 2023641) (lf 136352529055760) (lf 8560081973902582349860)) (node (lf 35737416572945) (lf 6778560549) (lf 1080963973643681808) (lf 35737416572945)) (node (lf 35738356211743) (lf 16712114405) (lf 927851479636181036) (lf 35738356211743)) (node (lf 15772278987) (lf 3326245) (lf 129756532932668) (lf 15772278987)))) (node (node (node (lf 22541666230281) (lf 8191291231262545068174) (lf 3539279) (lf 1153022668803866632)) (node (lf 125355601207458) (lf 14564368585) (lf 105557411594275) (lf 125355601207458)) (node (lf 1387172460931514418) (lf 136904835670185) (lf 9150449835259330035736) (lf 1387172460931514418)) (node (lf 141300197744825) (lf 141303956283625) (lf 8855337975369133785142) (lf 141300197744825))) (node (node (lf 113260302033030) (lf 123709085573321) (lf 3375473) (lf 17181261866)) (node (lf 57727112224777) (lf 1007643) (lf 927848737836482614) (lf 57727112224777)) (node (lf 8120639529) (lf 7584211023) (lf 864783491727196200) (lf 8120639529)) (node (lf 15369674949) (lf 210014909087806) (lf 15839518828) (lf 15369674949))) (node (node (lf 10671562903) (lf 16443416773) (lf 3441023) (lf 15570108476)) (node (lf 59927477723173) (lf 1153045214564909264) (lf 3087368208) (lf 59927477723173)) (node (lf 1116998273120780440) (lf 13577312604388730732592) (lf 900819985864507436) (lf 1116998273120780440)) (node (lf 99135754527523827993837576) (lf 3522833) (lf 116010288382000) (lf 99135754527523827993837576))) (node (node (lf 1302559) (lf 1728663) (lf 878294296917508126) (lf 7674638259462424887334)) (node (lf 132504104607913) (lf 16443547813) (lf 1008922871206674448) (lf 132504104607913)) (node (lf 4362592287) (lf 2023543) (lf 1117002666804314156) (lf 4362592287)) (node (lf 15906513093) (lf 3506487) (lf 1098994321514725456) (lf 15906513093))))) (node (node (node (node (lf 1597587) (lf 44535523106831) (lf 3506497) (lf 96766150443016)) (node (lf 10551816850382935736334) (lf 6510288981) (lf 878301993499017246) (lf 7674674293757002055728)) (node (lf 131954281685160) (lf 1908841) (lf 83565971079192) (lf 131954281685160)) (node (lf 12953575607) (lf 16712130791) (lf 1008922871206674476) (lf 12953575607))) (node (node (lf 110511187370119) (lf 62127843434569) (lf 3490135) (lf 93469494558756)) (node (lf 1035920284480454790) (lf 16711885001) (lf 109964249595948) (lf 1035920284480454790)) (node (lf 1515577) (lf 15906726059) (lf 900806791724892190) (lf 1515577)) (node (lf 140750441922744) (lf 9187586568371679461560) (lf 14966439950) (lf 140750441922744))) (node (node (lf 1225023082331250702) (lf 16175079633) (lf 3375481) (lf 130853695766576)) (node (lf 8560118005452542083208) (lf 1826975) (lf 1008919579315667022) (lf 8560118005452542083208)) (node (lf 106115288719529) (lf 132507192058063) (lf 1080956277062205480) (lf 106115288719529)) (node (lf 98531217785703672605851654) (lf 17249018049) (lf 1004393987374891044) (lf 98531217785703672605851654))) (node (node (lf 10671546503) (lf 974919) (lf 107212987154448) (lf 17181868148)) (node (lf 35737416622121) (lf 1925351) (lf 116553870049296) (lf 35737416622121)) (node (lf 1556658) (lf 141303419117745) (lf 1116992771199516716) (lf 1556658)) (node (lf 7969930299079227113608) (lf 3490073) (lf 1062965522348212272) (lf 7969930299079227113608)))) (node (node (node (lf 9597689991) (lf 12322920481182758518798) (lf 3342663) (lf 6493992579054663139336)) (node (lf 1351843) (lf 6510288969) (lf 954870333990141982) (lf 1062946276330930224)) (node (lf 4094058533) (lf 66527500509225) (lf 954846689523761176) (lf 4094058533)) (node (lf 105565935550622) (lf 66528306077753) (lf 1117015860944044076) (lf 105565935550622))) (node (node (lf 1171471) (lf 62128917192777) (lf 3440993) (lf 11006345252)) (node (lf 57727112241189) (lf 761931) (lf 123158389325868) (lf 57727112241189)) (node (lf 35737953558553) (lf 1639370194860933164) (lf 1080950779504066590) (lf 35737953558553)) (node (lf 1630403) (lf 17181868268) (lf 14161362986) (lf 1630403))) (node (node (lf 1745043) (lf 1745107) (lf 3473785) (lf 134152364916786)) (node (lf 59926672416811) (lf 193520556802136) (lf 83565836697616) (lf 59926672416811)) (node (lf 136901614297257) (lf 131957436235982) (lf 109955994992684) (lf 136901614297257)) (node (lf 15503843527) (lf 141303956250849) (lf 950373881590972452) (lf 15503843527))) (node (node (lf 31337759301641) (lf 1777875) (lf 116559171977232) (lf 1153014974101405732)) (node (lf 35737416605737) (lf 1925283) (lf 100059182383120) (lf 35737416605737)) (node (lf 173727132655660) (lf 8121131093) (lf 1008911876090232876) (lf 173727132655660)) (node (lf 8560262142083443753096) (lf 3473695) (lf 1071979319209607224) (lf 8560262142083443753096)))) (node (node (node (lf 13355835527) (lf 131405666967695) (lf 3359055) (lf 6789194527430081380360)) (node (lf 3020234789) (lf 5973286937) (lf 92369915838504) (lf 1153035865627951152)) (node (lf 7852236857) (lf 136905372803273) (lf 8264961083723387158552) (lf 7852236857)) (node (lf 1441187619047702576) (lf 13872496542763149099064) (lf 1080987063388209198) (lf 1441187619047702576))) (node (node (lf 43433863667727) (lf 14027448521) (lf 3539297) (lf 96768432144426)) (node (lf 26940786647049) (lf 679963) (lf 123158389325870) (lf 26940786647049)) (node (lf 4362543129) (lf 1974509) (lf 9150512888952648220702) (lf 4362543129)) (node (lf 11953940565910645915652) (lf 17181868268) (lf 1826876) (lf 11953940565910645915652))) (node (node (lf 2080579607) (lf 1744981) (lf 3416479) (lf 17181376568)) (node (lf 33538393350181) (lf 123709958062288) (lf 92361929850896) (lf 33538393350181)) (node (lf 136901614182553) (lf 62129722695761) (lf 131948911902764) (lf 136901614182553)) (node (lf 57729259986953) (lf 3547567) (lf 1044957720237375526) (lf 57729259986953))) (node (node (lf 10330573028832560988168) (lf 1777815) (lf 878288798956634136) (lf 1153018272636338212)) (node (lf 62126769446953) (lf 15638241445) (lf 954868679756480528) (lf 62126769446953)) (node (lf 4362592311) (lf 16712114389) (lf 954873077803057196) (lf 4362592311)) (node (lf 1712331) (lf 3391797) (lf 17181696060) (lf 1712331)))) (node (node (node (lf 40133852274697) (lf 8781650092566125265038) (lf 3391829) (lf 96766553096206)) (node (lf 125355601207458) (lf 16711885013) (lf 105564055535660) (lf 125355601207458)) (node (lf 93696104730989123407855638) (lf 9150666052579048063144) (lf 756691601769955358) (lf 93696104730989123407855638)) (node (lf 141300197744817) (lf 141303956283577) (lf 8855364996966898057270) (lf 141300197744817))) (node (node (lf 13825597574) (lf 132505178595529) (lf 3441009) (lf 101166881374256)) (node (lf 57727649128457) (lf 14899888330) (lf 1080963977066709046) (lf 57727649128457)) (node (lf 8120639513) (lf 7584210991) (lf 900812289283031080) (lf 8120639513)) (node (lf 1026937276696404162) (lf 210014640652350) (lf 15973736558) (lf 1026937276696404162))) (node (node (lf 10268893319) (lf 1098997070630109380) (lf 3473791) (lf 15838576700)) (node (lf 61026184060967) (lf 106994141370981130044981282) (lf 100059182366736) (lf 61026184060967)) (node (lf 1116994424628641944) (lf 132507192107241) (lf 927841584031383596) (lf 1116994424628641944)) (node (lf 99135754527527676485877768) (lf 3375385) (lf 122607358148656) (lf 99135754527527676485877768))) (node (node (lf 1288046537603203086) (lf 2023647) (lf 89620801224734) (lf 8560081975002093977638)) (node (lf 12886352040) (lf 15369543845) (lf 1080980466318344208) (lf 12886352040)) (node (lf 34638307647519) (lf 991351) (lf 954876376337989676) (lf 34638307647519)) (node (lf 1712325) (lf 3326269) (lf 140751650029648) (lf 1712325))))) (node (node (node (node (lf 106663500726406) (lf 12322920481182758551622) (lf 3522881) (lf 114358336749576)) (node (lf 122056462221454) (lf 5973385289) (lf 878307491057238046) (lf 8781478938181588418608)) (node (lf 1466419) (lf 66528037642313) (lf 819738698689380376) (lf 1466419)) (node (lf 12953575583) (lf 16712130743) (lf 1080980466318344236) (lf 12953575583))) (node (node (lf 110512261243017) (lf 62128917192783) (lf 3539287) (lf 96768029491236)) (node (lf 8486322021408760414342) (lf 14564270233) (lf 116559171977260) (lf 8486322021408760414342)) (node (lf 4362543159) (lf 16040943787) (lf 927828389891768350) (lf 4362543159)) (node (lf 565315) (lf 9445854497302006923448) (lf 1071979316391034894) (lf 565315))) (node (node (lf 10035389090457605750792) (lf 132506252353737) (lf 3408249) (lf 17181311024)) (node (lf 15704875170) (lf 1843297) (lf 1080977173353726030) (lf 15704875170)) (node (lf 106115288719513) (lf 1080995317913796814) (lf 1116985074618040360) (lf 106115288719513)) (node (lf 13893181639) (lf 17248952545) (lf 950356289404665892) (lf 13893181639))) (node (node (lf 12282224791) (lf 581655) (lf 13086605328) (lf 6494001601647080685604)) (node (lf 35737416622097) (lf 1892547) (lf 123151745122320) (lf 35737416622097)) (node (lf 1556650) (lf 16443662515) (lf 900825483422728236) (lf 1556650)) (node (lf 8560226109437932765320) (lf 3522841) (lf 1071972721602969648) (lf 8560226109437932765320)))) (node (node (node (lf 11208302727) (lf 12322920480632667160590) (lf 3375433) (lf 8560027915313891016712)) (node (lf 1368227) (lf 8120967257) (lf 1008913529518686238) (lf 1071953475719888944)) (node (lf 7852236851) (lf 136904835915977) (lf 1008889885857513496) (lf 7852236851)) (node (lf 1581121) (lf 13872496543863466164312) (lf 1117024657037197356) (lf 1581121))) (node (node (lf 25840603766799) (lf 53331750363153) (lf 3473761) (lf 129753378816036)) (node (lf 26940786663433) (lf 1007709) (lf 107214597963822) (lf 26940786663433)) (node (lf 66524816023607) (lf 16175177963) (lf 1116979577059901470) (lf 66524816023607)) (node (lf 1663171) (lf 2097396) (lf 14161412144) (lf 1663171))) (node (node (lf 1745049) (lf 1728707) (lf 3506553) (lf 12348522552)) (node (lf 33538124898341) (lf 193520556802128) (lf 954846689523597328) (lf 33538124898341)) (node (lf 136901614297241) (lf 131407344877774) (lf 113254932529196) (lf 136901614297241)) (node (lf 13893165191) (lf 141303956250817) (lf 1044957720103157796) (lf 13893165191))) (node (node (lf 1261038683667218440) (lf 1827033) (lf 116561319460880) (lf 792723698397610020)) (node (lf 35737416605713) (lf 1990851) (lf 116553870065680) (lf 35737416605713)) (node (lf 1564735) (lf 16712114419) (lf 1080969471201902636) (lf 1564735)) (node (lf 1695947) (lf 3490079) (lf 140752455139384) (lf 1695947)))) (node (node (node (lf 13356032135) (lf 113813078204559) (lf 3440975) (lf 7674638242969750470664)) (node (lf 88255274378863047984037892) (lf 8120901657) (lf 107213658357800) (lf 1153052358302613552)) (node (lf 7852204069) (lf 136905372803241) (lf 8855256894083166552088) (lf 7852204069)) (node (lf 1441187619047669808) (lf 141303956300021) (lf 8855301946572114755638) (lf 1441187619047669808))) (node (node (lf 113810124955783) (lf 15101206735) (lf 3162467) (lf 11408998442)) (node (lf 57727649128485) (lf 1007691) (lf 131954482479150) (lf 57727649128485)) (node (lf 8120705081) (lf 1941733) (lf 92362064101416) (lf 8120705081)) (node (lf 14295834821) (lf 210014909153390) (lf 14161526846) (lf 14295834821))) (node (node (lf 3691192343) (lf 12544200349672429731908) (lf 3359103) (lf 12751192124)) (node (lf 59926672416805) (lf 140752589668568) (lf 954855485616750608) (lf 59926672416805)) (node (lf 864792845495894168) (lf 13577312605488510992464) (lf 136347495284780) (lf 864792845495894168)) (node (lf 99135754527527676485877828) (lf 3375377) (lf 950360688256548912) (lf 99135754527527676485877828))) (node (node (lf 1261056277933662216) (lf 1728711) (lf 107212584615960) (lf 7674674287159932289060)) (node (lf 62125695639569) (lf 15906676901) (lf 954873077803057168) (lf 62125695639569)) (node (lf 35738356146207) (lf 16443547861) (lf 1008916274136809516) (lf 35738356146207)) (node (lf 15906463941) (lf 3359031) (lf 1044957723055947856) (lf 15906463941)))) (node (node (node (lf 40134926016521) (lf 8781650092016033906830) (lf 3424597) (lf 114358739402766)) (node (lf 15302172834) (lf 15101272265) (lf 105557613084716) (lf 15302172834)) (node (lf 93696104730989123407757334) (lf 9150666052579047833768) (lf 86864505962526) (lf 93696104730989123407757334)) (node (lf 141300197695665) (lf 141303956185273) (lf 8855392018564662329398) (lf 141300197695665))) (node (node (lf 13825720463) (lf 132506252353743) (lf 3457393) (lf 11811651632)) (node (lf 57728185999369) (lf 6510321749) (lf 1080971125167358006) (lf 57728185999369)) (node (lf 66524816023593) (lf 62129856700463) (lf 927833887449907240) (lf 66524816023593)) (node (lf 1630279) (lf 1720442135784570942) (lf 2097235) (lf 1630279))) (node (node (lf 12282175639) (lf 729159) (lf 3506559) (lf 16375513148)) (node (lf 1450033) (lf 1892581) (lf 105557411594256) (lf 1450033)) (node (lf 9150449853405433495704) (lf 141303419347153) (lf 954863182198259756) (lf 9150449853405433495704)) (node (lf 128107132035271) (lf 3408153) (lf 950373882396278832) (lf 128107132035271))) (node (node (lf 1288063580369010710) (lf 1630359) (lf 107212987269150) (lf 1153018273038991402)) (node (lf 131954281685160) (lf 7047274567) (lf 1117009263874179088) (lf 131954281685160)) (node (lf 4228309039) (lf 8121147447) (lf 1008919572671741996) (lf 4228309039)) (node (lf 1941713) (lf 3350935) (lf 140752455336016) (lf 1941713))))))
set_option maxRecDepth 524288 in
private def p13530 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf2c15185030262057432a404d80ce151c1478539009a147402c8181092a140c098815f80e6057c1ee449580ce151c147804f0a820fde12582bf0a360db4356404d80ce151c14780990a72125424b82c50c7a140c02b813100e60f741f0845908960fdc21686df0a3605bc2a08089009a0194003463d81320e8602d871485a70ee4123c6f50889057e22c83e908ae1a740acc2bb0dd503761608247053e0b4a04cc53900ce151c29d812f0132057c32a863d0a8614e429d80dd0a3a019c2a3812f0132140c14b817300b21c2c22c807307d20f8434e844b056210b416640998a72019c2a3853b025e1254027854101320564315836d0c9e043432983a10c9114f615f836d0da9037629c80670a8e14ec097853d02be195406e863d878e135429d8545020a03e431e40dd8a86019c29d853d02be140c29c80670a8e04bc14b805706fe05d4328870b08b20fdc22b83b9055e0b3421a80dd080f1024203453d858a14ec38c82a30a7a0b5a38ec51b086210cc227871b86da0e4238cc54300ce1354162805b011214e42a3853b025e0dfc38c845908ae019c2a3828f02de0ee415782cd086210cc29b840501ce065a38cc4290a361c62371c45d0833110420c453d80b60b1404482a305aa14e4033854706fe0f1c2a286e308ae116429e82890e33013c2a046e382de1b8a29ec53900ce151c097837f088a0e4c18382410a791bbe00e80748dbf019c2a3837f0e2a061c029805b02ca140c083813102391b761e582d68db30a4c369c3070725019e36c86d3078a019a29fc1830ddd0b260c281a083bf0a3411682c881ff094415e406780ce09b413786df00d30af40fc83b280cf03fc28e853b02f61b7429c8495092e019c031c06300d2001a033c53b01fe14740bd87190a0614fc36983c10a8a1b7429c838700ce1b7c1d283050522135408280f90d3608cc2d78641085a0a0422581bf03be104429e801d03b914fe36983c10a8a0b0c29f833b05ca16f238cc0ff0a3a1b4c29d817b009e150415f851b0daa10c421984050782151426a810501f2065c08a863e81ff0b1437486d3078203fc29c43a3870e0e8a38bc26700e11c56162818701111b8e37183bc8dfb1004202845908660fa421886fd00fd03fe2a280670a7614dc07f80e9024e18f2389c6e500aa10d403f83f188120fc208bc64f0cbe045c316406780ce0f1436943f988960fe2386c0730e0310b4373c44b07c11b7637386eb08ae117c22c843308520fbc38082b10d39019e29d80670a3a1b4c36c817b024a1c34281805505221c440cb83c10db91c46200840508b210cc1f4843100fe1c3e15882cc8dcf0aec157869d0dce1c02386c17b024a053c29c838100b21c3c0c9804f0a820afc28d86d50852043c384c45907ee0472369c6df0cca12543308119013218ca033c70900ce0f0c2a146c58d8a115a033c709058a14ec369870d0112019c0ab470d824a05bc0c585370a721c3c0cb80e90e191b4e29d8709058a049402d814f011214e40b784d50da61c3e200840508b210cc22b84310de20abc380470d87821512385c3dd00e51c2629d853709aa03f4073864681bb05bc0c581970a7214dc1c08057077a037408f46e78dce0fa237fc6ff00fd1c1e0db825c8e03146c166854105221c02382c24d04b91c0e21984308e03013c28146ff8d4e01ca37ec26305991bee01785368df303a40cb46ef867a0eea373c4590851062616281890dcd1b7e1ba85410dbe0da436586ee8da7065c1e080f90a890f7e09a83de883b0a2c12586d287bf092c145805500e60f741ef845908aa0fa420e807f0562096237bc2a5062a0e9a36bc2c105421b5a37ac45908ad1bce19a83b08de30e040ba83b88ddf1b542a146ed8852146a375c38103020ee2374c18b0dcf019c04446dd8dba1512372c29105991b8e19e85368dc3012c00346df857e1b6236ec0e90a6d1b6e16082d68db3150c365c2c10d951ab635682588daf0f4416b441f8896107a36ac24b050a0964356851a8da70964039841d08aa0f7a368c6a900fd1b2e15086ca8d9f0dbc1b982f08d9b10cc1f746cb87860b5a364c4310866113a363c3e90d8b116420046bd85821af204bc009012d0c0e0a0829700e9005e0478303002d114e227803988660f92008c03900220a02085c09306ce042a060c1f90579029e06080a686030c0417844398396001a21bc29b0501005e00b80a687430d9c34c4273874209cc1d443e780ea0f561ea83e685bb0b7421c8453086d1b0e17d808d811a026a360c06902451afe19280c6813f023404f40018002072c02882a703d50bf60468098813b023417e809c864f0c9c06346bd85320b5235dc45907d11ae613583eb0896108235bc547061615ea35ac37d07261ace0cb844d8892112c2014321889a0c7e220841285bf0c8416f831e8c1f03ac071856e879b02c4054860e84370b0415083cd05ad07b6160823703de086a0f3c1ed04e2079a358c08d05fa027a357c2a700f11ab621586ab88aa1072354c26907710d3616181c703de08d410d434b83de080a172c34d05ca0d2a353c3e908b20f72352c14f055201e2351c3b907de10cc22f46a1818e0ca415e469f86620cdc178459982e61a7228dc285057e0b3228cc519026a04a42cc45198a36049c28c469d80b201fa34dc23305220b42176c2ed05c2027a34cc0490215) (ReplayFast.packedGroup 6 0x19de14f80a4883f04f403742738ca215c20a6c50905161b9c20f814d04e609621f2c05500620f92334c41907d9192612083690c91194614884328c9304f40398269072107a60d8830503d1109e103831f856e0eda135c6bb0dea05660ac840883db0df428484df003a0a5c183823100aa092c36f8427005a00c42b481ed037e09ac18f81dc869b00b4018834c884f109c041461b8832082a2ecc37d076d114e2eb84530bb1076614e83750e0a01c40d8826703b1185e1488615860e183e38b81dc8bc30df41dc440b857e0cd4284829109be08a42b481ef04060b3421586ab0815176609887188baf015c0988074892f0adc1044459805a011c075854a88af137c2a58103036a185a22ac6a700f9112e355842b059910ce15f84328893083437183ba80c30184003444180a601540438522887b07bc0e54433859610ac35583e68863142414882bf05961c040a644278d9a117c36383bc8147028c36044258d920b42211c42d05a10f9e1b68258829b00842848125029a0f9a210c33d02fe0ef2206c3750e09102e0d8825687ff0e1c1d243f5838e078a00bc5e1002d0f8604886a0879b0afc36a40ed81da192204bc2f3012d02be05783cc836b039c30741a7834e06d212cc24b04b109fe219827e87b311041ec42d588960b521d4c44b08910b7e22a83f4838b0ffc0e242db87fe102a135c42304d50b66213826a85ab1084135427f884a09aa0e2c40d0389090614d8650843f016c044421d85521c7210cc2c10db906f60d581bc83cf0b0416c40a585820b52047c08f0149078616082da818f024406341cb858608620e4c2c30439055e161821e8287024c34c40dd80be1a92043c2c5010d02fe14f8240814f0aa418280bf016602ec05e81e703d6027413f81cb039219dc33886690d4a029a010c0210a1201340a184df0036037401583c70c11050e3658571009a15bc18485090286137c082801b01ee055c01582df0c31055e14b82c1053e026c224844b087a0b54110867b06b1026e1be83928043008404d8509009a04e4284804d09be006c2b681e107c2186c01582a5062a0e9c1d483870ab2015c0ab83750ad50f862b683c103c3142402684df00360a442b781050d3603dc119842d0bb21afc34286150bae112c15281e107c201d4029805705020e1c2ac4089858a02221f3c49700e500862b6802101350f9603e830d857208220abc291061a146a010c509009a055c2b38021024a0a4403783e1089610b41688377845e137a186c3e70869076e148836906ea15ac0dcc24b057e09620abc2a5024a14240ab81b90ad60dd432841b98522146c216844b07c201cc02a81618c7a148a04dc1610ada026c13782750372142402685670ae20c340a1829106fa0e4c39184450892015422c844b0a46115c21682cd055e0ee40b7808883730a6c1bb856a813714242b681db009a15c40a1849d06ee15ac0dc809b07ca15bc18482910e4a10c421684330896113c1f0871e8e4b1a6c26f43e586fa0a441f282d104420cd40db820303de15a411484de87cb050c218842d0866112c22783e1072601bc05d862a86ef15c41be856d009a14240a18536837309341bb81b883b7013428485710ada159c18683e503b615aa1f2c5670ae2142402683e50a350906160824105a919ee160833b0ad208ec16a449780ae1562209c0f706b109ce1b4827287cb10c421684330896113c1f0867a84bb125c1ca41db849a008414b81430e4a09a4132807507c60f9422084330826113c0ed839503620da412e47278882099420981dc8cf70a5c0a18021061a19ea392c29702860c341c9844f08660f940374723852e050c010830d0e4301d422983928e3f0e4c13480728e0f015403f44118896104233dc70700e90b5e16083c705ad0b4e16983928bbf116422b83b8802f177c33d801705011c761c3814f074d0cfe19f854a8e330dfc1c942578496095a385c2c505460b5a383c26907251bee184830d0af11bae0e081dc8dd3006426f80f7008d1b7e0c1854a869b0d342b446c7867a152a193c091064d1a7602a80728813060434e43db88120f6a20ac45908291afe026802b0c2a006c00f850a8d5b0df4356407781221afa037c07704c601ba06ec3c701b91ab619e843b86b20ef437a843a8d4701cc37384028ca30934383443f888210fa0dcc1b904b903960728179032d192607a80e50aa9151e20081968a8b0f043794543866a0eca2a0c1050d21147614b851c87df125c1c843e9830600bc1f4808308b20fbc2148433059a117c15783b88a7707bc15e4537851e1c721f4c3e908ae01fc26ac2bb0771013626a85030099147603984530721140e16086dd079609b424ac0c10761019e351807e809b135402681890a3a150c0338547051e12542818055027a194224ac4950a85135635684d50532150413686490a3a14dc28180550a76019c2a38141052e0b0403983dd08b20fa42a282b102f601fa2a2c41d06d201a229bc6ad0546135635682c105aa0b5c324853b078e135429b85448d5b150c324851d092a140c02a853b00ce151c0a0828f0ca301cc1ee83e108b2112c1f4842d059a0ac403e86fb09a91926026863d858a1ba229cc07f0d8e065a29bc10501f2135428e8537005e0cf430e8645042a00fa24bc6ab088d026609b871a809b026403385470a7201342a182c10dba)) (q (ReplayFast.packedGroup 6 0x10361a083ba868b0a7420641cd868a07340e541bb83de08e419981bb0405110614682d0817b0df422040bb887e10ba059c0b3016e02c405e860a816702cc05d80ad0c2102ce059860c866f0cdc1d8449b809a1bec35b858e88bb0f6c21a415d82a20572059c0b30ccd0bde17b808c88b30a6436d44578416112e15682ca806f00dc003434985ce0bac1a4439980b20dfc14781810732027604e82cc884b0a3c11684250da50dde120836906ed01ce14b8072850f0a5c1434207856e081a1bbc37f06ed11061c88247076d0ba6174837888670f2437940dd8e1a0b32032c2bf01b90186032806088630d0431041c383860e4a213c2fb013d108e18386ac862b0c54039441f80aa1bfa20ec3bd048e0e4a1f7c2af05990e8e06780d50cfd04461f78111021e0e8a20bc2f7013d102e02b807287df197c1f7864c82a305440a98325864a0124028432582ca066c19244098cae066c33043ff87221b24165436786ce050a1f9c07702d10fbe08686308747046431441118222192a11fc23f03cd0446088862c864b014402483a302d2031c174832506f20eb21d1c2e1018e05a21ccc2b1055e019a1bbc0570a390dce11982ce86d705cc02c87110325009e013814b00be1aba189c149070e0c4a00dc01b00dd0d3619a8202862b1b9c216851a83c70a9418a81e2869705241d1433f867a0ef2196c0eb067a0d62194c0eb008d0c8e0c185508643060c2824319830615220d1c13d0a6d03ee0a280fb03450c4e1e786f684ff060c13f42dd857e0b2a16dc0eb005e011a143c01d060e114a0bec17d04ff00bc041425d857a059c12bc329018d088e02a812900e610741ee82b10d7610220d9c3fb07f21b3422d815881730df41c84053806202e4105402185b60fca000c021009e15ac125802100020a8c05f80a50ace08841228237050e15bc2b481c10d9615c4183837d0676014c20b845b084d014e1d4841105aa0e4c0ee8053024a06ca0e1c27f089d06f6018861e836b04ac1c840018042013c00041b3803201e200bc1c70395000600b80010ace15b42b582bf050a06cc2b881b504b21aac2158377059506d61b6856a8367159c2b582bf050a06cc1b4837304b21aac21582cb044615a419a81bd014d06ce1e083ae81bb112c12c40a784720d2a00bc0010ace15b42b5856f045a029c2b680010ace15ac26f82850ade0afc0ef842b0d56095c12c81b3085e10fc21a83db085a104401082a9045a127c24d836b002e148c02d8087005a152c0da80dd009a055403c801900850376185801f03ba0d6c1ac81c306460b74196401780420a142b782bf03be10bc21f843507b610b420884290dea1aec116849d0942005c02681590ab2037401186e083d70c4c1784017803e0c2c07b81dd008e0d640df81c1005a0ce42b481ef02ad000600b856d004212742508001004a1b820f4c05b010d0006250849d004207a418c8243000107a62b582bf050a01342b58021093a12841218001060a0c542b8836d0276097412c400180021b8200bc56f0ada15ac26f8233002e029e04d8570802f005c2b6409d84d610a200bc021013a148c02d8087002e0034010849d09421b8200bc021013a148c02d8087005a15bc26f8233054e1abc0aa804d05fa03dc00b82350ad20cfc15f8285059610a4215842f082a1aac21f820d04ae0d640df81e8802f15bc26f80210d5e055402680f7020a0374153849d08ae19c405380ab0d260e6400b409d8ade137c11982bf050a0b2c21484350d7610541ed809c83630174370409d8ade137c1198021069a0c840f58569046a06c404e41eb86760834105826701730ae403e409d89be15bc01082a7013a07ac18d804d020a03dc34a409d88ae137c2b78021054e0c840f281eb06360e7c0268105013a03dc34280b90ce10c860df81c70ad20cec10641b1804e1ba4026409b850a10ca034c1b106d21c12010c09b00d200840b0c3c7029b09140f340218ada137c0a680210536159c1178509003a0c842b8809b05a210b4373841e804305342b6809b00d2058426f8021044208bc11485670ad20c640db83f482c314241908571027a15b404d82d1085a1b9c039805700aa05842ac4321829a026c0348317878207b61ba83ae829b15b42b5809b00d20534110840a829b0afc04d82cb085610b43558259029a0db42b8414d813601a401083c1062e053204dc50905220a5c2b686cb0ae101a62b7806903da1af428486cb0ae204f404d4273883211741de409b8d9615c422c84df0a1202fc11b85670ad2007418381c101360c840ee41ed8ad615bc03485090d9615c405f8567060e137c00e84530ab207b40b041db87de0962034c56f08b2137c284856d00d2076c2b882d1085a104437382730ace007430a42738ada1424034856f03b615c422c82d1085a0ea4373864883b7137c284845906ea09042b3801d0846104437381d880d315ac139850909be01a41528567003a15b42b78459057e0b2c21a83db085a1b9c22040698ada137c284856f08b20afc165842d0dce104421586ab00d2159c00e86170ae2076c21880710c1e015c18283ff0ab101a62b7856d08b20afc165842b0d5601a4139c5090ade1164139856c80d3142422c802103b60c6c21883a504f209f4034461b8c36117222cc22109be08cc118856d0cee159a220c07108b2110233dc037010d) (q (ReplayFast.packedGroup 6 0x147a047c08f08ae0002047c12b06fe058c28f82c5011e141402b81a30aa209341f0816702d205bc083811d01ba0fe4157845b0bc1023e147808f0b26111a047c1b5011d115e032851f04f70b140c3871504f60972032c0650a0a04f41be82fb0a3a05bc061c36902ce01dc1d9406580ca115c28280c30856164e355804f07ce154222bc6170001030e28d808f809e1542007c0790342003c061808e80cb013c2a8836d009e15440e7855305120192167c17b0dea1aec314426381060204131859480a7105435d805284bf0fb422b841904be083203ec2cf05a20ab403e443d84520c3421485d483af075c1f6415d82ba056a0dcc2850371037614880dc84470a2c1114209851a08bc018820886970a741a543bb836e0d1213fc18304fd0d2e1e2837506950be60bd851b06820eea0f8c50904f209f41c28383057a15b434f81f10c4108e6018802f0b25029e0f78509066a08e421e80a707660be42d346218d9e0eca2d8c1330d0509fe35d85b104fd175601882290c420b4415882ad04be020433485d480fb098c03e45b1805e16c2326c2b1059d01f6018807d0415192e142811500c906560ca843484130704104464984520c32314c08101060aec3544441845e1102310c229059e0c3421443bb885201fe35d86f507760ef415d807e87df05ec20084050e221bd438183ef0d5109fe37a86bb03061aa413f461f870a0e9a2fec429059d0bd617a809e8bd7109c20b83b28b770da41e644ed87ba1b9c35d842d09d916d638186cd09db1b94158870680cf0a4402a8181070202742b382b100cd10f61a1843c861b105435d803101060204133830c887b0b0c0f7823909da10f22ccc0e709e50f9e14783e687b30da41ec436b851e0daa136c26d0b690bee2b38055051e0df417d85988b6b09bc1f04559851e16ea0b9c12f02e6065a29dc22709f1112e11982d086af0c1c1ab4379865607e40ff85590bfa0af2177c2e305de0de21bbc13d06ed06d61b681b487cf0afc1f343f7851e0fdc2cf433383de13b40ab432f846608a42ce41cd849a03fe161853a814f0b0c0f78239039a029c199832f01fd0fa61f4859083eb07d415e40538062014c133820c846b07bc11a801684130fb435d84190852112c10445a78586073407fc0ff05e1165615882ca88af0fb435d84190852115a26cc3690a3903460688636875b0df41d68328883f0db41ef43eb845a0b421b5c44506d6113a181c41f0d3a0ac42da42d386fa0b4a0eac14100aa0a4c1be83ad02f6019c22283dd0e0e0acc1c9830303aa0faa20dc3d30ca90d6622282af0bd502ee05d835887f70a3c200840506d71bd438184d882c704dc147817306d6165408783fa8127024c048816282ef05dc37c407d88360fc403e41c3852e04c41bf81c289b30fbc2f04195880e0652076c0ed0b4e03d426c4619806200fc3114617851e05ec1be8055075a159c2ccc4290e1e019a276c277057909c611b827108790fee1bf8059023a0fec38186cd09d916562ca8445089e1aec38184ed8e1e16621ffc28f07fd04fe07c84ec80d30c1c14983a900d2099436c40f3827e03cc0cb4615878e12720c8c1070321184e1b4843883c30a7c11d81e088731acc1c843d9826e0e421cac1ad08710666078816b033107560ea82d4808f0f5c0234329888a1b620ebc02f07b20ca2034c3a908220e5403481d687c7100c0cb40ad815a1c9c1f14611819219e22cac37f025e0e42070c0e101d203c42a940e18b2a03842c5460f888a041c384460d826e16aa17dc6bb0dea0bea305c2970d45076e14481da805700ac30445df830a177c02846018366060408e45f5835615b413787048bc70c1c2f145ef82d2059403b819b076117ae37a85e08bc703ac3564247848e1b622efc04902c9175e10882bc8a3b015428e45d5806208222e9c6bb0109057e0c0815e886f1a0433f80d50cd9071e16181c7086d03ee1e480fa8b9f0f241d745c980c202222e2c4bd097e001a0dac37f036916ee09e869c8b6b1c0437245b1857602022d5c0e906fa0cf40bc84a08b4f03b4077804c81eb03d4078804c8a73015429c83ad8d761bd41d6456b82d603bc0cc415f80ae057a29cc3dd0ad512161be817b032e14e420082bb0bbd0eb60bd82fb8bc20aec38340ad852e02b2046c2f7011a0bec1d6448385121c6a174c483090a001a170c2e105d1114e14f823b014909c613880a488430a5c22941c5870210820bec05902f906a614b85d6812f06a40e2408b8116025a0e7c2a3043107260e481cf000d10de12684368ae30b1415e4329803a0ca205ac2990e0902ce161856c815f0cec1a084b6815702cc05580af0cd602d4309407f84d201fa1a6c239069915be110834d835606bc1a6456d835e093c15e40ab8166186433980ab0cf9078e0d581ad03c50e1e154824f035a0e1c02f82808ad7050403941a386fa068a1fac23d07e907ae18881ea8ad315a42a7802f09c515a601a803109b5159e15782bb0e2515662ff81ff0c01152e01a83410b4d148e2da85bb01b616aa284c093012205a226fc5b10b6a03542d544a1832e1b141de449f8b5616ec06b85b0832306340b240b7832217d2058c0310b4902b602a8720815302b405485c5016e1752054c0b10152173a056c5c90bc602b42e941918bde06442f5435d85860d7417242dd850a0b7224ec2a30db5) (ReplayFast.packedGroup 6 0xce414c84f30c92167211ac133032d087e17b859702f606342d0829109da0bdc2cb81fd826a1a720c6c2f70b2e087c28b80b50a6606341e185390b45063605a853305ee165c0bd821f0a2e0bdc2cb86cb08b2168c20f859e816b1b2c2d1821f0a2e0b0417b84bd097e0df42e4816f0b2202d42f082a7055e0d0411a859d0b3e093435e85d700c2063205ac6cb0b460df417b8597043e145c09a845b07520ad40d183690b3e02d40fe86bc843f1b2c2d1830d0a66087c0b782f70b2e04dc02785910096167c2e281a304c208ec22282af0b3a1bd4206430d85ee165c36585a3026e03c4110817b09e608dc2ce830d080215ac2b1430f80aa0504242430982f21642182c6e707c50bde27983050a660bdc28b80550612168436b85a3052e02fc2cd801d00e20f7413f859086130bdc28b8291060a14cc02a8309078a168c1be83e88613170c1524305830e12f425f85c885ef073c2d082f10216168a0d8c1b100f10bc602783f6842b085417242a786fa0ef2150c17906820df420e41778c6a18fc0678626820b0cf4082817685330b0c1994261826e0df41b681da8477017433d423586da04f40ed42138612104a0ffc5ab02c101b62cc806c83470df42414163867a0d042c041618aa600e60b18505017e153414a81610aaa00e436d81e709b60a841108237003a155c2a7830703821bac20786bb082a0f9428f823b0002040c07c8646807305842aa80390aae0a841e880a50346000201cc1610aaa058c28283cb0071058e0e78001031e136c30a8555020603e40b140178686005a0f2c3410066186c1db4199828e0b2208dc185078a0692085c3c507620ebc1b7814307e5041603f840081d303a421140f18546029204ac2b90851023e20083ef0dfa1bd413084d4811b062c10f402589ca046c27e802509ea03c404684ff06fa025426782970282041404783d309e20ebc0ba8612820b009427a8299011a13fc01284f5012a133c0a0829709ca046c27e80f10d6a0c1c05f84f6812b023427f837d09ca046c27e802509ea03c40828095054602fc05284f7044208dc18384f9067610ea082c16f02f60a9a04ac025023602341e984e509fa13d427f84fb075e0da4147837d01e204dc21c408d804a13d404684cf012a13c4096817509ca046c27e80f1032e100437a81c509dd025604686cb011f133c08d84fd004a13d427d808f09a605ec2b385b508be14fc277408f804a13d426784fb0522046c27e84e50316059c19381350332101438183eb05a213dc113823509f1023608d80250206046c012808d09fa13d427280f102d6025404786cb05521a0c34885db0bba049c1cb839b075613c4345868d00be0d4c1aa82810d1e1a2410980270491023e27284f502d613f4078808e812b0e740aa8540811b139408d84fd004a13d4078808d02aa135c082816b012a19bc17b83b2811b02341d9408f89ae04142d8408d8d960aa4272811b09fa009427a80f108de11b4195808d0d3e09441c183a5060a1b2c27d811b09fa07e40ff833701fe14ea046c4fb05520e141d28305061e13dc146822d06b6110c38183ea804b046c27e808d039e13ec237846d041e17ac269804b0dc20bc41e284ff03ca0ecc1b4810b004a13dc047818309dd009602e80250d5d042e0a3810b0bdd023e147837d060e023c1ac838e83cb11bc23683ab040207e40ff81e509ee0c1c11683370b9a17ec08c85f0866f03fc15e84f90bee0d7419d85f885e30234025811b09fa073c27d846f08da0ec4100837903fe08b40f284f6811b133c046816f08de11b4107816509a6060427882df82120142046c46f08da023427f820f09a60bec28184fa854b170424a408d878a1b5c27d82df09ee0a941e284e508de11b41d783b103e20cdc1b7833105e20c3c1d3815309ae023404a863285bf046c27e822d06f20ec208dc33507660da40b08545086613fc27a84fb051e0df4272813702d60e4422382df0236041c0b2816f06d50a9e10f84d2853305e4277418d810e0632143c12d081509d614a86ee83cb0a9c1ca8007004a0792015c01d00550036006803c847f0f1c11f426782f609fc0738546827f0e04300411d86760ae2022c45d0089023e147830703be1b241c740898c5a032431b406d827e1642034c29504ce01b40ee4039807201a42a84039811e00040a0837d0112153436c811d089e152401c805700e50226000835108a6022208ec141075a0472047c00102820df429b855280d301a4047855284770f2c0b4c6db04ea1c52034c6bd08b20d441e5800100d2153411d808989b6040c0b4406988b20f2c00086bd04420a6412682c106fa0a4c18382870a0a04dc034845b0112147c0bd84db042303e435a408980b6022404382bd077a084419d854e850f05041d6851f0c7a152414384da863f0b142b642d5851e0b4215cc4150dea021215ac29702820e4209dc1390276144a159c18f026e146208fc381023d09a60bc833e841f061c2e44085841a082c132831e8107020c1dc845b08be0b5436682b50109020e15d82b30d72021203ec34102f2039c25040538452014c214864d00f90206041808104ce09a415c82bb041e1b8c1df425f8452192412f82638852098a0b1c2a305ae029411b81630aa9068e26d8103046e05a607c81638a9e0b9419d8644811305bc044408f811e1524032811d8c7a)))) (q (q (ReplayFast.packedGroup 6 0x14424584d90e09015e160856c807f0f1401f84bb02920b6a01fc03f0dae131201fc03f00ae11e426182bf050a02741d0848a810315bc263823308d5015e261828500ae04a418a407581a2034a023c289036900fe0d5834480731bd4134402b805600fc02386cb079600041e3808500ea0a8c0528081079600040ba82a3014a088402d808507020f1c043802d0072163c11b858303820cec0c6403987960004093805b010e00b402782a3014a088404283c70072161c0d18237088a160420a86f50382125c378403980720212040c22100b60e0427584e9010e04bc36c8237005a111408e84e280eb02141e58001078e1b2c163808100ea13ac2748175048e0ce419d827109c501d60ba821b00e9020604284cd0a26144401cc2310071011e015803f008e05a400040478e161b2c02384cd09d6015c042845903ce0094125814d09d20c1c11b84e30382070a023c14d008d01d602b8074808f0b1c0b080e7031e086201fc0470102000426e86cb0aca021401f83c70ac608c42a4403f893a00fa040c0470796073c365856508b2141c09e815d0ca901d600e8295025a0c1403a403f88b203c2015c04700560a8c16b81cf00021b2c042803f09d6134426e837d09d204bc14f403f8546029411082d7039e000401f852100da020411b855c807f0a8c16b81cf000202140e886cb007e14bc2968263052604bc0ba8210807f0a8c052822105ae073c00086cb010a05ec01f858f010208dc2c1403f80b20a4c1bf803f046e16040e08031010500fe1bf812f01f21b64226817280571b2c02380e90056144c2808507053200fc1e583c7000202fc288403f85820a92015c0e9010a07443658295003a00ac297852100ae06a4210837f07aa098c1e3823f0b7e0a04293402b81d20214365814b03ce088401f802b0aca163c01c81d702f900fe11f803f0ad2188a015c0e9029602140e8802b03ce088422c8085003a1b2c16380ad0002054432a813102c2087c17b414b8d9602141e583c7015a0002074c6cb010a13ac26884cd09ba0a4c098814b03ce0f2c1e3800109d207540bd830701d1052e36584eb02620dfc0428245053e13a2056c14b00da02b42b2414b80aa09ac09681b281e30574159865481d70704112833b040e1762074c2bb05a5011e02380e901d60f1c24e814a81d703a416381610296073c07886cb02060884275858f01d60cf40f0808d0a5d0786017821482971b2c28940e9858e058407480010796073c0c48501010a079c0c18221029a14442f184cc81d30b1c0b081e1078e03a4306851081d3063c08182c702c203c4110808501d2074414984e9026e039c11b838b02c60b942c086870542052c24d41e1893a0b1c0b0818f099a039c0a6851102060cf434b82e5046207842854231846203a2023c2a70c7a0b1c0b080850d960b4427580e7008e088411881e7078e163a168c1410c7a0b1c0b082d105e20c2429c84d08613099c073852d078e191a178c14106fa063c163816101be040c187823f09a201f429340478a5e13ac017827f003a011a153c001079601ac22c85de848f0df40a08247054d03a60bc80e885a305042d5429f84d60ca2045c08b0dd906ce1ee8274823f01640d9811e850f0a44168842d04e71b9c14341ff8456020205fc0f9025e1212042c0bf010902060bd8080810b07fc04281cf000102160ff82a3010a0b5c2bc408583fe03c411086cb0af60214292805b009e021c2ba8237005a15cc09b81a306760ae4222408583fe03c4110817b09c208dc2b980818676021401880808433040c32341ff8432000405f850b03fe15ec13980bf058e086400084e10437039c0b041ff817e07fc10d857884e7050418785250c7a156c0ba8273032d07fe05f850b0432000416386cb03fe15ea134c26902c107fe0a081fe84330bc414f821885e3138425184a505e2083c29242f180f60f2c0f382370c3215ca075c4eb01d6163a131c52d0a5e0c1c292420980620824324826285b706140d2425384a6093402842998a0e0164280428183820b6210ac61d0c8a085432040d38c4a18bc069862c82ef0b041e940d182ee036c06841778c72033c32e40cd819a0226140817701960222064c5af019216a2140c0cd0c6a189406a8636819b105c14080cd0c72032c32e40cd81b2033431b42818c6a190c069863e815b015414b8141060e08c400e80ad04e909ce02b860a811705ec03f408587e211841f6841900620cec04240218042022a030c0610501087e13f83d705b505ae154816a841b0d04224418d84e6083204ac341012a0b720b5c15500f1056e073812f02d5050e0438003007902d61b8814302c901c61a083be80d301bc038838d00d101b6036821f0a6501b603680b50b4101b60ad85a303e201b20adc2c705ee0e2c1e9815b051e0bdc2cb806d06f60b5421683a907b20eba0adc15b065e13ca0adc06d04f203fa036c2f70b2e01b42d182990a2e05040c6815b08350a660c685a100da0bc42d1416b87f6065a036c2f70b2e0a64036816a85330bdc081416b82d60aa410f853300b6021c16284bd097e16bc14080150dc105ae28b82990b3e0bdc2cb8135031a168428d8435080e0c2417b8597032605ac2b14299849a0d141ba821f0a660b140fbc2bd03ee0eca10fc18d0b420bdc2cb817b043e145c027859f0a3610a4167807f005a) (q (ReplayFast.packedGroup 6 0x7c42a282e502c6018408185e6803301ac00c8001007200ec039858c803301ac018827b0a56015403e8561030204a41358029016a02dc1ee80a1021e09d40af806f0036088c2bb8283003201340078153063602a4062403980d6000401d852b0c7a15840ba8381012a15142c580f9032e00e4200403180d616340188001007601ce03c852a8063163409e806b095a094c010852b00aa01cc21980ff07ba162c2bf8031019501e631e856109ce12b4010800100f2058201dc50f007614e42c6403b80f6020401d407b831e01ec2878561025a064401440818a1e05ec09a80bd07be1b9c1b48403075e065c1e080e0807700ec007407d8bbe00ee287803b0696000201dc135062e162c0418160806b0f140f64025845205e404082af055a029413281e4801f003c0158584801f003c294863d0abe00d400081270952129c1c0803b0a1a00942a8807d0afa08ec370403b801e14a431e855f006a00041438025046608a42c3803b0af900d6007827b0a51003e007800101d6034c2c4400f801e157c075858900be06042f581270052064c083810d022218cc1ce862a801f03ac2c4800f006a1434072c17b00bb13b4056403581a60002007c0eb0b12003c01a8000801f03ac2c4805f02f601741e08587001e013407a8234801f161c2a8807f0852003c013857480bb017c0758589029e0aa425484a7075e0ec41b780e500ba1a7a072c04d026603942a840eb804a0e642af832305f60fec28680eb000203cc02680270aea1104214827f0aa103ae0128323087a15f41cc855f030a16dc07f40e9830e147c073c0570aad038e07180d501b6190a071c62701b218ba06ec5bb014d034e01a810a8047008c370405d8622187a011c02300b9034602a84550011010e0168042817f1b2422540bb81ee02ea038c01f017d00ce114803306820b7421484150dea082c15b8070810300cc04040ab873e02aa05dc1df045a0c2c05d408184520d040404071870205fc038405f82f6100402f86bb0dea0ac415786d0819708ac08e4011802201861628060812b04d404a40bd851607f205bc4090c9d018e03181c6816b060408f40038006072200bc23d002d01a61498068816705e40ad40b1847214c40198534815b04d40044095824e145203cc0e7052e05040b8819704e6100a02ec05d00f1006e09c801a807b00f41b9409380ee02b203fc183067a01fa01ec0f90329008610781870125005600a8095007900160108004815f105c21383b4815b10dc05686110d2102b61d180cb0ce9000e0d681af0396000a054c6b1084e1c12022c233008a1a6a053c117014e046408a862a814f194c0898630814b00cc106409f849a0af204ac2c304ee085c15e408f87120c02041c17b02090196059800280bf05ec047405780ca0582002c2f30009005e0f9801680a7039c0718000808304f406e403f852a076201dc34d014d00a602c813e801f0a341f5400985221a72002c009034d000e0148041000a01ec0078003007610cc06984688053015c020803f0082001403d80290716003c001856d00760cd405883b305de185c0278462807f0b8c2b686f3007e0cd4256809f093d010617582e7068e003c2b680af0b79001618f800f0052015c2478041000a121c1be804f017a04dc24682bf06da0ffa002c005008200a42e7838b009e0bba020c057001e00a4002848f017a11d424786f30792121c1be82d5085a0ea415a83690bea19442464005800a003c24882eb05ce0d1c19d805e800b003c02b8029000a12442478227009e123416e842d075210a437a8415051e03ac0568489014a11ea002c00f00ae123c248822700520e2c17382e308ea0d241e9833b0ada00140c28165027a19442f6848d033e04840a285f5063a11ec36180a8800b15b423a838b000a000c17481310bda066c19280b50be900a602986cb00520c7c247800f05d60b9c001856d096a01041a7854a81030ae42fe405f8c0615b201ac149023500a6029802908ce06ac1a28025063e1194007803500be11a421980830129017e18f8465001e06ac1a282f9004900a602980290006017c01d800f016e16941c3800f010202dc001803b05ce0bac1a78430810302dc24084af0452060412f8209067612c404084b6816f00c405b40298052003c0d7824f000615c42b6803b016211d2014c053035e093c2b880030076003c11482c705d60b9c074802901de0d1c12481bd01a103be11480d3091211fc00e86070c120f3c1b2848701de1812074c2eb05ce02041a380030076003c06880d3816215b2068c491067616f42b640bf86161baa029c05700a60c7c2494053801e132c2398053068212e205ec22908c902de0198480815b089c027848d05ba10bc21f84650676084a052c04f091a00140018027036a0ba2043c3410179021607c8196810708a41138470807f0d941b0803e8103090c0f1403f835606bc101400f80ae00fc23c800f09821314148831f091605ec09a8302807f00fc02b84c480bf016c0a1403f807e1324027853d098500fe01f831f091500fe02784c301020b7421486bb0dea003c2608159011612ec1c3803f098e0cf4259403f829e0f0410e80b706c617fa007c08308f20e8424581cf098a00fc26483990976051c02f818505ce15b4137827d001e048a041c03f09920df40d5800500d604f42b6831f04de) (ReplayFast.packedGroup 6 0x16ca003c00d000e000403b8015001500461d8800380ee003403b84170005003600380cd0001001e0ce819f078a059c006809104ae031c03b801102ca0ecc08482e1000e027c13e80a2802f148c1f085b90b52036c2d9401585da031a009c0130b8e174406c85ca8027004c06a80db0bc9004e2f980d70bb500160aa80048023059c0b2807706ce0eca007c0c90b5900360d281a107920402005c0e30cba18b406b863e801301940f5400780ca001a002c2a90749000e00086610c66033c31d4001800200140018035001d00060098019000205ec02e800100160da400484cd002605ec00c805f0006003c002829d01520c5c0538511024a0212005c003001e00242668019000a0dd41a2866507821444119866303f60eca004c003009e003a002c003001e013c0028513001204e4026812500160004009801900ce1594275800d049a061416480fb01be163c02280ff0161002600580010026000c007804f000a144c275801900121b9c21684330d36163a005c003001e013c00285130026039400c40058006003c0278013003200140008617026e13341338056800b001400c8013051e000c007804f001604f408984cd002e0f24288844b085209fc02b400b831e000c007804f0026006400883690232002c00a83c9002f02bc319400b86fa0a3c02a855900821b9c1ea816d05620aac216845105b20ff406882d507260bfc005820503a6025a00ac01906fa000c0078511084a0904285401186fa00641478003001e013c009851d017200441b5400586fa00641478003001e013c009866107920054002851d0172133405f8510800b000c007865f04b61964213862d009e04ec002401586d20054092838d014e0bd432d4015802602dc0c1805680270034001800f0026013c2804013801a1344001800f00320054292801d045e110421684110dce004c01f852e802704f40094015801a000c0078015077614ba00ac003001e0064148813d002a0b5421683a901720da412040158006003c14d800d09a211f423f8019046608a4296852706ee06dc0dd83f5002e1484047806280270a4400e822f088210b41d484110dce01a405c4011801a0c84280400d801a0b14001800f049a004a006c0110006003c006804f0a0d003600a80010022000c0078019001a013c26685050166144a00ac0110006003c02784770041004613d800100220df41c582c50006003c1268019058e09740b7836b056a0da41d7854307a5004600884eb00020064001800f039a160c01285568027062c12e40118006003c006c375068a0b1412681f6800700640018255079a0da41d9841700a2012408840038006007c0008019057e00342f582610a5e00440a780dc80230034001801f0002006415f82610a5e009c26880230a8a14b2006c01f0002006415f826100b607a4162801f003201940258509006e003400d80110aae13ac0198582802314240258065000e004c00a85eb00020aa42a281f102d600440d8810301da013405585e880371424032863d003e13742b2854900a6006a001c00300320a1415f801f00020b3421686e7013a017c0bd802906d200ac0568507075e0f042f5806d01ba04940aa80f5032d00ae01483690006006412a85eb01ba04440a782de80530f3400c400380320a1415f82cd08561aac00183690371000e00c8285057e007c00082cd085a0ea4014800300320a1415f801f00020b3421686e7017a144a001c01f0002006414282bf059a10a4167802d01160ce416383b3075e012c28483d306be000c00f800100320a1415f82cd085215a4167402986fa0262013c17b02ea1482011c285057e0b3421a840701f200f43258196803f008c014801f00320a1415f84e1059a10a413f854c8047008c0158147004e0bf406e80188057008c12a85de8053008c0c48019050a0afc26880290a5a08cc165842b0d56062401580d30a5d00a60118189003e1494189852f005210ac355802b87ce0062011c02300320a1415f809d04f600a421683a90046034c023852e8053146c00c40238032146c26e84290052141c1d080228053126400c80d300421594290831905f5008e2a4827f0a41007e00f8019057e008c0ef842f087e10ac35584290dea08b414280d304b20da41d9832b018603a40e2833d06ae159200fc02306a2095400f81010051007e00f818500320afc01181df085209540a881a500fe0f14073401f830a006415f802303be0624217843f045a0d440e8825509a2007c0268151034a147c19683c504c5007e2688019057e077c21a83db085a1044116828501ee0c2c03880bb003e149c19c81dd037e07bc0218156805306642ef40238866008c069858e8047006404d822f09d1006601584e70032143c01483a10a56008c2b0803102de05840178381074214ac02c804f001e034c2c6836d0256011c0ed84450562174a018c3a10a56013c007805901a616341c081650256011c0c0860e804700642878029030a051c0d28199095612b41e48167020209b4011402982c2014c014852b0062163400085450b16040c01c80ff03fe15fa01cc5db04ce044c2f585c680630584014852b000204dc13340298002006428784ab095a02340f4856102c2014c014858d025e013c025800f04c200dc144836d055e021c2bf402982c212ac256801b855207a400a804b006e))) (q (ReplayFast.packedGroup 2 0x64060827904a2094c004800480330ebc1e085eb0022137a006c5eb003207e4006400f882e003a003c00702ed005e3588201002e01d200cc00701f9002e213800a8023040c003c0070021000e000808900320cd4001401980ea0002001c1030002000c03a40158756109c049400d89be0af42d485af01aa) (q (ReplayFast.packedGroup 1 0x1c12b8202800f001437983ab084e0d9424f801303e9000e0028427000500161d98335000a0ecc1d78007018201dc008800e800b0ecc1988509001a) (ReplayFast.packedGroup 0 0x40018011000a00540054003800a1bcc1d58003002e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13530 : (runProg 5 (evenMask 217) (s13530,get4 s13530 0) p13530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h63 h64 h78 h80 h87 h90 h93 h94 h102 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u78 (R u70 Z282 70) 78) 102)
  have u72 := (R u102 (R u78 (R u70 Z288 70) 78) 102)
  have u86 := (R u102 (R u78 (R u70 Z293 70) 78) 102)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s13530 := ⟨⟨⟨⟨⟨(R u65 Z25 65),(R u102 (R u70 Z1988 70) 102),Z3614,(R Z6700 u64 64)⟩,⟨(R (R Z748 u16 16) u47 47),(R u107 Z2241 107),(R Z4200 u87 87),(R (R Z7604 u64 64) u94 94)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R u113 Z2603 113),(R Z4922 u86 86),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R u63 Z1591 63),(R u63 (R u43 Z3018 43) 63),(R Z5490 u86 86),(R u63 Z1591 63)⟩⟩,⟨⟨Z161,Z2049,Z3719,(R (R Z7065 u16 16) u80 80)⟩,⟨Z936,(R u107 Z2274 107),(R Z4332 u86 86),Z936⟩,⟨Z1388,Z2680,(R Z5210 u86 86),Z1388⟩,⟨(R (R Z1672 u80 80) u94 94),Z3100,Z5698,(R (R Z1672 u80 80) u94 94)⟩⟩,⟨⟨(R (R Z352 u69 69) u87 87),(R u102 Z2086 102),Z3830,(R (R Z7337 u16 16) u80 80)⟩,⟨Z1020,(R u109 (R u107 Z2409 107) 109),Z4564,Z1020⟩,⟨Z1432,(R u63 Z2807 63),(R Z5321 u86 86),Z1432⟩,⟨(R u43 Z1789 43),(R u126 Z3301 126),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u43 Z1789 43)⟩⟩,⟨⟨(R u107 Z551 107),(R u43 Z2213 43),Z3886,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94)⟩,⟨Z1203,(R u113 Z2507 113),(R (R Z4804 u72 72) u86 86),Z1203⟩,⟨(R Z1465 u90 90),Z2881,(R Z5449 u86 86),(R Z1465 u90 90)⟩,⟨Z1870,Z3434,Z6472,Z1870⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z2018 u47 47),Z3620,(R (R (R Z6778 u16 16) u64 64) u80 80)⟩,⟨(R (R Z773 u77 77) u80 80),(R u43 Z2245 43),Z4220,(R Z7654 u94 94)⟩,⟨(R u93 Z1292 93),Z2646,(R Z4956 u86 86),(R u93 Z1292 93)⟩,⟨Z1604,(R u107 Z3041 107),(R Z5496 u86 86),Z1604⟩⟩,⟨⟨(R (R Z189 u66 66) u72 72),Z2058,Z3758,(R (R Z7296 u16 16) u80 80)⟩,⟨Z990,(R u107 Z2278 107),(R Z4348 u86 86),Z990⟩,⟨(R u26 Z1416 26),(R u113 Z2726 113),(R Z5216 u86 86),(R u26 Z1416 26)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z3104,(R (R Z6234 u16 16) u80 80),(R u49 (R u1 Z1694 1) 49)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z2100 u72 72),Z3860,(R (R Z7343 u16 16) u80 80)⟩,⟨Z1096,(R (R Z2456 u47 47) u64 64),Z4664,Z1096⟩,⟨Z1446,(R Z2836 u87 87),(R (R Z5419 u86 86) u87 87),Z1446⟩,⟨(R u107 Z1818 107),(R u126 Z3305 126),Z6304,(R u107 Z1818 107)⟩⟩,⟨⟨(R u107 Z558 107),(R u43 Z2224 43),(R Z4012 u72 72),Z7405⟩,⟨Z1210,(R u113 Z2515 113),(R (R Z4809 u72 72) u86 86),Z1210⟩,⟨(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125),Z2946,(R Z5466 u86 86),(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125)⟩,⟨Z1887,Z3460,(R Z6490 u64 64),Z1887⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2026,Z3654,Z6794⟩,⟨(R u113 (R u65 Z875 65) 113),(R u43 Z2249 43),Z4240,(R (R Z7659 u64 64) u94 94)⟩,⟨(R u26 Z1316 26),Z2663,(R Z4962 u86 86),(R u26 Z1316 26)⟩,⟨Z1636,(R Z3075 u64 64),(R Z5528 u87 87),Z1636⟩⟩,⟨⟨Z309,Z2068,Z3762,(R (R Z7305 u16 16) u80 80)⟩,⟨Z996,(R u45 Z2301 45),(R Z4388 u87 87),Z996⟩,⟨Z1423,(R u126 (R u102 Z2768 102) 126),(R Z5232 u87 87),Z1423⟩,⟨Z1731,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R (R Z6248 u16 16) u80 80),Z1731⟩⟩,⟨⟨(R (R u74 (R Z509 u66 66) 74) u90 90),(R u109 (R u107 Z2140 107) 109),Z3864,(R (R Z7354 u16 16) u80 80)⟩,⟨Z1102,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z4769 u72 72) u86 86),Z1102⟩,⟨Z1456,Z2840,(R (R Z5425 u86 86) u87 87),Z1456⟩,⟨Z1837,Z3309,Z6334,Z1837⟩⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R u107 Z2228 107),(R Z4036 u72 72),Z7428⟩,⟨Z1216,(R u113 Z2521 113),(R Z4843 u72 72),Z1216⟩,⟨Z1577,(R u126 Z2978 126),(R Z5470 u86 86),Z1577⟩,⟨(R u109 (R u102 Z1924 102) 109),Z3467,(R Z6578 u94 94),(R u109 (R u102 Z1924 102) 109)⟩⟩⟩,⟨⟨⟨Z141,Z2043,Z3684,Z6824⟩,⟨(R (R (R Z930 u66 66) u86 86) u90 90),(R u107 Z2269 107),(R Z4324 u86 86),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨(R u26 Z1325 26),Z2673,Z4999,(R u26 Z1325 26)⟩,⟨(R (R Z1651 u16 16) u64 64),Z3087,Z5669,(R (R Z1651 u16 16) u64 64)⟩⟩,⟨⟨(R (R (R Z347 u69 69) u72 72) u87 87),(R u102 Z2078 102),Z3810,(R (R Z7328 u16 16) u80 80)⟩,⟨Z1003,(R u45 Z2310 45),(R Z4412 u87 87),Z1003⟩,⟨(R u26 Z1427 26),Z2787,(R Z5315 u86 86),(R u26 Z1427 26)⟩,⟨Z1771,(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R Z6278 u16 16) u80 80),Z1771⟩⟩,⟨⟨(R u43 Z531 43),(R Z2178 u10 10),Z3881,(R (R (R Z7363 u16 16) u80 80) u94 94)⟩,⟨Z1110,(R (R Z2485 u80 80) u110 110),(R Z4795 u72 72),Z1110⟩,⟨(R Z1461 u90 90),(R Z2865 u64 64),(R Z5444 u86 86),(R Z1461 u90 90)⟩,⟨Z1859,Z3395,Z6456,Z1859⟩⟩,⟨⟨(R Z616 u80 80),(R u107 Z2233 107),Z4096,(R (R Z7460 u64 64) u94 94)⟩,⟨Z1221,(R u113 Z2556 113),(R Z4883 u72 72),Z1221⟩,⟨(R u63 Z1581 63),(R Z2996 u90 90),(R Z5477 u86 86),(R u63 Z1581 63)⟩,⟨(R u102 (R u70 Z1979 70) 102),Z3575,Z6664,(R u102 (R u70 Z1979 70) 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u102 Z1990 102) u110 110),Z3616,(R Z6708 u64 64)⟩,⟨(R (R Z749 u16 16) u47 47),Z2242,Z4206,(R Z7643 u94 94)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R u113 Z2617 113),(R Z4937 u86 86),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R u63 Z1592 63),(R u107 Z3028 107),(R Z5491 u86 86),(R u63 Z1592 63)⟩⟩,⟨⟨Z175,Z2054,Z3721,(R (R (R Z7067 u16 16) u64 64) u80 80)⟩,⟨Z970,(R u107 Z2275 107),(R Z4334 u86 86),Z970⟩,⟨Z1411,(R u49 Z2682 49),(R Z5212 u86 86),Z1411⟩,⟨(R Z1673 u94 94),Z3101,Z5702,(R Z1673 u94 94)⟩⟩,⟨⟨(R Z376 u6 6),(R u102 Z2087 102),Z3831,(R (R Z7339 u16 16) u80 80)⟩,⟨Z1021,(R u109 (R u107 Z2419 107) 109),Z4652,Z1021⟩,⟨Z1433,Z2816,(R Z5322 u86 86),Z1433⟩,⟨(R u43 Z1792 43),(R u126 Z3302 126),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u43 Z1792 43)⟩⟩,⟨⟨(R u107 Z554 107),(R u43 Z2214 43),(R Z3976 u72 72),(R (R Z7386 u16 16) u80 80)⟩,⟨Z1204,(R u113 Z2509 113),(R (R Z4806 u72 72) u86 86),Z1204⟩,⟨(R (R (R u93 Z1514 93) u94 94) u125 125),Z2885,(R Z5450 u86 86),(R (R (R u93 Z1514 93) u94 94) u125 125)⟩,⟨Z1884,Z3436,Z6476,Z1884⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z2020 u47 47),Z3641,Z6779⟩,⟨(R u49 (R u1 Z840 1) 49),(R u43 Z2246 43),Z4228,(R Z7655 u94 94)⟩,⟨(R Z1304 u90 90),Z2647,(R Z4957 u86 86),(R Z1304 u90 90)⟩,⟨(R u93 Z1610 93),Z3052,(R Z5499 u86 86),(R u93 Z1610 93)⟩⟩,⟨⟨(R (R Z193 u66 66) u72 72),Z2059,Z3759,(R (R Z7297 u16 16) u80 80)⟩,⟨Z992,(R u45 Z2298 45),(R Z4350 u86 86),Z992⟩,⟨(R u26 Z1417 26),Z2734,(R Z5217 u86 86),(R u26 Z1417 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R u126 Z3195 126),(R (R Z6236 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113)⟩⟩,⟨⟨(R u78 (R u74 Z486 74) 78),(R u45 (R u43 Z2103 43) 45),Z3861,(R (R (R Z7344 u16 16) u80 80) u94 94)⟩,⟨Z1097,(R (R Z2457 u16 16) u47 47),Z4700,Z1097⟩,⟨Z1447,(R (R Z2837 u87 87) u127 127),(R (R Z5421 u86 86) u87 87),Z1447⟩,⟨(R u107 Z1819 107),(R u126 Z3306 126),(R Z6314 u94 94),(R u107 Z1819 107)⟩⟩,⟨⟨Z565,(R (R u43 Z2225 43) u47 47),(R Z4024 u72 72),Z7406⟩,⟨Z1211,(R u113 Z2516 113),(R (R Z4810 u72 72) u86 86),Z1211⟩,⟨(R u26 Z1530 26),(R u26 Z2956 26),(R Z5467 u86 86),(R u26 Z1530 26)⟩,⟨Z1888,Z3463,(R Z6492 u64 64),Z1888⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2028,Z3656,Z6801⟩,⟨(R u113 (R u65 Z876 65) 113),(R u43 Z2250 43),Z4244,Z7673⟩,⟨(R u26 Z1318 26),Z2669,(R Z4963 u86 86),(R u26 Z1318 26)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z3077 u64 64),(R Z5569 u87 87),(R (R Z1648 u16 16) u64 64)⟩⟩,⟨⟨Z310,Z2069,Z3763,(R (R (R Z7306 u16 16) u64 64) u80 80)⟩,⟨Z999,(R u45 Z2307 45),(R Z4396 u87 87),Z999⟩,⟨(R u26 Z1424 26),(R u102 Z2772 102),Z5254,(R u26 Z1424 26)⟩,⟨Z1745,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R (R (R Z6258 u16 16) u80 80) u94 94),Z1745⟩⟩,⟨⟨Z512,(R u109 (R u107 Z2141 107) 109),Z3866,(R (R Z7360 u16 16) u80 80)⟩,⟨Z1104,(R Z2482 u110 110),(R Z4778 u72 72),Z1104⟩,⟨Z1457,Z2841,(R (R Z5426 u86 86) u87 87),Z1457⟩,⟨Z1843,(R Z3315 u127 127),Z6356,Z1843⟩⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R u107 Z2229 107),(R Z4040 u72 72),Z7429⟩,⟨Z1218,(R u49 Z2532 49),(R Z4845 u72 72),Z1218⟩,⟨Z1578,(R u126 Z2983 126),(R Z5474 u86 86),Z1578⟩,⟨(R u109 Z1930 109),Z3496,(R Z6586 u94 94),(R u109 Z1930 109)⟩⟩⟩,⟨⟨⟨Z158,Z2044,Z3688,(R Z6847 u64 64)⟩,⟨(R (R Z931 u86 86) u90 90),(R u107 Z2270 107),(R Z4329 u86 86),(R (R Z931 u86 86) u90 90)⟩,⟨(R u26 (R Z1330 u10 10) 26),Z2674,Z5018,(R u26 (R Z1330 u10 10) 26)⟩,⟨Z1658,Z3089,Z5676,Z1658⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z2080,Z3826,(R (R (R Z7331 u16 16) u64 64) u80 80)⟩,⟨Z1005,(R u45 Z2311 45),Z4488,Z1005⟩,⟨(R u26 Z1428 26),(R u63 Z2795 63),(R Z5317 u86 86),(R u26 Z1428 26)⟩,⟨(R u102 Z1774 102),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R Z6280 u16 16) u80 80),(R u102 Z1774 102)⟩⟩,⟨⟨(R u107 Z545 107),(R u74 Z2201 74),Z3883,(R (R (R Z7365 u16 16) u80 80) u94 94)⟩,⟨Z1113,(R Z2486 u80 80),(R (R (R Z4799 u72 72) u86 86) u87 87),Z1113⟩,⟨(R Z1462 u90 90),(R Z2866 u64 64),(R Z5445 u86 86),(R Z1462 u90 90)⟩,⟨Z1861,Z3399,(R Z6458 u94 94),Z1861⟩⟩,⟨⟨Z724,(R u107 Z2234 107),Z4192,Z7506⟩,⟨Z1245,(R u113 Z2557 113),(R Z4889 u72 72),Z1245⟩,⟨(R u63 Z1582 63),Z2999,(R Z5478 u86 86),(R u63 Z1582 63)⟩,⟨(R u102 Z1981 102),Z3578,Z6666,(R u102 Z1981 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2003,Z3618,(R (R Z6767 u16 16) u80 80)⟩,⟨(R Z750 u47 47),(R u43 Z2243 43),Z4208,Z7646⟩,⟨(R (R Z1253 u72 72) u86 86),Z2628,(R (R Z4952 u86 86) u87 87),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u93 Z1599 93),(R u107 Z3033 107),(R Z5494 u86 86),(R u93 Z1599 93)⟩⟩,⟨⟨Z176,Z2055,Z3722,(R (R Z7294 u16 16) u80 80)⟩,⟨(R Z985 u87 87),(R u107 Z2276 107),(R Z4336 u86 86),(R Z985 u87 87)⟩,⟨Z1413,(R u113 Z2714 113),(R Z5213 u86 86),Z1413⟩,⟨(R (R Z1674 u80 80) u94 94),Z3102,(R (R Z6108 u16 16) u80 80),(R (R Z1674 u80 80) u94 94)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R u102 Z2089 102),Z3858,(R (R Z7340 u16 16) u80 80)⟩,⟨Z1039,(R u109 (R u107 Z2421 107) 109),Z4656,Z1039⟩,⟨Z1444,Z2819,(R Z5323 u86 86),Z1444⟩,⟨Z1807,(R u126 Z3303 126),Z6296,Z1807⟩⟩,⟨⟨(R u107 Z556 107),(R u43 Z2222 43),(R Z3984 u72 72),(R (R (R Z7397 u16 16) u64 64) u80 80)⟩,⟨Z1206,(R u113 Z2511 113),(R (R Z4807 u72 72) u86 86),Z1206⟩,⟨(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125),Z2886,(R Z5451 u86 86),(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125)⟩,⟨Z1885,Z3437,Z6478,Z1885⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z2021 u47 47),Z3651,Z6781⟩,⟨(R u113 (R u65 Z866 65) 113),(R u43 Z2247 43),Z4232,(R Z7656 u94 94)⟩,⟨(R u26 Z1312 26),Z2648,(R Z4960 u86 86),(R u26 Z1312 26)⟩,⟨(R (R Z1623 u87 87) u127 127),Z3067,(R Z5500 u86 86),(R (R Z1623 u87 87) u127 127)⟩⟩,⟨⟨Z300,Z2066,Z3760,(R (R (R Z7298 u16 16) u80 80) u94 94)⟩,⟨Z993,(R u45 Z2299 45),(R Z4352 u86 86),Z993⟩,⟨Z1419,(R (R Z2759 u38 38) u62 62),(R Z5218 u86 86),Z1419⟩,⟨(R u113 (R u65 Z1720 65) 113),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R (R Z6242 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113)⟩⟩,⟨⟨(R u78 (R u74 Z492 74) 78),(R u109 (R u107 Z2129 107) 109),Z3862,(R (R Z7351 u16 16) u80 80)⟩,⟨Z1099,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z4736 u72 72) u86 86),Z1099⟩,⟨Z1448,(R (R Z2838 u87 87) u127 127),(R (R Z5422 u86 86) u87 87),Z1448⟩,⟨(R u107 Z1827 107),Z3307,Z6326,(R u107 Z1827 107)⟩⟩,⟨⟨Z573,(R u107 Z2226 107),(R Z4026 u72 72),(R Z7422 u64 64)⟩,⟨Z1212,(R u113 Z2517 113),(R (R Z4814 u72 72) u87 87),Z1212⟩,⟨(R (R (R Z1543 u14 14) u29 29) u62 62),(R u26 Z2962 26),(R Z5468 u86 86),(R (R (R Z1543 u14 14) u29 29) u62 62)⟩,⟨Z1889,Z3464,Z6560,Z1889⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2032,Z3680,Z6819⟩,⟨(R u26 Z894 26),(R u43 Z2251 43),(R Z4254 u86 86),(R Z7677 u64 64)⟩,⟨(R u26 Z1320 26),Z2671,Z4997,(R u26 Z1320 26)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z3078 u64 64),(R Z5577 u87 87),(R (R Z1649 u16 16) u64 64)⟩⟩,⟨⟨Z320,(R u102 Z2076 102),Z3764,(R (R Z7320 u16 16) u80 80)⟩,⟨Z1001,(R u45 Z2308 45),(R Z4404 u87 87),Z1001⟩,⟨(R u26 Z1425 26),(R u126 (R u102 Z2774 102) 126),Z5295,(R u26 Z1425 26)⟩,⟨(R Z1756 u38 38),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R (R Z6260 u16 16) u80 80) u94 94),(R Z1756 u38 38)⟩⟩,⟨⟨(R u43 Z519 43),Z2155,Z3875,(R (R (R Z7361 u16 16) u64 64) u80 80)⟩,⟨Z1106,(R (R Z2483 u80 80) u110 110),(R (R Z4784 u72 72) u86 86),Z1106⟩,⟨Z1459,Z2852,(R (R Z5427 u86 86) u87 87),Z1459⟩,⟨Z1847,Z3339,Z6384,Z1847⟩⟩,⟨⟨(R Z590 u16 16),(R u107 Z2230 107),Z4056,(R Z7433 u64 64)⟩,⟨Z1219,(R u113 Z2552 113),(R Z4862 u72 72),Z1219⟩,⟨(R u63 Z1579 63),(R u126 Z2984 126),(R Z5475 u86 86),(R u63 Z1579 63)⟩,⟨(R u102 (R u70 Z1973 70) 102),Z3564,(R (R Z6600 u64 64) u94 94),(R u102 (R u70 Z1973 70) 102)⟩⟩⟩,⟨⟨⟨Z159,Z2047,Z3708,(R (R Z7056 u16 16) u80 80)⟩,⟨(R (R Z932 u66 66) u86 86),(R u107 Z2271 107),(R Z4330 u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z1383,Z2676,(R Z5193 u86 86),Z1383⟩,⟨Z1660,Z3091,Z5689,Z1660⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u87 87),Z2081,Z3828,(R (R Z7333 u16 16) u80 80)⟩,⟨Z1008,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z4498,Z1008⟩,⟨(R u26 Z1429 26),(R u63 Z2796 63),(R Z5318 u86 86),(R u26 Z1429 26)⟩,⟨(R Z1781 u66 66),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R Z6284 u16 16) u80 80),(R Z1781 u66 66)⟩⟩,⟨⟨(R u107 Z547 107),(R Z2202 u110 110),Z3884,(R (R (R Z7366 u16 16) u80 80) u94 94)⟩,⟨Z1155,(R u49 Z2505 49),(R (R Z4801 u72 72) u86 86),Z1155⟩,⟨(R Z1463 u90 90),Z2867,(R Z5447 u86 86),(R Z1463 u90 90)⟩,⟨Z1862,Z3432,(R Z6460 u94 94),Z1862⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R u107 Z2236 107),(R Z4194 u86 86),Z7507⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R u113 Z2558 113),(R Z4890 u72 72),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨Z1589,(R u63 (R u43 Z3005 43) 63),(R Z5488 u86 86),Z1589⟩,⟨(R u102 (R u70 Z1982 70) 102),Z3604,(R Z6670 u64 64),(R u102 (R u70 Z1982 70) 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z2017 u47 47),Z3619,(R (R Z6773 u16 16) u80 80)⟩,⟨(R (R Z772 u77 77) u80 80),(R u43 Z2244 43),Z4216,Z7649⟩,⟨Z1254,Z2645,(R Z4954 u86 86),Z1254⟩,⟨(R u93 Z1601 93),(R u107 Z3035 107),(R Z5495 u86 86),(R u93 Z1601 93)⟩⟩,⟨⟨Z187,Z2057,Z3724,(R (R Z7295 u16 16) u80 80)⟩,⟨Z986,(R u107 Z2277 107),(R Z4346 u86 86),Z986⟩,⟨(R u26 Z1414 26),(R u113 Z2720 113),(R Z5215 u86 86),(R u26 Z1414 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z3103,Z6160,(R u49 (R u1 Z1688 1) 49)⟩⟩,⟨⟨(R Z378 u16 16),Z2092,Z3859,(R (R (R Z7342 u16 16) u64 64) u80 80)⟩,⟨(R (R (R Z1091 u69 69) u86 86) u87 87),Z2435,Z4660,(R (R (R Z1091 u69 69) u86 86) u87 87)⟩,⟨Z1445,(R Z2834 u127 127),(R Z5324 u86 86),Z1445⟩,⟨(R u107 Z1815 107),(R u126 Z3304 126),Z6302,(R u107 Z1815 107)⟩⟩,⟨⟨(R u107 Z557 107),(R u43 Z2223 43),(R (R Z3996 u72 72) u87 87),Z7399⟩,⟨Z1209,(R u113 Z2513 113),(R (R Z4808 u72 72) u86 86),Z1209⟩,⟨(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125),(R u113 Z2928 113),(R Z5464 u86 86),(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125)⟩,⟨Z1886,Z3439,Z6482,Z1886⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z2022 u47 47),Z3652,Z6788⟩,⟨(R u113 (R u65 Z872 65) 113),(R u43 Z2248 43),Z4236,(R Z7657 u94 94)⟩,⟨(R u26 Z1314 26),Z2662,(R Z4961 u86 86),(R u26 Z1314 26)⟩,⟨Z1625,(R Z3073 u64 64),(R Z5503 u86 86),Z1625⟩⟩,⟨⟨Z308,Z2067,Z3761,(R (R Z7303 u16 16) u80 80)⟩,⟨Z995,(R u45 Z2300 45),(R Z4376 u87 87),Z995⟩,⟨Z1420,(R u102 Z2763 102),(R Z5219 u86 86),Z1420⟩,⟨(R u113 (R u65 Z1723 65) 113),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R (R Z6246 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113)⟩⟩,⟨⟨(R u78 (R u74 Z498 74) 78),(R u109 (R u107 Z2139 107) 109),Z3863,(R (R (R Z7353 u16 16) u80 80) u94 94)⟩,⟨Z1100,(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z4745 u72 72),Z1100⟩,⟨Z1449,(R (R Z2839 u87 87) u127 127),(R (R Z5424 u86 86) u87 87),Z1449⟩,⟨(R u107 Z1828 107),Z3308,Z6332,(R u107 Z1828 107)⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),(R u107 Z2227 107),(R Z4028 u72 72),(R Z7425 u94 94)⟩,⟨Z1215,(R u113 Z2518 113),(R (R Z4820 u72 72) u87 87),Z1215⟩,⟨Z1572,(R u126 Z2973 126),(R Z5469 u86 86),Z1572⟩,⟨(R u109 (R u102 Z1918 102) 109),Z3465,(R Z6568 u64 64),(R u109 (R u102 Z1918 102) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2035,Z3683,Z6823⟩,⟨Z906,(R u43 Z2252 43),(R Z4256 u86 86),(R Z7686 u64 64)⟩,⟨(R u26 Z1322 26),Z2672,Z4998,(R u26 Z1322 26)⟩,⟨(R (R Z1650 u16 16) u64 64),Z3079,Z5668,(R (R Z1650 u16 16) u64 64)⟩⟩,⟨⟨Z344,(R u102 Z2077 102),Z3765,(R (R (R Z7323 u16 16) u80 80) u94 94)⟩,⟨Z1002,(R u45 Z2309 45),(R Z4408 u87 87),Z1002⟩,⟨(R u26 Z1426 26),(R u126 (R u102 Z2777 102) 126),(R (R Z5313 u86 86) u87 87),(R u26 Z1426 26)⟩,⟨(R u102 Z1768 102),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R Z6262 u16 16) u80 80),(R u102 Z1768 102)⟩⟩,⟨⟨(R u43 Z522 43),(R Z2177 u10 10),Z3880,(R (R (R Z7362 u16 16) u80 80) u94 94)⟩,⟨Z1108,(R (R Z2484 u80 80) u110 110),(R Z4793 u72 72),Z1108⟩,⟨(R Z1460 u90 90),(R Z2861 u64 64),(R (R Z5428 u86 86) u87 87),(R Z1460 u90 90)⟩,⟨Z1858,Z3392,Z6454,Z1858⟩⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R u107 Z2232 107),(R Z4064 u86 86),Z7447⟩,⟨Z1220,(R u113 Z2555 113),(R Z4870 u72 72),Z1220⟩,⟨Z1580,(R u126 Z2989 126),(R Z5476 u86 86),Z1580⟩,⟨(R u102 Z1975 102),Z3572,Z6656,(R u102 Z1975 102)⟩⟩⟩,⟨⟨⟨Z160,Z2048,Z3710,(R (R Z7062 u16 16) u80 80)⟩,⟨(R (R (R Z934 u66 66) u86 86) u90 90),(R u107 Z2273 107),(R Z4331 u86 86),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨Z1385,Z2679,(R (R Z5208 u86 86) u87 87),Z1385⟩,⟨Z1669,Z3096,Z5694,Z1669⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u87 87),Z2083,Z3829,(R (R (R Z7334 u16 16) u80 80) u94 94)⟩,⟨Z1009,(R u45 Z2330 45),Z4500,Z1009⟩,⟨Z1431,Z2797,(R Z5320 u86 86),Z1431⟩,⟨Z1784,(R u63 (R Z3237 u47 47) 63),(R (R (R Z6289 u16 16) u64 64) u80 80),Z1784⟩⟩,⟨⟨(R u107 Z548 107),(R u43 Z2212 43),Z3885,(R (R (R Z7368 u16 16) u80 80) u94 94)⟩,⟨Z1201,(R u113 Z2506 113),(R (R Z4803 u72 72) u86 86),Z1201⟩,⟨Z1464,Z2880,(R Z5448 u86 86),Z1464⟩,⟨Z1869,Z3433,Z6470,Z1869⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R u107 Z2239 107),(R Z4196 u86 86),(R Z7577 u64 64)⟩,⟨(R (R Z1249 u86 86) u87 87),(R u49 Z2578 49),(R Z4891 u72 72),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u63 Z1590 63),(R u43 Z3009 43),(R Z5489 u86 86),(R u63 Z1590 63)⟩,⟨(R u102 (R u70 Z1985 70) 102),Z3613,(R Z6672 u64 64),(R u102 (R u70 Z1985 70) 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13530 ok13530)
