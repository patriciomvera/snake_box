import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s23444 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1143993478645399568) (lf 57349) (lf 57349)) (node (lf 59926403915789) (lf 954868682172563520) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 97866467393556) (lf 1712209) (lf 1712209)) (lf 16577880247)) (node (node (lf 7379454317793767399558) (lf 7822338305145354944536) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 135801968418983) (lf 17181597708) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827033) (lf 107764756545596) (lf 1827033) (lf 1827033)) (lf 3490079)) (node (node (lf 10268876947) (lf 123155906297886) (lf 10268876947) (lf 10268876947)) (node (lf 69823216672815) (lf 1153012773199069192) (lf 69823216672815) (lf 69823216672815)) (node (lf 778319) (lf 7674692302657953431590) (lf 778319) (lf 778319)) (lf 3440993)) (node (node (lf 999886538786652302) (lf 1008922871206674478) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 44535120453701) (lf 936842186350477324) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751456828358694338600) (lf 1153051259596275772) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 13087211566))) (node (node (node (lf 1597587) (lf 112159850332176) (lf 1597587) (lf 1597587)) (node (lf 34637770743823) (lf 113263388508236) (lf 34637770743823) (lf 34637770743823)) (node (lf 14027448525) (lf 6936777493816350752788) (lf 14027448525) (lf 14027448525)) (lf 16846250171)) (node (node (lf 81000834017446539126980612) (lf 756691601904173086) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638710399019) (lf 2097247) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901717) (lf 134154378182736) (lf 8120901717) (lf 8120901717)) (lf 3506485)) (node (node (lf 12282159251) (lf 116559507521576) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028284) (lf 1153024867827154952) (lf 175926223028284) (lf 175926223028284)) (node (lf 1153045214564942032) (lf 8707709972986590625834) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3482023)) (node (node (lf 1026915284316102818) (lf 7527136373262611120182) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 128107132035269) (lf 1044938474622779404) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676941) (lf 1153052362329145452) (lf 15906676941) (lf 15906676941)) (lf 918844288233209928))) (node (node (node (lf 1006706695) (lf 86871619387416) (lf 1006706695) (lf 1006706695)) (node (lf 7717969971) (lf 123159530176596) (lf 7717969971) (lf 7717969971)) (node (lf 15101206673) (lf 114360215797796) (lf 15101206673) (lf 15101206673)) (lf 17249067233)) (node (node (lf 113810124972175) (lf 6863008537417445982238) (lf 113810124972175) (lf 113810124972175)) (node (lf 9224227824150620029098) (lf 950373883738456132) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1007709) (lf 8781415881189735350308) (lf 1007709) (lf 1007709)) (lf 3178821)) (node (node (lf 972861642219094152) (lf 123156845821996) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 565315) (lf 1062927584632881164) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 8707709977384637136946) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506559)) (node (node (lf 57727112241161) (lf 139650191573046) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772246155) (lf 103363622961166) (lf 15772246155) (lf 15772246155)) (lf 17248919785) (lf 15033983072))) (node (node (node (lf 40134926016521) (lf 7527091320773662916632) (lf 40134926016521) (lf 40134926016521)) (node (lf 7852236821) (lf 679948) (lf 7852236821) (lf 7852236821)) (node (lf 9003002018649834406084) (lf 17181261866) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293455)) (node (node (lf 1225023080250834952) (lf 8265006123018195828766) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 35738356244527) (lf 1153002877594271752) (lf 35738356244527) (lf 35738356244527)) (node (lf 1728667) (lf 8707718976887310499876) (lf 1728667) (lf 1728667)) (lf 3342673)) (node (node (lf 12684845205) (lf 918839882200645678) (lf 12684845205) (lf 12684845205)) (node (lf 117111747289221) (lf 2097164) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 1062977067757174888) (lf 16443547813) (lf 16443547813)) (lf 819744752982736926)) (node (node (lf 90068884532266470469812234) (lf 1144016568390189114) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1062970472298815690) (lf 1098979473678565390) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 2007157) (lf 7084261372214724771856)))) (node (node (node (node (lf 1138821) (lf 100065222246416) (lf 1138821) (lf 1138821)) (node (lf 15906218155) (lf 123158187999296) (lf 15906218155) (lf 15906218155)) (node (lf 53331750412361) (lf 114359142055956) (lf 53331750412361) (lf 53331750412361)) (lf 13872496543863466164312)) (node (node (lf 2885787659) (lf 9371864807339775852568) (lf 2885787659) (lf 2885787659)) (node (lf 9076653868811560468630) (lf 1062965520469164052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728711) (lf 17181409340) (lf 1728711) (lf 1728711)) (lf 3227941)) (node (node (lf 117108257235077) (lf 139648580960286) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115691405471) (lf 8560054936911655288840) (lf 106115691405471) (lf 106115691405471)) (node (lf 1827023) (lf 1153049059096592422) (lf 1827023) (lf 1827023)) (lf 3539297)) (node (node (lf 8191210140077751713934) (lf 15033172014) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259986953) (lf 140748897206284) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960491) (lf 8560172060188781084734) (lf 7449960491) (lf 7449960491)) (lf 1597486))) (node (node (node (lf 2483101701) (lf 9664659472) (lf 2483101701) (lf 2483101701)) (node (lf 11611218065) (lf 9371954907919625748556) (lf 11611218065) (lf 11611218065)) (node (lf 114912858284177) (lf 1098979474081218580) (lf 114912858284177) (lf 114912858284177)) (lf 14093884496544902398014)) (node (node (lf 1171471) (lf 9371702681051725103134) (lf 1171471) (lf 1171471)) (node (lf 94905178124558541550665754) (lf 140751649669156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288921) (lf 17181769832) (lf 6510288921) (lf 6510288921)) (lf 3424567)) (node (node (lf 1253401) (lf 139649252048936) (lf 1253401) (lf 1253401)) (node (lf 21475369020) (lf 8707745983091911983112) (lf 21475369020) (lf 21475369020)) (node (lf 1925349) (lf 8560172049193664806954) (lf 1925349) (lf 1925349)) (lf 3424633)) (node (node (lf 30239724216359) (lf 109963377180726) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560226109437932765320) (lf 1062953972912341004) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 69826438094895) (lf 954875282128011340))) (node (node (node (lf 9597689991) (lf 94568200896536) (lf 9597689991) (lf 9597689991)) (node (lf 1089973376620322978) (lf 139652204838996) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 679955) (lf 93469628776486) (lf 679955) (lf 679955)) (lf 141304291655872)) (node (node (lf 7600770206283894702214) (lf 819742001653530654) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9224227823600260169882) (lf 140751650029648) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007691) (lf 9002812838871671652388) (lf 1007691) (lf 1007691)) (lf 3293511)) (node (node (lf 972878684850651272) (lf 837769590141796398) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1663171) (lf 140747420631052) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1153025970157371442) (lf 7047258149) (lf 7047258149)) (lf 878301992559493136)) (node (node (lf 12416524455) (lf 7822320309438543102010) (lf 12416524455) (lf 12416524455)) (node (lf 59928820162629) (lf 6936714440123032567822) (lf 59928820162629) (lf 59928820162629)) (lf 1941713) (lf 139651063988344))) (node (node (node (lf 84122371432583) (lf 7822257240352062128152) (lf 84122371432583) (lf 84122371432583)) (node (lf 1387172460931350548) (lf 116010422517772) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 778329) (lf 134152364916786) (lf 778329) (lf 778329)) (lf 3358995)) (node (node (lf 114358941237384) (lf 109961766567966) (lf 114358941237384) (lf 114358941237384)) (node (lf 35738356211743) (lf 12349145096) (lf 35738356211743) (lf 35738356211743)) (node (lf 9224371956932425629850) (lf 8707800041680603316260) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490133)) (node (node (lf 120958896783508) (lf 12885426222) (lf 120958896783508) (lf 120958896783508)) (node (lf 8412670170696942895236) (lf 855774093314916364) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 140753461772398) (lf 7047274535) (lf 7047274535)) (lf 107212987891742)) (node (node (lf 1053936882281627786) (lf 900825486644019264) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 61028331806735) (lf 8707718964792682594318) (lf 61028331806735) (lf 61028331806735)) (lf 16443654372) (lf 756683905322778640)))) (node (node (node (node (lf 1138823) (lf 7379562399781945344016) (lf 1138823) (lf 1138823)) (node (lf 12684992677) (lf 7822338331533634011208) (lf 12684992677) (lf 12684992677)) (node (lf 44535388905489) (lf 6567779561946705330196) (lf 44535388905489) (lf 44535388905489)) (lf 1693419988264484952)) (node (node (lf 13624270987) (lf 954846691940007960) (lf 13624270987) (lf 13624270987)) (node (lf 106115288604825) (lf 1507411) (lf 106115288604825) (lf 106115288604825)) (node (lf 1826967) (lf 17181425726) (lf 1826967) (lf 1826967)) (lf 3211559)) (node (node (lf 2080579607) (lf 7379562412976084877352) (lf 2080579607) (lf 2080579607)) (node (lf 140200686117023) (lf 1062950676256882696) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944728738600517712) (lf 846777896424407082) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211625)) (node (node (lf 1351843) (lf 7084387493895012302902) (lf 1351843) (lf 1351843)) (node (lf 57729796874249) (lf 107764488110092) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 1153051260133146692) (lf 16040943787) (lf 16040943787)) (lf 1008913531129298998))) (node (node (node (lf 4630683653) (lf 711652307095502872) (lf 4630683653) (lf 4630683653)) (node (lf 12953395345) (lf 8265096221399022469198) (lf 12953395345) (lf 12953395345)) (node (lf 123709085556937) (lf 1153035863748902932) (lf 123709085556937) (lf 123709085556937)) (lf 141304358985967)) (node (node (lf 25840603750411) (lf 864777994169073694) (lf 25840603750411) (lf 25840603750411)) (node (lf 138001528627387) (lf 1062965522482430002) (lf 138001528627387) (lf 138001528627387)) (node (lf 15101272277) (lf 17181868148) (lf 15101272277) (lf 15101272277)) (lf 3350935)) (node (node (lf 10330573011789929414664) (lf 102266124582956) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575609) (lf 1153052355618258952) (lf 12953575609) (lf 12953575609)) (node (lf 1925351) (lf 8781695107665167712298) (lf 1925351) (lf 1925351)) (lf 3187075)) (node (node (lf 127005875298439) (lf 8265096208204882935862) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663051) (lf 1062963868517138444) (lf 1663051) (lf 1663051)) (lf 16040911055) (lf 13691805772))) (node (node (node (lf 10134610055) (lf 918817891967942680) (lf 10134610055) (lf 10134610055)) (node (lf 4094058533) (lf 17046683768) (lf 4094058533) (lf 4094058533)) (node (lf 1728659) (lf 97867943788586) (lf 1728659) (lf 1728659)) (lf 3326211)) (node (node (lf 927828394254614662) (lf 7822257243650597011486) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4094124077) (lf 1099008065611399276) (lf 4094124077) (lf 4094124077)) (node (lf 1827037) (lf 1098979475154960420) (lf 1827037) (lf 1827037)) (lf 3457353)) (node (node (lf 1269907) (lf 12214255662) (lf 1269907) (lf 1269907)) (node (lf 97926681079912863791333380) (lf 1507340) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 1062952878501363772) (lf 6778560549) (lf 6778560549)) (lf 918841536568459288)) (node (node (lf 101716168319113) (lf 927843785873408058) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827939109294114947140) (lf 8781388847497343172622) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2105553) (lf 684626311284719632))) (node (node (node (lf 92919001391241) (lf 9371783742546483036184) (lf 92919001391241) (lf 92919001391241)) (node (lf 105015777091763) (lf 116011227922444) (lf 105015777091763) (lf 105015777091763)) (node (lf 974931) (lf 13154844740) (lf 974931) (lf 974931)) (lf 3424537)) (node (node (lf 12013723795) (lf 112160789856286) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956063) (lf 129751499767816) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820749) (lf 1153049058962374692) (lf 6241820749) (lf 6241820749)) (lf 3473751)) (node (node (lf 1302559) (lf 1144024264971190318) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 1071946878649925644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 1153025970828460092) (lf 16577781927) (lf 16577781927)) (lf 107213926809644)) (node (node (lf 33538124898341) (lf 918839885153534016) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644900102929432590) (lf 1153035863346249742) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16443539668) (lf 92368640737296)))) (node (node (node (node (lf 1204363) (lf 105562780467216) (lf 1204363) (lf 1204363)) (node (lf 1062952877763674276) (lf 13422755912) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12396644407632502259728) (lf 1153011674492731412) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 17114816755)) (node (node (lf 42332338626571) (lf 123155503644696) (lf 42332338626571) (lf 42332338626571)) (node (lf 101717040758936) (lf 15839420524) (lf 101717040758936) (lf 101717040758936)) (node (lf 9076798002143725928598) (lf 17181474884) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3244331)) (node (node (lf 10671562903) (lf 109962437656616) (lf 10671562903) (lf 10671562903)) (node (lf 140200551833759) (lf 7231970428395444469768) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457315920) (lf 1062950678538584106) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244397)) (node (node (lf 1351717) (lf 837769594302578742) (lf 1351717) (lf 1351717)) (node (lf 114912455614661) (lf 134152767569932) (lf 114912455614661) (lf 114912455614661)) (node (lf 1639370194860933164) (lf 1153051260938453072) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 12483584058))) (node (node (node (lf 13221568645) (lf 7526983234382605828120) (lf 13221568645) (lf 13221568645)) (node (lf 105564660367504) (lf 13825409102) (lf 105564660367504) (lf 105564660367504)) (node (lf 14027432081) (lf 93469494558756) (lf 14027432081) (lf 14027432081)) (lf 9445881521099733975230)) (node (node (lf 81605370723237347941498886) (lf 1008893184392413214) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 138001394393259) (lf 116011631575108) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101272217) (lf 6936741473815424745508) (lf 15101272217) (lf 15101272217)) (lf 3473729)) (node (node (lf 119307280490633) (lf 112161729380396) (lf 119307280490633) (lf 119307280490633)) (node (lf 141300197728441) (lf 846754799297871884) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925315) (lf 846777896961278002) (lf 1925315) (lf 1925315)) (lf 3383707)) (node (node (lf 1035927981061849222) (lf 123157516910646) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893214411) (lf 1071984262045827084) (lf 13893214411) (lf 13893214411)) (lf 17248936169) (lf 14228676692))) (node (node (node (lf 1122313) (lf 10200924184) (lf 1122313) (lf 1122313)) (node (lf 7852154917) (lf 1062965519663857672) (lf 7852154917) (lf 7852154917)) (node (lf 102762089264516544363790356) (lf 114360618450986) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3293449)) (node (node (lf 44531361898505) (lf 9371783745845017919518) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953559213) (lf 882780298318807048) (lf 12953559213) (lf 12953559213)) (node (lf 1810587) (lf 8560136017098110894116) (lf 1810587) (lf 1810587)) (lf 3359055)) (node (node (lf 10671579275) (lf 1008908577555300398) (lf 10671579275) (lf 10671579275)) (node (lf 125907840344261) (lf 13959299084) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 140750240546878) (lf 16443613413) (lf 16443613413)) (lf 1144003925751349272)) (node (node (lf 32438747504683) (lf 9371900854828492554298) (lf 32438747504683) (lf 32438747504683)) (node (lf 130306960629957) (lf 7674611224670521081870) (lf 130306960629957) (lf 130306960629957)) (lf 16443662515) (lf 684626316250775568))) (node (node (node (lf 6198790635083801870468) (lf 7527172385566955733016) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 135802505339063) (lf 127557509644300) (lf 135802505339063) (lf 135802505339063)) (node (lf 581655) (lf 15973417070) (lf 581655) (lf 581655)) (lf 3359007)) (node (node (lf 46730922074131) (lf 113260301500446) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638576082975) (lf 7231862342004387381256) (lf 34638576082975) (lf 34638576082975)) (node (lf 14832804045) (lf 828755801064947750) (lf 14832804045) (lf 14832804045)) (lf 3391835)) (node (node (lf 10551960982613777367054) (lf 13690830894) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15503843527) (lf 140748628738060) (lf 15503843527) (lf 15503843527)) (node (lf 66527500755017) (lf 8560226102284798001212) (lf 66527500755017) (lf 66527500755017)) (lf 100066497314862)) (node (node (lf 59927477723179) (lf 8265069192104676802624) (lf 59927477723179) (lf 59927477723179)) (node (lf 8191291231262545068174) (lf 1153051256509267982) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8121147447) (lf 837748699420803088))))) (node (node (node (node (node (lf 90117) (lf 6863008529720864587792) (lf 90117) (lf 90117)) (node (lf 59927477723149) (lf 116561118134336) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535523156041) (lf 12349243412) (lf 44535523156041) (lf 44535523156041)) (lf 17114783927)) (node (node (lf 7379454317793767399556) (lf 8265060162915189489688) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7010591510958326464662) (lf 140751649488910) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777863) (lf 114361826410556) (lf 1777863) (lf 1777863)) (lf 3522847)) (node (node (lf 14295408787) (lf 9371954882630858309662) (lf 14295408787) (lf 14295408787)) (node (lf 69823216672799) (lf 828755799051681800) (lf 69823216672799) (lf 69823216672799)) (node (lf 1040479) (lf 8781496947082539794470) (lf 1040479) (lf 1040479)) (lf 3473761)) (node (node (lf 999903581552459926) (lf 116556286296110) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729259987013) (lf 1044928579017981964) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638012073) (lf 1153052359107919932) (lf 15638012073) (lf 15638012073)) (lf 376867))) (node (node (node (lf 7158066364012550996100) (lf 113259361976336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61027123585067) (lf 116561923440716) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912858316945) (lf 9002812830075578630164) (lf 114912858316945) (lf 114912858316945)) (lf 1144052310303654074)) (node (node (lf 9887797121270329483274) (lf 7379454321087469649950) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 33539064487979) (lf 116010826104868) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385241) (lf 17181573200) (lf 5973385241) (lf 5973385241)) (lf 3522869)) (node (node (lf 10671546503) (lf 123156577386536) (lf 10671546503) (lf 10671546503)) (node (lf 175926223028284) (lf 7231979435594699227144) (lf 175926223028284) (lf 175926223028284)) (node (lf 1153045214564909264) (lf 1153024870108856362) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3252619)) (node (node (lf 8412490009117514285188) (lf 7822284278442500816950) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912455598217) (lf 1062952873400696844) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906480301) (lf 1153055660864077932) (lf 15906480301) (lf 15906480301)) (lf 927851487487967304))) (node (node (node (lf 2617319431) (lf 9371657641756916432920) (lf 2617319431) (lf 2617319431)) (node (lf 63225610002451) (lf 9371954912317672259668) (lf 63225610002451) (lf 63225610002451)) (node (lf 8265082710607389065360) (lf 129753378816036) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 17249067201)) (node (node (lf 113810124955787) (lf 7084369466302363254814) (lf 113810124955787) (lf 113810124955787)) (node (lf 9224227824150620029082) (lf 1062965523690389572) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761883) (lf 1153014974101405732) (lf 761883) (lf 761883)) (lf 3195205)) (node (node (lf 972878684850667668) (lf 11543707692) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 581699) (lf 1071934784021839884) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 9002857882564526833714) (lf 7315726437) (lf 7315726437)) (lf 3539327)) (node (node (lf 57727112224777) (lf 7527136375461634375738) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634004080183119200394) (lf 114358739402766) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1941737) (lf 1144037463741677664))) (node (node (node (lf 40134926082057) (lf 819738703118647320) (lf 40134926082057) (lf 40134926082057)) (node (lf 7852040213) (lf 1728524) (lf 7852040213) (lf 7852040213)) (node (lf 8117540287063797563540) (lf 12349489202) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3375377)) (node (node (lf 9731956873) (lf 105563719991326) (lf 9731956873) (lf 9731956873)) (node (lf 35738356244511) (lf 91268592222216) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056395) (lf 7674728330355460833316) (lf 2056395) (lf 2056395)) (lf 3375445)) (node (node (lf 14832607381) (lf 927847081589604398) (lf 14832607381) (lf 14832607381)) (node (lf 8412670172896167502018) (lf 765702099425329164) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 140753059119208) (lf 15369543845) (lf 15369543845)) (lf 878301993499017246)) (node (node (lf 102815948431499) (lf 139650460008506) (lf 102815948431499) (lf 102815948431499)) (node (lf 1062970472097464516) (lf 140749837549582) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 8121131123) (lf 8264852992934283558928)))) (node (node (node (node (lf 1204357) (lf 7379535378184181071888) (lf 1204357) (lf 1204357)) (node (lf 103915460059301) (lf 12885884992) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535523123217) (lf 129752305074196) (lf 44535523123217) (lf 44535523123217)) (lf 1693419988264583272)) (node (node (lf 2885804043) (lf 927825094175735832) (lf 2885804043) (lf 2885804043)) (node (lf 106115288719529) (lf 1098959680724262932) (lf 106115288719529) (lf 106115288719529)) (node (lf 2023635) (lf 107764890763326) (lf 2023635) (lf 2023635)) (lf 3309861)) (node (node (lf 14295408773) (lf 94569274638376) (lf 14295408773) (lf 14295408773)) (node (lf 140200686117051) (lf 9002812823478508863496) (lf 140200686117051) (lf 140200686117051)) (node (lf 2089183) (lf 1153052357631524902) (lf 2089183) (lf 2089183)) (lf 3162467)) (node (node (lf 303139) (lf 983086) (lf 303139) (lf 303139)) (node (lf 57729796874309) (lf 101167015542796) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 8560226103384309628990) (lf 15906726059) (lf 15906726059)) (lf 139651063988270))) (node (node (node (lf 4630585349) (lf 1143993478646005776) (lf 4630585349) (lf 4630585349)) (node (lf 1417385) (lf 13691191372) (lf 1417385) (lf 1417385)) (node (lf 15101206735) (lf 140749837598740) (lf 15101206735) (lf 15101206735)) (lf 14093884496544365527102)) (node (node (lf 25840603766799) (lf 94568603549726) (lf 25840603766799) (lf 25840603766799)) (node (lf 94905178124558541550600218) (lf 140752454975524) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901705) (lf 130857722298476) (lf 8120901705) (lf 8120901705)) (lf 3506487)) (node (node (lf 1261021641035644936) (lf 11543101484) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115691421881) (lf 1153035862943596552) (lf 106115691421881) (lf 106115691421881)) (node (lf 1990885) (lf 8560226092389193351210) (lf 1990885) (lf 1990885)) (lf 3449251)) (node (node (lf 88859811084653856798556166) (lf 8265060179407863906358) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560262138234951729288) (lf 140750239547404) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 13503516619794991923246) (lf 954875284275494988))) (node (node (node (lf 10134560903) (lf 837753097467314200) (lf 10134560903) (lf 10134560903)) (node (lf 1089971177395601554) (lf 15033368672) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1745107) (lf 114360350015526) (lf 1745107) (lf 1745107)) (lf 3162371)) (node (node (lf 927820697673220230) (lf 100066161770526) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1548349) (lf 1062977069569114216) (lf 1548349) (lf 1548349)) (node (lf 614427) (lf 1153019372147982372) (lf 614427) (lf 614427)) (lf 3375433)) (node (node (lf 1269787) (lf 864791188308672558) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 11006148620) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 1153055656971763762) (lf 7315693637) (lf 7315693637)) (lf 13087408144)) (node (node (lf 12416524453) (lf 109963645616186) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 7674584203072756809742) (lf 44535388872717) (lf 44535388872717)) (lf 17248886993) (lf 17046986878))) (node (node (node (lf 92919001325703) (lf 8264979098121896673304) (lf 92919001325703) (lf 92919001325703)) (node (lf 1499191) (lf 14161477644) (lf 1499191) (lf 1499191)) (node (lf 729159) (lf 17181327410) (lf 729159) (lf 729159)) (lf 3391763)) (node (node (lf 82814444134824463330082835) (lf 9371846796239801221150) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 69823350956087) (lf 103363220307976) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810525) (lf 8781587017975575740452) (lf 1810525) (lf 1810525)) (lf 3539285)) (node (node (lf 14765490330) (lf 1144019866924613678) (lf 14765490330) (lf 14765490330)) (node (lf 8412670172895966150788) (lf 936838887815544844) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 140753864425588) (lf 7449927719) (lf 7449927719)) (lf 10940039198)) (node (node (lf 8633913990596238000266) (lf 109964048269376) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644900102929465414) (lf 1153025967741452302) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16443654356) (lf 7084306408210998558736)))) (node (node (node (node (lf 1204359) (lf 7600923328666862616592) (lf 1204359) (lf 1204359)) (node (lf 15906218149) (lf 112163608428616) (lf 15906218149) (lf 15906218149)) (node (lf 53331750395921) (lf 828752501322055700) (lf 53331750395921) (lf 53331750395921)) (lf 1693419988130267224)) (node (node (lf 11476885643) (lf 116558433779736) (lf 11476885643) (lf 11476885643)) (node (lf 864792845495894168) (lf 1507423) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2023623) (lf 114362363281476) (lf 2023623) (lf 2023623)) (lf 3309863)) (node (node (lf 3691192343) (lf 105564391079976) (lf 3691192343) (lf 3691192343)) (node (lf 105015911309471) (lf 1071957875511640072) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738600517712) (lf 882806693443436586) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309929)) (node (node (lf 1368227) (lf 7600896327959819272246) (lf 1368227) (lf 1368227)) (node (lf 99135164195684672269221896) (lf 114361557975052) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846250155) (lf 1153052359644790852) (lf 16846250155) (lf 16846250155)) (lf 12215148598))) (node (node (node (lf 4630814725) (lf 6715326495137909162008) (lf 4630814725) (lf 4630814725)) (node (lf 1581225) (lf 116562057658446) (lf 1581225) (lf 1581225)) (node (lf 14027432137) (lf 1153049057888632852) (lf 14027432137) (lf 14027432137)) (lf 141304358985919)) (node (node (lf 43432789794823) (lf 900806791724908574) (lf 43432789794823) (lf 43432789794823)) (node (lf 103916399648939) (lf 140752455090226) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564368585) (lf 6936723459416915230756) (lf 14564368585) (lf 14564368585)) (lf 3375425)) (node (node (lf 1261056275853262856) (lf 105564659515436) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 141300197744825) (lf 9529573388) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990887) (lf 1153049059365027882) (lf 1990887) (lf 1990887)) (lf 3219847)) (node (node (lf 819747502366670982) (lf 116560447045686) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5302231115) (lf 1071971067906097164) (lf 5302231115) (lf 5302231115)) (lf 17114718415) (lf 13826023502))) (node (node (node (lf 11208351879) (lf 927825091356901400) (lf 11208351879) (lf 11208351879)) (node (lf 4094058517) (lf 116007603634184) (lf 4094058517) (lf 4094058517)) (node (lf 1744981) (lf 12349423658) (lf 1744981) (lf 1744981)) (lf 3350935)) (node (node (lf 1187857) (lf 8264979101420431556638) (lf 1187857) (lf 1187857)) (node (lf 4362575917) (lf 140753327775852) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 140749837729828) (lf 1810643) (lf 1810643)) (lf 3539273)) (node (node (lf 1269899) (lf 1144014369366392878) (lf 1269899) (lf 1269899)) (node (lf 97926681115941660810297348) (lf 12616957964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 1098981675520393276) (lf 16443580645) (lf 16443580645)) (lf 107212585238552)) (node (node (lf 128105521160357) (lf 8265096210403906191418) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344237589254090412032012) (lf 1153011674090078222) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1153052362330144976) (lf 6715299469142098378768))) (node (node (node (lf 110511187435657) (lf 7527136356769936703512) (lf 110511187435657) (lf 110511187435657)) (node (lf 101717107957927) (lf 122608297689100) (lf 101717107957927) (lf 101717107957927)) (node (lf 679959) (lf 13960151120) (lf 679959) (lf 679959)) (lf 3473689)) (node (node (lf 12013756563) (lf 9371864810638310735902) (lf 12013756563) (lf 12013756563)) (node (lf 34638576148527) (lf 130851011411976) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305045) (lf 8781713118765142343716) (lf 15101305045) (lf 15101305045)) (lf 3490135)) (node (node (lf 10551960965571011592206) (lf 927853678659469358) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13893181639) (lf 140748494503948) (lf 13893181639) (lf 13893181639)) (node (lf 15503777959) (lf 7674728343549600366652) (lf 15503777959) (lf 15503777959)) (lf 107213927415852)) (node (node (lf 24741897609229) (lf 112163071557696) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644899552838074382) (lf 8707908115977032499214) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2023543) (lf 9371702673355143708688)))) (node (node (node (node (lf 1335435) (lf 9371810759746200797200) (lf 1335435) (lf 1335435)) (node (lf 34637770743847) (lf 1144024264971583560) (lf 34637770743847) (lf 34637770743847)) (node (lf 12396644407632368042000) (lf 828755799856988180) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 17114816747)) (node (node (lf 42334217707533) (lf 10201530392) (lf 42334217707533) (lf 42334217707533)) (node (lf 105565532782744) (lf 16376291444) (lf 105565532782744) (lf 105565532782744)) (node (lf 1777753) (lf 127557308317776) (lf 1777753) (lf 1777753)) (lf 3309867)) (node (node (lf 10268893319) (lf 8265060171711282511912) (lf 10268893319) (lf 10268893319)) (node (lf 864796144299327646) (lf 7674692286165279014920) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 9445746397716005191888) (lf 1098979475557613610) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3309933)) (node (node (lf 3020234789) (lf 102266795671606) (lf 3020234789) (lf 3020234789)) (node (lf 110514274869385) (lf 17181376524) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429720636300764741676) (lf 8781713156148537688168) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 13087752250))) (node (node (node (lf 11074183301) (lf 7600770210677578252312) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 1144027563506466894) (lf 1466419) (lf 1466419)) (node (lf 15101206729) (lf 97867541135396) (lf 15101206729) (lf 15101206729)) (lf 9445881521099197104318)) (node (node (lf 87420906365067) (lf 86869472034846) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015911211163) (lf 127557510299752) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564270233) (lf 7010528450110397169700) (lf 14564270233) (lf 14564270233)) (lf 3506497)) (node (node (lf 119309428007061) (lf 927836089292013612) (lf 119309428007061) (lf 119309428007061)) (node (lf 17248559293) (lf 855761998686830604) (lf 17248559293) (lf 17248559293)) (node (lf 1925283) (lf 1062950679075455026) (lf 1925283) (lf 1925283)) (lf 3408255)) (node (node (lf 1384489) (lf 9371954895824997842998) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 140753058463756) (lf 13758980235) (lf 13758980235)) (lf 17248936145) (lf 15033172003))) (node (node (node (lf 13745036271623) (lf 1143997876691910680) (lf 13745036271623) (lf 13745036271623)) (node (lf 7852154901) (lf 140751649439752) (lf 7852154901) (lf 7852154901)) (node (lf 102762974726248130400632852) (lf 127554758180906) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3244301)) (node (node (lf 44531361882121) (lf 7527136360068471586846) (lf 44531361882121) (lf 44531361882121)) (node (lf 105565801365676) (lf 140746615259144) (lf 105565801365676) (lf 105565801365676)) (node (lf 1826971) (lf 8707709969688055742500) (lf 1826971) (lf 1826971)) (lf 3440975)) (node (node (lf 12550660251) (lf 102262634922030) (lf 12550660251) (lf 12550660251)) (node (lf 125908377215173) (lf 15570108428) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 1062957276547874884) (lf 15906676933) (lf 15906676933)) (lf 1144021517937393688)) (node (node (lf 25841543503883) (lf 123157785346106) (lf 25841543503883) (lf 25841543503883)) (node (lf 8707854109071898132676) (lf 8560054940210190172174) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577880243) (lf 83572547584016))) (node (node (node (lf 7379382255801213173892) (lf 7822320290746845429784) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101717107859607) (lf 129756532932620) (lf 101717107859607) (lf 101717107859607)) (node (lf 974871) (lf 16376070260) (lf 974871) (lf 974871)) (lf 3408159)) (node (node (lf 5704425491) (lf 9371873817837565493278) (lf 5704425491) (lf 5704425491)) (node (lf 69823216705583) (lf 8560027915313891016712) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810645) (lf 846777896155971622) (lf 1810645) (lf 1810645)) (lf 3318163)) (node (node (lf 86441664369572064459407374) (lf 1008919572671741998) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13893165191) (lf 101166478606348) (lf 13893165191) (lf 13893165191)) (node (lf 66527500738633) (lf 8707800054874742849596) (lf 66527500738633) (lf 66527500738633)) (lf 107214597963822)) (node (node (lf 59926403964941) (lf 927847084408291392) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125297806) (lf 1153055654555844622) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7986896951) (lf 864770297587679248))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7600878292670588829712) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234469) (lf 9371900858127027437632) (lf 11611234469) (lf 11611234469)) (node (lf 53331750412365) (lf 103364025614356) (lf 53331750412365) (lf 53331750412365)) (lf 16577781943)) (node (node (lf 1138699) (lf 918817894920978456) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651925158) (lf 140752454795278) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023641) (lf 129754989428796) (lf 2023641) (lf 2023641)) (lf 3178789)) (node (node (lf 10268876933) (lf 10604183582) (lf 10268876933) (lf 10268876933)) (node (lf 69823216607263) (lf 7231889363602151653384) (lf 69823216607263) (lf 69823216607263)) (node (lf 778271) (lf 1153024869840420902) (lf 778271) (lf 778271)) (lf 3490145)) (node (node (lf 999903581552459918) (lf 14227767342) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 40136939708425) (lf 1062942977795899404) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 1153055657642852412) (lf 7449976939) (lf 7449976939)) (lf 1335342))) (node (node (node (lf 1089541) (lf 116557896908816) (lf 1089541) (lf 1089541)) (node (lf 61026049810447) (lf 1008918474770874444) (lf 61026049810447) (lf 61026049810447)) (node (lf 123709085573321) (lf 846777894948012052) (lf 123709085573321) (lf 123709085573321)) (lf 2089087)) (node (node (lf 9887797121270128132100) (lf 7600815249972386922526) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34638576115755) (lf 1004406082002976804) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288969) (lf 129757942218856) (lf 6510288969) (lf 6510288969)) (lf 3359031)) (node (node (lf 12282224791) (lf 9371954888128416448552) (lf 12282224791) (lf 12282224791)) (node (lf 175926223028284) (lf 8560145008904202862600) (lf 175926223028284) (lf 175926223028284)) (node (lf 106994141370981130044981282) (lf 8707718980185845383210) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375481)) (node (node (lf 1026913085091496068) (lf 864791192066850870) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8560262142083443769540) (lf 1071960072789655564) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1067481769849749676) (lf 13423370312))) (node (node (node (lf 4764803079) (lf 92369177608216) (lf 4764803079) (lf 4764803079)) (node (lf 133603213631667) (lf 14228062292) (lf 133603213631667) (lf 133603213631667)) (node (lf 696403) (lf 134151425392676) (lf 696403) (lf 696403)) (lf 141304358772929)) (node (node (lf 113810124955783) (lf 7822239229252087496734) (lf 113810124955783) (lf 113810124955783)) (node (lf 9224227824150619963546) (lf 140751649931332) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778267) (lf 828760198977306660) (lf 778267) (lf 778267)) (lf 3227973)) (node (node (lf 7969822186296669536392) (lf 1144008871808794668) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1614019) (lf 140747017928716) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 1153024870645727282) (lf 7852597349) (lf 7852597349)) (lf 878296495001272336)) (node (node (lf 11342766245) (lf 105565599039546) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 134149948997646) (lf 1679437) (lf 1679437)) (lf 17248919761) (lf 1335416))) (node (node (node (lf 79791760605864921497911300) (lf 100065759117336) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1387172460931465236) (lf 122606552645644) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 9003002018649834406036) (lf 103366038880306) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3457297)) (node (node (lf 114908697059465) (lf 9371810767442782191646) (lf 114908697059465) (lf 114908697059465)) (node (lf 69823350956091) (lf 93467615510536) (lf 69823350956091) (lf 69823350956091)) (node (lf 1663131) (lf 8560172045895129923620) (lf 1663131) (lf 1663131)) (lf 3391829)) (node (node (lf 12617728148) (lf 954868679756480558) (lf 12617728148) (lf 12617728148)) (node (lf 7822338331541218279556) (lf 101166075904012) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 1099008063799459948) (lf 1892455) (lf 1892455)) (lf 918841536971112478)) (node (node (lf 837764100167843978) (lf 7527172407557188288576) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062970472298815684) (lf 8707709957593427836942) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 8121131093) (lf 86871082516496)))) (node (node (node (node (lf 1335429) (lf 7822257235954015617040) (lf 1335429) (lf 1335429)) (node (lf 130303739125925) (lf 1144019866925072448) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412305) (lf 134150351650836) (lf 53331750412305) (lf 53331750412305)) (lf 1693419988264583256)) (node (node (lf 10403045515) (lf 113259898847256) (lf 10403045515) (lf 10403045515)) (node (lf 106115288719513) (lf 140752454844436) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728663) (lf 114361960628286) (lf 1728663) (lf 1728663)) (lf 3326245)) (node (node (lf 954846693886673028) (lf 864783491727212584) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115691372703) (lf 855785093397463048) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826975) (lf 828760199379959850) (lf 1826975) (lf 1826975)) (lf 3309923)) (node (node (lf 319523) (lf 139646433427502) (lf 319523) (lf 319523)) (node (lf 44535120437257) (lf 103366441533452) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846282987) (lf 1153055657777070142) (lf 16846282987) (lf 16846282987)) (lf 837769597188259894))) (node (node (node (lf 2483134469) (lf 139647641436176) (lf 2483134469) (lf 2483134469)) (node (lf 1581229) (lf 1144026463994839116) (lf 1581229) (lf 1581229)) (node (lf 123709085573265) (lf 9002857866071852417044) (lf 123709085573265) (lf 123709085573265)) (lf 14093884494345342271550)) (node (node (lf 43432789811215) (lf 819741997224280094) (lf 43432789811215) (lf 43432789811215)) (node (lf 105016045559987) (lf 1062965521677123622) (lf 105016045559987) (lf 105016045559987)) (node (lf 5973286937) (lf 134156257230956) (lf 5973286937) (lf 5973286937)) (lf 3359035)) (node (node (lf 10330573011789929414664) (lf 7822239236948668891180) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575613) (lf 1153049057083326472) (lf 12953575613) (lf 12953575613)) (node (lf 1876163) (lf 8781587021274110623786) (lf 1876163) (lf 1876163)) (lf 3506553)) (node (node (lf 88859811120682653817520134) (lf 112162400469046) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262142083443769480) (lf 140750642249740) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040943823) (lf 1008918479804039244))) (node (node (node (lf 11208302727) (lf 864774695634190360) (lf 11208302727) (lf 11208302727)) (node (lf 1089973376418857106) (lf 1144037459111116896) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728707) (lf 129753513033766) (lf 1728707) (lf 1728707)) (lf 3195139)) (node (node (lf 927828394321764490) (lf 9371765731446508404766) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4362575931) (lf 140753059340392) (lf 4362575931) (lf 4362575931)) (node (lf 1007643) (lf 846777896021753892) (lf 1007643) (lf 1007643)) (lf 3408201)) (node (node (lf 3959676955) (lf 927841584031383598) (lf 3959676955) (lf 3959676955)) (node (lf 46734412161093) (lf 11140382732) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 855787295641944124) (lf 7315693605) (lf 7315693605)) (lf 878288798956634136)) (node (node (lf 11342749833) (lf 112162668904506) (lf 11342749833) (lf 11342749833)) (node (lf 59928820162573) (lf 8560027918612425900046) (lf 59928820162573) (lf 59928820162573)) (lf 2105577) (lf 17047249022))) (node (node (node (lf 110511187370119) (lf 837753101628162072) (lf 110511187370119) (lf 110511187370119)) (node (lf 34638307680295) (lf 14966784012) (lf 34638307680295) (lf 34638307680295)) (node (lf 974937) (lf 12617973820) (lf 974937) (lf 974937)) (lf 3375385)) (node (node (lf 10134659219) (lf 7600977379558972555294) (lf 10134659219) (lf 10134659219)) (node (lf 35738356146207) (lf 107761266884616) (lf 35738356146207) (lf 35738356146207)) (node (lf 6510321749) (lf 8707908128071660404772) (lf 6510321749) (lf 6510321749)) (lf 3359063)) (node (node (lf 120958896783508) (lf 109959216431150) (lf 120958896783508) (lf 120958896783508)) (node (lf 1630279) (lf 1044925280483049484) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 8707718990081450033212) (lf 15638257831) (lf 15638257831)) (lf 13087522846)) (node (node (lf 1053944578863022218) (lf 7600977398250670227520) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100948774286038799349235726) (lf 8560226076996030562318) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 134706416615636) (lf 7379454313390888255504)))) (node (node (node (node (lf 1335431) (lf 8265006115321614434320) (lf 1335431) (lf 1335431)) (node (lf 15906349229) (lf 116561655005256) (lf 15906349229) (lf 15906349229)) (node (lf 53331750363153) (lf 6936714443421567451156) (lf 53331750363153) (lf 53331750363153)) (lf 2056315)) (node (node (lf 13624500363) (lf 9371900836136794882072) (lf 13624500363) (lf 13624500363)) (node (lf 105565532897448) (lf 1827000) (lf 105565532897448) (lf 105565532897448)) (node (lf 1630359) (lf 129755526299716) (lf 1630359) (lf 1630359)) (lf 3326247)) (node (node (lf 3691241495) (lf 7822320299542938452008) (lf 3691241495) (lf 3691241495)) (node (lf 140200551866551) (lf 1098979473275912200) (lf 140200551866551) (lf 140200551866551)) (node (lf 1585320401457348696) (lf 936849888971980842) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3342697)) (node (node (lf 1400995) (lf 7822257256844736544822) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485877768) (lf 127555697704972) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15772246187) (lf 8781695128555888640080) (lf 15772246187) (lf 15772246187)) (lf 13087719478))) (node (node (node (lf 10000343173) (lf 7084261376612771282968) (lf 10000343173) (lf 10000343173)) (node (lf 1384593) (lf 1008919574282502222) (lf 1384593) (lf 1384593)) (node (lf 15101206733) (lf 1153051256911921172) (lf 15101206733) (lf 15101206733)) (lf 141304358887615)) (node (node (lf 43433863667727) (lf 918821190502826014) (lf 43433863667727) (lf 43433863667727)) (node (lf 103916399648923) (lf 116011094704188) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368537) (lf 1153012775078117412) (lf 14564368537) (lf 14564368537)) (lf 3408193)) (node (node (lf 1261056275853246472) (lf 900814491527741484) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 17248559295) (lf 738668406630367244) (lf 17248559295) (lf 17248559295)) (node (lf 1892547) (lf 8781713122063677227050) (lf 1892547) (lf 1892547)) (lf 3416479)) (node (node (lf 1035927981128999074) (lf 9371900852629469298742) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 7181295691) (lf 140751447654412) (lf 7181295691) (lf 7181295691)) (lf 17248936173) (lf 116561319755860))) (node (node (node (lf 11208417415) (lf 1008889885857529880) (lf 11208417415) (lf 11208417415)) (node (lf 7852236851) (lf 122604673400840) (lf 7852236851) (lf 7852236851)) (node (lf 64327135043605) (lf 103365502009386) (lf 64327135043605) (lf 64327135043605)) (lf 3547567)) (node (node (lf 9346855575561) (lf 837756400163045406) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953559227) (lf 9126903816) (lf 12953559227) (lf 12953559227)) (node (lf 1810635) (lf 7010609514903689986084) (lf 1810635) (lf 1810635)) (lf 3391821)) (node (node (lf 1532059) (lf 864793387331960878) (lf 1532059) (lf 1532059)) (node (lf 97926681115943859833552900) (lf 12751192076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 140750106329148) (lf 15638241477) (lf 15638241477)) (lf 10939990040)) (node (node (lf 128104447385737) (lf 954865383637680186) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871749) (lf 8560036925811680657422) (lf 130305886871749) (lf 130305886871749)) (lf 16577896691) (lf 6862873421732043227152))) (node (node (node (lf 110512261177481) (lf 864774699392434200) (lf 110512261177481) (lf 110512261177481)) (node (lf 135802102669491) (lf 116011630624780) (lf 135802102669491) (lf 135802102669491)) (node (lf 778263) (lf 15570763880) (lf 778263) (lf 778263)) (lf 3490073)) (node (node (lf 1220629) (lf 7822347315643144585246) (lf 1220629) (lf 1220629)) (node (lf 34638576148511) (lf 134149546344456) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101305037) (lf 1153051257985663012) (lf 15101305037) (lf 15101305037)) (lf 3539287)) (node (node (lf 10551960982613777399830) (lf 1008918473160097838) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503794375) (lf 101166210138124) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266164902) (lf 8560172059089269456956) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 11544059948)) (node (node (lf 59926403964965) (lf 9371864829330008408128) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532717199) (lf 8781695092272004923406) (lf 131405532717199) (lf 131405532717199)) (lf 8121147507) (lf 94567664025616)))) (node (node (node (node (lf 1597579) (lf 109960827043856) (lf 1597579) (lf 1597579)) (node (lf 25841409253391) (lf 139651399532616) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858317001) (lf 1153014973027663892) (lf 114912858317001) (lf 114912858317001)) (lf 17114816699)) (node (node (lf 9887652990688889487364) (lf 1143997876692516888) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1531963) (lf 16376389748) (lf 1531963) (lf 1531963)) (node (lf 6510288981) (lf 129756331606096) (lf 6510288981) (lf 6510288981)) (lf 3375413)) (node (node (lf 12282175639) (lf 8265069178910537269288) (lf 12282175639) (lf 12282175639)) (node (lf 1144019871287689374) (lf 8560136001704948105224) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1013431976714764496) (lf 140749837778986) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3342701)) (node (node (lf 88255274378863047984037892) (lf 9371783759039157452854) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455614601) (lf 855787287454646284) (lf 114912455614601) (lf 114912455614601)) (node (lf 13429720636300764741676) (lf 1153051262549065832) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 12886237248))) (node (node (node (lf 13221666949) (lf 8264852997332330070040) (lf 13221666949) (lf 13221666949)) (node (lf 3959873587) (lf 139651802185806) (lf 3959873587) (lf 3959873587)) (node (lf 123709085524113) (lf 12349374500) (lf 123709085524113) (lf 123709085524113)) (lf 9445881518900173848766)) (node (node (lf 113809185431691) (lf 10603577374) (lf 113809185431691) (lf 113809185431691)) (node (lf 138001528610987) (lf 134154580066420) (lf 138001528610987) (lf 138001528610987)) (node (lf 778333) (lf 7674611236765148987428) (lf 778333) (lf 778333)) (lf 3522881)) (node (node (lf 119309428007049) (lf 113261241024556) (lf 119309428007049) (lf 119309428007049)) (node (lf 17248559289) (lf 936826793187459084) (lf 17248559289) (lf 17248559289)) (node (lf 1990851) (lf 1098979476094484530) (lf 1990851) (lf 1990851)) (lf 3441023)) (node (node (lf 22542605918217) (lf 12214796342) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772278987) (lf 140753326931980) (lf 15772278987) (lf 15772278987)) (lf 2105583) (lf 15033720928))) (node (node (node (lf 22541666230281) (lf 6863008534118911098904) (lf 22541666230281) (lf 22541666230281)) (node (lf 4093943829) (lf 140752454746120) (lf 4093943829) (lf 4093943829)) (node (lf 102762974708232082422267924) (lf 129753781469226) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3293453)) (node (node (lf 1225023080250851340) (lf 7600923336363444011038) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1564735) (lf 78074452492296) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 9002857874867945439268) (lf 1728715) (lf 1728715)) (lf 3457359)) (node (node (lf 12550627475) (lf 12482723886) (lf 12550627475) (lf 12550627475)) (node (lf 117111478853765) (lf 15838576652) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 140750643200068) (lf 15906676901) (lf 15906676901)) (lf 878296495940796446)) (node (node (lf 58827026571307) (lf 9371954898024021098554) (lf 58827026571307) (lf 58827026571307)) (node (lf 990906280989769924) (lf 8707628892800135020558) (lf 990906280989769924) (lf 990906280989769924)) (lf 16846315699) (lf 9371630615761105649680))) (node (node (node (lf 7379454313395251101828) (lf 109961363914776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 135802102669479) (lf 129757338238988) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038938879508502) (lf 2097336) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3440927)) (node (node (lf 1677893637) (lf 116558836432926) (lf 1677893637) (lf 1677893637)) (node (lf 69823216705567) (lf 1153011673687425032) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810637) (lf 1062950678270148646) (lf 1810637) (lf 1810637)) (lf 3375457)) (node (node (lf 87421577519247) (lf 113257751363630) (lf 87421577519247) (lf 87421577519247)) (node (lf 8486430125394151096454) (lf 846770192460890124) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500509225) (lf 8707908141265799938108) (lf 66527500509225) (lf 66527500509225)) (lf 102265520603182)) (node (node (lf 33538124849165) (lf 113262583201856) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125265038) (lf 90169885884436) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8523800631) (lf 79172890640400))))) (node (node (node (node (node (lf 1106053) (lf 8264961079325340647440) (lf 1106053) (lf 1106053)) (node (lf 12684992683) (lf 1008911877701107776) (lf 12684992683) (lf 12684992683)) (node (lf 44535523155985) (lf 104463537258516) (lf 44535523155985) (lf 44535523155985)) (lf 1144050111280365750)) (node (node (lf 1006739467) (lf 112160387203096) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651826838) (lf 116010825973780) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777815) (lf 134153036005436) (lf 1777815) (lf 1777815)) (lf 3195173)) (node (node (lf 14295441557) (lf 1144001175227400222) (lf 14295441557) (lf 14295441557)) (node (lf 106115691405495) (lf 7674611221371986198536) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843423) (lf 1153029267886997542) (lf 1843423) (lf 1843423)) (lf 3514795)) (node (node (lf 999903581552427150) (lf 123153356161070) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 57729796874311) (lf 1071950177184858124) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742763) (lf 7674728344649111994430) (lf 7315742763) (lf 7315742763)) (lf 548910))) (node (node (node (lf 872488965) (lf 123154966773776) (lf 872488965) (lf 872488965)) (node (lf 61026049777679) (lf 123158993305676) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448521) (lf 1062950677062189076) (lf 14027448521) (lf 14027448521)) (lf 14093884496544902529118)) (node (node (lf 9887797121270329483268) (lf 92369580261406) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 67623924949035) (lf 1062972118612672548) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120967257) (lf 134155988795496) (lf 8120967257) (lf 8120967257)) (lf 3408183)) (node (node (lf 12282159239) (lf 11275272232) (lf 12282159239) (lf 12282159239)) (node (lf 21475369022) (lf 1153025967338799112) (lf 21475369022) (lf 21475369022)) (node (lf 1892581) (lf 7674728333653995716650) (lf 1892581) (lf 1892581)) (lf 3408249)) (node (node (lf 1026915284114751620) (lf 105565330604086) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7969930299079227113608) (lf 140750105313292) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1957999) (lf 927853686511222860))) (node (node (node (lf 2617368583) (lf 774702706844860440) (lf 2617368583) (lf 2617368583)) (node (lf 837769598262853778) (lf 1144030862041350228) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 942163) (lf 17181212708) (lf 942163) (lf 942163)) (lf 17248821441)) (node (node (lf 711647915559436422) (lf 8264961087021922041886) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9224218816401005428890) (lf 1062965524495695952) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1007699) (lf 6936777502612443775012) (lf 1007699) (lf 1007699)) (lf 3342661)) (node (node (lf 972878684850667656) (lf 139649520484396) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1630403) (lf 101165002031116) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 8707718984583891894322) (lf 7047258181) (lf 7047258181)) (lf 107212047761424)) (node (node (lf 101716168335525) (lf 9371810782835944980538) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551710789) (lf 17181032462) (lf 59928551710789) (lf 59928551710789)) (lf 2105581) (lf 1597560))) (node (node (node (lf 79791760605869319544422404) (lf 9371765728147973521432) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1387172460260261908) (lf 116009617113100) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 9003002017000365523092) (lf 114361155321906) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3522833)) (node (node (lf 14026940553) (lf 900806794946347038) (lf 14026940553) (lf 14026940553)) (node (lf 35738356211759) (lf 97865662087176) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056347) (lf 8560226089090658467876) (lf 2056347) (lf 2056347)) (lf 3473749)) (node (node (lf 14765211796) (lf 105561169854510) (lf 14765211796) (lf 14765211796)) (node (lf 8412634141899923931268) (lf 846766893925957644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 140753327554668) (lf 7449944167) (lf 7449944167)) (lf 1008913529518686238)) (node (node (lf 1053944578930204834) (lf 7822320312737077985344) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1695823) (lf 7674701296663068655630) (lf 1695823) (lf 1695823)) (lf 134706416615636) (lf 9371657637358869921808)))) (node (node (node (node (lf 1597573) (lf 102264245534736) (lf 1597573) (lf 1597573)) (node (lf 130304812884139) (lf 139650862661696) (lf 130304812884139) (lf 130304812884139)) (node (lf 53331750395977) (lf 17181081620) (lf 53331750395977) (lf 53331750395977)) (lf 13872496543863466164312)) (node (node (lf 11476787339) (lf 8265096191712208519192) (lf 11476787339) (lf 11476787339)) (node (lf 101717107875993) (lf 14161362986) (lf 101717107875993) (lf 101717107875993)) (node (lf 2023647) (lf 134153170223166) (lf 2023647) (lf 2023647)) (lf 3162407)) (node (node (lf 1237015) (lf 927833887449923624) (lf 1237015) (lf 1237015)) (node (lf 140200686117047) (lf 1044936277747367944) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843297) (lf 8707664936990316838954) (lf 1843297) (lf 1843297)) (lf 3178857)) (node (node (lf 352291) (lf 17046683694) (lf 352291) (lf 352291)) (node (lf 57729259970569) (lf 104465953177612) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 1153035866970128452) (lf 16040943819) (lf 16040943819)) (lf 954870335600754742))) (node (node (node (lf 4630618117) (lf 6198817661073102192664) (lf 4630618117) (lf 4630618117)) (node (lf 1417361) (lf 139651667968076) (lf 1417361) (lf 1417361)) (node (lf 14027448465) (lf 1153029266679037972) (lf 14027448465) (lf 14027448465)) (lf 115457101795695841518534718)) (node (node (lf 43433863553039) (lf 837756396002197534) (lf 43433863553039) (lf 43433863553039)) (node (lf 105016045559979) (lf 116010826219570) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120901657) (lf 17181802604) (lf 8120901657) (lf 8120901657)) (lf 3391803)) (node (node (lf 1261056275853262868) (lf 100067101294636) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 141300197744829) (lf 1153051256106614792) (lf 141300197744829) (lf 141300197744829)) (node (lf 1876131) (lf 8707908131370195288106) (lf 1876131) (lf 1876131)) (lf 3539321)) (node (node (lf 127005875314855) (lf 8265069186607118663734) (lf 127005875314855) (lf 127005875314855)) (node (lf 8560262142083443753096) (lf 1044949469739221004) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 17114718439) (lf 112163273244748))) (node (node (node (lf 13355786375) (lf 900803493190025240) (lf 13355786375) (lf 13355786375)) (node (lf 8929061901273685835922) (lf 139653010145376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990867) (lf 17181229094) (lf 1990867) (lf 1990867)) (lf 3293443)) (node (node (lf 927828394321764486) (lf 7084387480700872769566) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 35738222026797) (lf 140753059438696) (lf 35738222026797) (lf 35738222026797)) (node (lf 104576584825608356753915930) (lf 1062950678135930916) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3424585)) (node (node (lf 1302683) (lf 1008906378532012078) (lf 1302683) (lf 1302683)) (node (lf 46734143692805) (lf 11408850956) (lf 46734143692805) (lf 46734143692805)) (node (lf 7852564549) (lf 882808893406216252) (lf 7852564549) (lf 7852564549)) (lf 878296495538143256)) (node (node (lf 15637749925) (lf 7822347331036307374138) (lf 15637749925) (lf 15637749925)) (node (lf 59928551661581) (lf 8707601871202370748430) (lf 59928551661581) (lf 59928551661581)) (lf 1908945) (lf 5829855753602429288464))) (node (node (node (lf 84122371432581) (lf 102264782405656) (lf 84122371432581) (lf 84122371432581)) (node (lf 11437512784544503578646) (lf 122608163454988) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 729111) (lf 12752191550) (lf 729111) (lf 729111)) (lf 3408153)) (node (node (lf 12013707411) (lf 8265060166213724373022) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956079) (lf 114358336749576) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510321741) (lf 8781695104366632828964) (lf 6510321741) (lf 6510321741)) (lf 3424599)) (node (node (lf 14765490324) (lf 13422362670) (lf 14765490324) (lf 14765490324)) (node (lf 5302198343) (lf 1062939679260966924) (lf 5302198343) (lf 5302198343)) (node (lf 16040911015) (lf 9002866895261339729980) (lf 16040911015) (lf 16040911015)) (lf 1144021518340046878)) (node (node (lf 1417261) (lf 8265060184905422045248) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 8781587005880947834894) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 134706416615636) (lf 7600815242275805528080)))) (node (node (node (node (lf 1597575) (lf 864770301345923088) (lf 1597575) (lf 1597575)) (node (lf 130304812884133) (lf 123158724870216) (lf 130304812884133) (lf 130304812884133)) (node (lf 12396644407632502292496) (lf 9002749779680795328532) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 8523833403)) (node (node (lf 909820593553129611) (lf 1008889887468552216) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 105565532897432) (lf 14161576004) (lf 105565532897432) (lf 105565532897432)) (node (lf 2023575) (lf 134153572876356) (lf 2023575) (lf 2023575)) (lf 3162411)) (node (node (lf 10268893331) (lf 8265042157312772997160) (lf 10268893331) (lf 10268893331)) (node (lf 140200551866527) (lf 140749837500424) (lf 140200551866527) (lf 140200551866527)) (node (lf 1585320401457348688) (lf 1044936280029069354) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178861)) (node (node (lf 1466531) (lf 8264979114614571089974) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485861384) (lf 129754720993292) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1941613) (lf 1153049061915164752) (lf 1941613) (lf 1941613)) (lf 1008913531397734458))) (node (node (node (lf 11074084997) (lf 7379409281792660979736) (lf 11074084997) (lf 11074084997)) (node (lf 1581201) (lf 123159127523406) (lf 1581201) (lf 1581201)) (node (lf 123709085556881) (lf 1153055654958497812) (lf 123709085556881) (lf 123709085556881)) (lf 9445881521099734106334)) (node (node (lf 81604190059559036492267526) (lf 954849988058660894) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103916399583387) (lf 122608298688574) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101272265) (lf 828755800930730020) (lf 15101272265) (lf 15101272265)) (lf 3440961)) (node (node (lf 101715094446217) (lf 109962706092076) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559225) (lf 765690004797243404) (lf 12953559225) (lf 12953559225)) (node (lf 1990891) (lf 1153051258388316202) (lf 1990891) (lf 1990891)) (lf 3359103)) (node (node (lf 1035920284480454790) (lf 1008906380142968886) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302214667) (lf 1062977062656868364) (lf 5302214667) (lf 5302214667)) (lf 1958125) (lf 14228414548))) (node (node (node (lf 13356032135) (lf 83570937151512) (lf 13356032135) (lf 13356032135)) (node (lf 3422855189) (lf 116010825875464) (lf 3422855189) (lf 3422855189)) (node (lf 102762974726248130400632900) (lf 107763548586026) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3178761)) (node (node (lf 44531361898509) (lf 102265185058846) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685107373) (lf 101164196659208) (lf 12685107373) (lf 12685107373)) (node (lf 2056413) (lf 7674692301558441803812) (lf 2056413) (lf 2056413)) (lf 3457357)) (node (node (lf 10671579283) (lf 900822184887795758) (lf 10671579283) (lf 10671579283)) (node (lf 117111747322053) (lf 13153894412) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 1098982775032021054) (lf 15638241445) (lf 15638241445)) (lf 13087473688)) (node (node (lf 12416524425) (lf 116560715481146) (lf 12416524425) (lf 12416524425)) (node (lf 121510062301381) (lf 828755799454334990) (lf 121510062301381) (lf 121510062301381)) (lf 16846332147) (lf 7600743184681767469072))) (node (node (node (lf 110512261243017) (lf 105563317338136) (lf 110512261243017) (lf 110512261243017)) (node (lf 105015777091751) (lf 116012436029452) (lf 105015777091751) (lf 105015777091751)) (node (lf 974919) (lf 15839199340) (lf 974919) (lf 974919)) (lf 3522841)) (node (node (lf 1677893651) (lf 8265069173412979130398) (lf 1677893651) (lf 1677893651)) (node (lf 69823216705591) (lf 17180983304) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843421) (lf 1153055656032239652) (lf 1843421) (lf 1843421)) (lf 3359067)) (node (node (lf 10551960982613777399822) (lf 112158239719470) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13490512007) (lf 846767993437601804) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 1153029269363392572) (lf 1908841) (lf 1908841)) (lf 13087637548)) (node (node (lf 33538124898317) (lf 7822347334334842257472) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092566125297862) (lf 1153049057485979662) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8523817079) (lf 819734300642885648)))) (node (node (node (node (lf 1335443) (lf 9371846788543219826704) (lf 1335443) (lf 1335443)) (node (lf 61026049810471) (lf 927853681478058060) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709085573325) (lf 828760197903564820) (lf 123709085573325) (lf 123709085573325)) (lf 16846315707)) (node (node (lf 9887797105876965343236) (lf 139648178307096) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34638710399027) (lf 2097235) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385289) (lf 130855843250256) (lf 5973385289) (lf 5973385289)) (lf 3391797)) (node (node (lf 10671546515) (lf 8265096200508301541416) (lf 10671546515) (lf 10671546515)) (node (lf 1581121) (lf 8781496930589865377800) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942040) (lf 7010609518202224869418) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3342703)) (node (node (lf 774711505958748292) (lf 7379562420672666271798) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 119311039013061) (lf 936852081955274764) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906726093) (lf 1153052362060709992) (lf 15906726093) (lf 15906726093)) (lf 13087801408))) (node (node (node (lf 13221798021) (lf 711652312061558808) (lf 13221798021) (lf 13221798021)) (node (lf 3691405331) (lf 1008922872817385556) (lf 3691405331) (lf 3691405331)) (node (lf 14027399313) (lf 103365099356196) (lf 14027399313) (lf 14027399313)) (lf 9408965512754617893054)) (node (node (lf 87420906365063) (lf 1144001175226794014) (lf 87420906365063) (lf 87420906365063)) (node (lf 7010609527555859234970) (lf 1062972120223285308) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 761931) (lf 8707628904894762926116) (lf 761931) (lf 761931)) (lf 3547567)) (node (node (lf 828746454143238280) (lf 116559775957036) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1153027620231151800) (lf 1044913185854963724) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 140749837844530) (lf 1990819) (lf 1990819)) (lf 3473791)) (node (node (lf 57727112241189) (lf 1144014369366933558) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893197963) (lf 140753461166092) (lf 13893197963) (lf 13893197963)) (lf 1958097) (lf 15033172035))) (node (node (node (lf 40133852274697) (lf 7084369463003828371480) (lf 40133852274697) (lf 40133852274697)) (node (lf 7852236837) (lf 116008409006092) (lf 7852236837) (lf 7852236837)) (node (lf 134704470204565) (lf 134151828045866) (lf 134704470204565) (lf 134704470204565)) (lf 3326221)) (node (node (lf 1225023080250851336) (lf 7822284265248361283614) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 35738356244535) (lf 6936615357632695353352) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056403) (lf 1153024869706203172) (lf 2056403) (lf 2056403)) (lf 3539279)) (node (node (lf 12550627467) (lf 1144016568389681198) (lf 12550627467) (lf 12550627467)) (node (lf 125908377247941) (lf 15972810764) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 140751448506448) (lf 16443547845) (lf 16443547845)) (lf 107212987285534)) (node (node (lf 90068884478223274941366282) (lf 12483231802) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062963875027697860) (lf 8781415869095107444750) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 9224480056519836713138) (lf 6715326490739862650896))) (node (node (node (lf 7379454317793297612932) (lf 7600977376260437671960) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 105015642841255) (lf 134154579509260) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777875) (lf 104466221613116) (lf 1777875) (lf 1777875)) (lf 3473695)) (node (node (lf 5704458261) (lf 9371900839435329765406) (lf 5704458261) (lf 5704458261)) (node (lf 34638307647519) (lf 6936723444023752441864) (lf 34638307647519) (lf 34638307647519)) (node (lf 794719) (lf 140749837746214) (lf 794719) (lf 794719)) (lf 3408225)) (node (node (lf 105014031999119) (lf 13825065006) (lf 105014031999119) (lf 105014031999119)) (node (lf 1646665) (lf 855777391849848844) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 1153049060572987452) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 112163272884270)) (node (node (lf 59927477723173) (lf 8265096213702441074752) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092016033906830) (lf 93468420816916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17114783987) (lf 9664053264))))))
set_option maxRecDepth 524288 in
private def p23444 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x183276ac4a71da919e633c873702ea13343144e45825e39043064285860e141c3228e4485070a0c24b8284872b0e543044dc39b8605d277ec1071df7047425a81429df3135c26c82c29ceb143473a4ef7862a391277ac5f705ca39c2779c1751de3392c1934e8989b213447444eef8a0e191c7654eed9bae059a775cdd10e4d3ba603780690045380e2258e028d5f1cd4357464d8c9a09ba352c7390d4939e627d8e789cc711142768daf0bca398a773c60d0c9b19343524ee59cfa1c92771c36f0ddb1ce4376847c9dc3142c7528311092e18e276fc261025d3a0674083268e47112c3914edd899a39da76dc507087612dc28d4ed984a230f276bc4ed0bca397235ec6bf0d793b566d787050e0e1cb4769c5e50c193b4639f86dd8e421b72767c05f02653b362fc8db89d9711042904df99bf20b12764c50d062e36f2745c14f1d153b1e22784e89d8b10bc1fe439588ee0e52760c50d1d813b0e25284150a25123e24784971d830c246de4e918d661aec39c87070cf21c1474881749d7f39cc088870902ea1a0e35f86829d7b13d421b851c9997097c6654ebb84de1aa639586a89d7304bc75bc7011d6b1cac3384eb389ee1192758ce4d02e93abe35986bb0e721c1c33c870502ea130c28a4ead84aa1ce4352826e9c93392439b4eab8b660fda754c50b062218e427381829d4f044c17a8ea29d1b13fc0a685130dfa1ce408882f91d193a9628583111b593a3e74786789d4712a427f814d1d2605d230dc61b0c321502750c50b0c3a0c5c31f446588961192230c35708c13a7e27e84231d3b0ee41ee4e9b8d761a040bb4e998896118274bc7070e093a5607782469d273714097408382223982040c081000e020a748c46f0a2939562818e549d1f1ce437e4e8d8cf205d2745c50d061a3a2609281829cab145437e87390cf21cdc72a4de9824637a2743c15901760602742c4f702d1396625184451cb13a0e6d783231d031c1438386ba8dcb1114251811101fe04bc336866f0e721cd433c86e502ea130c22d4e7f8dfa39f639c87369cf7140c2fe82eb0c5139e608381689cef140c2fe83030c5139d618981251b7939ce25485149ce318a4737c7370e7239b635983229cd7041408080229cd304946d64e678a0e13dc28f4e6586e60eb2731cdd308b5398628282e3029a05d272fc23d04c91b3639a86cc9cbb111424e845b1cb7374c6d74e5988b604bc72bc6e50e6a19ba72ac17508f618a2729c11902851a0638386809ca31834727c7050e0e1cb2726c3231c9719e4724c7390d6537ce2838df2833b00cc0ce4e47896613ec231468f89f20d5c2314657895e04ca2b9c0650d1e1cc432b45718ae615c424c4e458c3a180c31c4e438a7614c402681b69c831cb433ac7070ce937762af8ddc9c7f15642d24e3d812613a271dc58b03cd1c760cb871c8b131624112808b03bd38e60cb827f036938de0868e3589f605aa719c08f03d11a5e34b86849c63065c2ee824a9c5f38743424e2d832e14ac125459d8b0e1672715c377004538a61a0845506a5389e2c285989c4b12cc24c4ddd88be17c26d3c03d1bb905760af815d0045193639c87248c97192c002454f8c9a00121aac3410a9e11541aa43d98322369a1eac3d907aa13a233bc1330cab195433b41a58322155c0d24e23832206921b5c34506d5388602981b69c3f15840d0c191034138261e78e088e3b03bc70046538ca61c7270ec7310d1d386e0c8803f0ac6069270cc16309d106c62a08023036215040118605024e0a1a0d3c1910ac217640d3800b04950f960e281911c32068c293852907c938660038009036e14c40f44e178b1607a270ac1910012069a709c191034d37d60c88df49c230d1401f856306cd383e1a2803f0ac60da2706c1910aae068234bc7310d2d0f960db801103d10f7e1f284d507bd382e0098377021a12ec1d64e098b3a381e0528e058e36197637d865c9c0712cc391c4fb08c91b1632d87230d8938062ec824c9bff02240fd80a4833f06440cf4dfd832200fc2b181a28e331c64344c7230d1137ee2ca809503d537e60478df78b2207a238bc59b0d2e1cc438b4df5855a091c124800b0a56069a6f9c4f309621472067c7390cf103360668011019d37c602185690355120604a84e8811b120423f808d1bdf02442744ded864e37ae394872b0d6d1b4639086d0887b141c25b843d0a3937a605f8dca9bcf004c0038de5821a059a6f1c507083e0ee41fc4dcb829e0602539c5091b9529c65388a73093137862c981e89bbf188430f8540875f056401143a9875e120c1d44ddd868a117c2af836a9bb706442b181a68b1f02ac6ec458d8b1e16342744dd9906202bc41d4dd782a2054c0114dd58976051a6e9c6ff1ba31cd43724dcf82b2025a1e9c3b307a511d623d84750c5137362848373077210741fc4dcb86e60ff231dc61d0c7537261dc83da9b8f16440f64dc58cf21ce43364dc38c52370634087070e810b060f281e902aa164c0a4c59509d104fe0a48487027d0afe16084e7057d36fe16683229b7b056c0c14dbb85be36e611e826e9b6f044c6dac0ff026136ce11e82cd04c936c6257860c897b0ba46d54469888a11a425e845a9b5f13fc24e84ed0a2936b60a781829b5704540ba451189de13fc20984a90a2136a629d85291b4f00ec0d34da581de092a0c5c18b0339) (q (ReplayFast.packedGroup 6 0x3e3e26686289dbb033c73e8dab9dba36aa39cc5e501fe39122d6c4b10e710ef61de85ad07ed3e36055830502f237043144f8b9cee3b947aa4e419efa39047924f89806a01ea6fbc08f1bed3e1e33e86db0e693e167be8e411ea91a1632586848e0b1c1422b4db5894636d27c1c47902653e0630b858d8bee18a2232c5e108c90fd62c683f507853dfe1dd83dc9efb044c0994f7b86de0fb221ec03906c9049e27b843c8243049c0904dd39ba6115a7bcc4fd1dd93dde22c8f759ba21bfc28a43d1869a11641e88f738dae1b9a762c4ed1d893dc61f88ed10c553dbe22c8dd10dfe144a7b6c14f02cd3dae08f80229ed312a428c4f67890e372a7b2c55f06cd3d8e77584568be30ee41fb45eb8be214ac2f54f6189ee14727afc61705ea370a7a4c3b307d93ce626583ec9e4f15240c54ec58a261bfc761cdd11c751bc62898dd308b5193e32786f09d5f0e243764eab82223d32748ce910265376e01f8dda9d233ad438085189d1b033c743c6fd0a3139761d983ea9c77179422d4e2786e60e92705c0350072118a6f8c1271b6f013c24c473989e6146a090c12100451cd62808f488e6713fc757473189fe3a42395c0071c150b060ca82c08e5312ec79c4721829a3c9a38fc4a91d191c562768e5c8dcb1414372470d894636da385c2611d0d1c1e2138eaa8df71424762455189fe3b0a0cec55103391be62a18e268def065471d46bf838237c20bbc50502ed146627f8518835706340d541df831e077a0f0c18f03c10d461a0835086a70d041a9445d888a11721f6c50107d9116e222845a88af111422b451789fe145a314c5030c5105ee282817a82e714140b941798a0a05e2315c5030c55189e28186268c5f140c31743f38a020fca1f8c50107e10fae28083ea87df14041f746a38d7e1a8a334c7070cd1153e399854e8d871ccc36146878e661a1a36bc7210dad199639086648cd71cac33546f58e561ca2377c7350ddd194639a86508d3f1cd434f44cf8e72133a075c73901d51ab639c86ac8d631ac438f46f38d621c52370c6b10dc11b1e35886c686e31bec1b846618df6198232cc6fb0cb1149639885248c971cc432545258e161492378c70d0a49133e37b84ce8ddf1be4267447d8de211f2364c6f508f919ae377847c8cd31bcc23e43718d920dc2075c66901d5194633580ea800b19440024f5d8bee3c0e30b814d1e0506b60c681ac9eb704540bac50502e93d66254851389fe144a230c4b309f211827abc14f0232060a316c5030c593d562fc8db0897b141425e4ebd8a0e3af2795c4bb1e553a560cb8e949c8f112c723435580620d522c4c18f0b1138ce0ca8e329c43064c7104de98a1a37a26e5c50d1b9538060cb8e009bc306546f0463b8a1618ea6e3c1951b8d0d8e1a2836286d30d141b445df889e177a0d1c191034506e60c981b883cb06540f245218a0e148228fc5070a3d1476283851c8a37141c28d41b7832606da0dac193036906ce0c981b288cf112c23344638896118a1e1c34907850d961a2836486cf0d141b343f98a120fe2291c5070a450df61a3837c83db06540f641e7832a079a0f5c19503d507a60ca81e887f714241fd43f78a120fda1fec50907f90ffe28483fe8c7f142c31f46378a1618da126c1970499093e0cb824e8497065c1254247832e091a124c197049136960cb8da4830f14340c341818a1a06026dec50d1b79060e2868182830b14340c246398a1618e231ec50b0c7910c625b84309dff0c4c77f4dfb832a37ea1f2c20507c9045e0118e6b022e0502765c4f70a0e3b2a7a9c4f70a0e12dc21d851c9ea303d40b341898a1a062272cc4ed1cb136b62868dac9e9f05540b44f4d81fe04ba7a5c4fd02cd3d260b984cb07d93d1e009810c9e8b0ee41f04f438cee1c22751c1111d453d06772860c9cd3142c18c8e689e7f03fc7904f3d89f6042c0b34f0d8a120dcc24c4e8784c63332739c50d1d0d1c161a583a68dab044c72c44318a0e13d4218851c8d9b0dbc1e983930d9a1b52338c4ff1ce61c1438087070e561cb43388f0c817f02ec05f80229e1b12bc031857d1e193cee08c8ec88a2b13fc28a4f39887e01cc0a0849507593cde25780630afa04cc72086109e6b13d420f83da9e67141408881749bd737ac1904f3181ea04aa797ce49064d119607a84648d9f1cac3674f2d9d6e04aa786cf0d02653cae08c807302813bd628186171de91cde39c85030e6e18a2794c6170a060bdc2fe86289cab3954237846d1b853c9e253861705fa3952792c5f90c211b2e36c86ca88b3111422c4f239e2a0ca2790c5e51cb13bce2828ef29e1b11ec308467985e217dc28281111e1a19e2327c0050df6193a75fc5051d7d37de0ca8df69e3f04440974f1d80ba04ca6d5c505060636aa77bc50b1ded3c6e09f8f198282047414a4eab86e63aaa339c6d10ce51ba638386e89c2f0384333c6bf0ccd1b6639c86d8826b065470b412b826a11bc0954f178d4a1aca78ac12f1e273ad435b446188961182347c44b0d1d3c4638486bd065137e63018df91d413c3e17783269e1b1ce4785c6b3064d3c2635e83269e0f109c5394eb18a0a3ac2782c2e30222392e1918e4b1cc13a6e28280ab1d360c926fcc61d062a056c6fc8efe9e070bf46e1c5031b8539162578e449e033bac3064e718a0639c277fc50d024a056c0c44edf9dbe) (ReplayFast.packedGroup 6 0x21bc08985e50a063ed41c284f12086272a433c86710d717e42fb89c090cf3d042f284a11f6a183426087250d4a39f47f7814f10ce2704484823d02260bd413748678c523ca417e88ca88d30a2c36a829101ea11a430788d30bf240e482989da88d30a2c14880f50daa11a40a7860f2072219c52785e50c2e40aa433c4ed20e641ba234c4691d4640e48308ed510d626e47af8a4e88d3219c23488c9136d11a623482f706062352433c8950c1e223c4da8867119a26ec27681111e4122562fc88d1118a3b5444a48c5918a2772468c5f905ee0c0c4358ed511a1223e2fb888f11a53d1e0038f469a9700ec4ecc5611c2526fe4df89d9060a0bec46049d9915a0bf44a449bf93620bdc18188ae93630bfc179830111b1265e0a7816a9207002400c810c919326644df88c905fa352a469c99d0bee41ea44ac9b513b223fc7538894918f17944d848c585ea240a447c2fd118921ae832888f132e21ac4e988d313ba179482a8f8a8c1f129c4474385888a0e1437186eb1ba21bb432a872702620e2430748c5918e414c462507b932e414c4ca4ea38bf2419c83285f7133a3a8c466501b82223a4c7994469949a41ec4f04385888a11a422e8385026219b432a86ed0e5e406a1c2c385071e1bb4392860e825b017c09650818982145283dc9071d4e2272447c4a1095e223a83ac4f108b5397e1688e5ea0d722442548a3e95cf017c11e8ae6a0ab13047da4d4b9332232475188629997352c82a8ccb1a89415612a825919bd352e67b8d4b1b09413e8279054a0c7044c2f28e58a0a7179482347378e6e144a827d04f04aa414a823c4ed1f691b56835906305220b540aa80f5051605ac27584f709fa41d42fb86d5094e3b5428a889313661c0408990469d733ae4288506d822604ba82acc8720aa31a2835c28b20c641ac4828a5120f626f2835c2d502aa03d41848183021e05ac275906b148a128c836907f825e3adc28a507b85aa17f408a8303200209bc83d825520fe17ac647507f866641f62f58cb0a0f731fc1998c88a0f3128483bc5e509e23ed283aca49145e270425084f120e717942fc8fb488b30d3422c50718bee17e44da506f894227042f285f71f6941b627b8a4aa0d70a4444d50698c1a393e7278512a0cf17dc2fc8866a0cb17dc2fc89baa0c70b541458ffb861618747fd8da50bb6190c31c506191fa232c7e48900a0bf176c6d2505d8bb2369236aca4111321b544dc505b8586378415f5059801207a236ac5e50da9415e02f8af4a0ab0944622505384be30ea827d04f18c941462158520a09f096461f504d948a26f444d8905131620a425181131d264022825c4c30982370a6a5c2511a95412627e816aa07740ec44d4fefa05627047f7889ea05712842fb8fb50c1a13b427887250e4e1cb473e8dd10cea18a422e8e7d0a0611147a0902b1e523ec408990430dda0e144e5502b85ba140c4cd89b9135a0bf421888cb1352060c087902b0261411e75a812e8d431ba43505045886a1482821c9db08622732820c5e5112540fe28f832b090e060a81ec38f19313d06432889b113e21bc2fc84a10bca3d0281dc9bd14a2277c79482f71d77044c11e85fd1d7540e644989b3149229144eb81130bf23ca417b823d1d773aec39e4f419e823ca281bc373084e0eb281ac2e9022a40ce39983229bab01dc147811d1ba93fee0aa8ffa9ffb3ff428a435d86ba042c723501d819a02ac80e5031819a0bfc0558bea8e6f1cdc37e502f801201ea1e8c49f07a140b60478022a0570e143765029860a24aa813c61705f618a2812cedd0df9408e13786a50cd9408621083faa03f0d24274501d85f22faa80dc3830c1d40661a583dca02f0c14803501589da144a809c5b307ed404624183f6a01f3a3c6d7500d9b8218b2805c0ab01bd402617f9007815605e2802c595012a07a2801c2f902ed400635586a90d0236ae39e8daa9cab053417e86171ca93ffe2fb860c9ffb393c7aa4ffb8c3a0b0a7dec0ad1f7a0fba7fcc173029605b27fbc0ad02e53fd627e84e89fe70c3c30d86389f6705347d94ff18346001c0db4fef8bf2044c39c4fed82b2030c0c04f5f822a3d7a7f5c0ad1ef53dce27883d31ee6115a7f4c4571dd618227e1cfc302e53f9e341872e9fcb3a5c28a45d78bae17a27f1c6f50c193f8630e863e9fbf04740a34fdd84be30f27edc37307ed3f6608d81409faf01cc09f44cf8766133a7eac43907c13f4e242849702813f4627283e09cbb0dbc72e4f6f89da1274207834d1edd3dd67ba845a9d3f13f474f83b906d30da42ad83e09f430dbc7d04dc9884237221cac0610afa0e527e7c071027d3f3608c8e731bd239aa2efc2450bbd3f2e2b1836a9f9317e476a4fc78232372a625cc9b189606fc62047038dba1c0a7e2c119028d3f0e23c83ec9f83101472e4fbf85ea05347ad41178236045a7dec4cb02e53eee17a8ecc9f73127407a8ec49f6f0c640c14fb59e02116a7d9c2fd1e653ec608981309f5f17746d2412d822202b40968f879d6a3e1a7d6c0c51b953eae27b816a9f53125c0c14f83869603d42314605895a1784233834b0aeb3e0c1c941af835e18142ba4fa78c060c6431f4f5f829a3d7a7d2c04900f53e8e0888fa1815a1cd27cfc3171f3b187431c4f9b8dba19fa7ccc4a901fe3b127cbc12f1f2b11ec3064f939cae04aa7c8c4c90c4d))) (q (ReplayFast.packedGroup 6 0x388228fc4b90a3d414e17c814d1d19027e01783510d8a027a826c0290315412e2c582091c6541162a6903f0e32166a821c5670a92277481fc02d031540ee25c8ebc9d1b02b42068e8d02ed40e62d4862a8f570dbc20483ec8f531eac3d480228b6316c41bc83f687b713e41dc84210b420d7c1ed40c38186373a815c4a50812144a66dc4a50a311d0639f87410dba3a5c1f5846b0a2532fe25a806f0212050265cc107170b13ec0b346278bee189a5bec10708c52d9e5c28cb916fa07d45b34cb983f632e25c2cba319b607cc6904b6f96de07dc0fe8cbe96df2e140f88b6ea04b40948158d2503ee2ea2815c1f904062dfa812cd6d1a3e07ec5ce46f1893a1bc2807c6670e113fbe5a781f1169532e61008cb88533011414c46a38dd61a8c1344fbb995e07ec6304fb1854a31822c8c59103cd3ebe0e6819e9f5315741ec4c1f9a7a307c1318cc49f1715740d04f7589e612c428f4f6b894e14527afc583206d3d062778512818b031406180229e4312a420a805f0a323adc7be4f018e2615fa777c03b007e118a772c1150bf2129c181904b1dc3409428a4edf88021462232c6f51d6a1192756c0f51d5313ec1334ea3895e04ba2eec15502d511962578f5508ca04ba2edc2490bba176c31c4e638bd2157c2314e5f89ae136416246278c1a3b943134e59877e008a347c4b30d1d38d61c386ec82df13ec085816e817f234c05f4c7f858a3ebc15f4c699bae38d205fc0bf075f234c0c3818502460eba632c4fb1ed905960b284d902dd30ee17a8d8c980312a428a49dd8afe26ee379868c912b13f40b448618c2e1cda3e9c15b030902c68078f5a808b26ec44a82910162183c4ee80450bca13b407f845b1ba21c9c37586551f2d01164ee8291051601143e986431e811f4e4dd8c0113b901d62f28cb0808b011461d89dd052226ec44a828b1daa17cc7ce9066808b22544ee84ed1376179414880b10c1e0114145826709fa21843e98c650c1a1c9c6e88457110e0d2c207807510f93196321906690c3144c38086f50c1a17e443247d39f92218420987d2987727744dd83331803179483e488f8a6e17b203ac075111d2b9e2fb904693bb0a4405889bb112a01141458ae713b92c2e129826e95cf183c573830b062226cc47e86d513ad0676585819d04ae094c61f4b0b9802319412e8c3a95cf41c4199832b112626cc81c811304ce13ac5458c8893bb0a2c4d989bb13ba0ce416a89d70daa08f447e88d3048e31aa4eec28b008a26cc2f589dd15ce23f417f898495cf053c0b24a8b8a2a1c0437a8eb51dbd26ee4dd8a4493bb301c63f8261191d26ee14889bb1135273e2768f7493772254276849d051603fc4de811320fd22560588a4b112a0a440588898912b02c402288951481234e08f8dac912b179444a48c9829e05a244ac0ff0bd6303243dc57f00ca1964389448f8c3a123c31c4869880a1efe1d983ee8dab1eec36a8fbe8d4f3ab4336468582463daa132c4f504c919a625084ab10f5194632286510a3e12142438ea88ca3136426b83111f520c4431c446989ea4112132c4370a4105ee25b843b0a4502c61458291008a05ec3288685016212842fc846909ee099c2f2823d0cd203fc08985eb1516308c1328385048e1a740a886a502d23b3419c82f51db623a2334c5e5016212842fc84f704ce1a9c33484f10f7e219e1a6880d9e02115a3ddc1151f7519a627b85210942111423487bb0bf221044438505022a0bd420f8ecd111a1aac1b786688f7f13dc13386a70f773b6c43e46a78c8a3d02058c4f704ce17ac2f280b110dd1a164dd804508d223f402284f704ce0a4414586850c8a40e2342c17b022a19442fc804509ee099c76d86a70d0a272236ac6810d551a9e27b851f09361484200817b022a011413382910d4e21a4406805f1efa19b406786d91f4241444e746a782f6045432885f90d0b08f40a682f504de1aac3408f5a8ca32914148804502f611a427b8267113603fc25189df11a62412132cc2304ca091c165815102d105ee14589bd051605ec4d9446989ee053c0b48339207d099e0aa82d502d10676602825117f905ee2f2804505220a2c2f58865016303fc606404588d20a2c1488895008a26cc30780f51cc626e2022c291112a183c46486d501ea219c0228a4113ae3a9c4494045852206ec22281150a0a17e44ee87bb11321efc4ed85e5047a053417a8ecd0d4e1aac34f8dd10ca219d434086691312397c133845d1f6205ec058819d0056011434249dd89da04542f2845b0dc61a9472c8fbb10dd219e47e890120c62102234c4690c8a0a4427b851f09363b6c46488950bd63d1c14586d51d2a03d44dd8f8913ba2b9c43788652082219a573cae7136626a440485e520ad2b9e58589d7142a2b9c4124b0b8bf2044428285e5070a219c4e549dd9196235c47488410fca23f411e805f0bca2c2a4ddc4f71ddd26d651980b51309234e0a682f511a304547498f5a825b0dbc09648c988d20cf477084d7066e265a350c45b0d420992462c6890cb5225623485eb05220a2c36a8e9501ea277c4de889b112a292c75389051d4a047c086803b066e413a44ac291051611a407a84f70c8a147c24284871d523bbc82644698daa0a4414584692075223e2c1843f0751219e11e8c6888d311a4287828b0daa0a4407a9039094221ac433899b13c6) (q (ReplayFast.packedGroup 6 0x24226c6c30f0c86180c31e88fd0b663e6420288f890b723f442d87e48baf08dc2eb40bd8c0214fc05e4949a172275a492d0b91491217618786430c06249431c472190ca42e44d945d789de175c42e84b31c06391c1a2835b048a252439049938bee129c27785150fb6395437e8413019e43a2390c86f0bd21c84299889e92931784253811121961bf438080cf0db21bd475a81330c1a182c02c84770bee15dc81b85e90a6620b451e84131f4514ce300853f0a66190c7f9424585aa0554183824490bb175c42e89490fb613bc25385150dfa033c20989930bee39548744993912617942f5889f10de0c3c3218d8d05f221624a4c4a709de200c3ed889f082617dc28986fd019e21c6862885890bb432c3808eb50222217479f882490bb04448048f3f04662482401c6431ded175e43888651c8e0d6c70184ef094e145437e80cf10060b542f485d712921754321885d0c71200e2598e030bc213bc25385150dfa033c4c98803210a0be44a8499389f63d3a401c11109de129c28a87011d6a1bd437e86d9019e200c20981330c1a182c02c84770aee40dc7d1899290e3219440489b310b7104c7cc47dd90e21f7417c885a90bb0b7442e90851005433e2fb858d219a185c4375027a04e22f23eec7dd10e2433c42d50e9a18a212a873c86f0e42227a803c30512b93e761858f9c9293266c46587211381217616e9085118221744a48111200d3cae7e68f2aa1cb17946e950e38182372a870c4a70a2a1c0437a8eb51f2d437e6ea8f18a1bb104c65050db820e059286cc5f90c19435e1a68d8e9c2f1c242098e169ba7103c1a68dd30a2543560368dd6817b0dcc78680bd0241434e285861d09020b121cbc57d072d09162eb85e9048a0b0a233ce1108cd434625a90a4a19f05340558176a19b25ec31450cb89de3002864c4ef1e3e431e75b8c00a18b0c140558737218713340bb50c1820e3f5c85fce0b028142f60aa90bb85ae05aa427c84f12ae3c0e0888f02a173428c23d8f3ea16f001c00480c69ccb12dc2128e649de302ac1768ef102f142d61d980ad02e63e6c1f64f17864e3c5c13750b3859a3c126e2c0cf1cfa3712858c2d3065139de1788eb1099a39c2468c113025e234433684cd1cfa39da779c14d05c63bca79fc4f11e7d42be081810b004537161788d478b1a13347994d4185ca3cbc84d465785c604448428dc50cad34960678e7d02ee13342c64d218bca280a687c15302d50a861508d251a8e0a8c6b642a18542348414f8d0e85430a941508d40a15b0d1c22684989ec712847b14fd796fa12d47b290a4822f121c08b46a38d4641d278cc4bb00e63c647eb492589ae139c0b34917922e24942fb880c8aab0eb41d3855506d542ae25d8141028601dc14a47058e0a3892769c4a11da51c1625d8b7d020e0e6c0a046138942179483b860d01ea1c9c0a08dd1092a1c12305c60b08da184a3dfc62d1da21efa7b1cf630c253b9e2fc8ee70f7532fe5be90a5197e3d92038c11d00e21d8e14781468ec31d843b18022a1531dac3b6802280db046c0368140a14f041c0b3480d895613c41a685e5101942960838722911f14a444750a3895e03fc83b50a189061472835c42d0a3a120c24383f909ca060222cc4f108b14116100904495cf129c5735009895e3c727c2c4af1f0939062578e409d370bb474d46f189da1bc2247c317091d3f56307906a9efb04548044f25895e3c92224c4fd1fa90dc62578f7c81d71124075434386860dc2061c3bf01853ebe01b8fae8cd312bc334509f811e07927bfc4fd1efd3ede0928fb68e0f142c383509d84121bda760c1191d81426e30b82e50b1939661fe83fb06f63962712c44b1c490fae204836f07d50fd622584fb09d202441fa509982b60602846c3450a7a14b427d908ca12f0ecc3d5477b85c20b7c3bd4d4f9aa22e341e78d4ea12b17943dc5093868a0d2427e843907b92df627d8b7c9e6b0d141a48f34a12312c42798e98a11f0d1429e852d096a42362f48e98a113188c2744ec5894e3b12430c5f710c13fc60e681a2937f10fc7f847a78c5211ec0ba419983322d9c0ff8b6e85770aec27447a38c0626fa3d0c7a1080a103c3d147a18f4e10243d04b7d896a2df27f8c345068e01cc25d83a69d7f10bc713c349068e404a552c4fb08c526fe08e8498817b02f41df83f89363109c713499d89ee147a4bdc4c1099a3afa4a9c50b0a1a26fc4a98aa513620be44ce47858f0a1e242a04945815a25ea49dc93b0b5225122b6c56d038a155c7f84aa58a1614344a989b1137e233253ec1e503ce00248444a6f815e23e2532caa514de29940ff8a7ca117065c0ca82c68d7f063435f4e49864e392431650898a52068a788cf111b5d421e02680e8a10b05347994abf8aae0754553c03703452a96552820103fa2afa345c0650cb21a2a552caa504062a9a841c50b0a0e19220efc58703bd41fe4b48a0f0b5227f283dc0530365271e18289c6a0c3258c05687fa8b3716142cd49538a1614344df88bf20c2254a452c04d036d228645288a0a0e7035404e48a58a12143405780ab114941c6345865d013941be29481eca0cf010c0d6506381a6033280ac5670afd011e02382272029418617a895ea02b15ac0d549bf8a1614344df4dc7811e371a487c49d20292286284850d114202b448750578afe1bcc34a50558ade) (ReplayFast.packedGroup 6 0x2fa60678e7d1a8d2f9e05e8a0896770f141fa8be917ce0f3459d4e478db20fca353c6a7109d23462fc84af0d661adc35286f51d6a09bc7aa825b025d0d6e05e8142852314bc29f85e8824312cc7238e0306b642342f4853f0baa0d745c281531bae048446841439132276c8598a08817b02f414881429adf14d429e86072159355e29e853906924222197c5e518f50a46323899c82870a442f58143065e02f452085e51ad60a344dc85f920f22c2e07a8164866712847da4143852229042f285eb09e2128419780bd0c86293c2fb8333028603d47da41438bee0a442f58a41065e02f40a18d56866717dc2f284a1051a0ccc769907713721c9408a83030d4a2c2c6b74143897617dc2f284a10286043c08e89b91da641dc6a983030c99355e5208c3b901a285a326c2530c992ace02480c6865f0a4405e82d50bd60cbc559828d065629044ed89b90bca30ea559c32f052217ac52087f18bca35aa197c32f06720a442f582d51482276c3f88643149d1fc62f282fd1aad0a461e280bd05222df43f890db12460b6470d894103360cdc6694a8d95562a3412b8ab28fe3041c25a87f106ba01b45be84b5214a157c08384fb211e17a429f8eec8fe3041c5be8fd721b600e419c813e8523041c5be8291027e01dc01c8fd6817b1fc405e4919807e3f2a3f8c7f1046e13dc3ed86471ea608cc290887d108a02042e7857d00c22cb23f8c233046e13dc3238f530a4202042e787f11ca2207402e8af68fe31fc448c8e6380be2bda728c57d00c62cb2727c64718f939163068725019e39f47c78f32817b226405e8e25a17229026d5c0ef049902f64c980bc9b1b04447c64d5f836606d402a85709327191c7ba4949812a07b2468c3771c4921c62c581ea90bb0944668485b9eaa3f9c7df40bd82e202f2427c1111c89207e29485370bd1202e05683ec8fbb012403c463d9aa60974668463b82223fda118c6030c7907661d984050b521d0431640bd817a076431d823101ea1f5413587dd1dca227a118c0bd03b218ec11b80f50faa08c2401c4051e811f5608a90cb1d6e3a8a31dc899017a076407a84af0faa200c31d8a4e900709ac3eec2d51ff51f560ec80bd01ea0454751866d019e3efc4ed46718aba384a31dc30311a1076605e81d90c76219405e81d90c7619c425384ef0faa17dc11b85150dfa033c42c87db082643123eac803113d19c631d84a70faa08dc33847d589de439a31dc4a701ea43220ecc899017a07643ea8643100618ec11b85b3100e253c06680ab178d1f5605e8237149e03d408884af025e19b40678989202e209a0ecc0f513b60444257898905f20762357c5611c4507667499084817b02f448081d9017a1f54357446789f6380c23347d591321f54321830b0c7608dc41385b3206226223eac4af022a17e4527830311a240043dd826f0dea096c7aa47bb8cfa36aa357c6d513b5076605e81d91201091627d84e883b302f444c80bd137208dc0ec830f0c86180c401863d13b6209c2d9901d1311076635781d9149e17dc8518237022212bc4138a4109f6091450b805f026619b40678ff901562622357ca4f13b60aae2fb8f0283b30b6416582d51282293c4ed8617029a0bf42c6873b0d5e0aac0ec89888e430dbc85a45d789f60a667318722848b380c723835b048902f605e8299108217e425384ef0226175c85187210f76144c37e86a511ae3b3417988bc8f77103c47445d7846e129c42d8e030bc2175a14cc0bd094e0a643ea87bb1e82103c43e47bb8bf21bf438086a50dea1eec769886f1d52224a3eac4a709de1f542f08e0320811f5628a87010dea13fe2fc84a70c190a6608a85f904d6129c27784ff21963b8437e8701019e1bd475a8fbf1e4a0dc43ea829907121bb45488a9f0672059214cca1d0c8631f44e58ea905311f5686587010dea3d542f0826b1c060a643ea434386863c023eac4a721961c0475a8f1f0dea3d5437e80cf1f7e13bc77087d505aa25223eac9250c8609846aa463b861618ea2ebc4ef1ff908c625384ef0a2a1bf406782311f7e1f52118cf7d1f7e212a05ec231017a129c27788cb11d2103c29985130dfa1b6473e85d70e42242446b85f7204d1c8675488fc8baf0c3c32186030c7a169c2d98e5d11f108c605e823110ca08dc43e85d709de129c20785130dfa033c4c984a70fba19c618786430c061f6c437863d10b216cc829888c8baf13bc2078803094e227c2fb85130dfa033c43887da8a67129c27790e4846302f486586fd019e39f429985d704623aa442e86711f66401c867467193c6421417c898e846342e42778231124219c450a45d78a66432c3808eb50dfa033c08880bd094e04cc2eb87211d52202c02f882d1f66203a405c111109e202c7ae881e909f432c37e80cf094e13bc2098a1d0bee43144274721a1961c0475a8111094e04cc37e80cf09de0f1418786430c06200c31e85b308861c84207867100be357c14587f08e43272c4b7871f85f242122ebd0cb0e023ad408884a7026642e450a805f104914ce05e872109f6099c27789a9081e266c38f8950817b175c42085d711963634225835d0966380c723834506b614cc728843f0bc2129c27785e9121202f42fb88f90c1a10147274e519b1a380c723834506b614cc2f084a70fca242428885f71ca114ce29985e89b1b363447e90a30bee)))) (q (q (ReplayFast.packedGroup 6 0xc7c1e290771812437c03989bf020a058c2aa908b01d20ddc735808f1cbe422616e8326981317ac27784a70a2a1c2435e9089104a104c86e8c0904c20ca283bc11d0852134c25d85eb017a13bc25385150dfe374418f9077216b42d486f4f49880a3d2283bc4ef094e145438086f50bca3b4c86e8ca10be610147868822925b02f416582d7218a13bc25385150e121af4858892e885310a420080bd09de129c28a87090d7a41dc07a892d02aa42c485d893e925b3b1405e4429817a13bc25385150e021bd437f8dd10dfa1a94214892d01ea38ec869c4a7136640c62fc82e9022a09bc81890c4925b10a40aa85eb017a13bc25385150e121af418f81690e520b2c16b90c5219e42c449650cf89de129c28a87010dea20242f290dca18b129c81a4809901237562fc8ed2885312ec05e83c51baa431483b8105211201cc21490bd033e2484519893f080a066c62050899baa17ac27784a70a2a1c2435e9088a19316cc1ae5089904a104c86e90891c360ca412f8c40a18b02f427784a70a2a1bfc6e89077216b03d471d5089882631cc65181370b9a0ea283bc155017a13bc25385150e121af40b4905385960ca2818c2550c193bb6174899a97cf2df47eb8107007204fa1adc8251a4a261205ec35b017a26064ce894d897213dc2e8851c922f0ecc4a648c78c822672403c4a109e2115a05ec917017a2f9c1ad88070bc2434446381151de217944c048c786b6178486888c6900f245c05e8be7100e04547788988900f034c8298eed2062201a829c47b0bf2201a48bc91717ce02f41ad90530bc243442f289d3029a26041668e9aa0a7245c5f3900113b5245e48b8fe3862a3bdc3018fe29ff33fe42745051a1a240727afc0771ebd40c62378dec9ec734944c449238c9216ec1aec603062a3f8205ec0bd104d01b625d810706ba01b45be8345206102f648b8be706b602f407a81071ec6248c83c85f30bf226e4820cef7062a3f8e2de8fe09ec7407452084a109e2116c37586bd13b630ee1718dbe92470d6c05e8107148102f61ad80bd0e5202f41ad83c51fc640745208c3b1372410450b84f1069a3d8c4914c3b8bf230ea7f1c4fb096a32fc7eb8cb9023a382c0b78155027e0b6c114829488530dcc21485549e330bc42fb8e77064611bc7f186b68e533c642c18728a0830a3c7e750319bae32e248bc0bd0c920d6c48b8a17201217ac80e8cb0a0132df427d84b5020e4294847855f0bd214fc1ae90d51971245e05e864906b62f9c804891720ca203452089db204f055465c491786fe047481385eb203a35ac1478a4106fe13c41a689171ec715f47b15027878a408e27d84b5218140261ad9009200240762f28a40a01312d485285e12001214e0558852a00f1bd47694853815a214a800c14d05c60b347f4846f1d613ff61d980ad12993fa6171814d059a36fc7588fe70d6d219e2508fe886b702f4433835a8fa302d43e84425896e109428d4ffb815621627f5cdc10b19219e3fb872110ce1f6c27b8ffb10de3ff43ed81711f4619044468ef7019a02b47f54ffd8e421fdc43387db113e2164692c2f101560c9c69286b29ff705341668e9b10b1219e4338721129e4102433c721024e21f4255884f113e253c2fb889309e2219a6f6cded0c193fe630e90d3058a0f0e2ca83c287a7101c1e94ff79bbe13a27f9c1151de13fae14b8be29fcf1bd47ca494d880e0fb2492c41107663faa3fbc72110ed1c8e16b81688e43249439187210fee3c0414b84f702223bc406981710c823e8c0668be3015a19344a64fcb84c231ea7d9c4f721791fde39089250e46055427b8fb30fee05aa402c5eb18f51fde1658805109e19343fb480582220bb419186b3019e05e405a88049d6712c4759480589ee3e8c427864d10093ece4928f010e4138ae1a38e2a9d0b0bb419349258e421c8c7e58111124a055474280f51d4619b46e281111f6524967f3867912493f9e4a7867910593f2e39182cb1f9604447da8fb29f97044439182cb1f6a24944a7882c9f1b198c06f47238e421c8c530c1551f551c8e7a98722933f17847018d208e471c8453082d71266213c40c81110a0a1c8c85c85f9133e3e34501499f933e3c063208ef694c31c8416b89331e0204442828819141e17dc391c09b095e3f2c2f089eb1a4212c439180f5025e37cc530866d08561bb41b789fc9f9712bc306872d0cea04cc02f89ea9f6b17dc73b47218e423ed48598111109e203c778895c9f6b1c84859867913c53ece778898e9c8b12bc2fb82f11c893e8e32090509f43180c31b496b85f225aa7c6c111095e017c20881330cda033c36c86411f4216b421589fc8e43044427b89c5029a3d7485c8a0f1406190442785ad1db62064200842b13d61c844fe4f01941e253c2fb8b3ba146280a4a7c4411be5213e3208eca8903120416045738d7e010c2b94807929e3bc440345f58bea193a1adc35b11311a9e1748eb50d6e0c9a326c2e902222344326832286b72cec353835a8c9b17e4088864d04c209548118ea28c9b17e40888f550c9a213a353c15517ce42e40888eed148226e427d85f911a20c8c165816d01ea1a9c7514eed85da0ba44a74b3b96762262749c2d3064139461788dec96772f9c1ad8679217205546a38a41149e262428583150c063bdc30e8fe10b6a16ec2d98a37016a2cea6a3c2ed1311) (q (ReplayFast.packedGroup 6 0x224c2fb8e511da50fae059894f0242288c51785e51c8a221c1dbc4b909ee110428e43b1997212d40838b7d02a605441b080231dd23f621cecf4b02ca13946f8414389ea107c85085f081fb13e485340b38a3e02cc07e83b102860e7409085e10bca0edc25383eb0aaa1adc35d87330dea3a5c23d8cdb0c2210542be8a9d046a24821f5c4a70bc213e486883eb18760c8c43782cb04c2406c0a5816a87d7129c35b86bb0e661bd474b847b0222336c30884150afa1f6c11a8844876f288c8688a9a873b147c05980fd0762050c2f285e10a1604841ce8603076e30ec2aa89cd08c2272a1dbc4a70bca178435986bb0e66033c74b810f02221454261817701520edc1f58a151b9a26d21f5c46121a220221dbca1314461c1444341438bc20c7c8288142876302cc40340fd8166147c090900113b6273425383b701fa0b2c27e816502d603d40a5901b10de041c1d843b7816640042e243b1939e275a059c51f024202cc2f085e51fc60e7425583b1125a0edc16582551c760ed62fc811507690ede862832313661ccc868811110c90ec62f089b9203a19348688898873b17942f0839d094e0ec42fc82e9022a431412a83b584de1aac74b86811f710ec64d689b308c226a21cec5e1144e285c230901c8167147c090839d095602cc1d882cb1f2a3f9c71d43b189560ec44dc892d01f90ec6174837d9bd64362059c39d0a3e048418f83150c06248c7f085b301660b2c7ca8e7905da32342048e5f144102ce18f851f12460e7425584bd01660bb407ec3230d6e0ec439940b39dee180c18a8fe10b7216cc2d384ab06fe1e1c3c1897f06de10246508cdb193617ac37e87010af615e41be86d90dea3ad442c83eb07e2183478f80f701fa0ed41db80b30be912f630183151fc216cc4c48a3705da02d419186b30d6e033c37a817502f10e7628f8121073a17cc3018c0905963e54253860d0e4a1cb40678e970a2a130c25e8e3b9cbe26b2604c39d0bfe180c2f98493090a147c0908c09142e26e4174864d0646226435b90090dea3b4c5204c09894e431476a860d135a26a44d9872d18123a5c76f439d8a3e04848208e3b05963e5472f839c9fcf4364392872d019e3a5c7dcc4bd0d4f130c28a439d894e26b42fc8ed50d4e0e745114f959cbe289a73cc9791cbf05548244e3b925a0c8c35986b7019e1bd40ba8179015238ec05a8e5f094e1cca72fca27142e373451b4e3b931243144a84df185b616be2d183e086fb04743018fe10b5e16cc1bf850b089612d424c837d1be2041c0a04c0988c20d5c2f4855307492c2e25390689247248c77b4a9d904a203c2f290009013272c859887c8a3f20240908a9d0a3e273480086410bca3dd45114a9d901204841978a9b939a42cc443492d85da0ba44a848098242202425c892d0a3f13d4320851e925b3c041bb8979135a3fcc410480982420cbc4438f010c9a26b2197c64108d105d62378f948243048419783c5017a129c27785150dfa1c0438480cf1d6a1af461d84fb1012052c2e28f3302ea21bc08784b520124302404c4fb197221bc7a88f1e900f0b8c2e2c2ed12b90ec62378fe68243048405e84ef094e145438486bd065e055427d83b10646148e178842985da263a1d8c2cb02d5048630e850b017a13bc25385150dfa1a9438086f508521c2435e8eb50db20cbc225815509f60e7409084e906460ec416e82ed12a20fae3018fe112de169c2d983eb12fd10a6253903082430cbc05e84ef094e145438486bd0e023ad41ce90c506460bb44a8850b024203d40838f1f10b10e7627d815505960b4c0b48e7901ea3c7c85e8848865f0cbc1ce89d7029a0b8c05e84ef0e621552197c0bd09420e742f28fe90a660cbc4e5439d873a02f427784a70a2a1c0437a86fd0d4a10a48698523065e2852291c4ef094e145438086f50a1e0c7c20785230c92292463e85f7051e18442be89208a470c7c77b8315124632341768984873b02f42f585e51daa14cc2fc839d065e26a21bbc4410c82148a197c0bd09de129c28a87090d7a0ddc1978555017a0ddc19784a70bca42e47f4886e865f0cbc214c5eb09de129c28a87090d7a1c0475a86f50dfa1a9444990d302223a8c4c2839d05da0984191432f8bd60c7c2148297065d10a62f2839d863e143c65886491246180c18a8ca1191e3f8420282ed0b6625fa1bbc3770bd602f427784a70a2a1c0437a86fd0d4a0e7486980bd09de129c28a87090cce1c0437a86ff1ba21794403845b196210a407a8401087e171440483cf195910a605e84ef094e145437f8dd1063e116c21480f50e510e761bb85eb017a13bc25385150e121af41ce85559876275a1cec0bd09de15542f284a70a2a1bfc6e8845b153a2a6c07a839c8aab02f427784a70a2a1bfc6e8831f216a1794214c4a721ba3fa44074377817a13bc25385150e021bd437e86a50852134426983770aaa24b486980bd09de129c28a86ff1ba22c2c71d4809863e42ac24a84bb1012302403b858307560d2c2f2880698130c7c14a813f00b203822aac4ef094e145438486bd063e143c4918ef70aaa292417883268aab10047dc839d823a12ec0a0839d093217cc76a43778bd602f427784a70a2a1c0437a86fd0d4a0ddc86980bd09de129c28a86ff1ba20c7c71d80f50e52433a1bbc42909ae055425d80bd09de129c28a87090d7a) (ReplayFast.packedGroup 6 0x302437e846a88af127422b45df8c02177a22cc49f08b116562ca8948951712a45454385895a0e121cac4ab072939462578f9698d305bc6344e458942411a366c4030d9937ae2ec85ee9b930c146e4497d815a02ac4be4dc9819e39146e4446b815a10346f58519098612fc23581771f36202a722c0ab21851e0e056840d1bd6145c16e86fd0c7e033c36c85a70f0538ee2d183e29c6b10346044e2b882a336a6f5c40d0a2e302437e45c18b9617041ef4ddf8b4610cc1f046f181fe1bc26e6c2f10d661aec3998e7d1d2e420423a4dc99cfa033c1828475202d37162ab83d89a4b3dfc8574c8d895240d24bdc66d1d6a033c380897a987713b452246819d2e1a044bdcc0109863cca181c4a902220c0c2fe8ee112f6130c6e14c098db2033c056817902ee11e479c4be9822205e21d6c4a707592c9e3808eb5153902ce4bd8111094e17dc5f480b295eb35741c78d6295cf03545934a9d894e3c7a54dc25b04dd264617c8990939f17848688d20936b113480f49b18e0e24aa4d6c4091279267e2f289d6925b330c67a81fb16e5248616889c48bdb14b429e85ec8e6b26c44fe80ad081a1cd2433c5e521b11c8e0aa8722908b17944d9445789da115a404c2e31dd9201e16783248faf0ee421083e08fa31f443eb45b189660e92284c5830749118e1dc902087b7112c28483b9084216c41ed436186c2118a3fbcd551ace07e468e47d5816a208a3ddc41500be3a423c1c783081a3ef23c1c47907e11c1e0a68706883b0ee420e8fda8e5702a416e817887b70f6c7fb435988420ee42d8850906e60ef439585a106b23722395c5411bbe3b1a394c3b3015a3f0a383c0ab20051bb61dc87068d6310bc80941d989de0762232c4650f751a9e27680ff0bca4382326c1552115184e0938437209213941b4460d8d763a5c66d43ad8e4a0eb4396460ba0363c7c26190c68c131ac434a45c586de336c37e86d91f81156e7f286ba8a0b00ec0cf442388463a7a230caf7188e06f462743b5894e0ed222dc11505d205e21dac6b30d760eb673e8e970b890e7625085e51dcd0e0614b8c7c86ef129c17490351fce09541da4375832e065415f412f80761aba038c075025e21dc038855b141101c603a8071134e17e408a839d14061284222850509da0dd44f58d2121b20e045858e350e490dd603a8071134e17e41ce8a03094204bc43b8d210e5203d4823407180ea0e74097887706ea12e40388913140640ec4f984f108820ddc50785f7075a27ac1a6857d1a42219a1d6c4f100e6184a1bac12f00ea21dc1ce8a09140613b4250837513d6348429989f309fa08d448984610e5a3a5c326902b077227f21baca0309da0474250879d0f3e01cc25d843f0282348407a81050202116c7628ae71ba2283c393850b0c1615dc1d683a9206e1cac24483751c5627f46eb840501d227cc04884fd06b21a9a1cec12f00ea21dc1ce850f0ab740ec05e89f2873b04bc03a8877141212d43ce879f09f60ec4852806d218227cc2f089eb023a13bc207860d134d0e0625084450c12219c392872d0dda3a5c1c0851287130dbc201839284cb156c2ac8e9882e7192463e412f80ea04bc504817304ca190403a8a0f0bee01d40978a0902e63af42588a0302221ce20b9c075025e282409487f713e504be03a838909fa12bc088812908720e740aa90bd1e9624cc07a812f0cda3ad406787010a2a130c0b980a901d208d47d7891305361c160cd8c3c873b0e2403a84af02222714382867d1d6a04bc07a839c871301d44f990cb0e023ad437a86fd095e044409485050f06269c7aa8f250faa0dc42fc80f5052e2a443768389133e27aa3c1c07513e61e0c4e290cb0dfa39f428787871dee283c37489688f0f192430e83150c0616f431f4783a1961bf406780750e0b421417c89688dd317dc18290cc8d4f186c27445f582aa17d2326ce970dd2144c22b8401203118362fc8b0a8beb0b5482445f389ca05aa1cec43909fa0e722f8c825103a0d3441045c5a10216321b4c36907b9155621b8df2897b25fc05687fe885313d425e43eb9e260ca21afcfa30b6610ac26a84d707ee124c31b435b88063972090c4a705e217dc0888dc512f602ce37e86a71b8501d628f80750bee17140598ed506b502ce090851f00ea02cc18f83eb0c921554214810716fa4344607835f0bc217a478c85d904a631aa2aac555104117161f580750a3e3d8c4134075885202cc18f83eb0c920484517807509f2041c86885e12002278c2bcc15502cd147e059831f07d6192463e84290242147c1788d41192215e42f58cb10bca40744eb8a231dca26cc147827109fa42f40aa8c6b1e960964082819f188d15e61f5851f1a8210a4090857909f2423c08383b102ce05543cc4579896a289c77289ad023a402465f451f81660c7c1f5864908520484517851f00eb17ac03a8a488a3f1f343e583b088c315f4305443186ae2df2214c0b3024210a433c90b3145e278c0aa81111e9603d47518eb50d6e3a144c74429863e02cc1f5864918fa0a6c44f88591a4a08d43ed43eb8af213d428f80b30af210a42f5843107d6118433c8a49143a20b42f280ff00be303457a857b9e8e3e222bcc3eb016604844108a2f0aab34944bc451f897212f621a851c885310d46f943eb929e0fac81d80b308c219e452485e508521b92230c0b3113e))) (q (q (ReplayFast.packedGroup 6 0x28440fd80eb0487220407cca1103f62d2a075c1c5169903760dd80eb17fe28440fd888101b903ae0dd8a1103f6161c0c7888103b6087410f806701bb2b540e68b4a80cf152c1a0804318721c3c38887131c3a149432586c30cb2419c2238c150ce20d4c03380650226090c2fd83c7094603e406e86630cca1b6407583ef098a0d0c23e4c398a9615fa2cbc59706a92ffe2b4838f0a96415c35f4b4f83de067a018c0311c512b960f78dda9423220461c8dc3110230e40f78a111f46316a508c881187207bc2828a1115ca220461c81ef1bfa315c5ff8b4f1cbe1b0470e819f0016387c0d08c5f0a56314c12d8c51049609ac1398c49035b010c2b481c10359302e0f78037806e067a508c881187223460f78fae910307d41008b4e86ab23445a98b4f03f22d7207bc1d7026e0a6a002c00506aa07cc07b4005800a07bc4408faf15e207ec5724881800a07bc2ae86c70b8e2bda363c0371fe10d5661c81fb0d8d0016002835503f607cc363cc430b8e311a1aac005187203de1008c5d0b8e318202dc05b187207f462a405b83ee07cc61f400583de2844002805b1f52059202dc55d1822314a002ca110aba3de448c81f71f9600146408c1118e100160f78a111ef23ea40fb855d000a30146088c02800b07dc2ae8005190e304463d4005868202240c7802700b21154412809b06aa05943638c11027e220402d80f7000928467bc85eb11a201640f78fa32062158c7b88fbb03960cdc14d8f1b0976302c0fd8bff18be316c62b8455079e0e3c5084c0b995a32547c48c0b08aa284404d8824a06323446088fbb98ee07ec6294f7983de3de46a58fcb11a23eec19d82db205713ec2bc4fcb8ac207bc3d54f89994a0e3c64a4f7988ce3dc60f78f7100760f642ae819f039631da7b8c03b03de07ec0cf8dc38396314a468c8d118ba07dc64248d1840607ec62a47ab903e169239dc5370b4919ee1bf807a88e7044c468447188e611c46e144758e7619ec30b84751cc10da6236813280df3e240b3406980d201bc27e84391ef23f2c1b4473f8b523dc21f9c4c907e512fe2538409097e1eac36c86dd0dfa1cfc28984c10b1912fe25385f7099212fc39b502185960b7474148c989f6041c25a88c8876b0ed4193460d8c1a0c9a798cdcb002e007406546059e62181280fc0ab20370c140bb50199e32145a809c2ef03b1403e07f901a8e8313bc2028740822f045c0a3500989fa053c7e681669faf0ec40368fd6a00713f42f983e29f5b065c0c982828ce3151c3384d9382b6187418b82c496632cc46cf838f1b25349e2fb862c960f349c1c78b0699c70e3c671411b82363eb27fcc2e1100d3cb679685149fef17941994ff39bf6162c71e81ea9fd303d47594fe7859a235a779c1151de53f965058fd993e602f44714fcb877639aa7e1c11903011f7e505807111c51dce03a87de8ebb1dcc03a875c918342543e348ad920a20262f288fc8d8b202436288c105c222b2362c2df05ce22ba052c6c501493f061c7809e8f47142c3d14fbd905217944124fb99a42282a612c5e51309252e4aa88b105ea252a385c5f71da5195e02f86568b233bdc2c985910c6d18f6612870b0c79331612f8cc49f63095442e4ccd999a096469c4fa3839e38327cdc0ef1b4a0c1c12647dd826e1f72717c02920ce38bc0c54f9782aa0ae42404c11839630427c9c2111f5d1f7601a81d701c61f727c7c2b304993d6e2a68201207d3d06184833e9c97191c23447418b520ecc3a090388ab7156c19243f388ee0fca02bc057036d37361668e4a9a8712e47b04cdd87e21bf2664c6b31b9a1cc473e846d1f1d30b61898f56984704946d64c2192063d1c06545a19c9a3d6a2a0c5a10a811a4e07f8692899f10147a084cf0df9305e6368fcb180530561e4838d06a1304610881a096df30445b78c2104be09446114c119822305466e825b198d30561298261199130466088c1504aa305a610cb6f184209646164b6f84c6097412b8d4296cf2d9c5b7820303f22d8a05cc08b0b1202e4330869a82f302d408a81789d9f12dc28d4613895a3b3a21bc4370c2641240b284e5007a0f72309c5550c25055e0ab81808d273e4c22c442d885a1a4a65fc4b500da0ec465f4f0b85e237247854f95820e3aa27c8cc911f6231aa7bfcc0f04ae31aa7b1cb21071e35da79cce1b1c46155c1d54f338826026c74f8f19a01e03722eccc6f18a60a946314109896a042485f42498bb209222d7c4fd077210842d74dcf8bea13ec225850d029e37a44cb8f4b215e0b6405d83bb1b9e164c2744f138a8615a41c8857e9ddb023c0f64d3d8c3a142c7fc485d9a7a21746a94ee98a1a053c4da4ee7820a059273fcee51cfe426a772c4a70a310fc636c8e7d07e13b863228f749ca70a3477e48c99eae23241958e529dbf0fdc1fd837b018d3b4601b81a49827304c12d8cd09d8f053c0c24ebd86720a6a2c9c59303cd3a7e27784130a2d133e28084ef099d3a46225844f0bdd3926301863e87e30fc41f784771f211a4e060906b09aa13641fc862f892a06022a7c5a905de3922265c17902ee11e423d84cb099a0fcc768862e81330d0434886930d86153c32c83510132019273cc1551c6d397e0138543079e19c61c78350841b08343384c25984a30a412f8c129cbb044c468832292b70534171817692930bb44ad446b881a) (ReplayFast.packedGroup 6 0xc2416a82c2872f0c441acc64319210ce60348849022601b4499814f09521ddc3ba83390fea1eec209840d126e24e449e84fd083a0d642d38931072e18b2036c06d063e01a4287826b0c920e02036c0691092053c28683b100da250c76a84731cba24fc6df82cb089613ec4988d930c3a12021d8c5f912850e1e08985f91e4a3abc1b8435f8c820d7a1c1c0691092250c25785f90fea044c331861300be19b432a8e411cfa0ec41c386c906de24f42158382870f131c54f8e7b070d0ec62818aa1070f19044a343839be60dfc1b6838707062bbc649843d00723e946f1439d928612ac433894f127d0ce64958069109217f4180833912623ca41cbc73d0d520e560898db8867324ac2fa83090fa624e406081d9127901a6034892f1102250419c849d1b5e1c0437a8867128501a64408941072e24cc1ca88ab128601a41ce8313048639fc4984069867222044a080690fea36bc37e8e7d082610542068939126e24f420e86ed1256169c4a382ef1a4d0e761ca8f5711550e5e1ca8e8b11550e5619c8881128201a43fa8daf0dfa033c3388881072a24c41cb869312850e5e19c8881128201a43fa8daf0e121bf434086cd12550e5619c8881128201a43fa8daf072e1bf219cc0690fea22044a0893f089612d41ca88ab073a24e42098e9f0dfa033c36c83b112620ce449e8e35015a0ecc405836d1f2a24cc22d82f1125e1e8c4a343399102250403487f5072a22ac1ce89391d3e1bf449f8339126e12d42258423128e3b74497811d1e1a180425a81070bad108e03487f5072a22ac4408941073a24e474f86fd019e24fc25a8339126e0dcc22587a30ce10ec6440894100d21fd41ca88ab073a24e474f86fd0db2033c20984ef127e0ce449b84b50896053472a8fbf0e52251c497893d06e61e8a1cec93f067210c449b4397819e26c21cac32b127d0ce603487f51102250471590d10bc21c0436786f5110225042528339128643442f0810721b23bec4974339928601a43fa888112821054252839521b2242c147892e8657053c65c406d85ce24aa034c6ab12660cac49780691ca624fa034c6ab12660cac497828d110225040368937094a01a449c840f069a3dbc48780f512861c0409f8fcf0d9e01641cb890a80d3114c3558933065624bc146806d126e22044a0894300d204fc07a81051d8a108c4d6406988a601b43bb877500d10cae4a1826b00da24dc25f88ab0d5624cc44089410eee1dd41ce893f1f2a3f5c86883b112623b9c1248be705ea08f419c832b1a910e76299839d0c1624e2036ca1101ea1aac49984bb00e62a74497888112821dd4036893f12862b562f285f91c892a761468fde942301cc25f88ab0d5624cc3ba813f051a250c497806d02ca24fc16a839d126112fe08c86ab126612fc7528946897f1aac4998ec11262046449582fb110225043bb87751b963cac87180a9126e24f425f89428d5722044a087770eea1aac54e8947142222ac08c9009185a438c4958939125e24f42fe901294230c7c5084a9d8d560c7c79d88ab142301c44a14881910224e44a184b90a1e231c27b8f53017a251c33188ab0bee203408c90c1127d220621a8d428d27250434989470bee3e5476a893e8d273e54349473391562504399823700e11cce399884888cb044423246718ce224ba145c28b109222044a087338d4e1ccc49f4881926619147ce84851ccd0a2e424828b11551cce45588490e6624cc145c11105161fd2399c7f51156264c4a087330802104c20a840d127224dc49e84f906ae3a72399c9931282212425785190e023ad47cc8a9d1d5a24fa355c31f076e250416d87750eee1aac4558fcd02c91aae49887770eea0b8c355892f023a32fc1668e83127d1aae498814d05c60c7c3bb8775016224fc7eb82db02dd1a3e73a89308d03251c6e4892a84cf099c499867912850a2e778892a84cf099c4a180bd12720a2c305c5f512610a2e1338941128612bc088814d1eba403c4a38ee1127d099e088868109521aac305894301ea03fc059893f128e1a3c499828b04ce242a347c4a90c1603fc49f84fb01ea044439990b3064624c41658f4e85173aa44988ecd125e0a2c1878c6e84cf13ec254811112f604cc30580f50e66018c49b868f1272432c37e80cf210a24c4133832712651b3635e89330d9a3a1445546cd92661dd48298df88d2724fc4a185eb0bca190c65846719efa24aa331cf53126d18ae737862a8c9702b4205836f02223e1c30942c99dde27620a4c149059117ee3528dba8b2f318c76c8c6c8adf00ac338417985fe05e2262c34d0d9911f601a810c888f044c30943db89f20f6a1f7c4271fb504c672b8130878f0f34822434380be1a4a121c947063222aa07ccedf0199019e4408a1103f62d2c0338a1103f62b945ab4067910203e40338a1103f62d6c110c1ef1f45019e2cb8a1103f62204033838f16963e4c56a40dd896a3a62033c0dd0b2e284412181fb03de019c0cf8f930342001c56a8527036e2d34075c1c117fd019e0ed81fb0b0e063c0f780eb16aa0cb411c8221169a15a410e821f1666038c56a802b0382019a110c0eb16aa0884599822516be15bc2df9087036d088683d827716a103ae10d822304422d345af90551665037650881fb110203740158b4b03f6073456a40dd910228440fd80dd169615a407540dd81ba)) (q (ReplayFast.packedGroup 6 0x1e92068c2e7064d02ce05a901a810718742858349089a05547fa407b80ba037a036c7c700f60a743d9806d010602cc23a83a70cd213dc323852108023b2c0078539003a14b411682330b9207ac0d180d103730cdc63e40d182ca066407a86630e9e04b43a240b38f8201b42538083061e02cc14e80210a7a093c03d8539003a190c63580d105ba0a7c7c88c8905b207aa068ca9f053a008429e824f18d605340b887b30a72007429a80171d1a07b406881b918c22f1c62782a7043a133c3a390930efd0c3e036808300f60c4414e85390a7a008400e80b3061e07b41268f908623190c059c7570f9a0bf405942f7815a2f12041c07b010608dc3a54083802e01b40b8801d01a603243d980ad068a2df42f688c1178901b63b6807b053a1ecc226801d002e14340a78e8b010608dc0658ec700da0c446ab84fd072e1e543e087b10f9a0bdc3a043718f821ec43a087cc810701ec0a7850d053a113427b86511aad01ee3d9879f00f61f1c1ca83b101060dc43a587b30f3e1f1c1ca83b1081a39fc73487cc86e31e7c3e380750ed9020e84989bf1a82020c73480710eca129c40183711d01020e84984a7070e28bc40186fd0e12033c35e80830ede04948448dac870f0e1c3ad84051cfd0ec603d83ed072a1f1c03d879f089a0d1c25d8f530f4635043e1439580f61e7c1ca83ed1ea626fc3c883b11de61d9a1f6c7c1074f049c1d343958f8e01ec3cf87b3072a1e541f68423081a1d2a211c2df0bf2129c28c86fd0e021a9437a8eb521b21d5c0898a9b20d90fb62fc84a7068a003c0108347003a005c849843f07da1adc35d86f51d2e18446d788030aee16c43d443958f8e01ec3cf87b3068a2df44df839507da1aec74b8daf1dca103441243ed85be0c9a1cac34516fa003c010801d002e1e3c3a484ed081a145c38486bd072a0c9c1718760874f0d140078347002e12dc238843b074d0e567ab82dd1e110d6605e87ac859f33d45de81f31a6d01ee3cf87b306b21e941ca82cf08ea003c00b88c700f60d143a587b908460cbc576834d0f610b3e16787c709ee14f414e85390c463ba4287800f0042007400b87b1017a42a2167c4f70a7a0a7429c86231dd210d42398d430eba0b3c3a980750e990b3e1678f050ed90e5642784410a0e0a74280844d07da0ecc27b8d571be60e5c0a5814f091e1f243da83950ed10fb614e8507089a13dc8498d570f5e01c40a78764870f424c3a843598f4a1f041ac87b307da1f1c25288030dfa1b6484b80a90e023ad437a8501091e372c7e38487024a423425287570f2a0e1c22287b8891f01c43b643ed8f820d643d984a510061bf436c83ed212d1026092818686b31ec43e087b3081212943cf8473091e146438486bd1ff21e0473f88070f160b8c1ac875e891f1ecc204877105c218321d3c079074d11d6258908c88e713f41a283491c7511c61a28347096e10ec2844465893a374a211c75700be1e9220ec14d0c750c361868c1f04b2304a1f6c74b015e1e221d8c1191e610e7642e8cc5199905860b08e18872b13c41ca43978c2e1f321cac2e508ea11c43774383a07a32a21b8c2e10ebd0d66734877a867314340ad89b4861b307c614825719a107560ea8ed0833306645b342f98b0a15342cc871920990bd65b28b7b03ea2e5a161cf190a250a2e1088e1e806315141c78030850b15846f5426f81ea41b2098c49f0262116211dc4f70a4101b60368647133a08ea133c36f069a0ecc1c486cb07d901b6184806d12b9090e0898ea31d6e3daa036c06d13122324186831105ba262c61282431f02263a121c4a70e7a1bd486c895080db0c4442c898f061a0b74036895084772164188898f061208ec16e806d12b908ee186895083b3416c0f48537049502c618081d880db3aec794406982223bc2022c069109201b44a389430bee08ec4988f03115602c449980451d1624ba11dc06d128e01144978e75115640a40348849008a24bc73a88ab00da099c4a340b1928601b44a38069109202c433c88aa81630114497868f128609bc036c92b0c4a01b44a08045125e08ec0588933061e0a14322893105f2324211dc045125e22ac1218c228163250c0348849063e044477880b080db143c034894300da22ac399823b126101b6022892f0d1e01b44998943008a24bc734826f9a82251a11dc06d126601a48598848816301c43fa406d8a1e011449780691d1601b44988733128501b6022892f00da251c74588ab01620be449540b1808a24bc187835880db01144978e8b115601a442481111eba250a022c94300d221240228941095201b44558733126205347df82f510b63a9c33e80cf12f602c42f080f50dea1bf41b8893f1c063c9428c8391126d011603688ab00d22124089826f0cc6250c03885f91e6e242c11d80451c9d08ee4a1806d115609bc0388069109212c42798ee1047509be4a185f900da22ac034884902261b5439c8931127e0a2c25884f3047711944a3406d80d201b44a0826b04760a5c4998849128612bc2fc81130cc60e0c5498a91073a10b43928ee3127908ee034884900da250408989430bf21ce44c9893e80db08ec0368947060224aa036c06d126608ec16e8ec704d6190c24785db1262427c7c8423b876201a4424811300da24cc0a784a9072e251c19c85190dfa1a9473e839504de18a4498823b0c2a) (ReplayFast.packedGroup 6 0x26601380988de30bbc1da46ef85ae3e5a376c1290e411b4e2ac87aa8d9b03fc7fb46cb863e0a5c636462b913e3bd4437404787d2089c02344c98dba100a070c05f081603820f5c5a905de15c40f5862b0d6611dc2648e468d930abc1ec44038766100a1cdc39b00f91b1685989e28d5f0ab474a46ab82223ac2201c4031ef51aa617788bc8d431b6448b469d880a1a74434446d9ce20c8c23d846d1e291a763818516835325d44d581a91235127e1fc806c84cf127c20182668d2f0bbc17888ba8d270bb42ad468f89763d7a340c2ef05ca22ba33ec057050d19de6e488588bf708045a9457185de0c920f5ce6f03d50fce17785a903d60fcc81c4057893215c402b45b38b663c1a19cc349067109b669c8cfb04da3532237c23d1b661a8434e846f08da17ea2d0c2e90b4116c625782e7022617e419385b11bda1adc75a825b20d919c633b86d28cd7199407040b18bfa02c22cfc2e1064915062cf85408cc7198c3358cd904062db2335c1ff04022e82331cbb719da07f46be4645881e336a321c03501d118ee297853f0bd206440cb8b6e8c5f07ec58845ab89523cb2217c42f046e030411a85bd1b96049408c829318f90bd62d58d1905ea07cc667442f818210bc1fd86fb09ca18ba314c6291a7d18e66588263181d18a666982591ad5189e021856910f514c61a485308c47135426c80968c3f0d1c1a483f700d9184e1fb8df7200a0fe2298c3470a6201b21d6c3ad1ffd14c621783f8850707940f38011003214c429b81b7049a0a0a1e8c09b07a1183e0338c5c8c17306c68d825b1a1918060f381e50a5238522cbc2c91d31077e04481df1eb509566b58c2b04c6334a129c05f114504be09782530c121c7430542538c0204be6368c630b2e094c12a8c03025e31ea162c2bf1c620b12305cc6d187a0974601460998da3f7463d46079df21772300c601182e380400586ae8c0300ec6d5852b1c4517d6057873e8bdb02fc0a78f3c8bbf130431345db823205022e2c6fd1d3d16c61738f1688bb07a480281e702be13a21d3c5e51da63bac22e40a18402028217fc6c5074e16c417982ff119d16c64c888c28b570bd40fd8201196d0fae0a682e30e620c8a099c3eb026515d625686cf1d6a15d22ccc54b005e0d422c8c59105de0bc4459459192e20bb447545778c7e16f431c45738a92070c0c5456b8382087c2b0c0270ae50f660338b5d18ba07cc621421d843a2d6210bc55d042e0f62271c4e309ae404428e45459faa183c24e84a3112d14d66b88d2304363412232cd711a8a0a946914339868e01b419c84650b660ffa28cc4a7093a2912289c00b00f9142625a8298891f0b9c4ae441f883e3d12238c471091e2b1a281c4e109a6059a107c20f0ded10f61d1843c89f32a2456884551585077e34b81de88e30f2c23844f3828e0432267c4e109a605aa0d2c1d30349131e2a481bf0ad215fa040c37f010111f609b847c897f1384269816c897b113c22882ad0499011e2b580470c1216aa24bd04d07222772247c3cf158111ce2ac8e9088e30f34561424588960912232c017003a031a226c8e700be20fa222c89d00d22632211c423175a363c1e68d908847108c6cc83cb1779108e1e483cf17690fb604780c687a32e4c1e88b9686370c6c7d0831c87c313f41f042bd857a333442e43d187922e421cec0130032031a15ecfb107390aee15e82ba878712f405587d4876337240558f8c830f02a40c34353871e0d4a1d7c2f1199102e611280b8874f1b144a54397895a1eea1cac20b14f9039625680e4870f180c2c8437185aa3d021b0c4ef08c9025604a83c286b3389c03643399d7e01b2188cf3500d906c67d681b0861f12a475c430989e20f4217bc4a91e3d03f627280fc856b187c2ef42a789fa13ec1b5429f81120292050c0a1118a3d6a050c02d079a035c05040f3856a03cc700427989f20d8212bc50d09d212340c1424f832a002400e808f075d056684f8158843b32741e78c92830315348264159830a05640f2417784ae318a096cec9092e3a82041c0b505da05da036c083043a17d40c0821d00da1f1c096824f1d52423407a84b30f421ec43ab84ef164e3d62127c7c7025a06043d990950f721ec43ab84050de104b6096806d06b21f1a0c0c237043a01b40b887c70f66007400b80c90e9614f42968f950bce425417b412d843a0b5453040e5881604b2041c79f00da01d43e3406d80da1e6c04187c10eda39d43b680e50302121c0ad800f004213dc8468de483031db476487c70eda14346b784b1096e126c07287b31b7a0b7428087570f721e543c4886b0f4a1f3422281130b520dbc335873d1a4d03963b6850d023203940c0824f097239d46b7424f81061f020c0c76d1e7603963b6808300da1e5c46384f70a6a046428684b9215a14f4303851d029e046428684b9215a007400b8183030209e406580e51f89020e3b6808300da1e6c184801d002e1f4c11b80ca843b01b43cd408380da1db43cd821d0a1e020c324834516fa39d41c0421d81061f1c253850f0f6614e429e85350a5a087419c8615049e17dc3cf87b909da1e14177873706e21034849874a849f020c3e6421d81061f343e387b30bee08743cf90130f11087627e87b083d716a4177862c8107020c3d98345068e1ec42028ec9090e125c7cf8ea10b4e16ec2dc85c5074a))))) (q (q (q (ReplayFast.packedGroup 6 0x1acc35b8e7d0dea163430a848100ce329464e8af107223b4c50a4057859608e416b83210d661adc73e86f52136267c7ff404189ee17446a18003015217342e386410596010411a80cd1cca02cc02b8075108623ac02f83290d72199406f84110fae23ca04ec069113d015e16581c90bee22f4474884105de15c4255805f1bda1adc2f08eb510123fa409540418ba2350c00185cd0c82191c05b809d024e01c402b884311d601040318ebd161d027628780cd0472399420f8a2f017a22a404e87e6816f0b2c2fb80b7024e3d8428f849b00ae0104308872f0d7a1aa419040b79a860b2c11c82d7016e02ca04ec253013902de0e48ef511ad02ce6a180b6808f13dc6d684870a39000e2e885bd0c82191c0018235008e282c50788190142350c28788770bee25a447180bd1b1a27cc2668463016627f2050c4f71ece1472023c003046a17442de86410596350c27b80471ea600a428e84871b96028441483e9089902860508075044a210c02f88ea844b089402f88e887d311141b4c2cb0d2e0c943598dc91315072633c82f1064a19dc35940b78fca02dc41640478ba2000c2e385bd03762bcc5778af115ba16140238ae303922ba213ec2cb04fa0da44c6889d01560f9e1768e4d17d10da61658697064a1acc6e480b910ad09f616587d9017220aa112c749106207ac41d4133895e044409940b78cf21f6a001c5d10c8e000c05b418b9436104451640b982220bc419286b71d6a02e20c0ca1b1476102c41540d9817a1d3444340b986d239da05bcd4305362ba2050c0750fc9027611c82d705360c745878b0d0afa1642014c02907f9022e40b89e9082227c2043c06715e1015e03888a6808301c42be88e880530fec24184d50a39000e00185d101d1000e00186470471000e2e885cd0b8e16f432086470a1e07bc11782070422010400180570f1e1fac0148d310386330202bcbf517de2d0c5e880db03861faa001c1ef0a1e000c02b8225121a1fec06c80d516d6070c5d74057810e1fec10f8056810f021c5f680db167d021e0438bcb0386244a043c39101b62cd40e185490ece15ca02bc5070fd6205c3fd881b0b52204c73283fd1022120c24a8493091215f402b8bd480830844103822f03de17442e685c70b7a143c04380291a6233040e180a080530274045878f005233ac6ca818b176500a602080b716e22ee401481c307221a2c2b940b78116009c3ad865f0ca61b8405b8d9b19de15341e6859c816f0e440c5841b079a33ca04ecbf517de2d0c5e8808901b6062a043c5d10b9a171c2de86410a1e000c04380410b121a64344809d01b203545d88b6b175e070c0c0409d8b121a6c330808b044a02e43fe8801016e0f9c6a186790fa1021e2e885cd0b8e16f4320850f010e0fa404e8b35167e070c1c887e90fe616a413e409d804e022404e865b0cbe1a2432986e1082e2fcc5e6854d079a166a20bc57307222f3c1e6841a87d32cf45e58bed0112062a043c5cd0b8e021c06d8b35167e2d040e185430ace125a043c5d11785000e3bb8003010e0fa420b8b631706070c1c8827c882f009c3ad865f0dc2106420b8391079a34ba043ccbd1a56021c5c0400397ba2f6c5ec8b37079a000a3c7c0d901aa2eca050cd3517be2e1c69680a119811dde3bb8b8101b22cda3bbc0d501b62f6213ec7ed1e0e1fba0abc77702ad09ee13d827c86a700ac1a94247880e104c4fc4087810e062a078c0f1048d055e6bc8b1b071e35ca08fc11f02ad127e1a38349093d1e2e008902e828b12340a2478599aa347c0f98b9c8f03016c5a94079806a01e23bfc201174d07a60f781e88097012c6db4065808601923bdcaeb16a6036c641419f8342067c29490588ac713647e8403f8ac600fc711822b1c251d9600387648e33381c38c47778eee35d41c88b188eef0e2c1c68b1c8eeb14140b24771848a17ba3b7cbe5167208045e4476984022e723aec3c311791c6e6bd8cd704022e7a387ca2b143229141338a388d0f021c06a875c814b0f3c052465d8022002403f41e783de079a31bc6851b95062634281888933122c26f863680f33d1c03c4065804e01921b3c0ad04cd06ae2c28046814f0dfc1b340a381a6031a001c5430e32029c38d80030cba028a0c5c02920e215ca000c5490ad2131c38787111c3a1a1c0d58001031509f613e84988ecf1a3437990148ecb149c0db46c7837e131c4dd8f5a8797081404782c086a3157410986c6814b00bc0528350813f036c1e5809e8ec313542f9475f826e0592053c0a71c0a166a3aec543079e3f023adc08720e5110e1bf84428e4315a4390475389463aaa3a8cf631afd1d3e6048e6c8e9b044405e8fb5145d094e129883700c220ba129c05d04a51d266ec87ce8e8f1d1c83080ab016a204a3a3c7e111ba02bc458474590e602f443a46c58d8a227a3a0c2fd05e2271239dc883107a02f444b45fb80ce32aa295c067190904fe64285fb187d00de01b819f007604fa164c52b0e7509a60cd826881bb12d46ed82c901b902ce18280b30b52403220fc4f5042a107a39fc73f0fd6018c408473f80be017448847378c8e3b6a399c5a9080e02bc3df47318bca2942394c0af0805132604180b5099219fa390c1bd1c5d1c7630f8e588e33150c2cd41df83ea077a1a9c54706a5028604380a08df707047894573805215ca2ccc3cf0b31) (q (ReplayFast.packedGroup 6 0x28e2045c08b00062672045c08b1492022c0508003113e05ec85180ff143a11ec02f81308117005405980031cce121c16a808b07f902ce050850f017a02842fb80150006399c243808b21462102050c06f145e0284037801505aa221c15589cc814300542f580030142202465840a18006399c243808b865a36b200ac003133a000c7ba80a1002a21d4001817b13d2017c069806f011627c450084a3069a03fc22c86e70dd61b4432a839308f236d200ac0a110ee000c7ba80b3014202dc3768003002a0364507401589ee034c46f8e67096e005473189e681b317dc05980a1214602de03780030a1e28bc4e185f70302399c0a784870962060c51182dd1f02401c39e40a1816e226c05b80b3000605ec05084f701a6005457b805f143102de05980b7059618aa05bc0b300de000c1658f750a1e1d3405b817b01b102de0bd80b681b313dc0698909143a00547314041a1223acc1a580f500820e22059c0b3141602cc0018f751a4241f2059c0b305ae13dc070806f0006226c5158a39008a1094858809b14321ae402f84110cd502ce165850f00de03640708003016628f4215823a81c30b5c0378003059607ac27b8045113628ac04d8edb0652286435c866501c107ae16b84f700de000c28782cb008a0ca435c866501b202cc517889f01363b6c0708a1c816713dc03780030bee07ac76d8e67096202ca0f5c2cb06521adc75a86f500060e040018e751eea07aa112c7e52166203a099c74717f5031e0018f748143241485989de80df000c23440418ce604aa001c0030c8e010406383b710ed000e03780a100de350c09980410c8e000c2878f5308563f9402c8fc70152280c4f589fd04ce27ca037c133018e010432380030a1e01bc0314133818e010432384351a8621da063c1290082191c001850f0c82282c50785f7018e3f644f9806f129e2cea063c647008219045078a0b018e15543ef8a03085a27f44b485a9082d031e21a8647008219045078a0b0bee04a4001806f11c604446f98739140502e6112889a80af0b5c02240418082000c32080570972350c7a980a1085210f451785eb143a29241a68731192d01be27b841880af190402086470596227c02b89e31e0a242416d841a80af1904020889f14a2000c02c82cb00ae04cc484405780821904528889f083610b47a9894f1cea28f450e8a49138221ac28080ff0e62044c1c2404180de015c02086250882350c063406f80ae01bc00140578172015c6a18041000601647a9843508560284134c905105228645158a3906ce291205cc05700823f1c0548d43000601647a984350856028438740578836010400180590596226c05c8904808301046a1844100ad02866a184b909ee000c8688b7d1c160e8c21a8f6480af01046a184010972028428782cb1ea610a402b41af8fca23f447488f111f2128404d818a808302843238041035e01c42208f611be6126c4568fff0e4a39f484d88d6835f191c02080710142000c02c82cb05ae11046f988ad1ec2126c7ff872d0cea1c9c34f85eb090617dc022876b0eda210447e870d01fe428c20b88cb04d20e9c47885a7056a229c1a583df0b8206bc2a04041883e028431282cb008111161788680883f107c2e88df2883f3d4c001815509ee15ec0b342db845e0b6a20dc4f7000610667a98014814325347a984f700060054037c44101c6028200ac14f002a005c0374015829e01bc3c58007002a012431b4417895e17dc36685e50bbd0ff64eb8893055623f2002c00516b90fa605e8a2e87cf210c05e888886d31a146d6418191b606044f842fd86d2283a093c2fd024d0da63a088e285f73ee4402427d85c222fa129c1ef05b5089644380bd108107ae45688fd01fe39420e4c5b50c3d062e27884c4830317dc05e8f031385049e17d88b0818f226c4828a51059637cc52282f101fe1aac266846c816f17dc0598ef513ae42e44e640b390fa224c4068886811b04743b14057885617dc02b88e911e2350440688d7204e23f202bc0bd05e220843a78a20808318ac02089091e0a278a020cef50cf2235a001c041000617442e386470a0e350c27b808d029e147423f8057046a08bc05d816712660b0414d850505e9015e6a18df310ee3d4c02b822b09ee147423f8df30a0e24cc16d8fb90bd61bbc0338cac811b010432387df09ee17446a180030b7a03346f9851d09c6120c04683f7018e13946f340578e7e015a031c7451069015e14d8fb90bd62c52023c04715ad010600185bd0ba217342e386410c8e141c6a184f70082015c7a9814f0a3a11fc0598235045e10b405d81670582141414d80b705ea242c49589351276018c58940b785ea211a059cf531a8602cc415889d1436017c577818b02860602059cf5301520b2c059898b1052286402f81eb15de28e42088143145502ce6a1889a80af350c05482cb00ae08d409380b3131a22741f3890681670b2c44d89051432249c03180b880af03347328057105622744838a1b00be09f202bc82906d22412023c62f1605010627b85d11a86000c2e685c70b7a190432385070082053c28e847f008e08d411780bb02ce0b04282829b05ea0112023cd431ea6011c4168a1d113e017c577840b082228f40a18a2e808f350c6f9804705ba3d4c3348057045601142fb84f70a3a11fc02382dd1be6053c28382cb064a) (ReplayFast.packedGroup 6 0xf642e3806d98c2311c0f98b60803f0084165801f032e1d5425490b303021dac3c9806d03061f2a0cbc12904da1dac0dc81970a7e0862136c53f05c6065c10cc21909f6142210cc0210596007c74187b6832f007c07a81070f6e3b5c3e240218a7e06442978197004218ec3cc826d0ed642cc10c875484db18ec07a801f0a1e00340c8819705221f1466582bd0c9201b43c9829715aa041c3db4219820e17bc8274021803e0864010864d09ae0dd416e876b03d642f4749804484330084326861506ea0b7419287931e5e39ea010c0210f95072625382f1075906e616e82df05c20b940dc8f570eb106e603687788363047414441839a821f1207ecc4718d6096465840c18232041c07e90ab2045007e00f87bc80db180c0c981970632049414440218c3a193200fc0030a7e064429781970bd2413a00dc0030bb90036006833b037200361168045032a065c06082bf03060644006802100da119466381f50b8e0a82006c00f032a065c15f853f0a76007c006801b032614bc3be81c9067a06c4136878c839306540c9853483070b443cc40c1830608b4022853f032214bc0cb83350662030415e82d10bde1ef43cc8f9506e20c2c18387550ed61f2c1818792830714fc0c8852f032e0cc415e85ef066a3dd2060c33106cd01b6010822d008a0b441528d4d067a35c2010c22d008a0b440ca81971a220cf4232401d8bfa0c0200bc00f032a40b2007c7c703920d14210800f0f621d2c5be908d09f611d43ab84b30f82086428887a5072e1c0423d86f50d9e3ad40c18db0801f003c06087c6801f003c0e484750f81003e0e4908d09661e9400786450f62424c715874a801f07241a28b7d0eae003c010801d002e1bf403687951d1642a418883390f990c4673e87c70dd21e22036c1c9211a12cc3d2834516fa1d5c243806d001e0d240108347003a005c790874b21c61ac485483030f9907260368359085608ec1ac806d062210ac0e4431186b20c441ac850f001e008400e80170f8e1ec405e848121510d660368349068e0d641ff85bf093d0d6621187c10f721f1c060874b1b5e1bfc6e884210f62104c25180a9203223043e0848508ae0f3c1ac40c18a6201b40078021003a005c06080712151128e27687b886b3108c29e852d0bce368c32485d106b1108e3e087b90f8e08b403685390a5a10842d287b10846109c29987a488470d1430f85bd0845108603683450692108424bc4fd07b912060a7848089270e2c59244858b9216dc30f448180063eaa237c3b30a2d08663e084130f61066610c8199008911b623688af12be0bc44aa446d88da0bb44e3446d91b20bbc467427d85c609f21bec2cd055317941be423d894e060616f8181047a1acc35d86ad1d2e0aa428a44638e023ad40898f4c889b3dfc6234441894e218221ec49d09da14543808eb50ea50fce33f86830dba1d0c1f942a989861304154440d9b82132a1f8c40d09520fc4743443789ee000c21b41bd965a06f4684442d95562b3c0e18a5c885310a459a8203179d10a60ff81fd1681107e20f81ff03fa2d7220fcb4b0406310a20dc259187910666ed859680b7016c7f78780882f311c657820116c110260558944814b152c052430186021cca1fed01d14950f9e2778b0a876713bc2768a22875f240405e8a2683c30f9c44e415f82be00640f043a79202289c05e8a4a85ef431c17b43939b9217121c4c24b05790e1625481111e863002009c0130a250e06383885886cf0cd46aa432586260dd2162c59509d10a6624285ff053107860f182c483b3161c38b81e0837f076416240c78826031a000c1bf0001027e1c6809e8613150c80a42db859a11ba16cc1c10c4d05263108148853f07ec14f42c389de1a7215ac1c10ac1099e178826683d70bc40f542ab881a27b2093c2e5024d09a65c482011985099e19281eb8d660ebc0678e7d098613043d3418b86323d5a0c1c05f0c09060616f832282f73a6c261855a818f13bc04d82c28143105420989e481170c64204406f8676318200ac067195d000e06382d9008a031c001801506be213c11d84011dc205ec4ce806f059602847de808b105102860c0801506be213c063865100063b840bd899d00de060c00a80c71dc2143c05e80a0830301bc00a80c70ca2213c1af8ee1019a06040378015018e1944427835f1dc2288c06685eb01420f0c2f28bc4830317ac45688ed116a02bc19b8be082670a5c17a4131817a222a063c003018e3b2c27b8003133a0054037835f1db6099c0c582670006267409882970bd6000c28781eb000601bc3f88a228263099c001801506be17ac0378ef7019a04c47dc813282630d7c27b8edb133a04c4134887d10de2104446818110b109a613481111e7e2094519864b142909a647488fd06861f92098c13111e1099e00a835f09ee000c4ce8e67090e372c6108f6c83d717ac05e88ad1ad506be7268f7c83172864414826900be226a0c1c8410fca23a4482805f035d06060a684c8826320845098a2b13e6273432b888681c32b1456983cf150103662568671071102de0df8b008117209433488210fb617c440e808b104500560018f75002a3b2c059c5eb1f7a32c2045c3b31ee603fc18482010d4500560018f7501160054050c003133a01bc51580031136291427b817b05b2128c2908a19008a017c04d818b0856))) (q (ReplayFast.packedGroup 6 0xa74129811512b642cc039814b029a003416581671d36020c0b888870a5a22320b8c44b0a160cf4868810716fa12d43d183c3104209e42af83b906f20dec18382cf0489059e42c8979067a10c43ff8e2b12dd052e0b380b5053a1b140a58a5082cf05e408a414b816a045417182cb2002350474185e121a2292205ac0b5022b000c03a8a4a81bb178486882d6816b0454039831f00061e1c05a811500e60b2c1338057063e000c77b8a51094e0ca40b986bb051e3a5c4948daf0a2a066c52484eb01ba311a039c07300ea26f208ac17f059604544ef880f094e2574176817a822b0c7c03889de816b02d40a58171022a0bb40b38075130505c60b380751121059e0a582cb093a13b4349843d10b1052e16b80750006225c4c38a3f05da1b9205ac167000606bc6a38167035e02d400181af113102d616583230d66033c5f486ab029605c40068003074e0ce451b80b5131106be0d7811505da0b2c133898f09f6187408a82dd022212a41658f2301ea0a642bb41af82f2227c0398fe310c905e6165826682cf000c4ed807510da252408ac2cb095204448194073859605e402b8167218a3bcc0398c8d10d901ce77982cb02ce43140bc8057022a0ba481a8e831d620c8c252814b09861acc35d80cf1d2e116c28b80a9080201cc4ea82e9022a3ac426183230d763a5c28b89cb101e10c420989cc80e732e403989c882ff000c4ed407380e603a20bcc16702f205fc16590c5022a0ba46e6826713c105fe0bc82cb02ce43141748155191a099c741889d1972291a0bcc31f04a6045417482cb1d62130c165816705d20c8c35d8e970a2e10040b382e905960c8c35980cf08b602a408a90351d62052c252817f218a0c7c0d781eb02f203a47a58235181603dc6378c7d055e171c1ec4179943e05e44bb41eb880a28e20d7c5b3143105fe1658167218a0ba474985a10d661aec26180cf1d2e116c0f5817f035e1544054897d0b6625b20bfc17f02ce0b2c2d0814b05d23a0c65c882483d7059c1748e9303d620b40bf816705d23a4c35986bb1d2e0b2c2d084c303d606bc71a8551147a0c7c4b8868f047105fe0b382cb218a05fc0d7898a82ff059c16590c5191a1f620b3c00313120b2c0d78827063e000c2b9414995ca0f8a099c5e121a222b205fc3170c660b1205dc5430ad207042bf40978292117200fc54b0b39003e006800f09f6053c0b3801f02fe04942438de9066a32e405d842f0a1a08bc20c8237012e02541e0813304ca0f6a04bc245012e0ac429840bb829e37a4006850d087213f47a580bf068a0cd405d83bb012e091415c8df0817f00341a4814f1e96240c6f480d3046e08bc11a85050af6112409a85c30b6e094c73a8293036602fc01a803d04ad02fe006834904a639d4149814f1e961414481850d01a602fc08683590562114407183d504af095c6b48b9b19fe347458b8af50ad511261178235089115ee11782350b8e11262248513029e3d2c28283d88ae701c452545719cb6115a19fc14f20910b2616a833e83df07bc164441983de1062022cddf0089057e0af8044806f07bc01b422d845a01120dfc1ef037d067e0f7819e8adb07bc55340dd83de037209ac1ef02690a0e0f782828ac307bc309455583de371222ec1ef08b905660f781588a8307bc7f9453f83de21c2282c1ef0a0914f60f78e0c8a7307bc369453583de38fa299c1ef1c3d0e1e0f783868a6307bc2c9452d8b5e0112289c1ef200914060f789d889cb1c8c02244e39f660112268c1ef1f5113360f786f6899742f402244c983de15b2262c1ef157d12e60f78a7c895707bc6fb44a383de3e2a24fc1ef213d12460f78d4a890b07bc719447b83de37f223ac1ef1bf511960f78df4834f07bc0d3442383de3782210c1ef1b51084e1098044883f07bc7094215842a0112108c2110089082e1058044840b0814022420984120112103c207008906860f781a0834707bc0d1423983de08e20f2c1ef03c908be1178044845708ac02243ff8b4601121edc1ef0b490b060f782c0845308a402241e383c601121d6cfeb203d06be17381ae86eb12841be430b801a0c2a1b8c00321b50da6203873308ee17d21b3c6af04920b7a0cbc22d032d0d160068344801f003c2f640c5801e03121acc00f0c6d06260078188822f003c08b4349801e40221a3c00f0d090d160078dce867b003c65f4339801e0f6a19ac00f215d0c960078c68817f003c05f4311801e3f32185c00f1cd50c1e007861a859f003c6eb4269801e00342f5845f1a4907d6167892d03ea09a2181c22d0ee90a8638d82a103fe080c5b5415d9ac6334c0e18b1680a321144de4023801e1244246805102ba37bc0114301824e25ac47242e585a6244a16fcc0318f6098c61e4177980605dc61e425995462af412c8aae85af000c1fe420f85aa083a12ac33b0c52095416a8daa83e7003c1b4406f867608b40228b61188e07cc0374257977633c40f98d3282fb1f4c12b817d1b790a961528cdf16e6080c67a42a5854a1dfc6c042a583fe0a92168c13f213a016a15fc09320910a960fe8bbc854333a40fe8bb0827f107c09f429184b631ea144c22d0c0109b66138d3b04b6359210cc4d109b6059a0dccd1d1ace07ec5cd4197802a0112010c0671939007e0078de91ce642ba006c00d0f3a008400f879905ae01140ca81910307) (q (ReplayFast.packedGroup 6 0x15a403285810bca178c1a986c11c3a14940ee86be80cb0e3c38887130d8619642b7809b00c902d6166886e80971c54412404580960b3a00fc0b5003e112c0228e0f0896137426983e3144603fc2e880e081ff11c453a8a7b079229da05ac0ff09c2134c05a816c81ff0af4001801f0896011470784dd0912134c2db85c70b9208d41fb83dd02fd007e281801f016b1344109401f8896114407f84bf028a007c05a844b008a383c2278451091612341088f8f097a092c547828703f6071453a8a5f0a66115453f4145803e112c0228e0f028a0a1427c41458896114407fc03b021a133c05a848d08fe3e4c0a3401f953202d42258451091a11fc07f803b09e603fc26e84d30896011470783e3039a141405a8f93028a112c0228e0f09c2137c1028a8f058e0a7c1a7834d156a007c53482a31399007e6ff865f0ca6007a0a2c44b008a383c55c40ff89a613840fe84dd09a6112c0228e0f07c603fc10884be81ff02d40a2844b008a383c1108ab914d6295c5438abb079e0e3c07f8878816b072c22580451c1e0af4267821105163e4c282853d049a095416484e109be137422784510912122c24684d308fe29d4146826514f23e3c156824b04e62a3c53880b514cd095622580451c1e113c2288ac304aa296427c8acb049609cc1c78aad03822452164c4cf039608445a78009182214a40fd81e9151d0936282844f08a209341ca8255051a07ec54742bd8946084a052cae504210116052844b12322b9426e84d300890a7e5358ab9005e0f3c14f859882ff05fc564428d94be29fc12d8a6884ab2a24568825b1561029627084d3014a3e4c0b540a5814a00ec244847f0756073c79c40a5891211fc12a83ab044208141098a8f06fe298c54c8a970112029212ac4e109a607f67c9816c83df0ff465d81fd0579068e0d1858b045a095426682d5051a0b240f783db0ab20fc2164c33b03460a3411682c909990a360d1822d026a006400484cd02aa0b54198816502d6181c0f784fb1b4a0a3408642558346162c1d8822c8347068c1a281a3045a08cc25181ef066e09520d1c22d07aa157411981a287fb1e140fb82bc87f314ec1ed42bd8f0a2dfc0f88b6881df18f407782bc87e72bec0f88b0887e318f47cd82bc87d3102445c80af11ed0f5602d822c878733845d481fd1ad905f62898159049e108c0be433b87860cec11685c7027d0f0e19d85c7078608b4119819e87a735440fd8b8c87870d5411641498a2608340a4415389fa41242ee815303c9068e1df81a2878331dc636820316a10efe01d8164877313f41dc43bb87762e0c1018d2e877707e40fb8bb687730b3c0b543b78b160ec62ae83da875b144c2988e3d03c90dee02d8541027d0de6214876e86e313440b2400b969e06840058e2c841b04d4004820c864f16a41f84305860a0c9a1acc1c315510c9e6e486fd1ed6130c26083ac85d70bac19386b30d7639f474b90811cf50d2622983fc8607072c18143458a72085219cc535042909d613a905e808312b4020432f8dce1b5c37186d9069a13c41e980d508050bc62ae85570ba509e6178899d065e1204420833909ee3b6c474809d11e209e41a188fc84f30cbc1788481133a241419c85ad085609e2197c33905e213dc76d8ecb0902267404e850f01720cbc50c8a2b00be10441d8898a865f02f4197433985e20cd676583298902027428788210fca02f441442f1800613dc2ee848105e20ca44ef8335013a253428790b301710cd617889050653350428780bd11ad0c7e001812e85e30274194831f1a860edc21584811a86100451188f1104228ac51082f10e163024392432f91e220847858978863f120404e831e865302742408371063f23c4515850f0cf202e2183c00d029e3f0c4818358813b02741838e4b086e2062183c437013a20a418f8307013a120433c87e4863f0cbc04e882c860f10d46a184370fb60276240809c8287171c0cc409d813a11a421a84f51e8a16d40a1409d813a0b8c06980cd09ea10d418f830712d225fc323873717e2102c4b7431f865e13d421a8a0f147a191c39b8bf108162872183c09d05c6392c4718a0b13fa17dc18285a9081a18b204ec435065e02741718d4304f2226c482898b147204441f9901684f30c1c18f827910b10c7e2fb854e860f25fc47c806911190b8e06982e30eb902764c789091a860272174c583039a00fc1d442e3878629ba16bc58f10a620c2162c38b07222c140f88af88583012400b401394e6004c38e401b800613dc2f9801a85630ac44c6401b8856006c15bc2b707ed006e283842b0036023c27b82c109c6371a160c513058212242b0401b803610ac15bc4831ec10ac61f488be84f319e445e401b88560fe426a801b0b29099e6458c0708aa323a12bc5010012095a132ca5314aa13a212bc81f03d1051623f8144846f07446054181859a060204bc2b7012d07ae6418b5903fa31020efc21b03bd06be55980cd077e0fbc3c5419b824a03c20bfca23104a104c2038a3082f7000c2858649151905e663d841b18c505c62318f5882cf09dc149414d8c72311a0a5c00311de01cc4f7411580061f8c0398814816b086c07540839a2e35840fd8b9480e7045405a82e305963a0c05a8115029a0b8c16583eb1d620c8c277810f0d661aec0678e9700e6261474d88250a3e30ea039c31f016a) (ReplayFast.packedGroup 6 0x94c02bc0190006015c036809100ae00ac00c800315ca088404b8c1d15c230bc6198547169207ec0448c35013e1724618409780ae006400182170029024604b85eb012203d4001814d0143000c2ae8c1118f902460488056812f13ec07a857881271c0c32240918006006400a40458032000c0cb402b805608b403380f70056019c0eb8091045a003414d85eb027a112c2eb84fb1c162e1410c85d5008902460158f93045a000c03380f7029900ae0018f9300da00661038019041e00642c5825305660ae4015833908e613f42e48097026a0834008826902f5006600c809104ae000c20b401988ea094c19b832d0032079c0f285310a5214dc049823305061dc44a98ab6803302840f381e50a6e00647c740a1866e0a240bc409185aa00ae048820b005613f40a4402b856600ac0c6802b0122082c1db85550842082c57280031f2612146b18d5d1ace2f8c5cd8687162d00ae048820b031e0244105823705660abc1f281cb05363f4c015409180060acc07e408780760692042c4cd01dd002e0cf82bd001501ce6718aee80e3000c6574067800631f2027c04f15de361c1c78d8a809f013c59183911b11013e1c68492805b01241f640038676000a002cdeb01e62e12001c0050006013c115829a800b000c1088207042a17342de85d118f231cc63b8b5118ea314c61e83cd011200b438c40038b9a094c2e3800500e201cc0018163187a31dc043820114d5000e04280670b7a000c1294087987a31dc005820114da1bba001c0030c9217ac7f084fb053102162e685c7000a01c403982532106021415c82b30a260c3412c8160810b17340054073833e002a007cb0503f62b62002c5c7009e0014007829704a6000c3c3407184a6013c00186491fc60a5a007c25302aa0f6415c82b30a2605dc0bc8a95048a223c48181e8800b08d42e885c704a6003c572801f03960ba4038816307be420c377800480e3094c0aa82cb07be2e14639808500e201cc40e408587be052c1e8811480e31054207882080cf171c03888d115ca16f412982af055a013c2e685d107be001411a828b0a0a05140b383df000a034c033860f0bf6021c10f8c4c80e31b24129400f809e003c038829680e7104c0508f11144501c60018e690c91003e00781708067091c4f74023815e0c9a007c0710a1a013c00685cd0006053c27d800f1cd2319407a810b0046094c74a8215006636b40c281f3021e02141278091048a18c463b8c7518de31e462985d90a86088c42581d90ff20c3c4ac4033801a01c463284fb0216008c12982151cd23a540a7844b0a1a173431a80bf0ba208445a8817918ee31d463c8c53187a31cc1e680891bba1c640198c7080e301c418b85cd0fa604b42da80570956002a038c07104a617ac108817880e3066c0a782531f6e36b41088366809f01c400182cb0c92142c0278f570232062c7648633018201cc06e8109047a26cc8108f5682133d5c16e81091d062652084c9d7094e0aa206ec2cb18763d5c16e85190ab501ce7ab82dd01ba000c525800305960c8435986b70d4a1bd40ba89b9000617e46ea8dbb13a5013e001807100e62404038810900e6241402788cb09fe1cbc35e8073059608f4858805711ad013e001864900e6047402788fc823b0b2c788410784a60852027c00d009d01c600186490a1601c408384fb0a12186408e818b018104760838a0b001a238c02789a70daa40ac4e240719416273c0018a090c92173408e818b11c601c440c8a031b5e1bfc6e8845706961c0437a86fd0db2033c2f58ca7141605d476a82fb08ee0a3c489857d13d612ec39a411d800628245018a0b1f92269a084c5e121a205fa027c11d0896041c27d8b7d1dfa12d419e87a302120a3c0a0804f073503060a780c1048905160a2860b03f609b20c7c1cb0a09063663182911805021e03383d9010e32945ae8c4d15ca3e2415a404b9f7a012a0bfc13300e63ee20b8c0030c9100be017854b1c1105160a28b4682db13b424e817110ed05165cc825b1715025e15782b3012d049e16e8e4905fd03fe236830105c2049c15840fb845203ec27b84cb04520c7a07dc981053503be0f7878481d73b9c1dc4023804603b476440238c3a0c5c76480231d8d038627b8f4e81af17442e382a081772f1c06b8b60814b03bc1c4409985a62482041cd6704062e6a023cb77174a06ac5d140438786010c10181ff16d1010e3b48cd4806333c465a81c115f90016033800480570a540d8829a80170bd4041800b0056011c7c9803116f607e45c6403183f6080c688402b8016029417a802b006207ec67c81c50342149c710868717ad00c65ba81c503421d945a7402b8016029401583410a860bd40c68569008603ac04c81ad04d602ec5bd81f90b0e086c0ed8b8d171e11940188b8a8177002c05281c103f6019437d8d150ba206e2052c2f5017607ec1018d13014a344205dc2f517222dec05281f907a5026634a86f3071e02ea005c2f51a322e5c0c781f7011235447c980a5008e356c1c780270682151c0058d65051612440dd81c5184e33f402180e10d22026436180fb06a503860218569031e06b435f826b03ba069c69d8031847e0904327400b83ee35440528d5b0a8e1784070850503422d3c613826d0a4e001c018800b0d8209ac70e81ad036e33f2070c38f0682063c0dd81c519fa)))) (q (q (ReplayFast.packedGroup 6 0x2604413882902ca04343f281c90bc24344059410d80962604195810c82e7012c194817280970a3c025882883270dcc10c410d82ca02ca025c10d00961f6c07d86a7104a062627d81a681f70ca4413404b82aa32e42f58fbd104a260479d88270fca03ec02585710ee61ffc07a834b062a0bb4133410d81fe04341038fbd02db17ac0a2410d81fe1f6c0d88e69044903fe166880e81f71f941bb8826805312dc10c40219d9e086200fc16500cd00460c980070022014c0c4401b8036007c0f98166803f13dc0fd801f00522604240802101f639942de81ae81f7007c0148481216e26047d2809d1c22086424081fb08560d7c28781a701fd008600f8481130200a40fd842b06be027428785ad084a24641ce90b704323e9407f810d01c1007e07d801f005207ec0f9842b046a038c23d8e650a3a0864241800f077a121200fc1fb04720734732842b03e607ec014809d0472073400f8507043238441e5800f800600841dd838b0722003c594405b80b605b204cc05b0131049e02d81268557016c17242a980b611b20b9c05b02e50a9602d82fc80c7016c03142a380b60c6a150c05b1f710a7e02d89228473016c11c429b80b627d214cc05b13d90a5e02d88da852b016c4f8429380b62682148c05b13dd0a3e02d8818851b016c4fd428b80b627da144c05b12c50a1e02d88dc850b016c502428380b6268a138c05b13fd09b602d89fc84d3016c501426580b6282a131c05b13e5098602d887284bb016c43b425b80b6217a12cc05b0535095e02d8a0e84ab016c18e425380b625a2127c05b12c1093602d89648497016c426424980b62382123c05b1161090602d88e2847f016c41a423d80b6283211dc05b134908ce02d8a068403016c4e24029885600a42de8520805310ac01441fb885607ec2dc852083f710ac28e848303ba0fda07fc05b063a03fc02741f3885607cc11d40a181420fea0f9c5b503ba10ac15b41a180b60a5a009c07d0092004a0c6c3ff0ac606820b2c05b0c9105460f48ae502c2138426d84e702aa08020a5c14b031a05440aa8e0082c707cc0a2816504c6058a0f9c1f3188a09845fe41f384be097460641e980b613f427b84d503e607ec2db85c903d2171c1fd806705a628244f989fd080a07aa0fdc083003214140e581fa83e708cc11e81f3083e14a42428004847b0064119c1e9045b412c0c142238752086203bc0770431086e02d89668433086c4e5896f045a088c1198219059a21f450c82e11cba39a44d44219843223a2111c21911d2086c4e58f5705ba08cc0c5832b045a231c50b8519143228541be89a884330864116421b84462874116821b143108de7408f6884672874111c22d04f2088c50c422d80b627aa111c223142e35041da82ef12ad08a61778e811b5d088e50b821b143a1bc44b7421b84360c5c7ab887d1cd226a42d8896e843701d4474421980ea286210ac14f0a1a3e9c1fa808a82d308540b442179a120e3c683421584be097461b416999ee05a41308c188067016c01984130555084602d8a08841f016c4d340fb80b603ea0dfc05b052905f602d829282b7016c83f415991a605640be8e89049e056c0df420d8a5e0fe2105c981013a221a0d1c2ed0c19055e26b84e702c1054e1b082611edd03e6282841680b70cec116805b082e068c02d822d02a601b2050c08f01f101c65de8bf901aa2cba02dc33b00ce016c0aa80a100e1000e0018156810b000c042416f800605ba052c0030149035e00180d6808f000c02342078006436a070c00301c10806001837a83d7000c0f541ff80061d7a0fec00306f107ee00183c082a7000c0a941f98006265a0f9c003077d07be001860683d3000c1b841438006050a075c00301d5079e001875083cb000c68741bf800606fa0efc00305a10776001876082bf000c0af41db80061dea0ecc0031a7906e6001852a8363000c36541ad8006198a0d3c0030bb906960018608825f000c09741a1800641220cec0032005066e0018d4e8333000c73c4197800629920c7c00318fd0636001819c82ff000c192417b800638da0bbc0031aed05c60018b1e82d7000c6c141698006337a0b3c003033105960018c3e82c7000c6024161800605aa0a5c00302d105260018d52828b000c643414180062c6a09fc00319f504f60018afe825b000c575411d800631b208ac003058d04260018ade820f000c5e040f780062e9a079c0031afd03be0018d0481bb000c6aa40c180062c8205fc0031b090286001822d0346134444a405b867602840d1822d00b6000c15f853e8143028400182a50459028600183bf00060a241168b4f03961fda02dc00306e2016a04dc5110136385a021c003204a12e4021409f800635e469581f119cd025e0018c828123000c827408380060592038c0030606020c116406f800632cc6818d0116ee16141e340678006322202bc00319090116001833e80571364270815507590066001813e800b0d54001c019000601bc05080450007000c5b080910056001404b8019000632c46308ddd0112161c0178c98805701c402b8106800b02441088091042a019c04b80570056000c6588caf15ee311c226854d0492001413582730aa6313c3908ca8812f019c0488211012208542f0805700560064001814d188e318407e8caf1d2a2d841398271189e11840ef8c908123) (q (ReplayFast.packedGroup 6 0x2eec5fb80d51659029608f8127001241ba04ac50b012a055415d81d8812f418c04b403b844603dc0794017829e06140528099017636b4091812501da3d5c00b81ef02b200ec82e81a5045605f2052c0bb032a02d46d68123024a03b424a829d1d8e005c776817f01e200ec052888f0183174407e40bb817602d46d6800d01860d1c01d8142817736b4092814f031e03c47c88098816b36b409180ed1eae053c0028ec7019600240bd40a58b2a04f2051c36d018100a601484f70902008413c851b11f602f40524097802a0a8c07c407380e6039c111408f816a0972044c5eb02c5014e208841505210136002802f16c2020c05d80db15ee1f7463e402f809a00bc0a18ca2805f013462c8097005e07dc5ac402f80a607340268c59042632742c38b59011200bc70d8c9280a731cc0478053010e020a047c1cb1c35014e64d8aef01ae324a026cb5900a62f0c00280d515de013410281cd024101365ac80531786001406a8aef03d608246518c9d03d608ac5ac8c41012e17342de8c9f0b0a097c650808f208a312c128804d036631cc1398c66811f0f1410e8da70105014e5ac80972096001464e8203040a08ac6208157193e328c2e68c9b00a63d6c34686530df1014e64d8c41011e312c0e1805320f62bbc0518e750199055e2de8ca2828318740b2413f86ba026209ecdc707ed033672181ec80f712a47b482370e021c2416e8eb50cce3c7403d810f030d0266100809900ea033204cc13f1336080404c848111ad033609f820113320264066848111a9033610080cd027e266404c813d00362744010864b0c820cd209fc9df027e080403a88d6827f39a409e402189ee1904010413d827a0802010c10d004104f609e89db04f2278a09ec9df13c61bc44ae40398072047a066c86f019a26044ed40eb801a03aa066c86f019a081c4eb40cd810603d476b89de8133001404c89db13ae3f244ef4099840e276c09e886f02260e5c04c89df0bf21a9c54589d709de27341ff80cd008e0f7a09ec13d027e0cac43789df0b62257209fc8d7027e276c64690c510d904fe103813d93ae276c2478e82822f04540c981168237046c18541358c2e0da2069c0d30cf501f6069807c825b034c22140c981a60322065c0d30195020606980808243034c11c404b8242012a002c005009504ae179837480df1274037407d86fe01f2093c37f06c5047e1bf8364822f0e9410c4115884e0862083c3a1043103be1d18218819b0d5c10c40a18732086203cc39f043100d62598218805b003408b4013800a012c00981db0ba2019a009c067045600142e885bd002600b40a140138ba207742e383e10b7a020c01a822b000a0644009807900960fa4066810680270fbc0094079810600d47118527114a386c0ab81dd0a1a053c12280791eae07fc0b28319027e066c0d4402d810600d40ab81dd005a14340a7824500f20c1c08082c0805b012c050802d07d2041a013c1bb00ce04740e881c703a6009a05bc0ef165500c601881bd038602da086c43b0431042616683ea81f32eac5738bea81ef2c1c1c58391160903ce6958d29071a2c2204fc1510a26125a039c02b013e0ea410c8b0703e201ca077cd97071e363a074cd9d165e0e3c6c840e78056039c074838d19ca07c469440e987e600aa073c2c50055038e169802a81bb039c0e6823881af0ea408640b19d6a15d47c1812a814b006c3208a3a810b01d44454015824e005203fc91b08b2247a036ca23050a09c4141828b01620932032cc4704be32c2027c1bf03160962022c4bb043100661c18af68017055408a4005845e002c2e38005045e08d40cf822f0016171c00c4043836a09dc13f81788017011411782350016019412a8015008616dc2e185c9010a0bc40274065845e07a40d3404f88f615b40278222802b035c152400b845e08d400a81bf00ca088400540159dee0e1c04c801480cb06fc06e870505550056015801506a201b2022c22f046a020c282804500ca07e427d8083045e08d40b38195093e12141888e750a6e223c0be80a4808b020c022822f046a03bc251831101e50196117823500fe128c032407f846a020c117807f0ba203e203fc22f046a372c0748fc71bd2020c321807f00321254243847b098a0e92032c5c901d2038c2e485c70b8608bc11a80f7090e125408c806d026a197403283a481ef42640ef40f38b9208bc07980e3023e053c041803502f503ce11680e881df083411740d7888a09f4154406f89da3dda032c151045d015e10b8b00805700ac02b80650ba2105a032c02b00ae054400185cd082d015e0a880568057054401580578b92170c001402b82a206c400185bf0ba2015c06b812d00de00ac0bb80f301ee03bc0b580650611035e1f281b902a213242e4800281830eac10c404788660862013c5d1004e011a037c0f301820704077404783b6012a015c15103cd009e11a822f000611ec06985bd0b8e059c06b81ad032e00ac013848501060584294803d054d009e02b806f0a8604240fe8391008e009c16c4109827a05c40a081ab021106c62e68066835f0a8465841738bd60a846b540038752000c10c4121887e0862086c38f043103fe74790ca81f7084c1ef40b38b4e0b0a025c82901f602cc09481730342012c416828f016604843f2850f02ca019c73a80fe8167012c416828f0fb6) (ReplayFast.packedGroup 6 0x5440008043001e0d2c00280f500de288c209802e8087003c48c80888053003c00483a6804b00240128029043600a400282410086011c74f86fd019e3df411d4043801e00a414a82410052010c0028e9f0dfa033c38380988087003c00283b3008e3a7c37e80cf0e0e013430180af00861e0c146404d800a011c1c9823c808f003c14a4029801e001412084a7040e0ecc28a86fd019e00a412783051efa1c1c14d82930c0602bc0218783053100a6129800f04820014209802f094e081c1d985150dfa033c0048707005200e42f58165035d00e600480708053003c0028241094e081c1d985150dfa033c7be820e8043003c27782628017003c004873b000a002c0108413005e00e408a80191e663fec42040198ba2173c002822b0002020400c4021801e222441c8851060a2212005c00f001600140048021005208fc130824b08263a7c01786fd019e3df4038825a8053003c010800b000a00a441c883108263a7c01787090d7a00e405780d1106500e6002906305ae17445e34029805201d442b4029801e00840028029007201042098075110901062e8802e8073013420081a3022900a6010800505da11ac0424021801e02e200dd063178d002e0048899000a002c74f86fd019e0e04420400b801e221a004c00f005200144c0800b0902143c004806304f20784010840b0c82006c83182d717e10026007850f0072002402080bd145e09e41314041808209e4132404194a200260148005007202b400589810902006c01086410816017c595800917e100e6007848111e2002c0148005080e00ba014c00f0016120400d850f000a011c020828711da09e401488fb0822017c32085ad165623d401c90d68083006c51c800f008e006c2878005017a010414c4047801e2604240801b0a1e20ec098887e8017002c240801b11f2002c2878047017a006c51c4047801e002c02b89810902006c002887f11da010603489728017003c240807911e201e44c084811082002c086800500be015c03c8279080213dc2408041096202c435b86db0e520d6c2d38047059a04fc484404784f2120419182dd117e19041184041801601e402b8279021a1204002834311fe190402385eb115a029405f400b821a001402f805700f209e4240809311961904086800500be015c03c84f70036111c089866d0cde036436c869f06960d34394835b0b4e126404a84b1154a010407a85e11b66002a04ac481116d024e48388cd02263e1406c85e106960d3484888fe80f304341b7805704f2143c00280ad01263ff405e864b0dbe1a0c4ad845b1302227403c88628127082c086864b0009015e007810d1302120400d800500ae0a5c14c864b04c1015e00d80930a1e120402b4093821a12040028093124a1ca41234093801e04344c084810a1e1b7c341809500c6001420e8092812b1204120409381ca03d4060400b801e0254021804720ba002a039c09308050096012824880d705940264057850e02f4146403b80e20592012c00f052202f4119401584ba090407f871e801f032c0028121004a027c00781cd004a027c0c1400f80d6001404e815102420054012822300e600ec00781c50b6e171c05b80571662105410f8e6310a901ae002809d02a2048400a8025013e01ac039803b0446071400785b70b8e02dc02b8b31082a087c4c4406b800a048403580ea802b00942e185cd002a032c04f81f4819700940c64015804a00140e78121002902660c48098812b025404c408f853a023a064c1410131002e005809881873cec04c40c181c2026205dc4e5013102d60af8098815f432404c40ab9fc60262053c29d025d029614e8fe6814330b404c40978332026203ccf01013101c614f809880ab3bfc04c404b9d920262023cef70131010e30e8098807f0c4c04c40098092034c00480c8807b02bc055828680630b341324025804a00041ff819c804b17242e8841702a2011c2e785d10b92037401580e904062eec56d838f1759005601f80fa8023078c04c4007815a091a000c001040e08ac12c803f034a000427d803f08be052a000c007007e17240088031007a005408380a101de01e42938115008616fc11585d1004a418c04b80a500e2030c00081b71c72012c0da8055050219f2021c03f000e157c06040118b9200c400a810701de00fc00880258b7e17446788d9d165a0be46cf4011802a001c2af85270b9200c401e80ef007e004411585d11c42311c5b08caf0d8e313a008c14f0a4e08ac2df85d1014a01c400081b700860042000c02516f22efc5a282270001009636390431a15001e00a8115008e1724018803d020e03bc01f836b000e002401285bf0456174406580b5014a3c9c34686f3098e029c2a4857f0ace3682053c5430afe0c242b281b71a1502965e98afd01aa2dca02dc21104d2016c1074031802a041c077803f006200fc00a807901de028408385d103760292018c5d1006102960ae842d00962b341ac8a5a809709ec6af403d8096005600280150b9200f4053803f014a059a053c03d0b92005401f8167014e13ec05d403d8ba2005401f8189024e157c08f803d029900561eb85bf0456174400a816109ce05540a782a2812f10b44508a84802b14b40b084e702aa053c04b8015010207fc6ac40c39502296c06a8a82817714a40f281ec814f029c0b78126816b))) (q (q (ReplayFast.packedGroup 5 0xb7400f802701423f1c05480130039007e00186250012007a013c00f00620b3422080258826098a00ec00f000618940068009000a00cc036890f02b63374136401382323fb408d40038026000c12e40138006095c007800106560034002818b04c6083c1508265082617e41f34003801a0014009801d00063a7c38486bd000242247ab401d801a0004195818b018614642f582cd030201440a240138026003c002800d110e216474f87090d7a023c2cf4013801e0034000801300aa02a444f80af027e221c059888c8027003c002800d110e21644328e9f05ce3a02008c00f0632085400b86190bad00360048899001e000400480051f8e0cac0058011008a020c07a8105020204ec09c800d018a038c57480610456247c48d891d065e01fa008c0010106002c1958fc700120014082801d002604dc024801100fa17ac80e814905a608aa00ec00f1f8e04140068101018a03d40058f5705ba0cac08c8009000a289451f8a35130e00744db8e69014204d4526401d801e002451284f1000a0074526804b06920b6a009cfc500160cac0048013011a29040078fc7020a003408080c501ea02a400485e5004a26ac4ba85f91baa04ac19987250186130473e8e7b145100962f284a10012001483c907508ee17e437186a1135d004e00780f500163d5c16e832b001206fc02780a1059a35041908a2914861ad427884a11d85004600780f500163d5c1958009000a01dc0908013059a29045138a4b007e030c8329078801700241084003801e28ba000c00b004a00a40008003059a003c002813311e2241420983e70bee17e448480ab1195000e0008133040e05b2000c00f004a081c1d98109001e001401282070002011420a8003034626140a98978800700140008045082a126c0128207206a17ac0048067028a00bc0b2803900a1000601282070106000400285eb01ea00440138003005a104c015802f0b960192013c1370349000e0d8800f0bd6000c200846f0e121af40d280090646024403382dd0a4609d406485bb0c7d004608080f500020024008847d010e00ac0138067000600ec0df402b801e0ecc0028519005a145437e87090db21af4742802b015a3d2403980a2805700dc0164011801e03d400080050766047428c85150e12199c008805903aa00b4209802b000a02b406f402b801e001407a802d0766146428a87090cce00ac8058037930a054c76b8117147100b60078a231dae28aa015c00f000a104c20a81171441004600783b30a32145437e80cf020a17ac015802d1fbe051c00880b503ca188c087872a80570b4c0158043026e06940e68036808700ac46881628003) (ReplayFast.packedGroup 4 0x472009c0010006040c085800d0252025c12c80a6801b08ac16980e303ae0472001c00f001a000400984a90766145438486bd0006292478789848007000c0068a51002608a44c5400d800600344de800f0002004c25480050006005c515801d011602a4063822a803b003c0098005000628ac209800109520ecc28a86fd019e241401781111cc200e200bc00f00260ecc0018001000a28ac493841300ba01ec1c289048027000c0048a4a801b003c00080030252002452585450766145438486bd01a2262a001c083001e03d400084af000a002400183af076616ac28a82f700be1bf447886d908260c3c0178479022a23e41718f488007003c0018001095e005c16e803f0632004c0048d41149d000e00780f500020024006801705ba000c0078001095e004e1d98e810a290036007800100120ebc1d9824305ee232a001ce25144d0006007800d000a00740018045082a0004004802f025a004c04140039136000c013800c803b000c006801d003e009e12e86f110b1007e44d801d801e000c312800902ca0034000800506563d5c1d985eb05ba007c01380a1003a32c428c82eb00a100760078001000a0034001832b07663d5c16e801f004e02842f58625001205940b981bf003a05a40e885da803b003c0008005001a000c19583b31eae)) (q (ReplayFast.packedGroup 3 0x4c14a8fff02ea13fc14d839700220a4a009c0010016005c27d814f000e178427780131ea24382005c0030015004601a8010802f17ac003c003001208440008005000e017c006809b001e00040948009000a000c0038053003200ba006c00f0006098a003c00f000600140128007001a39a40018017041d001e002802f022a010400d8003000a00f40038288802f00042548003004214543808eb504de003c00b800104d604a40d082de802f09ac000800302520024233805a8027000c132400d801201ac08a800d000600040028253004609b2006c25700070034009800309f60b3416980ba801b0034000812904b2) (ReplayFast.packedGroup 2 0x1a001c0058005000204a4004800f082600bc2778003002201c400a825280230004001800f0482044413280090016059412b80670bee2a2a003c00b000a3a7c38086f5000e1784001800104ca3d54107400f801e000c0058005004a003c00b8001001612a400280070bc2000c7b487010dea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23444 : (runProg 6 (evenMask 217) (s23444,get4 s23444 0) p23444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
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
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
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
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h62 h64 h70 h78 h80 h87 h88 h90 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s23444 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4825 u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1114,(R Z5776 u124 124),Z1114,Z1114⟩,⟨Z2049,(R (R Z7177 u16 16) u80 80),Z2049,Z2049⟩,(R u107 Z3041 107)⟩,⟨⟨Z192,Z5030,Z192,Z192⟩,⟨Z1401,(R (R Z6098 u64 64) u70 70),Z1401,Z1401⟩,⟨(R u107 Z2227 107),(R (R Z7363 u16 16) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3465⟩,⟨⟨(R u78 Z486 78),(R (R Z5305 u62 62) u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1590,(R Z6805 u64 64),Z1590,Z1590⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7533,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3760⟩,⟨⟨(R Z772 u80 80),(R Z5572 u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1838,(R Z6965 u70 70),Z1838,Z1838⟩,⟨Z2652,(R Z7793 u64 64),Z2652,Z2652⟩,(R (R Z4412 u87 87) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4881 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1162,(R (R Z5821 u62 62) u126 126),Z1162,Z1162⟩,⟨(R u120 Z2078 120),Z7239,(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R u109 Z3151 109)⟩,⟨⟨Z270,(R Z5194 u87 87),Z270,Z270⟩,⟨Z1468,(R (R (R Z6291 u16 16) u64 64) u80 80),Z1468,Z1468⟩,⟨(R u43 Z2245 43),(R (R Z7386 u16 16) u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3569⟩,⟨⟨(R u107 Z554 107),(R (R Z5406 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1647 u24 24) u28 28) u64 64),(R Z6855 u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64)⟩,⟨(R Z2485 u80 80),Z7601,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3830⟩,⟨⟨(R Z931 u90 90),Z5664,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1875,(R Z7004 u70 70),Z1875,Z1875⟩,⟨(R u120 Z2772 120),(R Z7850 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z4592⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4935 u62 62) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u26 Z1258 26),(R (R Z5855 u62 62) u126 126),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u120 Z2095 120),(R (R Z7301 u16 16) u80 80),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R u120 Z3298 120)⟩,⟨⟨Z335,Z5247,Z335,Z335⟩,⟨Z1514,Z6630,Z1514,Z1514⟩,⟨(R u45 Z2300 45),Z7420,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3632⟩,⟨⟨(R Z613 u80 80),(R (R Z5501 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6897 u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),Z7701,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3885⟩,⟨⟨Z999,(R (R Z5707 u62 62) u126 126),Z999,Z999⟩,⟨(R u109 Z1936 109),(R (R Z7059 u16 16) u80 80),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u120 Z2877 120),(R (R Z4704 u62 62) u126 126)⟩⟩,⟨⟨⟨Z160,Z4994,Z160,Z160⟩,⟨(R u26 Z1326 26),(R (R (R Z6037 u16 16) u70 70) u80 80),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2202,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2202,Z2202⟩,Z3388⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5272,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1574,(R Z6763 u64 64),Z1574,Z1574⟩,⟨(R u109 Z2324 109),Z7464,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3696⟩,⟨⟨(R u78 Z703 78),(R Z5543 u87 87),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1775,(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),Z1775,Z1775⟩,⟨(R u113 Z2557 113),(R Z7759 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4206⟩,⟨⟨Z1067,(R Z5751 u124 124),Z1067,Z1067⟩,⟨(R Z1993 u70 70),(R Z7135 u28 28),(R Z1993 u70 70),(R Z1993 u70 70)⟩,Z2946,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4847 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1125 88),(R (R Z5781 u62 62) u126 126),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2054,(R (R Z7182 u16 16) u80 80),Z2054,Z2054⟩,(R Z3073 u64 64)⟩,⟨⟨(R u1 Z200 1),Z5035,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1412,Z6218,Z1412,Z1412⟩,⟨(R u107 Z2232 107),(R (R (R Z7369 u16 16) u64 64) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3491⟩,⟨⟨Z500,(R (R Z5312 u62 62) u126 126),Z500,Z500⟩,⟨Z1601,Z6813,Z1601,Z1601⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7560 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3764⟩,⟨⟨Z776,(R (R (R Z5579 u62 62) u87 87) u126 126),Z776,Z776⟩,⟨Z1847,(R (R Z6970 u64 64) u70 70),Z1847,Z1847⟩,⟨(R u49 Z2694 49),Z7798,(R u49 Z2694 49),(R u49 Z2694 49)⟩,(R (R (R Z4416 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4901 u62 62) u124 124) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1239 88),Z5831,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2082,(R Z7255 u28 28),Z2082,Z2082⟩,(R Z3234 u64 64)⟩,⟨⟨Z300,Z5207,Z300,Z300⟩,⟨Z1489,(R Z6346 u64 64),Z1489,Z1489⟩,⟨(R u43 Z2249 43),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3575⟩,⟨⟨Z565,(R (R Z5417 u62 62) u126 126),Z565,Z565⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64),Z6865,(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2507 113),Z7613,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3860⟩,⟨⟨Z941,(R (R Z5678 u62 62) u126 126),Z941,Z941⟩,⟨Z1886,(R Z7012 u70 70),Z1886,Z1886⟩,Z2807,Z4626⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4964 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1302 u90 90),(R (R Z5862 u62 62) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7307 u16 16) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z348,(R Z5255 u124 124),Z348,Z348⟩,⟨Z1518,(R Z6670 u64 64),Z1518,Z1518⟩,⟨(R u45 Z2309 45),Z7442,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3649⟩,⟨⟨(R Z617 u80 80),(R Z5521 u87 87),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6916 u64 64) u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2526 49),(R Z7711 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z4004⟩,⟨⟨(R u88 Z1020 88),Z5719,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1955,Z7073,Z1955,Z1955⟩,(R u120 (R u88 Z2882 88) 120),(R Z4728 u124 124)⟩⟩,⟨⟨⟨Z172,Z5006,Z172,Z172⟩,⟨(R (R u26 Z1333 26) u28 28),(R Z6058 u70 70),(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨(R u43 Z2211 43),(R (R Z7351 u16 16) u80 80),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3401⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z5283 u62 62) u126 126),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1578,(R (R (R Z6769 u16 16) u28 28) u80 80),Z1578,Z1578⟩,⟨(R u109 Z2328 109),Z7475,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3713⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R (R Z5549 u62 62) u87 87) u126 126),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1781,(R Z6938 u70 70),Z1781,Z1781⟩,⟨(R u49 Z2579 49),(R (R Z7767 u28 28) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z4244 u124 124)⟩,⟨⟨(R Z1091 u87 87),(R Z5758 u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2006,Z7148,Z2006,Z2006⟩,(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z4785 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4859,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1132 88),Z5790,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2062,Z7191,Z2062,Z2062⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u65 Z233 65),(R Z5044 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1456,(R (R (R Z6253 u16 16) u28 28) u80 80),Z1456,Z1456⟩,⟨(R u107 Z2237 107),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3500⟩,⟨⟨(R u43 Z519 43),Z5373,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1608,(R Z6844 u28 28),Z1608,Z1608⟩,⟨(R Z2456 u64 64),(R Z7588 u28 28),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3794⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5653,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1856,(R (R Z6994 u28 28) u70 70),Z1856,Z1856⟩,⟨(R u113 Z2720 113),(R Z7829 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4496⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4923 u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1244 88),Z5838,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2086,(R Z7282 u64 64),Z2086,Z2086⟩,Z3239⟩,⟨⟨Z314,(R Z5225 u87 87),Z314,Z314⟩,⟨Z1496,Z6518,Z1496,Z1496⟩,⟨(R u107 Z2269 107),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3613⟩,⟨⟨(R Z589 u28 28),(R (R Z5462 u62 62) u126 126),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u88 Z1656 88),(R Z6882 u64 64),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u113 Z2511 113),Z7624,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3866⟩,⟨⟨Z982,Z5693,Z982,Z982⟩,⟨Z1890,(R Z7023 u70 70),Z1890,Z1890⟩,(R u120 Z2819 120),(R (R Z4644 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4971 u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u26 Z1312 26),(R (R (R Z5872 u62 62) u124 124) u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7321 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3327⟩,⟨⟨(R Z352 u87 87),Z5262,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u26 Z1524 26),Z6694,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2313 109),(R Z7451 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3656⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z5530 u62 62) u87 87) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1754,(R (R (R (R Z6922 u16 16) u28 28) u70 70) u80 80),Z1754,Z1754⟩,⟨(R u49 Z2532 49),(R Z7737 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4092⟩,⟨⟨Z1029,(R Z5735 u124 124),Z1029,Z1029⟩,⟨Z1964,Z7079,Z1964,Z1964⟩,(R u120 (R u88 Z2886 88) 120),(R Z4737 u87 87)⟩⟩,⟨⟨⟨Z184,Z5011,Z184,Z184⟩,⟨Z1387,(R Z6070 u70 70),Z1387,Z1387⟩,⟨(R u43 Z2217 43),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3434⟩,⟨⟨(R u65 Z446 65),(R (R Z5290 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1582,(R (R Z6775 u16 16) u80 80),Z1582,Z1582⟩,⟨(R u45 Z2334 45),(R Z7482 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3721⟩,⟨⟨Z724,(R Z5558 u87 87),Z724,Z724⟩,⟨Z1807,(R Z6943 u70 70),Z1807,Z1807⟩,⟨(R u113 Z2616 113),(R Z7775 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4316 u87 87)⟩,⟨⟨Z1100,(R Z5765 u124 124),Z1100,Z1100⟩,⟨Z2021,(R Z7162 u64 64),Z2021,Z2021⟩,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z4797 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4866 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1146 u70 70),(R (R (R Z5814 u62 62) u124 124) u126 126),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z2074 u56 56),(R Z7201 u64 64),(R Z2074 u56 56),(R Z2074 u56 56)⟩,(R u109 Z3143 109)⟩,⟨⟨Z251,(R (R Z5049 u62 62) u126 126),Z251,Z251⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z6278 u16 16) u80 80),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2241 107),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3521⟩,⟨⟨(R u107 Z545 107),(R (R Z5388 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1617,Z6849,Z1617,Z1617⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7593 u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3813⟩,⟨⟨Z883,(R Z5660 u124 124),Z883,Z883⟩,⟨Z1864,(R (R Z6999 u28 28) u70 70),Z1864,Z1864⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z7839 u64 64),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,(R (R Z4546 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4929,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R Z1248 u87 87) 88),(R (R (R Z5850 u62 62) u124 124) u126 126),(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨(R u120 Z2091 120),(R (R Z7294 u16 16) u80 80),(R u120 Z2091 120),(R u120 Z2091 120)⟩,Z3260⟩,⟨⟨Z323,(R Z5230 u87 87),Z323,Z323⟩,⟨Z1501,(R Z6542 u28 28),Z1501,Z1501⟩,⟨(R u107 Z2275 107),Z7414,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3617⟩,⟨⟨Z606,(R (R Z5486 u62 62) u126 126),Z606,Z606⟩,⟨Z1664,(R Z6892 u70 70),Z1664,Z1664⟩,⟨(R u113 Z2516 113),(R Z7688 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3881⟩,⟨⟨(R Z988 u87 87),(R (R Z5700 u62 62) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 Z1918 109),(R Z7028 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u120 Z2871 120),(R (R Z4688 u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4977 u62 62) u87 87) u126 126),Z141,Z141⟩,⟨(R u26 Z1316 26),Z6014,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2177,(R (R Z7326 u16 16) u80 80),Z2177,Z2177⟩,Z3357⟩,⟨⟨Z360,Z5267,Z360,Z360⟩,⟨(R u78 Z1559 78),(R Z6724 u70 70),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2317 109),Z7456,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3680⟩,⟨⟨(R u109 Z659 109),(R Z5537 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1769,(R (R (R Z6926 u16 16) u70 70) u80 80),Z1769,Z1769⟩,⟨(R u113 Z2553 113),(R (R Z7747 u28 28) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z4118⟩,⟨⟨Z1044,Z5742,Z1044,Z1044⟩,⟨Z1986,Z7101,Z1986,Z1986⟩,(R u113 Z2928 113),(R Z4748 u124 124)⟩⟩,⟨⟨⟨Z188,Z5021,Z188,Z188⟩,⟨Z1393,(R Z6082 u70 70),Z1393,Z1393⟩,⟨(R u43 Z2223 43),(R (R (R Z7359 u16 16) u28 28) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3460⟩,⟨⟨Z463,(R (R Z5296 u62 62) u126 126),Z463,Z463⟩,⟨Z1586,Z6786,Z1586,Z1586⟩,⟨(R u109 Z2360 109),(R Z7491 u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3735⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5564 u62 62) u87 87) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1827 107),(R (R Z6958 u64 64) u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2636,Z7782,Z2636,Z2636⟩,(R Z4374 u87 87)⟩,⟨⟨Z1104,Z5769,Z1104,Z1104⟩,⟨Z2044,(R Z7169 u64 64),Z2044,Z2044⟩,(R u43 Z3009 43),(R Z4815 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4838,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1115,(R (R Z5777 u62 62) u126 126),Z1115,Z1115⟩,⟨Z2050,(R (R (R Z7178 u16 16) u28 28) u80 80),Z2050,Z2050⟩,(R u107 Z3044 107)⟩,⟨⟨Z193,Z5031,Z193,Z193⟩,⟨Z1407,(R Z6166 u64 64),Z1407,Z1407⟩,⟨(R u107 Z2228 107),(R (R Z7364 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3467⟩,⟨⟨(R u78 Z492 78),Z5306,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1591,(R Z6808 u28 28),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7536,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3761⟩,⟨⟨(R Z773 u80 80),(R (R Z5574 u87 87) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1840,(R Z6966 u70 70),Z1840,Z1840⟩,⟨(R u120 Z2673 120),(R Z7795 u64 64),(R u120 Z2673 120),(R u120 Z2673 120)⟩,(R (R (R Z4413 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4887 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1163,(R (R Z5826 u62 62) u126 126),Z1163,Z1163⟩,⟨Z2079,Z7246,Z2079,Z2079⟩,(R Z3153 u126 126)⟩,⟨⟨(R Z271 u14 14),Z5199,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1471,(R Z6310 u28 28),Z1471,Z1471⟩,⟨(R u43 Z2246 43),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3570⟩,⟨⟨(R u107 Z556 107),(R (R Z5410 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z6856,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R Z2486 u80 80),(R Z7604 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3854⟩,⟨⟨Z932,Z5666,Z932,Z932⟩,⟨Z1876,(R Z7005 u70 70),Z1876,Z1876⟩,⟨(R u120 Z2776 120),(R Z7851 u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z4596⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4936,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1270,Z5856,Z1270,Z1270⟩,⟨Z2097,(R (R Z7303 u16 16) u80 80),Z2097,Z2097⟩,(R u120 Z3299 120)⟩,⟨⟨Z341,Z5248,Z341,Z341⟩,⟨Z1515,Z6638,Z1515,Z1515⟩,⟨(R u45 Z2301 45),(R Z7422 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3633⟩,⟨⟨(R Z614 u80 80),(R (R (R Z5506 u62 62) u124 124) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6898 u70 70),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2523 49),Z7703,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3886⟩,⟨⟨Z1005,Z5709,Z1005,Z1005⟩,⟨Z1939,(R (R Z7062 u16 16) u80 80),Z1939,Z1939⟩,(R u120 (R u88 Z2879 88) 120),Z4708⟩⟩,⟨⟨⟨Z161,(R Z4999 u124 124),Z161,Z161⟩,⟨(R u26 Z1327 26),(R (R (R Z6038 u16 16) u70 70) u80 80),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2203,(R (R (R Z7343 u16 16) u28 28) u80 80),Z2203,Z2203⟩,Z3392⟩,⟨⟨(R u88 Z385 88),(R (R Z5275 u62 62) u126 126),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1575,(R (R Z6765 u16 16) u80 80),Z1575,Z1575⟩,⟨(R u109 Z2325 109),Z7468,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3707⟩,⟨⟨(R u78 Z716 78),(R Z5544 u87 87),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1778,(R Z6933 u70 70),Z1778,Z1778⟩,⟨(R u113 Z2558 113),(R (R Z7762 u28 28) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4208⟩,⟨⟨Z1076,(R (R Z5752 u62 62) u126 126),Z1076,Z1076⟩,⟨(R Z1994 u70 70),(R (R Z7136 u28 28) u64 64),(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R u26 Z2950 26),Z4779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4850,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1126,(R (R (R Z5786 u62 62) u124 124) u126 126),Z1126,Z1126⟩,⟨Z2056,(R (R Z7184 u16 16) u80 80),Z2056,Z2056⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u1 Z206 1),(R Z5039 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1444,Z6227,Z1444,Z1444⟩,⟨(R u107 Z2233 107),(R (R Z7370 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3495⟩,⟨⟨(R u78 Z503 78),(R (R Z5325 u62 62) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1602,Z6837,Z1602,Z1602⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7565 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3765⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R Z5584 u62 62) u87 87) u124 124) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1849,(R (R Z6982 u28 28) u70 70),Z1849,Z1849⟩,⟨(R u113 Z2714 113),Z7803,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4420 u87 87)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4902 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R (R Z5835 u62 62) u124 124) u126 126),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R u120 Z2083 120),(R (R Z7256 u28 28) u64 64),(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R Z3235 u64 64)⟩,⟨⟨Z308,(R (R Z5220 u62 62) u126 126),Z308,Z308⟩,⟨Z1490,(R Z6348 u64 64),Z1490,Z1490⟩,⟨(R u43 Z2250 43),(R (R Z7392 u16 16) u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3578⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (R Z5429 u62 62) u87 87) u126 126),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1652,(R Z6873 u64 64),Z1652,Z1652⟩,⟨(R u113 Z2508 113),Z7618,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3861⟩,⟨⟨Z959,Z5682,Z959,Z959⟩,⟨Z1887,(R (R Z7015 u64 64) u70 70),Z1887,Z1887⟩,(R Z2810 u56 56),Z4628⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4968 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1304 u90 90),(R (R (R Z5866 u62 62) u124 124) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7314 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3317⟩,⟨⟨(R Z349 u87 87),(R (R Z5256 u62 62) u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1519,Z6674,Z1519,Z1519⟩,⟨(R u45 Z2310 45),(R Z7443 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3652⟩,⟨⟨Z618,(R Z5522 u87 87),Z618,Z618⟩,⟨Z1731,(R (R (R Z6917 u16 16) u70 70) u80 80),Z1731,Z1731⟩,⟨(R u49 Z2528 49),(R Z7732 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R (R Z4044 u62 62) u126 126)⟩,⟨⟨(R u88 Z1026 88),(R (R Z5723 u62 62) u126 126),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1956,Z7076,Z1956,Z1956⟩,(R u120 Z2883 120),(R (R Z4730 u62 62) u126 126)⟩⟩,⟨⟨⟨Z175,Z5007,Z175,Z175⟩,⟨Z1360,(R (R Z6062 u28 28) u70 70),Z1360,Z1360⟩,⟨(R u43 Z2212 43),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3403⟩,⟨⟨Z429,Z5284,Z429,Z429⟩,⟨Z1579,(R (R Z6770 u16 16) u80 80),Z1579,Z1579⟩,⟨Z2329,Z7476,Z2329,Z2329⟩,Z3715⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R Z5550 u87 87),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1782,(R Z6940 u70 70),Z1782,Z1782⟩,⟨(R u49 Z2588 49),(R (R Z7768 u28 28) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R (R Z4246 u62 62) u126 126)⟩,⟨⟨Z1093,(R (R Z5759 u62 62) u126 126),Z1093,Z1093⟩,⟨Z2017,(R Z7151 u64 64),Z2017,Z2017⟩,(R (R (R Z2995 u90 90) u124 124) u126 126),Z4789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1134 88),(R (R Z5794 u62 62) u126 126),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2064,(R Z7192 u28 28),Z2064,Z2064⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u65 Z237 65),(R (R Z5045 u62 62) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1460 u90 90),(R (R (R Z6255 u16 16) u28 28) u80 80),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2238 107),(R (R Z7377 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3505⟩,⟨⟨(R u43 Z522 43),(R (R Z5380 u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1610,(R Z6845 u28 28),Z1610,Z1610⟩,⟨(R Z2457 u16 16),(R Z7590 u28 28),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3799⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5656,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1859,(R (R Z6995 u28 28) u70 70),Z1859,Z1859⟩,⟨(R u113 Z2725 113),(R Z7831 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R (R Z4506 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4925,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u120 (R u88 Z1245 88) 120),(R (R Z5841 u62 62) u126 126),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R u120 Z2087 120),(R Z7286 u64 64),(R u120 Z2087 120),(R u120 Z2087 120)⟩,Z3241⟩,⟨⟨Z318,(R Z5226 u87 87),Z318,Z318⟩,⟨Z1497,(R Z6532 u64 64),Z1497,Z1497⟩,⟨(R u107 Z2270 107),Z7402,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3614⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5471 u62 62) u126 126),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1658,(R (R (R Z6885 u16 16) u70 70) u80 80),Z1658,Z1658⟩,⟨(R u113 Z2512 113),(R Z7626 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3868⟩,⟨⟨(R Z983 u87 87),(R (R Z5696 u62 62) u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u45 Z1892 45),(R Z7024 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u120 Z2821 120),(R (R Z4668 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4972 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1313 26),(R Z5954 u70 70),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2155,(R (R (R Z7322 u16 16) u28 28) u80 80),Z2155,Z2155⟩,Z3328⟩,⟨⟨Z353,Z5263,Z353,Z353⟩,⟨(R u26 Z1530 26),(R Z6698 u64 64),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2314 109),(R (R Z7452 u28 28) u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3660⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5531 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1755,(R (R (R Z6923 u16 16) u70 70) u80 80),Z1755,Z1755⟩,⟨(R u113 Z2550 113),(R Z7739 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z4112 u124 124)⟩,⟨⟨Z1030,Z5738,Z1030,Z1030⟩,⟨Z1965,(R Z7081 u64 64),Z1965,Z1965⟩,(R u120 Z2887 120),Z4739⟩⟩,⟨⟨⟨Z185,Z5013,Z185,Z185⟩,⟨Z1388,(R Z6072 u70 70),Z1388,Z1388⟩,⟨(R u43 Z2218 43),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3436⟩,⟨⟨(R u65 Z449 65),Z5291,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1583,(R (R Z6776 u16 16) u80 80),Z1583,Z1583⟩,⟨(R u109 Z2356 109),Z7483,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3722⟩,⟨⟨(R Z746 u16 16),(R Z5559 u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1815 107),(R (R Z6945 u64 64) u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2617 113),Z7776,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4360 u124 124)⟩,⟨⟨Z1101,(R (R Z5766 u62 62) u126 126),Z1101,Z1101⟩,⟨Z2022,Z7163,Z2022,Z2022⟩,Z2999,Z4798⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4867,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1159,(R Z5815 u124 124),Z1159,Z1159⟩,⟨(R Z2075 u56 56),(R Z7217 u28 28),(R Z2075 u56 56),(R Z2075 u56 56)⟩,(R u109 Z3145 109)⟩,⟨⟨Z263,(R (R (R Z5054 u62 62) u124 124) u126 126),Z263,Z263⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z6286 u16 16) u80 80),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨Z2242,(R (R Z7383 u16 16) u80 80),Z2242,Z2242⟩,Z3524⟩,⟨⟨(R u107 Z547 107),Z5392,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1619 u87 87),Z6850,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2482,(R Z7595 u28 28),Z2482,Z2482⟩,Z3816⟩,⟨⟨(R u26 Z894 26),(R (R Z5661 u62 62) u126 126),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1867,(R (R (R Z7000 u28 28) u64 64) u70 70),Z1867,Z1867⟩,⟨(R Z2757 u56 56),Z7843,(R Z2757 u56 56),(R Z2757 u56 56)⟩,(R (R Z4548 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4930,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1254,(R Z5851 u124 124),Z1254,Z1254⟩,⟨(R u120 Z2092 120),(R (R Z7296 u16 16) u80 80),(R u120 Z2092 120),(R u120 Z2092 120)⟩,Z3261⟩,⟨⟨Z328,(R (R Z5232 u87 87) u124 124),Z328,Z328⟩,⟨Z1506,(R Z6550 u28 28),Z1506,Z1506⟩,⟨(R u107 Z2277 107),Z7415,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3618⟩,⟨⟨Z607,(R Z5491 u124 124),Z607,Z607⟩,⟨(R u88 Z1666 88),(R Z6893 u70 70),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R u113 Z2517 113),(R Z7693 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3882⟩,⟨⟨Z989,Z5701,Z989,Z989⟩,⟨(R u109 Z1925 109),(R (R Z7030 u64 64) u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u120 Z2874 120),(R (R Z4701 u62 62) u126 126)⟩⟩,⟨⟨⟨Z146,(R Z4978 u87 87),Z146,Z146⟩,⟨(R u26 Z1317 26),(R Z6026 u64 64),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2178,(R (R Z7327 u16 16) u80 80),Z2178,Z2178⟩,Z3375⟩,⟨⟨Z366,Z5269,Z366,Z366⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z6730 u64 64) u70 70),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2321 109),Z7457,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3683⟩,⟨⟨(R u109 Z660 109),(R (R Z5539 u87 87) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1771,(R (R (R Z6927 u16 16) u70 70) u80 80),Z1771,Z1771⟩,⟨(R u113 Z2554 113),(R Z7750 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4120⟩,⟨⟨Z1045,(R (R Z5745 u62 62) u126 126),Z1045,Z1045⟩,⟨Z1990,Z7102,Z1990,Z1990⟩,(R u113 Z2934 113),(R (R Z4749 u62 62) u126 126)⟩⟩,⟨⟨⟨Z189,Z5023,Z189,Z189⟩,⟨Z1394,(R Z6086 u70 70),Z1394,Z1394⟩,⟨(R u43 Z2224 43),(R (R (R Z7360 u16 16) u28 28) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3462⟩,⟨⟨(R u26 Z469 26),Z5297,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1587,Z6788,Z1587,Z1587⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7522 u28 28),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3756⟩,⟨⟨Z750,(R Z5567 u87 87),Z750,Z750⟩,⟨(R u107 Z1828 107),(R (R Z6961 u28 28) u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2642,Z7783,Z2642,Z2642⟩,(R Z4376 u87 87)⟩,⟨⟨Z1105,(R Z5771 u124 124),Z1105,Z1105⟩,⟨Z2046,(R Z7172 u64 64),Z2046,Z2046⟩,(R u43 Z3015 43),(R Z4816 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4842,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1122 88),Z5778,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2051,(R (R Z7179 u16 16) u80 80),Z2051,Z2051⟩,(R u107 Z3045 107)⟩,⟨⟨Z194,(R Z5033 u124 124),Z194,Z194⟩,⟨Z1408,(R Z6168 u64 64),Z1408,Z1408⟩,⟨(R u107 Z2229 107),(R (R Z7366 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3488⟩,⟨⟨(R u78 Z496 78),(R (R (R Z5310 u62 62) u124 124) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1592,Z6811,Z1592,Z1592⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7538 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3762⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5575 u62 62) u87 87) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1841,(R Z6967 u70 70),Z1841,Z1841⟩,⟨(R u49 Z2682 49),(R Z7796 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R (R Z4414 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨Z35,(R (R Z4892 u62 62) u126 126),Z35,Z35⟩,⟨Z1164,(R Z5829 u124 124),Z1164,Z1164⟩,⟨Z2080,(R Z7248 u28 28),Z2080,Z2080⟩,Z3211⟩,⟨⟨(R Z272 u14 14),Z5201,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1477,Z6316,Z1477,Z1477⟩,⟨(R u43 Z2247 43),(R (R Z7388 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3572⟩,⟨⟨(R u107 Z557 107),Z5411,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z6858,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),Z7608,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3858⟩,⟨⟨(R Z933 u90 90),(R Z5669 u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1884,(R Z7006 u70 70),Z1884,Z1884⟩,(R Z2785 u126 126),(R (R Z4616 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4950 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1293,(R (R (R Z5860 u62 62) u124 124) u126 126),Z1293,Z1293⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7305 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3300⟩,⟨⟨Z344,Z5252,Z344,Z344⟩,⟨Z1516,(R Z6650 u64 64),Z1516,Z1516⟩,⟨(R u45 Z2305 45),(R Z7434 u28 28),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3635⟩,⟨⟨Z615,(R Z5507 u124 124),Z615,Z615⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6900 u64 64) u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2524 49),(R Z7704 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3992⟩,⟨⟨(R u88 Z1016 88),(R (R Z5715 u62 62) u126 126),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1943,(R (R Z7066 u16 16) u80 80),Z1943,Z1943⟩,(R u120 Z2880 120),(R (R (R Z4722 u62 62) u124 124) u126 126)⟩⟩,⟨⟨⟨Z164,(R (R Z5000 u62 62) u126 126),Z164,Z164⟩,⟨(R (R u26 Z1330 26) u28 28),(R Z6044 u70 70),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨Z2204,(R (R Z7344 u16 16) u80 80),Z2204,Z2204⟩,Z3395⟩,⟨⟨Z386,Z5276,Z386,Z386⟩,⟨Z1576,(R (R Z6766 u16 16) u80 80),Z1576,Z1576⟩,⟨(R u109 Z2326 109),Z7469,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3708⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R Z5545 u87 87),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1779,(R (R Z6936 u28 28) u70 70),Z1779,Z1779⟩,⟨Z2575,(R Z7764 u28 28),Z2575,Z2575⟩,Z4224⟩,⟨⟨(R Z1089 u87 87),Z5753,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z1995 u70 70),Z7141,(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R u26 Z2962 26),(R (R Z4782 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4853,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1128,(R Z5787 u124 124),Z1128,Z1128⟩,⟨Z2058,(R (R Z7186 u16 16) u80 80),Z2058,Z2058⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u65 Z231 65),(R (R Z5040 u62 62) u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1445,(R Z6232 u64 64),Z1445,Z1445⟩,⟨(R u107 Z2234 107),(R (R Z7371 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3496⟩,⟨⟨(R Z509 u90 90),(R Z5330 u87 87),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1604,(R Z6840 u28 28),Z1604,Z1604⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7578 u28 28),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3773⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5585 u87 87) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1850,(R (R Z6992 u28 28) u70 70),Z1850,Z1850⟩,⟨(R u113 Z2718 113),(R Z7817 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4470⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4903 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R Z5836 u124 124),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z2084,Z7263,Z2084,Z2084⟩,(R Z3236 u64 64)⟩,⟨⟨Z309,(R Z5223 u87 87),Z309,Z309⟩,⟨Z1493,Z6386,Z1493,Z1493⟩,⟨(R u43 Z2251 43),(R (R Z7393 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3589⟩,⟨⟨(R Z587 u16 16),Z5448,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u88 Z1653 88),(R Z6877 u64 64),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2509 113),Z7620,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3863⟩,⟨⟨Z960,(R (R Z5685 u62 62) u126 126),Z960,Z960⟩,⟨Z1888,(R (R Z7021 u64 64) u70 70),Z1888,Z1888⟩,(R u120 Z2816 120),Z4632⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4969 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1305 u90 90),(R Z5867 u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7316 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3319⟩,⟨⟨(R Z350 u87 87),Z5257,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u26 Z1520 26),(R Z6686 u64 64),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2311 45),(R Z7444 u28 28),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3653⟩,⟨⟨(R u45 Z634 45),(R Z5525 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1742,(R (R (R Z6918 u16 16) u70 70) u80 80),Z1742,Z1742⟩,⟨(R u49 Z2529 49),(R Z7733 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z4056⟩,⟨⟨(R u88 Z1027 88),(R (R Z5730 u62 62) u126 126),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1959,Z7077,Z1959,Z1959⟩,(R u120 (R u88 Z2884 88) 120),(R (R Z4732 u62 62) u126 126)⟩⟩,⟨⟨⟨Z176,(R Z5009 u124 124),Z176,Z176⟩,⟨Z1371,(R (R Z6064 u28 28) u70 70),Z1371,Z1371⟩,⟨(R u43 Z2213 43),(R (R (R Z7353 u16 16) u28 28) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3432⟩,⟨⟨(R u65 Z434 65),Z5285,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1580,(R (R Z6772 u16 16) u80 80),Z1580,Z1580⟩,⟨(R u45 Z2330 45),Z7479,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3716⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z5556 u87 87) u124 124),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1784,(R Z6941 u70 70),Z1784,Z1784⟩,⟨(R u113 Z2605 113),Z7772,(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R Z4248 u62 62) u126 126)⟩,⟨⟨(R Z1094 u87 87),Z5761,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2018,Z7158,Z2018,Z2018⟩,(R (R Z2996 u90 90) u124 124),Z4790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4863,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1136 88),(R (R Z5805 u62 62) u126 126),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2067,Z7193,Z2067,Z2067⟩,Z3105⟩,⟨⟨(R u65 Z239 65),Z5046,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R (R Z6256 u16 16) u28 28) u80 80),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2239 107),(R (R Z7379 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3506⟩,⟨⟨(R u43 Z531 43),Z5384,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1611,(R Z6846 u28 28),Z1611,Z1611⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7591 u28 28),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3800⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5657,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1862,(R (R Z6996 u28 28) u70 70),Z1862,Z1862⟩,⟨(R u113 Z2726 113),Z7834,(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R (R Z4508 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4927,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u120 (R u88 Z1246 88) 120),(R Z5844 u124 124),(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨(R u120 Z2089 120),(R Z7289 u64 64),(R u120 Z2089 120),(R u120 Z2089 120)⟩,Z3246⟩,⟨⟨Z320,(R Z5227 u87 87),Z320,Z320⟩,⟨Z1498,(R Z6534 u28 28),Z1498,Z1498⟩,⟨(R u107 Z2272 107),(R Z7410 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3615⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5478 u124 124),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u88 Z1660 88),(R Z6886 u70 70),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u113 Z2513 113),Z7627,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3875⟩,⟨⟨(R Z984 u87 87),Z5697,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u45 Z1904 45),(R (R Z7026 u64 64) u70 70),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u120 Z2868 120),(R Z4684 u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4974 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1314 26),(R Z5956 u70 70),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2175,(R (R Z7323 u16 16) u80 80),Z2175,Z2175⟩,Z3339⟩,⟨⟨Z354,(R Z5265 u124 124),Z354,Z354⟩,⟨(R u78 Z1548 78),(R (R (R Z6715 u16 16) u70 70) u80 80),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2315 109),Z7453,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3672⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5532 u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1756,(R (R (R Z6924 u16 16) u70 70) u80 80),Z1756,Z1756⟩,⟨(R u113 Z2551 113),(R (R Z7740 u28 28) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R (R Z4114 u62 62) u126 126)⟩,⟨⟨Z1031,(R Z5740 u124 124),Z1031,Z1031⟩,⟨Z1975,Z7090,Z1975,Z1975⟩,(R u113 Z2921 113),Z4740⟩⟩,⟨⟨⟨Z186,(R Z5018 u124 124),Z186,Z186⟩,⟨Z1390,(R Z6074 u70 70),Z1390,Z1390⟩,⟨(R u43 Z2221 43),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3437⟩,⟨⟨Z459,Z5292,Z459,Z459⟩,⟨Z1584,(R (R Z6777 u16 16) u80 80),Z1584,Z1584⟩,⟨(R u109 Z2357 109),(R Z7485 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3724⟩,⟨⟨(R Z747 u16 16),(R Z5561 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1818 107),(R (R Z6949 u28 28) u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2626,Z7777,Z2626,Z2626⟩,(R (R Z4362 u62 62) u126 126)⟩,⟨⟨Z1102,Z5767,Z1102,Z1102⟩,⟨Z2038,Z7164,Z2038,Z2038⟩,(R u43 Z3002 43),(R (R Z4811 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4874 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1160,(R (R Z5816 u62 62) u126 126),Z1160,Z1160⟩,⟨Z2076,(R Z7226 u64 64),Z2076,Z2076⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z268 u14 14),(R Z5055 u124 124),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1466,(R (R Z6288 u16 16) u80 80),Z1466,Z1466⟩,⟨(R u43 Z2243 43),(R (R Z7384 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3563⟩,⟨⟨(R u107 Z548 107),Z5398,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1622 u87 87),Z6851,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R Z2483 u80 80),(R (R Z7596 u28 28) u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3817⟩,⟨⟨Z906,Z5662,Z906,Z906⟩,⟨Z1870,(R Z7001 u70 70),Z1870,Z1870⟩,⟨(R Z2759 u62 62),(R Z7845 u64 64),(R Z2759 u62 62),(R Z2759 u62 62)⟩,(R (R Z4582 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4932,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1255 26),(R (R Z5852 u62 62) u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2093,(R (R (R Z7297 u16 16) u28 28) u80 80),Z2093,Z2093⟩,Z3262⟩,⟨⟨Z330,(R (R (R Z5233 u62 62) u87 87) u126 126),Z330,Z330⟩,⟨Z1507,(R Z6562 u28 28),Z1507,Z1507⟩,⟨(R u45 Z2297 45),Z7417,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3619⟩,⟨⟨Z611,(R (R Z5492 u62 62) u126 126),Z611,Z611⟩,⟨(R u88 Z1669 88),(R Z6895 u70 70),(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u113 Z2518 113),(R Z7695 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3883⟩,⟨⟨Z992,(R (R (R Z5705 u62 62) u124 124) u126 126),Z992,Z992⟩,⟨(R u109 Z1930 109),(R (R Z7033 u64 64) u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u120 (R u88 Z2875 88) 120),(R (R Z4702 u62 62) u126 126)⟩⟩,⟨⟨⟨Z158,Z4991,Z158,Z158⟩,⟨(R u26 Z1324 26),(R Z6028 u64 64),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2179,(R (R Z7328 u16 16) u80 80),Z2179,Z2179⟩,Z3378⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z5270,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1572,(R (R Z6732 u16 16) u80 80),Z1572,Z1572⟩,⟨(R u109 Z2322 109),Z7459,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3684⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5540 u62 62) u87 87) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1772,(R (R (R Z6928 u16 16) u70 70) u80 80),Z1772,Z1772⟩,⟨(R u113 Z2555 113),(R (R Z7753 u28 28) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4196⟩,⟨⟨Z1046,Z5746,Z1046,Z1046⟩,⟨(R Z1991 u70 70),Z7103,(R Z1991 u70 70),(R Z1991 u70 70)⟩,(R u113 Z2937 113),Z4750⟩⟩,⟨⟨⟨Z190,(R (R Z5027 u62 62) u126 126),Z190,Z190⟩,⟨Z1395,(R Z6088 u70 70),Z1395,Z1395⟩,⟨(R u43 Z2225 43),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3463⟩,⟨⟨(R u26 Z473 26),(R (R Z5301 u62 62) u126 126),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1588,(R Z6792 u64 64),Z1588,Z1588⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7527 u28 28),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3758⟩,⟨⟨Z761,(R (R Z5569 u87 87) u124 124),Z761,Z761⟩,⟨Z1833,(R Z6962 u70 70),Z1833,Z1833⟩,⟨Z2648,Z7787,Z2648,Z2648⟩,(R Z4378 u87 87)⟩,⟨⟨Z1112,(R (R Z5772 u62 62) u126 126),Z1112,Z1112⟩,⟨Z2047,(R (R Z7173 u16 16) u80 80),Z2047,Z2047⟩,(R u43 Z3018 43),(R (R Z4823 u87 87) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4844,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1123 88),(R Z5780 u124 124),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2053,(R (R Z7180 u16 16) u80 80),Z2053,Z2053⟩,(R Z3047 u124 124)⟩,⟨⟨(R u1 Z195 1),(R (R Z5034 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1411,(R Z6194 u28 28),Z1411,Z1411⟩,⟨(R u107 Z2230 107),(R (R Z7368 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3489⟩,⟨⟨(R u78 Z498 78),(R Z5311 u124 124),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1599,Z6812,Z1599,Z1599⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7551 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3763⟩,⟨⟨(R Z775 u80 80),(R (R Z5578 u87 87) u124 124),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1843,(R Z6968 u70 70),Z1843,Z1843⟩,⟨(R u49 Z2688 49),Z7797,(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R (R (R Z4415 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4896 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1167,(R (R Z5830 u62 62) u126 126),Z1167,Z1167⟩,⟨(R u120 Z2081 120),(R Z7253 u28 28),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z273 u14 14),(R (R Z5206 u62 62) u126 126),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1484,Z6336,Z1484,Z1484⟩,⟨(R u43 Z2248 43),(R (R Z7390 u16 16) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3574⟩,⟨⟨(R u107 Z558 107),(R (R (R Z5415 u62 62) u124 124) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),(R Z6862 u64 64),(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2506 113),Z7612,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3859⟩,⟨⟨(R Z934 u90 90),(R (R Z5670 u62 62) u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1885,(R (R Z7008 u64 64) u70 70),Z1885,Z1885⟩,Z2787,Z4624⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4963 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1301 u90 90),(R Z5861 u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u120 Z3310 120)⟩,⟨⟨(R Z347 u87 87),Z5253,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1517,Z6658,Z1517,Z1517⟩,⟨(R u45 Z2307 45),Z7435,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3641⟩,⟨⟨(R Z616 u80 80),(R (R Z5508 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6907 u28 28) u70 70),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2525 49),Z7708,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3996 u87 87)⟩,⟨⟨Z1017,Z5716,Z1017,Z1017⟩,⟨Z1949,(R (R (R Z7067 u16 16) u64 64) u80 80),Z1949,Z1949⟩,(R u120 (R u88 Z2881 88) 120),(R (R (R Z4724 u62 62) u124 124) u126 126)⟩⟩,⟨⟨⟨Z165,Z5001,Z165,Z165⟩,⟨(R (R u26 Z1331 26) u28 28),(R Z6046 u70 70),(R (R u26 Z1331 26) u28 28),(R (R u26 Z1331 26) u28 28)⟩,⟨Z2206,(R (R Z7347 u16 16) u80 80),Z2206,Z2206⟩,Z3399⟩,⟨⟨(R u88 Z398 88),(R Z5282 u124 124),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1577,(R (R Z6768 u16 16) u80 80),Z1577,Z1577⟩,⟨(R u109 Z2327 109),Z7474,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3712⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z5548 u87 87) u124 124),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1780,(R Z6937 u70 70),Z1780,Z1780⟩,⟨(R u49 Z2576 49),(R (R Z7765 u28 28) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4236⟩,⟨⟨(R Z1090 u87 87),Z5755,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1996,Z7146,Z1996,Z1996⟩,(R (R Z2993 u124 124) u126 126),Z4783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4857 u62 62) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1130,(R (R Z5788 u62 62) u126 126),Z1130,Z1130⟩,⟨Z2060,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2060,Z2060⟩,(R Z3076 u28 28)⟩,⟨⟨(R u65 Z232 65),Z5042,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1447,(R (R Z6242 u16 16) u80 80),Z1447,Z1447⟩,⟨(R u107 Z2236 107),(R (R Z7375 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3498⟩,⟨⟨Z512,(R Z5333 u87 87),Z512,Z512⟩,⟨Z1605,(R Z6843 u28 28),Z1605,Z1605⟩,⟨Z2435,Z7584,Z2435,Z2435⟩,Z3793⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5586 u62 62) u87 87) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1853,(R (R Z6993 u28 28) u70 70),Z1853,Z1853⟩,⟨(R u113 Z2719 113),(R Z7822 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4492⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4921,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u120 (R u88 Z1243 88) 120),(R (R Z5837 u62 62) u126 126),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨(R u120 Z2085 120),(R Z7277 u64 64),(R u120 Z2085 120),(R u120 Z2085 120)⟩,Z3237⟩,⟨⟨Z310,(R Z5224 u87 87),Z310,Z310⟩,⟨Z1494,(R Z6494 u28 28),Z1494,Z1494⟩,⟨(R u43 Z2252 43),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3591⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5452 u62 62) u126 126),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1655,(R Z6880 u64 64),Z1655,Z1655⟩,⟨(R u113 Z2510 113),Z7623,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3864⟩,⟨⟨Z971,Z5688,Z971,Z971⟩,⟨Z1889,(R Z7022 u70 70),Z1889,Z1889⟩,(R u120 Z2818 120),(R Z4640 u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4970 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1306,(R (R Z5868 u62 62) u126 126),Z1306,Z1306⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3325⟩,⟨⟨(R Z351 u87 87),Z5258,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1521,(R Z6688 u64 64),Z1521,Z1521⟩,⟨(R u45 Z2312 45),(R Z7449 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3654⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5527 u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1746,(R (R (R Z6919 u16 16) u70 70) u80 80),Z1746,Z1746⟩,⟨(R u49 Z2530 49),(R Z7734 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z4064⟩,⟨⟨(R u88 Z1028 88),Z5732,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1962,Z7078,Z1962,Z1962⟩,(R u120 (R u88 Z2885 88) 120),Z4734⟩⟩,⟨⟨⟨Z178,(R (R Z5010 u62 62) u126 126),Z178,Z178⟩,⟨(R Z1383 u28 28),(R Z6068 u70 70),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2214 43),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3433⟩,⟨⟨(R u65 Z440 65),Z5287,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1581,(R (R Z6773 u16 16) u80 80),Z1581,Z1581⟩,⟨(R u45 Z2331 45),Z7480,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3719⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R (R Z5557 u62 62) u87 87) u126 126),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u43 Z1789 43),(R Z6942 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2614 113),Z7774,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4252⟩,⟨⟨Z1095,Z5763,Z1095,Z1095⟩,⟨Z2020,Z7160,Z2020,Z2020⟩,(R (R Z2997 u90 90) u126 126),Z4792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4865 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1139,(R (R Z5809 u62 62) u126 126),Z1139,Z1139⟩,⟨(R Z2073 u56 56),Z7200,(R Z2073 u56 56),(R Z2073 u56 56)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z244 u70 70),(R Z5048 u124 124),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z6266 u16 16) u80 80),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2240 107),(R (R Z7381 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3517⟩,⟨⟨(R u107 Z542 107),Z5385,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1614,(R (R Z6847 u28 28) u64 64),Z1614,Z1614⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7592 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3810⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5658,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1863,(R (R Z6997 u28 28) u70 70),Z1863,Z1863⟩,⟨Z2734,(R Z7836 u64 64),Z2734,Z2734⟩,Z4536⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4928,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u120 (R u88 Z1247 88) 120),(R (R Z5845 u62 62) u126 126),(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨Z2090,(R Z7292 u64 64),Z2090,Z2090⟩,Z3258⟩,⟨⟨Z321,(R Z5229 u87 87),Z321,Z321⟩,⟨Z1500,(R Z6540 u28 28),Z1500,Z1500⟩,⟨(R u107 Z2273 107),(R Z7413 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3616⟩,⟨⟨Z605,(R (R Z5479 u62 62) u126 126),Z605,Z605⟩,⟨(R u88 Z1662 88),(R Z6888 u70 70),(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u113 Z2515 113),(R Z7629 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3880⟩,⟨⟨(R Z985 u87 87),(R Z5699 u124 124),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u45 Z1905 45),(R Z7027 u70 70),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u120 (R u88 Z2870 88) 120),(R (R Z4686 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4976 u87 87) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1315 26),(R Z5990 u28 28),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2176,(R (R Z7325 u16 16) u80 80),Z2176,Z2176⟩,Z3351⟩,⟨⟨Z357,(R (R Z5266 u62 62) u126 126),Z357,Z357⟩,⟨(R u78 Z1553 78),(R (R Z6721 u28 28) u70 70),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2316 109),Z7455,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3675⟩,⟨⟨(R u109 Z657 109),(R Z5533 u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1768,(R (R (R Z6925 u16 16) u70 70) u80 80),Z1768,Z1768⟩,⟨(R u113 Z2552 113),(R Z7746 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R (R Z4116 u62 62) u126 126)⟩,⟨⟨(R u88 Z1032 88),(R (R Z5741 u62 62) u126 126),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1980,(R Z7097 u28 28),Z1980,Z1980⟩,(R u113 Z2924 113),Z4744⟩⟩,⟨⟨⟨Z187,(R (R Z5019 u62 62) u126 126),Z187,Z187⟩,⟨Z1391,(R Z6078 u70 70),Z1391,Z1391⟩,⟨(R u43 Z2222 43),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3439⟩,⟨⟨(R u26 Z462 26),Z5293,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1585,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1585,Z1585⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7488 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3733⟩,⟨⟨(R Z748 u16 16),(R (R Z5563 u87 87) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1819 107),(R Z6950 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2628,(R Z7781 u64 64),Z2628,Z2628⟩,(R (R Z4364 u62 62) u126 126)⟩,⟨⟨Z1103,Z5768,Z1103,Z1103⟩,⟨Z2043,(R Z7166 u64 64),Z2043,Z2043⟩,(R u43 Z3005 43),(R Z4814 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1161,(R Z5820 u124 124),Z1161,Z1161⟩,⟨Z2077,(R Z7238 u28 28),Z2077,Z2077⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z269 u14 14),(R (R Z5056 u62 62) u126 126),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1467,(R (R (R Z6289 u16 16) u64 64) u80 80),Z1467,Z1467⟩,⟨(R u43 Z2244 43),(R (R Z7385 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3564⟩,⟨⟨(R u107 Z551 107),Z5403,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1625,Z6853,Z1625,Z1625⟩,⟨(R Z2484 u80 80),Z7597,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3825⟩,⟨⟨(R Z930 u90 90),Z5663,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1874,(R Z7003 u70 70),Z1874,Z1874⟩,⟨(R u120 Z2763 120),(R Z7847 u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩,(R (R Z4584 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4934 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u26 Z1257 26),(R Z5854 u124 124),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R u120 Z2094 120),(R (R Z7298 u16 16) u80 80),(R u120 Z2094 120),(R u120 Z2094 120)⟩,Z3263⟩,⟨⟨Z331,(R Z5234 u87 87),Z331,Z331⟩,⟨Z1513,Z6588,Z1513,Z1513⟩,⟨(R u45 Z2299 45),Z7419,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3620⟩,⟨⟨(R Z612 u80 80),(R (R Z5497 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1674 u80 80),(R Z6896 u70 70),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2519 113),(R (R Z7696 u28 28) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3884⟩,⟨⟨Z993,(R Z5706 u124 124),Z993,Z993⟩,⟨(R u109 Z1931 109),(R (R Z7035 u64 64) u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u120 (R u88 Z2876 88) 120),(R (R Z4703 u62 62) u126 126)⟩⟩,⟨⟨⟨Z159,Z4992,Z159,Z159⟩,⟨(R u26 Z1325 26),(R Z6034 u70 70),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2201,(R (R Z7330 u16 16) u80 80),Z2201,Z2201⟩,Z3380⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5271,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1573,Z6739,Z1573,Z1573⟩,⟨(R u109 Z2323 109),(R Z7460 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3688⟩,⟨⟨(R u109 Z664 109),(R Z5541 u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1774,(R (R (R Z6929 u16 16) u70 70) u80 80),Z1774,Z1774⟩,⟨(R u113 Z2556 113),(R (R Z7758 u28 28) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z4200 u87 87)⟩,⟨⟨Z1065,(R (R (R Z5750 u62 62) u124 124) u126 126),Z1065,Z1065⟩,⟨(R Z1992 u70 70),Z7104,(R Z1992 u70 70),(R Z1992 u70 70)⟩,Z2942,Z4772⟩⟩,⟨⟨⟨Z191,Z5029,Z191,Z191⟩,⟨Z1397,(R Z6094 u70 70),Z1397,Z1397⟩,⟨(R u107 Z2226 107),(R (R Z7362 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3464⟩,⟨⟨(R u26 Z475 26),Z5302,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1589,Z6797,Z1589,Z1589⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7530 u28 28) u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3759⟩,⟨⟨Z767,(R (R (R Z5570 u62 62) u87 87) u126 126),Z767,Z767⟩,⟨Z1837,(R Z6963 u70 70),Z1837,Z1837⟩,⟨(R Z2651 u56 56),(R Z7790 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(R Z4392 u87 87)⟩,⟨⟨Z1113,Z5774,Z1113,Z1113⟩,⟨Z2048,(R (R Z7175 u16 16) u80 80),Z2048,Z2048⟩,(R u107 Z3037 107),(R (R (R Z4824 u62 62) u87 87) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23444 ok23444)
