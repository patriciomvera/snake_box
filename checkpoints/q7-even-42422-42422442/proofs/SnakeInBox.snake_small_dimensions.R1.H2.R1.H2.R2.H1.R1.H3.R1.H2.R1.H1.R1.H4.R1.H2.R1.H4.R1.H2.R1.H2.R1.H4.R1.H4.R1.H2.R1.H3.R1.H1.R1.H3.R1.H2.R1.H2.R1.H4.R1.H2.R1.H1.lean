import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s39839 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 115457101795695841518534718) (lf 140753326932016) (lf 57349)) (node (lf 105014166282383) (lf 1008922877850550356) (lf 105014166282383) (lf 105014166282383)) (node (lf 141300197744825) (lf 122606956314666) (lf 141300197744825) (lf 141300197744825)) (node (lf 8389402717) (lf 855760899175481356) (lf 8389402717) (lf 8389402717))) (node (node (lf 40133852274697) (lf 3178789) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727649128485) (lf 8265042148516679974936) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455598217) (lf 140752455024682) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258149) (lf 8707745986390446866446) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731956875) (lf 3424599) (lf 9731956875) (lf 9731956875)) (node (lf 1378164162030886946) (lf 139654889193596) (lf 1378164162030886946) (lf 1378164162030886946)) (node (lf 8781650092566125297806) (lf 8781280757807751200776) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906726093) (lf 855785095008075832) (lf 15906726093) (lf 15906726093))) (node (node (lf 14295441557) (lf 1144021517400522768) (lf 14295441557) (lf 14295441557)) (node (lf 12953526441) (lf 9371954901322555981888) (lf 12953526441) (lf 12953526441)) (node (lf 581655) (lf 6272532573176966791180) (lf 581655) (lf 581655)) (node (lf 974963) (lf 846770199574429734) (lf 974963) (lf 974963)))) (node (node (node (lf 1597575) (lf 17249050817) (lf 1153051259327840312) (lf 1597575)) (node (lf 864779649745617040) (lf 138548129792016) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1630403) (lf 950352990869733412) (lf 1630403) (lf 1630403)) (node (lf 1827023) (lf 936852085981970444) (lf 1827023) (lf 1827023))) (node (node (lf 92918464454789) (lf 3162419) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447385737) (lf 116558836432926) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772262603) (lf 116011094704184) (lf 15772262603) (lf 15772262603)) (node (lf 15369543845) (lf 1062930883168043028) (lf 15369543845) (lf 15369543845))) (node (node (lf 9346855575561) (lf 3260771) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685041813) (lf 9371783751342576058408) (lf 12685041813) (lf 12685041813)) (node (lf 12396644407632502259728) (lf 1071944681372106760) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1958123) (lf 936856485370658884) (lf 1958123) (lf 1958123))) (node (node (lf 1237127) (lf 11275624488) (lf 1237127) (lf 1237127)) (node (lf 102816351084699) (lf 950360685572194312) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023575) (lf 8781316788803793485836) (lf 2023575) (lf 2023575)) (node (lf 2056315) (lf 8781713119864653971494) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630683653) (lf 3211529) (lf 140753059151976) (lf 4630683653)) (node (lf 11342749829) (lf 92369177608216) (lf 11342749829) (lf 11342749829)) (node (lf 7822338331541218279556) (lf 1062965521542905892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8302034753247350751392) (lf 1153051256375050252) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1006739467) (lf 3547567) (lf 1006739467) (lf 1006739467)) (node (lf 3288686605) (lf 113262180548666) (lf 3288686605) (lf 3288686605)) (node (lf 130306155323595) (lf 122609506680912) (lf 130306155323595) (lf 130306155323595)) (node (lf 1908841) (lf 765703206855852070) (lf 1908841) (lf 1908841))) (node (node (lf 88520417992845) (lf 3228021) (lf 88520417992845) (lf 88520417992845)) (node (lf 1098981675520901284) (lf 9371954888128416448552) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 14027432081) (lf 8707628889501600137224) (lf 14027432081) (lf 14027432081)) (node (lf 17248919761) (lf 8707610890496253411364) (lf 17248919761) (lf 17248919761))) (node (node (lf 119307280490633) (lf 16912769148) (lf 119307280490633) (lf 119307280490633)) (node (lf 69823350956063) (lf 122604942131212) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272265) (lf 140748226920460) (lf 15101272265) (lf 15101272265)) (node (lf 16846250171) (lf 1062952877561839658) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2617368583) (lf 3195157) (lf 2617368583) (lf 2617368583)) (node (lf 1892519) (lf 8264898033328603856920) (lf 1892519) (lf 1892519)) (node (lf 57729796874309) (lf 140752454991910) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876163) (lf 846770197963816974) (lf 1876163) (lf 1876163))) (node (node (lf 112709673787531) (lf 3490125) (lf 112709673787531) (lf 112709673787531)) (node (lf 12819161231) (lf 138551887888456) (lf 12819161231) (lf 12819161231)) (node (lf 8117504253868195217548) (lf 140751649931332) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 140748898172970) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422740499) (lf 3473789) (lf 3422740499) (lf 3422740499)) (node (lf 1107989974287270038) (lf 7600959383852160712768) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 121510330671253) (lf 1071960074534895624) (lf 121510330671253) (lf 121510330671253)) (node (lf 9224480056519836713138) (lf 8560118002699601379364) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671579275) (lf 954870335869190202) (lf 10671579275) (lf 10671579275)) (node (lf 140200551866527) (lf 1062972117136277518) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810635) (lf 7674593209172499939340) (lf 1810635) (lf 1810635)) (node (lf 141304224522429) (lf 104466221613104) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 90119) (lf 9445881521099734106334) (lf 8781713126461723738162) (lf 90119)) (node (lf 8191210140627843072142) (lf 6198790635077291409424) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 141300197728417) (lf 14966816928) (lf 141300197728417) (lf 141300197728417)) (node (lf 15101305045) (lf 1071933684510490636) (lf 15101305045) (lf 15101305045))) (node (node (lf 79791760533807327459983364) (lf 3309861) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31339370061833) (lf 9298086838244058185752) (lf 31339370061833) (lf 31339370061833)) (node (lf 119311039013001) (lf 122608297689136) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852564549) (lf 87970862727188) (lf 7852564549) (lf 7852564549))) (node (node (lf 113809185431687) (lf 3391835) (lf 113809185431687) (lf 113809185431687)) (node (lf 1466515) (lf 9371702681051725103134) (lf 1466515) (lf 1466515)) (node (lf 44535523156041) (lf 846754804398145544) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980484301) (lf 1098979474886524984) (lf 16980484301) (lf 16980484301))) (node (node (lf 2080579607) (lf 918841536568459288) (lf 2080579607) (lf 2080579607)) (node (lf 34638576115755) (lf 9371900864724097204300) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827033) (lf 7231763265011608305676) (lf 1827033) (lf 1827033)) (node (lf 2023667) (lf 936839987327270950) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1335443) (lf 3162371) (lf 140750240579646) (lf 1335443)) (node (lf 1008911880453030032) (lf 7527028265980833103888) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 46734143692805) (lf 950357388916310052) (lf 46734143692805) (lf 46734143692805)) (node (lf 12986944728738600517712) (lf 1098981672567603212) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110512261111941) (lf 3326259) (lf 110512261111941) (lf 110512261111941)) (node (lf 1044928033423917192) (lf 102265856147496) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8634004080183119200394) (lf 1004417078461595704) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986864231) (lf 8707800032884510294036) (lf 7986864231) (lf 7986864231))) (node (node (lf 44531361898505) (lf 3211625) (lf 44531361898505) (lf 44531361898505)) (node (lf 16443138197) (lf 8265006128515753967656) (lf 16443138197) (lf 16443138197)) (node (lf 114912858316945) (lf 738665108900970504) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114718415) (lf 1098992669026058320) (lf 17114718415) (lf 17114718415))) (node (node (lf 31337759285257) (lf 13087752250) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150620029082) (lf 1004407179635572744) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973385289) (lf 765699906978791436) (lf 5973385289) (lf 5973385289)) (node (lf 8389615675) (lf 855777391849898026) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11074084997) (lf 3195149) (lf 140753461805166) (lf 11074084997)) (node (lf 1368103) (lf 112160387203096) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 140751649669156) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 87970460073998) (lf 843877) (lf 843877))) (node (node (lf 10403029131) (lf 3260741) (lf 10403029131) (lf 10403029131)) (node (lf 7315218445) (lf 139650460008506) (lf 7315218445) (lf 7315218445)) (node (lf 130305886871693) (lf 129754989428831) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282128667113555558440) (lf 1062940782262845478) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114909770817679) (lf 3375481) (lf 114909770817679) (lf 114909770817679)) (node (lf 1098981675520786580) (lf 7822320309438543102010) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 15101206673) (lf 1044909887320358920) (lf 15101206673) (lf 15101206673)) (node (lf 130857723298000) (lf 7010528450110397169700) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 119309428007049) (lf 17046683715) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115691405471) (lf 1004407179904008204) (lf 106115691405471) (lf 106115691405471)) (node (lf 761931) (lf 6789140486433576091660) (lf 761931) (lf 761931)) (node (lf 1711436586065756268) (lf 8707746001783609655338) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 11208302727) (lf 3375385) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663461) (lf 7822257240352062128152) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259970569) (lf 950357389318963242) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892547) (lf 882783596853985294) (lf 1892547) (lf 1892547))) (node (node (lf 918813498284261508) (lf 3457359) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 104465014505614) (lf 123158993305676) (lf 104465014505614) (lf 104465014505614)) (node (lf 8707854109071898083468) (lf 1099008065611399276) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846282987) (lf 107762877497392) (lf 16846282987) (lf 16846282987))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 9371846814931498893376) (lf 1515577) (lf 1515577)) (node (lf 8117540287063797563540) (lf 7674728314962298044424) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389566565) (lf 882808892064038948) (lf 8389566565) (lf 8389566565))) (node (node (lf 837756402512576650) (lf 954870336271843392) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 17114325151) (lf 950349691261059092) (lf 17114325151) (lf 17114325151)) (node (lf 2056415) (lf 765688905688498188) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131228) (lf 129754989428784) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1106053) (lf 9408965512754617893054) (lf 1044938479991849016) (lf 1106053)) (node (lf 123705863954585) (lf 92368640737296) (lf 123705863954585) (lf 123705863954585)) (node (lf 9445602264933595545760) (lf 114359947386960) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16980353237) (lf 1153019370537369612) (lf 16980353237) (lf 16980353237))) (node (node (lf 79791760605869320014209028) (lf 3260711) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 101716168335525) (lf 9371954879332323426328) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560226109437932765320) (lf 127558314950704) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443580645) (lf 140748226986004) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671480971) (lf 3440993) (lf 10671480971) (lf 10671480971)) (node (lf 12550824083) (lf 7822284265248361283614) (lf 12550824083) (lf 12550824083)) (node (lf 44535523123217) (lf 765699906710355976) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826438324303) (lf 114361827065936) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10268893331) (lf 1135014318682636312) (lf 10268893331) (lf 10268893331)) (node (lf 11585104749883086422042) (lf 950340894362599432) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1728711) (lf 1152999579327774732) (lf 1728711) (lf 1728711)) (node (lf 7986815033) (lf 8707691956389057855526) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 872488965) (lf 3252619) (lf 1071964476071067716) (lf 872488965)) (node (lf 417827) (lf 9371783738148436525072) (lf 417827) (lf 417827)) (node (lf 117111747322053) (lf 122608164306980) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457315920) (lf 8781532961585907662860) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 110512261243017) (lf 3506491) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 113260972589096) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1062972119954849848) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577798375) (lf 90170691289124) (lf 16577798375) (lf 16577798375))) (node (node (lf 44533509398541) (lf 3195245) (lf 44533509398541) (lf 44533509398541)) (node (lf 12416491669) (lf 7822320299542938452008) (lf 12416491669) (lf 12416491669)) (node (lf 15101206735) (lf 1153011673687425032) (lf 15101206735) (lf 15101206735)) (node (lf 16040960233) (lf 140753058922600) (lf 16040960233) (lf 16040960233))) (node (node (lf 10330573028832560988168) (lf 13423370312) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953559227) (lf 1062965519663857672) (lf 12953559227) (lf 12953559227)) (node (lf 794713) (lf 103364831576076) (lf 794713) (lf 794713)) (node (lf 17114833147) (lf 1071950177184907306) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13221601413) (lf 3244303) (lf 8707800059272789360708) (lf 13221601413)) (node (lf 1324114368157466630) (lf 138548666662936) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 15503794375) (lf 122606686961702) (lf 15503794375) (lf 15503794375)) (node (lf 942183) (lf 1062937482520002574) (lf 942183) (lf 942183))) (node (node (lf 11476787339) (lf 3375433) (lf 11476787339) (lf 11476787339)) (node (lf 7315169293) (lf 116561118134336) (lf 7315169293) (lf 7315169293)) (node (lf 130306960662733) (lf 17181409363) (lf 130306960662733) (lf 130306960662733)) (node (lf 15638241481) (lf 828755800662409258) (lf 15638241481) (lf 15638241481))) (node (node (lf 114909770817673) (lf 3473785) (lf 114909770817673) (lf 114909770817673)) (node (lf 12819308711) (lf 9298077849736501100602) (lf 12819308711) (lf 12819308711)) (node (lf 1728707) (lf 7674647250169005228040) (lf 1728707) (lf 1728707)) (node (lf 7852679219) (lf 103365099257892) (lf 7852679219) (lf 7852679219))) (node (node (lf 7969822186296669536392) (lf 864783498371137576) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575583) (lf 1004392886386851854) (lf 12953575583) (lf 12953575583)) (node (lf 1007699) (lf 8707601870102859120652) (lf 1007699) (lf 1007699)) (node (lf 141304224768245) (lf 103366441500720) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 13355835527) (lf 3490073) (lf 13355835527) (lf 13355835527)) (node (lf 31339370061863) (lf 7379562404179991855128) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135754527523827993837576) (lf 950367284923760682) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1990851) (lf 846777894545326094) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 3293521) (lf 1171471) (lf 1171471)) (node (lf 130854635749518) (lf 123159127523406) (lf 130854635749518) (lf 130854635749518)) (node (lf 61028197556239) (lf 720652915320127496) (lf 61028197556239) (lf 61028197556239)) (node (lf 9224444023324234301610) (lf 130852622024752) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1243039678253408274) (lf 3506559) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 3825541145) (lf 9298077853035035983936) (lf 3825541145) (lf 3825541145)) (node (lf 729159) (lf 9002947931467330224136) (lf 729159) (lf 729159)) (node (lf 16980549875) (lf 1071960076413943844) (lf 16980549875) (lf 16980549875))) (node (node (lf 10551960982613777399830) (lf 1135014321366990912) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028280) (lf 950360686377500692) (lf 175926223028280) (lf 175926223028280)) (node (lf 1728667) (lf 7231889365801174908940) (lf 1728667) (lf 1728667)) (node (lf 9335178535360133824700) (lf 1062953972912341040) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1597573) (lf 17249067233) (lf 7674701319752812838968) (lf 1597573)) (node (lf 106113677861009) (lf 112159850332176) (lf 106113677861009) (lf 106113677861009)) (node (lf 565315) (lf 17181597856) (lf 565315) (lf 565315)) (node (lf 778319) (lf 8781478918390379118604) (lf 778319) (lf 778319))) (node (node (lf 92919001325703) (lf 3375405) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160359) (lf 105563719991326) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663051) (lf 950360688390766642) (lf 1663051) (lf 1663051)) (node (lf 15906676933) (lf 846770198366470164) (lf 15906676933) (lf 15906676933))) (node (node (lf 13892706439) (lf 3539297) (lf 13892706439) (lf 13892706439)) (node (lf 12416606373) (lf 7379535391378320605224) (lf 12416606373) (lf 12416606373)) (node (lf 53331750395921) (lf 882793497022201864) (lf 53331750395921) (lf 53331750395921)) (node (lf 1648386740300103758) (lf 134153036365940) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 10671546515) (lf 10940039198) (lf 10671546515) (lf 10671546515)) (node (lf 138001394393259) (lf 1004393985495842824) (lf 138001394393259) (lf 138001394393259)) (node (lf 2023647) (lf 666609713886167052) (lf 2023647) (lf 2023647)) (node (lf 1693418338862825528) (lf 1062952877293404198) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1071971073140834384) (lf 1409392645)) (node (lf 1466531) (lf 7822320286348798918672) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 950373881590972452) (lf 117111478853765) (lf 117111478853765)) (node (lf 123709622460577) (lf 1153035863212032012) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7379454317793297612932) (lf 3440961) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15771984011) (lf 139649252048936) (lf 15771984011) (lf 15771984011)) (node (lf 100344827939109294114947140) (lf 122608298721342) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911015) (lf 882795697656070180) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605750796) (lf 3244399) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16443220133) (lf 8265060171711282511912) (lf 16443220133) (lf 16443220133)) (node (lf 14027432137) (lf 8707610875103090622472) (lf 14027432137) (lf 14027432137)) (node (lf 16040927441) (lf 747687701318516772) (lf 16040927441) (lf 16040927441))) (node (node (lf 88520954912905) (lf 14228414548) (lf 88520954912905) (lf 88520954912905)) (node (lf 138551351550138) (lf 122606285062156) (lf 138551351550138) (lf 138551351550138)) (node (lf 729113) (lf 1044923083876270092) (lf 729113) (lf 729113)) (node (lf 17114816755) (lf 1153022671085568042) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 7231862348606289805445) (lf 3457297) (lf 1153055658179723332) (lf 7231862348606289805445)) (node (lf 11342766215) (lf 6862945483724127797272) (lf 11342766215) (lf 11342766215)) (node (lf 8486430125394151096454) (lf 116011094556710) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 106994141370981130044981282) (lf 8707601871202370748430) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7453250302387237781643) (lf 3195211) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040419495) (lf 112163608428616) (lf 16040419495) (lf 16040419495)) (node (lf 121509793800333) (lf 1062972120357503038) (lf 121509793800333) (lf 121509793800333)) (node (lf 1049465172316979368) (lf 1044928582776586282) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 936836693155233928) (lf 3375485) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12819259559) (lf 9298167921729048674362) (lf 12819259559) (lf 12819259559)) (node (lf 64327135043605) (lf 882808890184990728) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846332147) (lf 1062939679261065252) (lf 16846332147) (lf 16846332147))) (node (node (lf 2080595987) (lf 918841537642201128) (lf 2080595987) (lf 2080595987)) (node (lf 12819325087) (lf 950360685974847502) (lf 12819325087) (lf 12819325087)) (node (lf 1007643) (lf 747674507178983436) (lf 1007643) (lf 1007643)) (node (lf 141304224719069) (lf 1062950674377408560) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1122313) (lf 3440927) (lf 1122313) (lf 1122313)) (node (lf 57728185999399) (lf 9371810764144247308312) (lf 57728185999399) (lf 57728185999399)) (node (lf 110514274869385) (lf 1062965521945559082) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876069) (lf 936852086116188174) (lf 1876069) (lf 1876069))) (node (node (lf 9961593089371192508422) (lf 3473749) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 35737416572945) (lf 138552693194836) (lf 35737416572945) (lf 35737416572945)) (node (lf 100949364644900102929432590) (lf 6789032397843495747592) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389501029) (lf 855781796473192498) (lf 8389501029) (lf 8389501029))) (node (node (lf 117108257235091) (lf 756694357259911184) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515673) (lf 9298086860234290741312) (lf 1515673) (lf 1515673)) (node (lf 679959) (lf 5460875833932270125068) (lf 679959) (lf 679959)) (node (lf 16980549845) (lf 8707800041680603316260) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521357615255) (lf 1135017070347386952) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115691421881) (lf 140752454844436) (lf 106115691421881) (lf 106115691421881)) (node (lf 9224371956932425629850) (lf 1153014972490792972) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544902529118) (lf 1062963868517138480) (lf 14093884496544902529118) (lf 14093884496544902529118)))))) (node (node (node (node (node (lf 90117) (lf 141304358985975) (lf 1062952878098710578) (lf 90117)) (node (lf 8191075032088930599054) (lf 1135023667417153620) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 141300197744801) (lf 14966587440) (lf 141300197744801) (lf 141300197744801)) (node (lf 6241820749) (lf 882782497342357516) (lf 6241820749) (lf 6241820749))) (node (node (lf 40134926016521) (lf 3195173) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833158153) (lf 9298059816646293913624) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668906181) (lf 122607894986800) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852630117) (lf 8707800029585975410702) (lf 7852630117) (lf 7852630117))) (node (node (lf 113809185431691) (lf 3490135) (lf 113809185431691) (lf 113809185431691)) (node (lf 1378164161560985618) (lf 6862945487022662680606) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 8781650092566125265038) (lf 1152998479547695112) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127639757) (lf 882806692772347960) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14295408773) (lf 10939990040) (lf 14295408773) (lf 14295408773)) (node (lf 12953526425) (lf 9372081002112122585152) (lf 12953526425) (lf 12953526425)) (node (lf 974871) (lf 639588116121894924) (lf 974871) (lf 974871)) (node (lf 1040503) (lf 8707628905994274553894) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1204363) (lf 141304224555201) (lf 882809993186279486) (lf 1204363)) (node (lf 1008894837821472912) (lf 139647641436176) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1663171) (lf 1004396186398179364) (lf 1663171) (lf 1663171)) (node (lf 2089183) (lf 1044938477039058956) (lf 2089183) (lf 2089183))) (node (node (lf 110510650499205) (lf 3195187) (lf 110510650499205) (lf 110510650499205)) (node (lf 128105521160329) (lf 123155906297886) (lf 128105521160329) (lf 128105521160329)) (node (lf 13758980235) (lf 122608164470840) (lf 13758980235) (lf 13758980235)) (node (lf 9003074085041038983332) (lf 936852086518841364) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 26939175854093) (lf 3309923) (lf 26939175854093) (lf 26939175854093)) (node (lf 16443220147) (lf 7527136365566029725736) (lf 16443220147) (lf 16443220147)) (node (lf 114912858317001) (lf 1098966279136378888) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718439) (lf 1098986071956291652) (lf 17114718439) (lf 17114718439))) (node (node (lf 1253401) (lf 11274838056) (lf 1253401) (lf 1253401)) (node (lf 138001260109995) (lf 1004403881100640264) (lf 138001260109995) (lf 138001260109995)) (node (lf 9076798002143725928598) (lf 1153002877862707212) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523849851) (lf 801734195516145706) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4630814725) (lf 3227913) (lf 1071986466303623276) (lf 4630814725)) (node (lf 15369314469) (lf 102264782405656) (lf 15369314469) (lf 15369314469)) (node (lf 8412634141899923931268) (lf 1071972720797663268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397716005191840) (lf 1153052355886694412) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 2885804043) (lf 3178821) (lf 2885804043) (lf 2885804043)) (node (lf 7315267627) (lf 116560715481146) (lf 7315267627) (lf 7315267627)) (node (lf 114912724082829) (lf 127557510332520) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047274569) (lf 91270202916902) (lf 7047274569) (lf 7047274569))) (node (node (lf 114908697059469) (lf 3277173) (lf 114908697059469) (lf 114908697059469)) (node (lf 1098981675520901268) (lf 7379562422871689527354) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 15101206729) (lf 828737101985349640) (lf 15101206729) (lf 15101206729)) (node (lf 17248886993) (lf 765702099828031524) (lf 17248886993) (lf 17248886993))) (node (node (lf 101715631349897) (lf 16913031292) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823216705567) (lf 1004403881369075724) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101272217) (lf 6125057699778824273932) (lf 15101272217) (lf 15101272217)) (node (lf 9372081034555501134010) (lf 1098981674580869162) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 4764852231) (lf 3277077) (lf 4764852231) (lf 4764852231)) (node (lf 15503515783) (lf 9297915701458217795608) (lf 15503515783) (lf 15503515783)) (node (lf 44535120437257) (lf 93464058789930) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876131) (lf 8707628892800135020558) (lf 1876131) (lf 1876131))) (node (node (lf 112709673787525) (lf 3359055) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040583335) (lf 139651399532616) (lf 16040583335) (lf 16040583335)) (node (lf 8707800064226900869260) (lf 140751447679056) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846266603) (lf 97867272699952) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403094675) (lf 3506557) (lf 10403094675) (lf 10403094675)) (node (lf 1107986675349635222) (lf 7822320312737077985344) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 134705007206549) (lf 1098981672299167752) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007157) (lf 8707691955289546227748) (lf 2007157) (lf 2007157))) (node (node (lf 12550660251) (lf 1008908577555300387) (lf 12550660251) (lf 12550660251)) (node (lf 1564831) (lf 140752454795278) (lf 1564831) (lf 1564831)) (node (lf 2056413) (lf 8707610877302113878028) (lf 2056413) (lf 2056413)) (node (lf 139104664527069) (lf 107764756545584) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 155655) (lf 9445881521099733975230) (lf 855787295641944120) (lf 155655)) (node (lf 8191210140077751713934) (lf 7600743184681767469072) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197695649) (lf 116011228725310) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101305037) (lf 1098955282677366796) (lf 15101305037) (lf 15101305037))) (node (node (lf 79791760605864921497911300) (lf 3162407) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728186064937) (lf 8265096191712208519192) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107132035209) (lf 116011630624816) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852564517) (lf 103364831641620) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671497359) (lf 3318163) (lf 10671497359) (lf 10671497359)) (node (lf 1990835) (lf 7527109338470707314718) (lf 1990835) (lf 1990835)) (node (lf 53331750412365) (lf 8707502788712033533960) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590605) (lf 140749837697080) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2080563219) (lf 954870333587488792) (lf 2080563219) (lf 2080563219)) (node (lf 34638576050203) (lf 8265096221399022469198) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777863) (lf 7674485122781442850828) (lf 1777863) (lf 1777863)) (node (lf 17114783975) (lf 1044926379994775590) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597587) (lf 3187075) (lf 936856487249707076) (lf 1597587)) (node (lf 303139) (lf 7600815242275805528080) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 950360687451242532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 140750105968652) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92919001391241) (lf 3277113) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560118005452542083208) (lf 105564391079976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1679437) (lf 1044951124375568440) (lf 1679437) (lf 1679437)) (node (lf 7449927751) (lf 8781713109969049321492) (lf 7449927751) (lf 7449927751))) (node (node (lf 44533509398543) (lf 3309929) (lf 44533509398543) (lf 44533509398543)) (node (lf 12685090981) (lf 9298023796645367906344) (lf 12685090981) (lf 12685090981)) (node (lf 123709085573321) (lf 846766899026231304) (lf 123709085573321) (lf 123709085573321)) (node (lf 2089199) (lf 140751448309840) (lf 2089199) (lf 2089199))) (node (node (lf 10330428896601853558792) (lf 12886237248) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227824150619963546) (lf 950373879711924232) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 729173) (lf 87970325856268) (lf 729173) (lf 729173)) (node (lf 8523833459) (lf 882798990016774186) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 13221568645) (lf 3244301) (lf 140753864458356) (lf 13221568645)) (node (lf 1324080283297005574) (lf 113259898847256) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 5302198343) (lf 140752454975524) (lf 5302198343) (lf 5302198343)) (node (lf 876645) (lf 103364831592462) (lf 876645) (lf 876645))) (node (node (lf 11476770955) (lf 3293509) (lf 11476770955) (lf 11476770955)) (node (lf 3288637453) (lf 109964048269376) (lf 3288637453) (lf 3288637453)) (node (lf 121510062301381) (lf 129757338894444) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638257865) (lf 140748629737510) (lf 15638257865) (lf 15638257865))) (node (node (lf 88520417976457) (lf 3408249) (lf 88520417976457) (lf 88520417976457)) (node (lf 12819308723) (lf 8265042167208377647162) (lf 12819308723) (lf 12819308723)) (node (lf 8265082710607389065360) (lf 1062924286098276360) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140753462198480) (lf 8707628904894762926116) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 6789122479188201341064) (lf 17047249022) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1581247) (lf 140752454778892) (lf 1581247) (lf 1581247)) (node (lf 1007709) (lf 846766899294666764) (lf 1007709) (lf 1007709)) (node (lf 1711436586065756252) (lf 8707800044979138199594) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 13355786375) (lf 3408153) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174565) (lf 8264979098121896673304) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874249) (lf 950360687853895722) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892515) (lf 936826793187737614) (lf 1892515) (lf 1892515))) (node (node (lf 112159850864778) (lf 3539279) (lf 112159850864778) (lf 112159850864778)) (node (lf 130854635782310) (lf 138552156323916) (lf 130854635782310) (lf 130854635782310)) (node (lf 1695823) (lf 1099008066416705644) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 114359947362352) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (node (lf 35737953443865) (lf 7600977398250670227520) (lf 35737953443865) (lf 35737953443865)) (node (lf 9003002018649834406036) (lf 8707745983091911983112) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389566549) (lf 936852087592583204) (lf 8389566549) (lf 8389566549))) (node (node (lf 1302559) (lf 1008911880586788928) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 950350790772703252) (lf 1581121) (lf 1581121)) (node (lf 1826971) (lf 6789167508031340363788) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345131196) (lf 130854501072944) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1138821) (lf 17249067261) (lf 1062952878501363768) (lf 1138821)) (node (lf 106113677910161) (lf 102264245534736) (lf 106113677910161) (lf 106113677910161)) (node (lf 1153027620231151776) (lf 129757338665068) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16980353229) (lf 846777894411108364) (lf 16980353229) (lf 16980353229))) (node (node (lf 84122371432583) (lf 3309863) (lf 84122371432583) (lf 84122371432583)) (node (lf 92919941079177) (lf 9372080980121890029592) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262138234951729288) (lf 129757338239024) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241477) (lf 846766899831537684) (lf 15638241477) (lf 15638241477))) (node (node (lf 113810124955787) (lf 3473761) (lf 113810124955787) (lf 113810124955787)) (node (lf 16308986035) (lf 9298023791147809767454) (lf 16308986035) (lf 16308986035)) (node (lf 53331750412305) (lf 87970057420808) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826438291535) (lf 127555966599272) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10671562903) (lf 1143997876691820568) (lf 10671562903) (lf 10671562903)) (node (lf 105016045559979) (lf 122606285029384) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023635) (lf 720657313635139596) (lf 2023635) (lf 2023635)) (node (lf 7852597305) (lf 882808892198256678) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1409359877) (lf 3260675) (lf 140750643232836) (lf 1409359877)) (node (lf 1351843) (lf 9298023783451228373008) (lf 1351843) (lf 1351843)) (node (lf 125907840344261) (lf 1004407181514620964) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345474257) (lf 1153029266142167052) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 6198790635083801870468) (lf 3350935) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994736881380117200906) (lf 116559507521576) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928820162573) (lf 1098994319904112696) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257863) (lf 828752502127525924) (lf 15638257863) (lf 15638257863))) (node (node (lf 44533509398537) (lf 3244397) (lf 44533509398537) (lf 44533509398537)) (node (lf 16443187365) (lf 8265042157312772997160) (lf 16443187365) (lf 16443187365)) (node (lf 123709085573265) (lf 747672308155727880) (lf 123709085573265) (lf 123709085573265)) (node (lf 17248936173) (lf 1071986464424575084) (lf 17248936173) (lf 17248936173))) (node (node (lf 10330573028832560971784) (lf 13691543628) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 139101174472891) (lf 140752454746120) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510288921) (lf 855771899526365196) (lf 6510288921) (lf 6510288921)) (node (lf 16980599027) (lf 140748897255466) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11074183301) (lf 3293455) (lf 9002947964452679057476) (lf 11074183301)) (node (lf 1384615) (lf 139648178307096) (lf 1384615) (lf 1384615)) (node (lf 13490512007) (lf 950357389050527782) (lf 13490512007) (lf 13490512007)) (node (lf 843843) (lf 140748226936846) (lf 843843) (lf 843843))) (node (node (lf 13624270987) (lf 3408201) (lf 13624270987) (lf 13624270987)) (node (lf 1351139264657915916) (lf 123158187999296) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 121510062301325) (lf 17181597884) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638241449) (lf 103365502828586) (lf 15638241449) (lf 15638241449))) (node (node (lf 720655664502898824) (lf 3506553) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16577454265) (lf 8265096210403906191418) (lf 16577454265) (lf 16577454265)) (node (lf 1990867) (lf 846777894142672904) (lf 1990867) (lf 1990867)) (node (lf 7986896947) (lf 855774093315014692) (lf 7986896947) (lf 7986896947))) (node (node (lf 7969822190145161576584) (lf 878307491728326696) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114341567) (lf 950352989393338382) (lf 17114341567) (lf 17114341567)) (node (lf 679963) (lf 8781388846397831544844) (lf 679963) (lf 679963)) (node (lf 141304224768237) (lf 855785088431358000) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 11208417415) (lf 3522841) (lf 11208417415) (lf 11208417415)) (node (lf 26940786663433) (lf 7527136356769936703512) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527527676485877768) (lf 950373881993625642) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990819) (lf 7674674275065304383502) (lf 1990819) (lf 1990819))) (node (node (lf 43431850270731) (lf 3342673) (lf 43431850270731) (lf 43431850270731)) (node (lf 4362477609) (lf 138552290541646) (lf 4362477609) (lf 4362477609)) (node (lf 100949364644900102929465414) (lf 6124949611188743929864) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941613) (lf 134151156957232) (lf 1941613) (lf 1941613))) (node (node (lf 10182981044251920580612) (lf 3539327) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1405158271937216536) (lf 9371864829330008408128) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 974937) (lf 1153035862943596552) (lf 974937) (lf 974937)) (node (lf 16443662549) (lf 1098981674178215972) (lf 16443662549) (lf 16443662549))) (node (node (lf 10551960982613777399822) (lf 918844288233209928) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028272) (lf 1004403881905946644) (lf 175926223028272) (lf 175926223028272)) (node (lf 2056395) (lf 7674611223571009454092) (lf 2056395) (lf 2056395)) (node (lf 9445872510601273245884) (lf 936856480001851440) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1138823) (lf 17249067201) (lf 8707800052675719594040) (lf 1138823)) (node (lf 123705863905425) (lf 113259361976336) (lf 123705863905425) (lf 123705863905425)) (node (lf 581699) (lf 17181696160) (lf 581699) (lf 581699)) (node (lf 1040479) (lf 1153022669072302092) (lf 1040479) (lf 1040479))) (node (node (lf 110511187370119) (lf 3178801) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447402121) (lf 109961766567966) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302231115) (lf 116011094655026) (lf 5302231115) (lf 5302231115)) (node (lf 15906676901) (lf 8707628896098669903892) (lf 15906676901) (lf 15906676901))) (node (node (lf 13892837519) (lf 3162467) (lf 13892837519) (lf 13892837519)) (node (lf 12416606357) (lf 7822257249148155150376) (lf 12416606357) (lf 12416606357)) (node (lf 53331750363153) (lf 936836692550746120) (lf 53331750363153) (lf 53331750363153)) (node (lf 1648386740300070990) (lf 17181409440) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 1237139) (lf 10603749406) (lf 1237139) (lf 1237139)) (node (lf 105015911276715) (lf 950352988990685192) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826967) (lf 846758103201513484) (lf 1826967) (lf 1826967)) (node (lf 1693418338862694456) (lf 140750106181670) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 140751448539216) (lf 2483134469)) (node (lf 1351717) (lf 7600977371862391160848) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 1004417077119418404) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345441441) (lf 1153049057351761932) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 7379454317793767399558) (lf 3473729) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 129205167022219) (lf 105565599039546) (lf 129205167022219) (lf 129205167022219)) (node (lf 100344237589254090412032012) (lf 116011631607876) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781927) (lf 1044925284241702948) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090457605750792) (lf 3285391) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16443220117) (lf 7822347321140702724136) (lf 16443220117) (lf 16443220117)) (node (lf 114912724066449) (lf 765686706665242632) (lf 114912724066449) (lf 114912724066449)) (node (lf 17248936145) (lf 6789149506826970382372) (lf 17248936145) (lf 17248936145))) (node (node (lf 101715631349909) (lf 14228676692) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564735) (lf 1004392886252634124) (lf 1564735) (lf 1564735)) (node (lf 15101272277) (lf 1062937482385784844) (lf 15101272277) (lf 15101272277)) (node (lf 17114816747) (lf 882808892466692138) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1006706695) (lf 3490065) (lf 8781713142954398154832) (lf 1006706695)) (node (lf 15503532199) (lf 7084306412609045069848) (lf 15503532199) (lf 15503532199)) (node (lf 1646665) (lf 950367284655325222) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 747675606690611214) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3375437) (lf 1155085) (lf 1155085)) (node (lf 12819193999) (lf 113263120072776) (lf 12819193999) (lf 12819193999)) (node (lf 130305886822541) (lf 140752455188542) (lf 130305886822541) (lf 130305886822541)) (node (lf 1925227) (lf 1062942981286101034) (lf 1925227) (lf 1925227))) (node (node (lf 936836693155217544) (lf 3391869) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 16577355943) (lf 9371954898024021098554) (lf 16577355943) (lf 16577355943)) (node (lf 102762974726248130400632900) (lf 936852085713534984) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 1071946878650023972) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080595979) (lf 954870334661230632) (lf 2080595979) (lf 2080595979)) (node (lf 17114325179) (lf 116011094360078) (lf 17114325179) (lf 17114325179)) (node (lf 104576584825608356753915930) (lf 6789149493632830849036) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224719037) (lf 1071957873766367280) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 22541666164743) (lf 3473695) (lf 22541666164743) (lf 22541666164743)) (node (lf 57727112241161) (lf 7527172385566955733016) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035271) (lf 1071972721200316458) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315726437) (lf 1062952875682791438) (lf 7315726437) (lf 7315726437))) (node (node (lf 9961593097067841052682) (lf 3490133) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1369129474381381648) (lf 139652204838996) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 131405532684431) (lf 846753704886501384) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389501005) (lf 936846589766008882) (lf 8389501005) (lf 8389501005))) (node (node (lf 14295408787) (lf 900827137522073616) (lf 14295408787) (lf 14295408787)) (node (lf 12953526441) (lf 9371873836529263165504) (lf 12953526441) (lf 12953526441)) (node (lf 778311) (lf 720654015100207116) (lf 778311) (lf 778311)) (node (lf 16443547861) (lf 8781713118765142343716) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521357615247) (lf 927853686511222860) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115691421857) (lf 122606553661476) (lf 106115691421857) (lf 106115691421857)) (node (lf 1810525) (lf 801717702841729036) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902398014) (lf 1071971067906097200) (lf 14093884496544902398014) (lf 14093884496544902398014)))))) (node (node (node (node (node (lf 155653) (lf 141304358985919) (lf 140750106279986) (lf 155653)) (node (lf 8191210140627843104918) (lf 1144052856904466556) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557171361) (lf 122607895838776) (lf 106115557171361) (lf 106115557171361)) (node (lf 8389369941) (lf 936825693676109836) (lf 8389369941) (lf 8389369941))) (node (node (lf 40134926082057) (lf 3227941) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999397) (lf 9371846792941266337816) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595131529) (lf 14161510448) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693637) (lf 8781713106670514438158) (lf 7315693637) (lf 7315693637))) (node (node (lf 87420906365063) (lf 3539287) (lf 87420906365063) (lf 87420906365063)) (node (lf 11289920815357025861650) (lf 7084306415907579953182) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8781650092016033906830) (lf 720654014831771656) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484325) (lf 936849888300892216) (lf 16980484325) (lf 16980484325))) (node (node (lf 954846693886673028) (lf 13087473688) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416524441) (lf 8265096218100487585864) (lf 12416524441) (lf 12416524441)) (node (lf 103367511432038938879508502) (lf 6789041407241773760524) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 974951) (lf 828753594659766310) (lf 974951) (lf 974951)))) (node (node (node (lf 1335435) (lf 17248821441) (lf 936853188714823742) (lf 1335435)) (node (lf 1008911880453079192) (lf 9371657637358869921808) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1613893) (lf 90165523906596) (lf 1613893) (lf 1613893)) (node (lf 1826975) (lf 1062952875548573708) (lf 1826975) (lf 1826975))) (node (node (lf 92919001325701) (lf 3277107) (lf 92919001325701) (lf 92919001325701)) (node (lf 828755251310133384) (lf 138549069316126) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15772278987) (lf 1004407182856798264) (lf 15772278987) (lf 15772278987)) (node (lf 7449944167) (lf 1062952876085444628) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361898509) (lf 3342691) (lf 44531361898509) (lf 44531361898509)) (node (lf 12013838485) (lf 7600923341861002149928) (lf 12013838485) (lf 12013838485)) (node (lf 123709085573325) (lf 140748226887688) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040911055) (lf 140750643003460) (lf 16040911055) (lf 16040911055))) (node (node (lf 31337759301653) (lf 13087604776) (lf 31337759301653) (lf 31337759301653)) (node (lf 7010609527555859234970) (lf 116011094310920) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1777753) (lf 738678309214519308) (lf 1777753) (lf 1777753)) (node (lf 8389615731) (lf 828755793683021866) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 9463472261) (lf 3293449) (lf 1099008064067895404) (lf 9463472261)) (node (lf 15369281669) (lf 105563317338136) (lf 15369281669) (lf 15369281669)) (node (lf 8412670170696942895236) (lf 1071979317867429924) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746397716005126304) (lf 1153055654421626892) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 5033287691) (lf 3195205) (lf 5033287691) (lf 5033287691)) (node (lf 2885984269) (lf 123157785346106) (lf 2885984269) (lf 2885984269)) (node (lf 130305886871749) (lf 129754989428819) (lf 130305886871749) (lf 130305886871749)) (node (lf 7047258185) (lf 828753601639153702) (lf 7047258185) (lf 7047258185))) (node (node (lf 88520417992841) (lf 3309941) (lf 88520417992841) (lf 88520417992841)) (node (lf 1098979476094877844) (lf 8265006138411358617658) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 123709085524113) (lf 103363220209672) (lf 123709085524113) (lf 123709085524113)) (node (lf 1153052362330144976) (lf 6789167521225479897124) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 119307817394313) (lf 17046683683) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953575611) (lf 116011094343692) (lf 12953575611) (lf 12953575611)) (node (lf 14564270233) (lf 6272631652368769122316) (lf 14564270233) (lf 14564270233)) (node (lf 2072701) (lf 140750106214442) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9597689991) (lf 3293461) (lf 9597689991) (lf 9597689991)) (node (lf 15503515783) (lf 9371702677753190219800) (lf 15503515783) (lf 15503515783)) (node (lf 57730333745221) (lf 116009885630506) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925351) (lf 828740400520232974) (lf 1925351) (lf 1925351))) (node (node (lf 79174300680324) (lf 3408207) (lf 79174300680324) (lf 79174300680324)) (node (lf 16040386703) (lf 113263388508236) (lf 16040386703) (lf 16040386703)) (node (lf 8707854109071898132620) (lf 1062977069569114216) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 101165807632432) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 3539325) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974287171734) (lf 8265042170506912530496) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 134704470204565) (lf 140750105935880) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566579) (lf 1153022670682914852) (lf 8389566579) (lf 8389566579))) (node (node (lf 12550627475) (lf 900827140743299136) (lf 12550627475) (lf 12550627475)) (node (lf 2089151) (lf 116009215361044) (lf 2089151) (lf 2089151)) (node (lf 1810587) (lf 8781397853597086302220) (lf 1810587) (lf 1810587)) (node (lf 139104664527037) (lf 114361826410544) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 155659) (lf 9445881521099197104318) (lf 882808893406216248) (lf 155659)) (node (lf 88521357598865) (lf 7822104113566684741648) (lf 88521357598865) (lf 88521357598865)) (node (lf 869299194305118368) (lf 122608298491966) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16980386013) (lf 140746883989516) (lf 16980386013) (lf 16980386013))) (node (node (lf 79791760605869319544422404) (lf 3211559) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727649128457) (lf 9371900836136794882072) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443769540) (lf 122608700391472) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6778560549) (lf 855771900063236116) (lf 6778560549) (lf 6778560549))) (node (node (lf 113810124972175) (lf 3375457) (lf 113810124972175) (lf 113810124972175)) (node (lf 12550824083) (lf 7822257243650597011486) (lf 12550824083) (lf 12550824083)) (node (lf 44535523155985) (lf 7674512142180183867400) (lf 44535523155985) (lf 44535523155985)) (node (lf 1135037413930598604) (lf 104466222415934) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 2080563207) (lf 1134990677302861848) (lf 2080563207) (lf 2080563207)) (node (lf 11585104751532957909018) (lf 9372081019704308629600) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2023641) (lf 8707502790911056789516) (lf 2023641) (lf 2023641)) (node (lf 2089207) (lf 1062940778772693030) (lf 2089207) (lf 2089207)))) (node (node (node (lf 7158066364012550996100) (lf 3195139) (lf 1044942878306795588) (lf 7158066364012550996100)) (node (lf 319523) (lf 7822176171160722800656) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 1004403882979688484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457348696) (lf 8560172032700990390284) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110511187435657) (lf 3359035) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044936279962468488) (lf 109962437656616) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928551710789) (lf 1044957721445335096) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449927719) (lf 747687708834709540) (lf 7449927719) (lf 7449927719))) (node (node (lf 26939175837705) (lf 3342697) (lf 26939175837705) (lf 26939175837705)) (node (lf 12685090965) (lf 9371810772940340330536) (lf 12685090965) (lf 12685090965)) (node (lf 14027448521) (lf 7674584199774221926408) (lf 14027448521) (lf 14027448521)) (node (lf 1958095) (lf 1062977066146562152) (lf 1958095) (lf 1958095))) (node (node (lf 10330573011789929414664) (lf 13087801408) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9224218816401005428890) (lf 1004417075240370184) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 5973385241) (lf 801728703997820940) (lf 5973385241) (lf 5973385241)) (node (lf 8523833451) (lf 936842186350526506) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 10000375941) (lf 3162383) (lf 1153029269497610302) (lf 10000375941)) (node (lf 1324114368224616482) (lf 116558433779736) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 98531217785703672605851654) (lf 950352991003951142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942181) (lf 882793497424855054) (lf 942181) (lf 942181))) (node (node (lf 13624254603) (lf 3342661) (lf 13624254603) (lf 13624254603)) (node (lf 7315267621) (lf 112163071557696) (lf 7315267621) (lf 7315267621)) (node (lf 130306155323589) (lf 130856850522222) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257833) (lf 93469226172458) (lf 15638257833) (lf 15638257833))) (node (node (lf 114908697043081) (lf 3424633) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416606375) (lf 9298059835337991585850) (lf 12416606375) (lf 12416606375)) (node (lf 696403) (lf 1071931485487235080) (lf 696403) (lf 696403)) (node (lf 140753462165712) (lf 1153014974101405732) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 7969714099905612644488) (lf 918841536971112478) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953575583) (lf 122606285078542) (lf 12953575583) (lf 12953575583)) (node (lf 761883) (lf 7010501415318493364236) (lf 761883) (lf 761883)) (node (lf 1711436586065690716) (lf 8781713122063677227050) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 10134610055) (lf 3424537) (lf 10134610055) (lf 10134610055)) (node (lf 22542605918217) (lf 9297996766251510611992) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877828) (lf 116011094589482) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990891) (lf 1062927584633159694) (lf 1990891) (lf 1990891))) (node (node (lf 112159649513604) (lf 3211601) (lf 112159649513604) (lf 112159649513604)) (node (lf 130853293572238) (lf 139651667968076) (lf 130853293572238) (lf 130853293572238)) (node (lf 61028331806735) (lf 140753864745076) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846250155) (lf 127554087092272) (lf 16846250155) (lf 16846250155))) (node (node (lf 46730922074117) (lf 3441023) (lf 46730922074117) (lf 46730922074117)) (node (lf 4362543145) (lf 7822338327135587500096) (lf 4362543145) (lf 4362543145)) (node (lf 9002984002601856041108) (lf 8560226073697495678984) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13724936101522781798484) (lf 1044938478649671716) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 34636696870935) (lf 1008913531800387648) (lf 34636696870935) (lf 34636696870935)) (node (lf 35738356228145) (lf 950352989795991572) (lf 35738356228145) (lf 35738356228145)) (node (lf 1728715) (lf 846770197829599244) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345000124) (lf 134153036005424) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1204357) (lf 141304359002337) (lf 1071960077756121144) (lf 1204357)) (node (lf 123705863954577) (lf 105562780467216) (lf 123705863954577) (lf 123705863954577)) (node (lf 1153027620231119008) (lf 134154579869812) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1135030266232471756) (lf 7674674273965792755724) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 92918464454791) (lf 3326247) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447402149) (lf 92369580261406) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769480) (lf 134155384815664) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241445) (lf 8707610881700160389140) (lf 15638241445) (lf 15638241445))) (node (node (lf 13892706443) (lf 3490145) (lf 13892706443) (lf 13892706443)) (node (lf 133603213598867) (lf 9298167906335885885470) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750395977) (lf 828750301493657608) (lf 53331750395977) (lf 53331750395977)) (node (lf 1648386740300103782) (lf 129754989854828) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 10268893319) (lf 1143997876692082712) (lf 10268893319) (lf 10268893319)) (node (lf 103916399648939) (lf 950349690455752712) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728663) (lf 6124985642184786214924) (lf 1728663) (lf 1728663)) (node (lf 7047159865) (lf 936852087726800934) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 1044949475376562256) (lf 2483101701)) (node (lf 1368227) (lf 7527172381168909221904) (lf 1368227) (lf 1368227)) (node (lf 112713432342661) (lf 950367284521107492) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709890896033) (lf 8707800028486463782924) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7379382255801213173892) (lf 3375425) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12550758539) (lf 123156577386536) (lf 12550758539) (lf 12550758539)) (node (lf 51132458639373) (lf 1099000916973879352) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638257831) (lf 103365100175396) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035244958226898321416) (lf 3162479) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16443187349) (lf 9371846801737359360040) (lf 16443187349) (lf 16443187349)) (node (lf 14027448465) (lf 846767998537875464) (lf 14027448465) (lf 14027448465)) (node (lf 16040960209) (lf 140753327358060) (lf 16040960209) (lf 16040960209))) (node (node (lf 88520954929289) (lf 13691805772) (lf 88520954929289) (lf 88520954929289)) (node (lf 16980091067) (lf 1004380791624548364) (lf 16980091067) (lf 16980091067)) (node (lf 729161) (lf 882793497290637324) (lf 729161) (lf 729161)) (node (lf 16980599019) (lf 846777896424374314) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13221666949) (lf 3326223) (lf 1153035866970128452) (lf 13221666949)) (node (lf 11342766215) (lf 6862900447727854010392) (lf 11342766215) (lf 11342766215)) (node (lf 15503843527) (lf 950360687585460262) (lf 15503843527) (lf 15503843527)) (node (lf 843811) (lf 738668407435853838) (lf 843811) (lf 843811))) (node (node (lf 11476885643) (lf 3424585) (lf 11476885643) (lf 11476885643)) (node (lf 12819194023) (lf 138551351017536) (lf 12819194023) (lf 12819194023)) (node (lf 130306155323533) (lf 17181409375) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108474212521) (lf 882798996190953514) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 936828446616682632) (lf 3187075) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12416508055) (lf 9298113878533520130106) (lf 12416508055) (lf 12416508055)) (node (lf 1728659) (lf 7674674271766769500168) (lf 1728659) (lf 1728659)) (node (lf 8255332403) (lf 936838887815643172) (lf 8255332403) (lf 8255332403))) (node (node (lf 7969822190145161560200) (lf 900812295390167080) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 140200686117023) (lf 1004396184921784334) (lf 140200686117023) (lf 140200686117023)) (node (lf 1007691) (lf 1153011673955860492) (lf 1007691) (lf 1007691)) (node (lf 139105067245805) (lf 936849882931986480) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128487) (lf 7822284261949826400280) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485861384) (lf 1004417077522071594) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1597603) (lf 8707691943194918322190) (lf 1597603) (lf 1597603))) (node (node (lf 43432789811215) (lf 3375445) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288670225) (lf 139651802185806) (lf 3288670225) (lf 3288670225)) (node (lf 100948774286038799349235726) (lf 6272523563778688778248) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792478797) (lf 17181179952) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1243039678052057092) (lf 10939924496) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1581241) (lf 7822347334334842257472) (lf 1581241) (lf 1581241)) (node (lf 729111) (lf 8781713103371979554824) (lf 729111) (lf 729111)) (node (lf 139104664461525) (lf 140750106165284) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551960982613777367054) (lf 927851487487967304) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1441187619047669808) (lf 116011094409236) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1663131) (lf 8707628891700623392780) (lf 1663131) (lf 1663131)) (node (lf 2089087) (lf 1062957271447273520) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204359) (lf 141304358772929) (lf 9002947957855609290808) (lf 1204359)) (node (lf 123708011454617) (lf 116557896908816) (lf 123708011454617) (lf 123708011454617)) (node (lf 614467) (lf 950350791846445092) (lf 614467) (lf 614467)) (node (lf 778271) (lf 855787292689154060) (lf 778271) (lf 778271))) (node (node (lf 110512261111943) (lf 3244337) (lf 110512261111943) (lf 110512261111943)) (node (lf 101716168319113) (lf 112160789856286) (lf 101716168319113) (lf 101716168319113)) (node (lf 99740291179273090748661770) (lf 1062965522482430002) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443547845) (lf 103364025516052) (lf 16443547845) (lf 16443547845))) (node (node (lf 7600770206283894702214) (lf 3195235) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16443187379) (lf 8264979106917989695528) (lf 16443187379) (lf 16443187379)) (node (lf 12396576851988690042896) (lf 1044923083607834632) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114718443) (lf 882809991307231294) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671546503) (lf 13087522846) (lf 10671546503) (lf 10671546503)) (node (lf 105015911211163) (lf 74772361117704) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023623) (lf 7674512144379207122956) (lf 2023623) (lf 2023623)) (node (lf 1693418338057388088) (lf 8707745999584586399782) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 1062977068025610344) (lf 4630618117)) (node (lf 2751766533) (lf 8265069165716397735952) (lf 2751766533) (lf 2751766533)) (node (lf 117111747289221) (lf 1044951123033391140) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345375905) (lf 8781713105571002810380) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 7379454317793767399556) (lf 3506497) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1053944578863022218) (lf 109963645616186) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344827939109294114947084) (lf 114361826435152) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15503777959) (lf 1062939682751217700) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389090457605734408) (lf 3342703) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16443023509) (lf 8265096200508301541416) (lf 16443023509) (lf 16443023509)) (node (lf 15101206733) (lf 846770197561163784) (lf 15101206733) (lf 15101206733)) (node (lf 17248919785) (lf 846768000416923684) (lf 17248919785) (lf 17248919785))) (node (node (lf 119307817394325) (lf 15033720928) (lf 119307817394325) (lf 119307817394325)) (node (lf 35738356244511) (lf 950352989259120652) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564368585) (lf 1071944681640542220) (lf 14564368585) (lf 14564368585)) (node (lf 17114816699) (lf 936852087995236394) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2617319431) (lf 3522833) (lf 1153051260938453072) (lf 2617319431)) (node (lf 127004935774343) (lf 7379454317788934766616) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259987013) (lf 1062965521677123622) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925349) (lf 8707610878401625505806) (lf 1925349) (lf 1925349))) (node (node (lf 5167521805) (lf 3391821) (lf 5167521805) (lf 5167521805)) (node (lf 16040583339) (lf 116561655005256) (lf 16040583339) (lf 16040583339)) (node (lf 130306960629901) (lf 1062965523690389572) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449976939) (lf 1071950180540858410) (lf 7449976939) (lf 7449976939))) (node (node (lf 3422724115) (lf 3416479) (lf 3422724115) (lf 3422724115)) (node (lf 855785096216887446) (lf 9372080998813587701818) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 102762089264516544363790356) (lf 1044938476770623496) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 140748494602276) (lf 16577880243) (lf 16577880243))) (node (node (lf 3959676955) (lf 1008898686447255592) (lf 3959676955) (lf 3959676955)) (node (lf 12819325087) (lf 122608164126734) (lf 12819325087) (lf 12819325087)) (node (lf 1827037) (lf 846767998806310924) (lf 1827037) (lf 1827037)) (node (lf 141304224653533) (lf 1098979471933243440) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 40133852209157) (lf 3490079) (lf 40133852209157) (lf 40133852209157)) (node (lf 31339370061861) (lf 7600959361861928157208) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912455614601) (lf 1071979318270083114) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852597349) (lf 140750105985038) (lf 7852597349) (lf 7852597349))) (node (node (lf 9961593097067841052678) (lf 3359063) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1466419) (lf 138553498501216) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297862) (lf 7674476113383164837896) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788191944845590604) (lf 140749435043890) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10268876933) (lf 918841536031588368) (lf 10268876933) (lf 10268876933)) (node (lf 12953526425) (lf 8265096213702441074752) (lf 12953526425) (lf 12953526425)) (node (lf 778263) (lf 6051171644292049518604) (lf 778263) (lf 778263)) (node (lf 1135041812513980628) (lf 1153051257985663012) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 105014166282395) (lf 954875284275494988) (lf 105014166282395) (lf 105014166282395)) (node (lf 141300197744829) (lf 122606687879206) (lf 141300197744829) (lf 141300197744829)) (node (lf 6510321749) (lf 828739301008605196) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544365527102) (lf 140751447654448) (lf 14093884496544365527102) (lf 14093884496544365527102)))))) (node (node (node (node (node (lf 286725) (lf 141304358953199) (lf 8707800049377184710706) (lf 286725)) (node (lf 8191210140627843104910) (lf 83572547584016) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 141300197728441) (lf 14161510560) (lf 141300197728441) (lf 141300197728441)) (node (lf 8389369933) (lf 1062926485121531916) (lf 8389369933) (lf 8389369933))) (node (node (lf 79790579942186610048679940) (lf 3260709) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 7822338305145354944536) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668971721) (lf 14966816816) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693605) (lf 765699907515662356) (lf 7315693605) (lf 7315693605))) (node (node (lf 9731956871) (lf 3359067) (lf 9731956871) (lf 9731956871)) (node (lf 1532083) (lf 8264898036627138740254) (lf 1532083) (lf 1532083)) (node (lf 1712209) (lf 639585917098639368) (lf 1712209) (lf 1712209)) (node (lf 15906676941) (lf 1062950677867495480) (lf 15906676941) (lf 15906676941))) (node (node (lf 1237015) (lf 900827138058944536) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 9371954905720602493000) (lf 1531963) (lf 1531963)) (node (lf 1777875) (lf 846754804666581004) (lf 1777875) (lf 1777875)) (node (lf 17114783987) (lf 103365233475622) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1597579) (lf 1157564759124213952) (lf 1062953978281427006) (lf 1597579)) (node (lf 1008911880453079184) (lf 7379454313390888255504) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 46734412161093) (lf 122606552743972) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 1071960074803331084) (lf 1843297) (lf 1843297))) (node (node (lf 110511187370117) (lf 3309875) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044936279962468516) (lf 139648580960286) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13893197963) (lf 1004410481391730744) (lf 13893197963) (lf 13893197963)) (node (lf 7047274535) (lf 140750106034196) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175854089) (lf 3178857) (lf 26939175854089) (lf 26939175854089)) (node (lf 16443138213) (lf 7822284270745919422504) (lf 16443138213) (lf 16443138213)) (node (lf 14027448525) (lf 6125057697579801018376) (lf 14027448525) (lf 14027448525)) (node (lf 1958119) (lf 1062963872007028816) (lf 1958119) (lf 1958119))) (node (node (lf 31337759301641) (lf 12483584058) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150620029098) (lf 122608164077576) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288981) (lf 747685508469276684) (lf 6510288981) (lf 6510288981)) (node (lf 8389615723) (lf 103365501911082) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 10000343173) (lf 3326217) (lf 140753327587436) (lf 10000343173)) (node (lf 1026913085091496068) (lf 109961363914776) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412670172895966150788) (lf 1098994318561935396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445746397715736690848) (lf 8707529813608332689422) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 9597722763) (lf 3227973) (lf 9597722763) (lf 9597722763)) (node (lf 7315218469) (lf 138550948364346) (lf 7315218469) (lf 7315218469)) (node (lf 112713566560397) (lf 129756533588076) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047028777) (lf 103365234393126) (lf 7047028777) (lf 7047028777))) (node (node (lf 114908697059465) (lf 3252619) (lf 114908697059465) (lf 114908697059465)) (node (lf 1098981675118133396) (lf 9298023806540972556346) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 14027399313) (lf 936823494652854280) (lf 14027399313) (lf 14027399313)) (node (lf 140753462198504) (lf 846770199440212004) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 119309428072601) (lf 17046986878) (lf 119309428072601) (lf 119309428072601)) (node (lf 12953575611) (lf 122608164110348) (lf 12953575611) (lf 12953575611)) (node (lf 1008925627771322520) (lf 738667307924226060) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 14020088513050675347548) (lf 8707718980185845383210) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10134560903) (lf 3277079) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 7379535382582227583000) (lf 1384489) (lf 1384489)) (node (lf 48933166948361) (lf 122606955397162) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990887) (lf 103363622862862) (lf 1990887) (lf 1990887))) (node (node (lf 918813498284261508) (lf 3440975) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040583311) (lf 116561923440716) (lf 16040583311) (lf 16040583311)) (node (lf 8707854107422429315212) (lf 140753059438696) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 12617777200) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013756563) (lf 3359103) (lf 12013756563) (lf 12013756563)) (node (lf 1107989973884518550) (lf 9298059838636526469184) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9003002018649834406084) (lf 7674701293364533772296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329415253) (lf 855787294299766820) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12550627467) (lf 954868685058244672) (lf 12550627467) (lf 12550627467)) (node (lf 17114325151) (lf 122606285127700) (lf 17114325151) (lf 17114325151)) (node (lf 1827019) (lf 1153012773467504652) (lf 1827019) (lf 1827019)) (node (lf 139104127525053) (lf 127555966140464) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445881518900173848766) (lf 936852088934760504) (lf 77978150488493595035746308)) (node (lf 106113677910169) (lf 86871082516496) (lf 106113677910169) (lf 106113677910169)) (node (lf 1153027620231151800) (lf 116011631378500) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 14832804045) (lf 8707664920497642422284) (lf 14832804045) (lf 14832804045))) (node (node (lf 79791760605869320014209030) (lf 3227943) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57728185999369) (lf 9298167903037351002136) (lf 57728185999369) (lf 57728185999369)) (node (lf 7969930299079227113608) (lf 122609505796144) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906709733) (lf 1062937482922655764) (lf 15906709733) (lf 15906709733))) (node (node (lf 13892722831) (lf 3408225) (lf 13892722831) (lf 13892722831)) (node (lf 16308986035) (lf 7527136360068471586846) (lf 16308986035) (lf 16308986035)) (node (lf 53331750412361) (lf 738678308946083848) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 107764757299268) (lf 1957999) (lf 1957999))) (node (node (lf 10256524826167014998022) (lf 1134990677303123992) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11585104751532957843482) (lf 639585919447449608) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1777815) (lf 8781289767206029213708) (lf 1777815) (lf 1777815)) (node (lf 2023655) (lf 8560118003799113007142) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1089541) (lf 3227907) (lf 1062957276816310340) (lf 1089541)) (node (lf 352291) (lf 8264898028930557345808) (lf 352291) (lf 352291)) (node (lf 97926681115943859833552900) (lf 116011094540324) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348688) (lf 8707745985290935238668) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110512261177481) (lf 3391803) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044936279962452104) (lf 112161460944936) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928820162629) (lf 1062965522885083192) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040927463) (lf 765702107344224292) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361882121) (lf 3178861) (lf 44531361882121) (lf 44531361882121)) (node (lf 16443220153) (lf 7527172394363048755240) (lf 16443220153) (lf 16443220153)) (node (lf 114912858284177) (lf 8560027915313891016712) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114718415) (lf 1071984265401319528) (lf 17114718415) (lf 17114718415))) (node (node (lf 10330573028832560988180) (lf 13423108168) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9224227823600260169882) (lf 1044951121154342920) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288969) (lf 828750301762093068) (lf 6510288969) (lf 6510288969)) (node (lf 8523833403) (lf 1062942977795948586) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11074117765) (lf 3211535) (lf 1153035866567475262) (lf 11074117765)) (node (lf 10847144904496058220550) (lf 123155503644696) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893181639) (lf 91265035534374) (lf 13893181639) (lf 13893181639)) (node (lf 876647) (lf 936836692953399310) (lf 876647) (lf 876647))) (node (node (lf 10403045515) (lf 3211591) (lf 10403045515) (lf 10403045515)) (node (lf 7315267597) (lf 113262583201856) (lf 7315267597) (lf 7315267597)) (node (lf 114912724033677) (lf 134154580099188) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608430249) (lf 801734202898137130) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 114909770817677) (lf 3449251) (lf 114909770817677) (lf 114909770817677)) (node (lf 16577405107) (lf 9371846811632964010042) (lf 16577405107) (lf 16577405107)) (node (lf 1745107) (lf 140746615554056) (lf 1745107) (lf 1745107)) (node (lf 140753327947984) (lf 828752495148138532) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 7969822190145161576596) (lf 954870333990141982) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17114341567) (lf 950349690858405902) (lf 17114341567) (lf 17114341567)) (node (lf 680011) (lf 7674584201973245181964) (lf 680011) (lf 680011)) (node (lf 1711436585663037532) (lf 1062947375842476080) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 11208351879) (lf 3473689) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241189) (lf 9371783742546483036184) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135164195684672269221896) (lf 122608164356138) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925315) (lf 140747018207246) (lf 1925315) (lf 1925315))) (node (node (lf 112159850864772) (lf 3244369) (lf 112159850864772) (lf 112159850864772)) (node (lf 130854635782286) (lf 116562057658446) (lf 130854635782286) (lf 130854635782286)) (node (lf 61028197556295) (lf 5239505895649074839560) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 129753110380592) (lf 15772246187) (lf 15772246187))) (node (node (lf 1243006692703223812) (lf 3473791) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 4362543129) (lf 8265060184905422045248) (lf 4362543129) (lf 4362543129)) (node (lf 9003002017000365523092) (lf 8707800026287440527368) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 1062952877159186468) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10551960965571011592206) (lf 1135012670153392192) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047669808) (lf 122605479002132) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2056403) (lf 7010528436916257636364) (lf 2056403) (lf 2056403)) (node (lf 9445872513899808129212) (lf 17181409328) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1335429) (lf 141304359002305) (lf 140750106329144) (lf 1335429)) (node (lf 123708011454623) (lf 109960827043856) (lf 123708011454623) (lf 123708011454623)) (node (lf 1153027620096901280) (lf 17181179987) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 794719) (lf 8707691942095406694412) (lf 794719) (lf 794719))) (node (node (lf 110510650499207) (lf 3309867) (lf 110510650499207) (lf 110510650499207)) (node (lf 101716168335497) (lf 102265185058846) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443753096) (lf 17181696048) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443613413) (lf 765693303735009300) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671480967) (lf 3514795) (lf 10671480967) (lf 10671480967)) (node (lf 12685090995) (lf 7084387486198430908456) (lf 12685090995) (lf 12685090995)) (node (lf 44535388905489) (lf 103364831543304) (lf 44535388905489) (lf 44535388905489)) (node (lf 1648378493627318350) (lf 130854501482606) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 1253527) (lf 10603487262) (lf 1253527) (lf 1253527)) (node (lf 103916399583387) (lf 1004392885984198664) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827015) (lf 6272559594774731063308) (lf 1827015) (lf 1827015)) (node (lf 1693418338862825560) (lf 1044938478783889446) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 4630585349) (lf 3293443) (lf 1062963873886077008) (lf 4630585349)) (node (lf 1400995) (lf 7600959357463881646096) (lf 1400995) (lf 1400995)) (node (lf 125908377215173) (lf 1004410480049553444) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345474209) (lf 8781587004781436207116) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 7379454313395251101828) (lf 3408193) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15772115115) (lf 138549740404776) (lf 15772115115) (lf 15772115115)) (node (lf 59928551661581) (lf 140752455139384) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 855774099891798052) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389073414974177288) (lf 3211631) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12684927125) (lf 7600977385056530694184) (lf 12684927125) (lf 12684927125)) (node (lf 123709085556937) (lf 8560036922513145774088) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248936169) (lf 140753864228980) (lf 17248936169) (lf 17248936169))) (node (node (lf 101715094462601) (lf 13826023502) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980123837) (lf 87970326142988) (lf 16980123837) (lf 16980123837)) (node (lf 5973286937) (lf 936836692819181580) (lf 5973286937) (lf 5973286937)) (node (lf 16980598971) (lf 8707691958588081111082) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221798021) (lf 3440913) (lf 8781713136357328388164) (lf 13221798021)) (node (lf 15503532199) (lf 9371657641756916432920) (lf 15503532199) (lf 15503532199)) (node (lf 13893165191) (lf 1004403883113906214) (lf 13893165191) (lf 13893165191)) (node (lf 942187) (lf 846766899428884494) (lf 942187) (lf 942187))) (node (node (lf 13624500363) (lf 3457353) (lf 13624500363) (lf 13624500363)) (node (lf 11476983951) (lf 139650862661696) (lf 11476983951) (lf 11476983951)) (node (lf 130306960629957) (lf 17181696188) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638012073) (lf 936842191719497770) (lf 15638012073) (lf 15638012073))) (node (node (lf 936836693155233932) (lf 3219847) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 16577405095) (lf 9371900854828492554298) (lf 16577405095) (lf 16577405095)) (node (lf 1744981) (lf 1153022668803866632) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 1044925280483147812) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269787) (lf 900827139132686376) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 122605076348942) (lf 1564859) (lf 1564859)) (node (lf 614427) (lf 6272640659568023879692) (lf 614427) (lf 614427)) (node (lf 141304224719085) (lf 1044936275599491120) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 7305658333200028598407) (lf 3408159) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833174537) (lf 9298023787849274884120) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147973) (lf 1044951123436044330) (lf 128106595147973) (lf 128106595147973)) (node (lf 8929278100447367282850) (lf 882808890587643918) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9961376916589078724614) (lf 3391829) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 4362477585) (lf 123159530176596) (lf 4362477585) (lf 4362477585)) (node (lf 100949364644900102929465358) (lf 630578717843881992) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792429645) (lf 103366039699506) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10268876947) (lf 13087408144) (lf 10268876947) (lf 10268876947)) (node (lf 1515689) (lf 8265069192104676802624) (lf 1515689) (lf 1515689)) (node (lf 680007) (lf 1153055654153191432) (lf 680007) (lf 680007)) (node (lf 16980549861) (lf 8707718976887310499876) (lf 16980549861) (lf 16980549861))) (node (node (lf 86441664369572064459407374) (lf 954873085252239432) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926222979120) (lf 1062965520469164052) (lf 175926222979120) (lf 175926222979120)) (node (lf 2056347) (lf 8781415867995595816972) (lf 2056347) (lf 2056347)) (node (lf 69827243663423) (lf 1071964470836232240) (lf 69827243663423) (lf 69827243663423))))) (node (node (node (node (lf 1335431) (lf 17249050849) (lf 8781713129760258621496) (lf 1335431)) (node (lf 123708011454609) (lf 123154966773776) (lf 123708011454609) (lf 123708011454609)) (node (lf 1614019) (lf 1004393987374891044) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 882808890453426188) (lf 1843423) (lf 1843423))) (node (node (lf 84122371432581) (lf 3309873) (lf 84122371432581) (lf 84122371432581)) (node (lf 128105521160357) (lf 113260301500446) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893214411) (lf 140752455090226) (lf 13893214411) (lf 13893214411)) (node (lf 16443547813) (lf 936830091722620948) (lf 16443547813) (lf 16443547813))) (node (node (lf 1187857) (lf 3228003) (lf 1187857) (lf 1187857)) (node (lf 12685041829) (lf 9297996775047603634216) (lf 12685041829) (lf 12685041829)) (node (lf 12396644407632502292496) (lf 1062937482117349384) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040943823) (lf 140750240350270) (lf 16040943823) (lf 16040943823))) (node (node (lf 1302679) (lf 11274616867) (lf 1302679) (lf 1302679)) (node (lf 138001528610987) (lf 122604673695752) (lf 138001528610987) (lf 138001528610987)) (node (lf 1630359) (lf 8707529812508821061644) (lf 1630359) (lf 1630359)) (node (lf 1693417238545760312) (lf 8707800042780114944038) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 2483200005) (lf 3178761) (lf 1071984267280367720) (lf 2483200005)) (node (lf 10773348921001831055364) (lf 86871619387416) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412670172896167502018) (lf 1044957720103157796) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9445746397716005191888) (lf 9003074034455920082956) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1138699) (lf 3522881) (lf 1138699) (lf 1138699)) (node (lf 3288686629) (lf 112162668904506) (lf 3288686629) (lf 3288686629)) (node (lf 114912724082885) (lf 116012436914256) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870068535266164902) (lf 140748495519780) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79724190736521) (lf 3482023) (lf 79724190736521) (lf 79724190736521)) (node (lf 846777896962130068) (lf 9298167911833444024360) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 123709085556881) (lf 7674611221371986198536) (lf 123709085556881) (lf 123709085556881)) (node (lf 15906709713) (lf 8560036937906308562980) (lf 15906709713) (lf 15906709713))) (node (node (lf 101715094446217) (lf 15033983072) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823350956091) (lf 1004396184787566604) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564368537) (lf 1098966279404814348) (lf 14564368537) (lf 14564368537)) (node (lf 16846315707) (lf 1044938479052324906) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1543626759) (lf 3178773) (lf 1153055658985029712) (lf 1543626759)) (node (lf 1368199) (lf 7822176175558769311768) (lf 1368199) (lf 1368199)) (node (lf 57729259986953) (lf 1098994318696153126) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990885) (lf 765690005200125966) (lf 1990885) (lf 1990885))) (node (node (lf 9887797105876965343236) (lf 3457357) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040419471) (lf 123158724870216) (lf 16040419471) (lf 16040419471)) (node (lf 8707854109071898132676) (lf 1099000917779185732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960491) (lf 1098971778305130538) (lf 7449960491) (lf 7449960491))) (node (node (lf 1812127763) (lf 3441021) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974287270054) (lf 7527172407557188288576) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 102762974726248130400632852) (lf 1062952875280138248) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315699) (lf 846777896021721124) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671579283) (lf 900827140340645946) (lf 10671579283) (lf 10671579283)) (node (lf 17114325179) (lf 1004407180038225934) (lf 17114325179) (lf 17114325179)) (node (lf 1810643) (lf 7231871351402665394188) (lf 1810643) (lf 1810643)) (node (lf 141304224653501) (lf 140749836845104) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 22541666230281) (lf 3522847) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786647049) (lf 7822320290746845429784) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035269) (lf 1098994318964588586) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258181) (lf 7674728318260832927758) (lf 7047258181) (lf 7047258181))) (node (node (lf 87420906365067) (lf 3408215) (lf 87420906365067) (lf 87420906365067)) (node (lf 1378133375235407890) (lf 139653010145376) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 8191291231262545068174) (lf 8707493781512778776584) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980484331) (lf 103366442352696) (lf 16980484331) (lf 16980484331))) (node (node (lf 117108257235077) (lf 1008913528579162128) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416524441) (lf 9371900858127027437632) (lf 12416524441) (lf 12416524441)) (node (lf 974919) (lf 6124958620587021942796) (lf 974919) (lf 974919)) (node (lf 2023543) (lf 765703199339659302) (lf 2023543) (lf 2023543))) (node (node (lf 88521357582479) (lf 1008922875703066708) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115691389089) (lf 116009886548010) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510321741) (lf 103363488645132) (lf 6510321741) (lf 6510321741)) (node (lf 14093884494345342271550) (lf 1071986461069115440) (lf 14093884494345342271550) (lf 14093884494345342271550)))))))
set_option maxRecDepth 524288 in
private def p39839 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43fc47b5129921a449e4b48966a24b0c1c1b051238f6e448630987090fdd446e1ec86252235447e4869064a23b0adc33b511b833e419a88cc26106cd445e2d9862ca22b1fec4b38969222722d41f85111878218743008d512202256c2b9895d121e18b2887c44f092944364ae895aa21718741de81dd03e1442647d891712c61f2a883c47511a723dc4ae88d2a20b0c8c1b051038a9a169c2af908f20c9440630d87a31aa21fec4ad90ff92ba25aa435c55f035e23dc4ae886aa1fb07c42c187faa1f70f6c40550f98f9618b4845d08b12b543de0cb81cea16f1d8c3e5487d922e21f26b9c915122e254a6b8c3f11adf21d46b6c9691169359e0cb878d06c135463d187ca9a8f064c8334d3f8c3e42da696c1e10409343630784310ad133f61b785b90361222e04586bd9116255441f46bb8d7a1aec2d14bad8f7a2eae3c6880a9143204c40747e5a17235440028d2d04562eac5d68d471ace0afc16682cb1a7e35bc67e8d5b046e1b9c87580cb20d60e6486390f51a1a00fc0ae8d6d0fca08fc440895511420c143a890e51ae11f965d68bab1a8e001469682cd1ade0afc69f8d5b046e1b9c83582cb19fa43ac1cc90c70cf21a2c3f2870c9adb351c0028d2d059a35bc1408d731ad943d602680eca1e7254c878c91710e143be06580e4a1db21cc44050e78d26427436c4d67a1ce359c85c8d51071234fc11b83871a8e00148768d2ca1d308dc87450e7a1de439c69f47e58fca35c2877c0051a5a08dc6a382cb059a33f46ad8d6f072643aa85ccd4721720014696823921ce34fc876d0ed19fa43ac1668d6ea1db001469682cb1a8d43ae37390e981960af285cd0b921cf351c00282bf1a5943963f286970e1903be06a85f881d703ac00980eea1c71f7c1dc50a78b16163485350e18c1215aa86cc5f920c2131c07648cb9216232a86bc0ed218f132426e85f8a12b114424a4d698d6219da4a0c453005910b620c8559085924ce2de85a2925f015484a484983ce0794016482d878e0e92415c957109120a6414800e849b08b4356824c892f094c156439783ca0ea20eac82d001d00160028d5a800f013c26d80ec800b351c19b8d0d072e0014003802f0072010467e8d69092e35bc1618d3f067235c418f8d510ea2431c1338d4704662eac5d680cb01ca03b408f84ab09b6136426381d51add0e5e19b8d0d1a8e125c6b782cf058633f469f804f01960394076811f09560c7c6a8815d067235c43a882311ade032c86382671a8e08cc5d58bad126615646b484d9098e07560ea86db0dda17e41cb90d90ea208c434183eb07721f1437e882b125d24ce25587511ade1a0c06590c704ce351c1198bab175a20ec86f8d6909b2131c0ea86db0dda17e41cb90d705f60fac1dc87c50eda1bf44a089471265435e0ae87510462435a24bc3391ae20cac6aa84971ae71cf46b950cda19a0bea223c41f09b6111a86fc4190d12156421750dd8b7a15aa86dc4d7098a17e286cc2fb21af20ac44d50d582ba1d4420c86890ab220ec21784ab0e1a1f144a250c79a8e08cc85e8d690832435c1238013005e013c0298cfd1a1a0b041678d3f1ade356c86386e7057a0ce46a883b51ae21c34344855921a9435e85e8d690832351c33c869b0d3e35bc6b882cf058633f469f8d5b009e032c19b831f1a1a3544076855900824356255883b085d434e42f887392aa228241ec1b1107a21ca868c5f309c925163b681750fe720e44a247eb8fd6178c3f94943883e111a492c419085e1db4464888f9276250a41dc15d0ea208c4461882b90562284181483192aa222a35bc831111d13ee32c883b124901c6210807109f61adc22c50b9a17234fa867c6e30dca17e2866c88b12aa226a132c677005a099433b802d0f1e06841b250c7809e33f40098d4704660b3c6ad8d6f072a431a452c15d05fd20d641a88a4a197107c02b86a10885432620f80570d421112863c6e705792196116824c907320e443250c5911a228e4ab88a2801708c413c800a892f1e4c6b6400b892e002c18144e98b1e0d92271c4e90bc2138a861c4a309c943062e28494a17f212c463c947118d09461168250a17b08cc02b86a1048d22164a38884a1771bbc06b82bca1730e546ad491f9062247c32c50b78c1216ec32050b592d221d2859c05d092d42c606b85f8a15f1d6c348877ca15b034c2fc50ab8f061e74854c3f5129a253c45c50a78c3e18ec31c88090be613f2852c93f11ad428e30f85c10a8a1902697c27504d234ba850c61f0a4a127c27f509f8c4241fa84ec48308ee168a645cc8d1916168a84dc7c10f7e19da84cc70b0416425e0f0802c892f1a9c1274491892e162c2485095883e159434e8446a12717140e850918b8a074a847c90f211b257447b508b92ba243a844c49b0975421e1078a46a10b087454c5083870a06040e8457d8b0615f43fd50818c3e14ac83fc44f0a0541f630f85370c1618fa83dc7b70fe141e624f84dea0ef188c3c687bd10220b7c1d5507590ea25a443450738c3a07743d781f320e31fec837c87d122e25c2836c6ef0bf1075683582bd073217e20e5c1d50b1e072a835c39701aa0af21d3c8c512ae23b21d2c3a70bee0e92834c6a50dbe1c5a385c19903be082a381c7030e1619da833c1e30409419630b85a70bfa18b2831c5ff0c2e1464314c5b30c51418606480cd0bf1) (ReplayFast.packedGroup 6 0x16ac3b5879b12b7252c4ae895b0f954a064a58796a4ff0de40c091d2a4fb18740c481f0a4f7143c91f5279922a245c45e836d07ed35b60b581ce87df35b41f752778b6a1b1c3ce52758f6a1ecc33b52738bca17dc3f85271917223564a788d4a4df45a40d5526b8e0a49aa932c8130f62184c932521f8c1a487a936c60d2325491692281b0a4d71bfc33b507f8e5a41fa934c79d0e1e1b043a652678216056290ac7b12429499638487e90ee21ddc38e51c78c361ebc8e351c38c3e18348e152638f3a25244b3c9690c36259c3fd518d8c3e4632897d12f24c315d42b99070a4bf08340c98625021605641018093013e077c84b525d832618942f2810b0405464e30f82152325496e3d88813175549060419240a27b1ec4311878d22794966311872910121674087917ca4af16c43d783c3225d49463129250a4ab1ec45d552538d8e020c21384748ad716fc2b54bab8c4a0f9c5d5525187d20812927c8e311a141fe312907ea49b038c016507f823641fa2aec54d0ab9492e312860d0b860844321521da43a0fda906c1b1241a21b2924c61f0c8618fc923c5490441471630e91c4a48b160c3ce524386da0fd2920d21b027623544a78856a47f112c239523d84660d02915c053030948161a0922b068521d61e0878306da18740c485b9240a21d241bc00f121620da908c3db242145be30e916ea4770c1c1eb922103ca079c8eb456b8ef215aa91cc68f0ced48de0c481aea46b151c0ac523380fe06c2918c28b050a0a3c69451c98c464722917c3d7244148b62a6816b0abd48561dd9214a457014c1235229832e4242913c1970b4548960cb81cca2bb113c8ae5223929a48364a7920c91f7245c47d48c18c3e464a42ec8c110b9238e4b488e2a4431edc1da91368367011407241ab836615d40d55201876a480290fc81f2345351e30f82111a8d48563119214a43b06bc8b388b8a29f153c8a74d0d8a9e343290dc6c70b6a020c225851108e5486602880e4a42f22fc1fb521590262eaa909c6130e121fa2908c3071acd483e21b8566a41b22e41fb50dd8a9e18443bc90dca4170f640cf81e30c4a419c8b9820a8ad7153c308856aa413184c3f75207922a245c45e83f6a40b25a445a894910d20fd43ce828d0361480e296909ea403078c3db83dd226d47fe38486130fe147f63d4878323e935c630e8d709acf0de46b351fb8a9e15aa8fccd510f360d7e1af895a9adf0ef40c483f11ade442a8fbd10d116d2eb630f83db10322eb28fac3c320e3186c83851d58b7247528f9d1b70f35445630d9114a3e30f3c311881b175947be8f683430ee61dec33b51ed830605ec01651eb8c4a067c0f1820aa3d3167c2ce8360a3cf05ac1a151e58c221fc28f1c821081d47863c691bf8c4646fa8efc49f0bf146fe1ed91bea3b31e3431187b107ca47628eec5f509cd476e31183db10262eb28ecc8131015475e0cb837906ba0d842c691b504be07440be802ca32b185c30087a3232921d643a896703e217643fd51d5835e43cc3cd435f92ba252a1aec35d0b420d7a8bdd17b0f2d41c683881f0902f1e3440b4411903610428e9c197233b16fc0e748178c46205c8ce51d1878a0ec48e7c375081947362f185e50751472e2a6876b0abd47261ed8baca38f1e0c1df9114a38b07c46b783f4a387207c32151c19ada0fca8dfc7bd237d228639586230f1a22828dfc72b102146f638484e6a26317942ee9130a37702b484851b98c3e20948c951b7a11a252a8dac09f012600b28d9c19f0b860df40e981cf02fa34b28d8c783220146be30b85b10c0243e2457c95d115d46b602280e8a357252c3cd51a9a24e25228d3c44b11fb25a447e8584a34b1e1c3c58676a347187c2a185c10c7d22fe46088bea34325bc474c93f11d1467e384854109c946763d8880aa33702040d851998ef218443f6519782d61d8c1a151958ff644a431651938a921912411c8232319464631283e120cd463e40a918d8c1a190a2b5c1810ad5461e84d9186a3170c1c1a151898aa617e28c3c3d707520eac189911ca30b02043f25183a0c200b28c0c0811a2545fe1e58410a2fb14d4281517b8afe11ca8bcc60b0a7a18fa8b2c3b322c945de2138f20879318941e44d2d8c4a0f346968065041134b631283cd226634b40ef802ca2eb16bc28d862a87930f248335173821608a289fc8b5117a25a448b8875122a44fc0f8517182ee00b2870c54f21c145be88b8189123207c443fc8c110fd45b61eb8360a2d7182c29f8640a2d324448b3c94f10d943f64b490fca2cb1edc3f65163916a22f44b4891710ea24540f885cd0c5935c66b881f09adb35b44b35161916a0fba8afc62507ba419a6a3c3dd1a8d457639484fca2b70eec20a5135a26a21d28a4c5b30c2e07748a481f0a2b31eec3dc8676a2af008c07651558c461ef41f08810a2a7153c307856aa2a3153c2b5514f8862159a8a6c54f0acd452e48b8914a29341d40d751478312442a05ec4530b4502ee05d80110179451631183e91015450e43a8969228322d41f9513f8aea18b289ec72b101144ee18383a4a2731ea43e55137860e0ea238ec71d0e4619da897c61b225d44d64b4890ca1fb186c87e51338c4a0f34898c19f040944be316890d12d243f643a896721f944b60f080ff040521ae2d6854d10d544ae83290ff87e2245448b88bc91ef)) (q (ReplayFast.packedGroup 6 0x1afa99fc04b01694cf63c683e7102145163d89144a677019405a533991d221ea05ec06d01794cde93a85f8a66b1354074522d8ec648b2999c7a30ff14cc62c1879aa65f0ddc95b532d8096011427152658f624994404532b8be6139426f805108894ca60639218a64f01340725325894219da991c78906161d82990c5d50ff14c7e0f8931d8bb21fea98dc2b5075544f640a913ca0e716ec8395319894a1c7c27e52f18f061e8c467886712da257c4a992f0a62f1e8c3c187f8a62b078c1055313808e02d2988c04509c14b46333877c8337066c968530f919e4c3643c88e71a594c2e2c0879303614c2600d80b4a60f1ebc982c7830ff54c0e21392e6a603128c27051958f06465297fc44b09e94bf600282aea5f7012c22052f98b1e082a97bc4a10bf14bd605786d702b60564248805125e7031c0764d2f834234ba978c7f90f2e1f1c38786c10de61d22977c97110fa07d2976c10f0a014bae0878158a5d31cb428052e78bfa1dac832908fa11e156a972d1290c594b8e846890f0c594b862fb8810a5bf237c47c52dd8aba423496dc90f0c554b660cc802ca5af1e0c96ac7a30ff54b4e2fa8504a5a30c240b452cf8d3a110a8d5d1b70ab521ae24f84fc8b5b16b43b586050abe21ac846858323554b3624d84f4a597175c27a52c9833205a2469c8d308dd4b1e1f192b8a58b1e3440552c3902a4722960c69308854afe1c383b8a57b0514050894ca5771c3c95cc25305e14ade1298364a56b032c07652b3a3d2123a956d2ad0f2d20a6414885ea5631bac15e529f8362459c94f52af8f62202a956c57f08d94a7e4888630a52f243431852918b7218c292bc7b11011494e94b880889e7126c2795241864a0a541b151fd8d820aba8bec25322eb0c1c1ae516380aa110a8aec10b23d544fe129835ca20713042fc50b3848609044a1509983aa2102842c0b92107011c0258568a0ef068403585a2a0e7182431f4d2f833600b2696c619253d25a62df929092bb14449204957833e34b24aac61722c5253e30b913e924b1a24492494d8c4a42624a3c1dd23f924fe0ee9256927b16a4929493b8bfa440a49ac3d720ed24c61e19072925b14b48ae49238c4245f2490c61722e924761398d2e914b08c4452491b84f642ca48bc5bf21052006108908483e718740f9424b845a092a318c6170c610c0e1188302860308c4180430584620c1217fc23105fd0ace11782b288571064215442f883210ba27ac61909e9157e2a6855e8ab715342ad462f8c2e18ba3fdc61b0ff507de30e81f683df18740f741f58c3a07d23fec61b0ff91fe630d87f889f3186c40044f78c3213e2279c61909e508fe30c84f6845708ac11f4867922e219a42dc91710b520be4a3882e9087251c42148ff92ae23fa24ec957093907564ab81d4918b255c462486192ae2182441c9571105242e4ab893091bf24fc46f4859927e2162467c94f119d24264a7894c91b3257446c48dd92ba23722edc9690bb522b64b488ac916722cc49e4907916624b2479c8b311e5233645988cc91e3242c47848539216214a422c90b1089063e49d818e915724ec45548639276218a481c955120520a64aa8828920b255449a484d92aa213232cc9210cb1240e48d86589203248c32c48ff923a19622edc9070bb5236648485da8b0b24142c248cf92021612433c9030b0920ce47f8584893b236424e444d919e11320c7c867031d003e419800e905f20bc00752ab8f0647d63d781dd23e94aa6353824f845a093a0f8c61d03e14a9e2d9862b8c2e18aa8a7c5bd0c1e453a3ffc61b0ffd483e308920ea2d7187c8b5526d903e49b283fc52d20fd46e610f91b8a31f188c8c748238c3e208a86fc04121bd10fe20f843e888b107c22247618aa61d82835c23720d505a62aa8168848f08cc12346458c3e1912321c61f0c85190630f86408c7f187c31f456f8a9e15ba2b4c54f0ad115b62a7856c8953108c2544441883e1102221c41f088513fe31084fe8c8f187c32344598842116215ec23705791406310850089fb188427e45038c42140a282c6210a09204631188109013188c404480d8c462032104c6250411080e3128202a0cf189483342058c4a0812103c625040d202e311880a901f188c40750fb8b8243ea8f5c3d923d5205e1e78816a1d708dc87550bb846e42ea83ec5c120f91c2e312870aa54b06440e652538a2e494a951c19f07c6082e312820aa54311442d1529f83de175c27a46298b66185c0d891690c514a762d9883d20c94a6e24f84e4907b20f448c5149831245228d4d1a90f354a6613086bea41f153c3ba920ea52f1dd43b7871c8acf1b1c2b352958dfe4692949c6b10db14a460e781d302f246d2896c62522594a3603c8425091d45e61ec819f06c1445e360848ca1f7187c30585370c8143e64b188e1922e238248ac8fb12c5235e30f917890e3185c87c486f8c461ef487d486d8c2e445c48a8911122e253c4a9886d2489159e2a780850b720dc494685830afe06c44378871127e245c46b895308e21e7c21287630acd03fe07f8105005949162dc8371010a1b1c922462d8c2e18b2947c7a9235d47f60c491fca51b153c2dc83710d8e4a2c3ce858112a2254c49f891711ae21c423881ab084a05ac2b4528b8b720dc404286c7036243cc3ce52898422073a943c49f250b182c29284dea507) (q (ReplayFast.packedGroup 6 0x34caa5cd4d71fdd34a6a5c8d28a9af3dd41658e2aa9ab3db471182cb1fcd534e1058222a9a3004c0118184a99f09bc13a8f50a99b009c00c80eca99707a42fc4f679fc23d9c1669026a9930124a63c69b048d531642e8918a987083c10254c18a4a18fa411c21d104552fe7b58e2105963f92a5ed061264d3df67ae8dd5059e3df2835d0bb0dd641ac2fc4d739ae61e72a5dc099005952e613d8f38a96f18242dd8642a96b16c431654b38b9218aaa15c6d7285552c62ff862aa95f01449a54d91824e3642a56c23504660aa2a55c0530add4f6602980570ad120a629393d883b700cc93e81f50ba6076c0ec805b119e05d420d8828a4a71fbc92987eca9531b34393874ca94f180431545cf90f623a443c861d01ea112c46785cf09e952962dc81aea94708242fa859f0a0952860f18222a93f178c2f283aaa93b151c36b8494a937095c35f54998a8e432a0cec59f033a13fca4bc4a70059525628185010b3e17d41054d0d8b7a3432a49c6e5095152462de8494a91f01340288568a91b0254083815281ff51d407f52538f624a5492940ff81fe425ea3a8209040e067484b548ba34a203aa44c101020e00b2a43c0a1012a00b29ecc729093e1d3427e86cd0da616749ec54858b6618b2a41c0af02b151861099460a5b7109c2fe908911ba4b6aa3cc44b08da2354a3c54818dae1d32a0fc7af283d51fe2f984dea8fb078c103410988ae042427f547b859a3d22a3cc91127c551260579448a8ef2084890547583be066410252e38bfa4b8a964c1df259151ce364808b28e32114495546f8a8e4bd2a36c1df0bf151ae285849b047d47563b191d4a8d31edc1d454678be6203222ec45d0ab54b660ce92d8a8cb042c103545b8c16516aa31c5ab0b6a29fa209c3c7082551861e8810b0411517e1e88208a34f18648d351f38ed647caa18c60b286151762e085450c8d516e29f8644a8b317042a18646a8af046c103545580f2123aa29c4270ed64162a28c4271e4947ce8f9855aa89f0f4c40751098c0a1dac884855ea89b0af416f87bb1021512e37d87cca8931b5c2a38490a88f163c3215441a8825124a238fa6a8930afc1658deca88f0b146ff54419ea251047a35445857e0b347e05443858e3fa2a20c2c11b95121e2d88486a87f172c316543da25218aa243c5ab0b722a2a23dc48708f6168a358c6b30d62168aa1dc5b10b7216d4540541fa83e18aa2aec4270ab950e648a8d50a3531e8c8d487fa9ae735cc31554378b7224248b3879d0b0606baa1ac0f528594b7e21392dea86714c432254318a7a1912a17c5c10c8550b66bd8d05025a3922a15c44f0a5a1252914c0b106fe48a2a14c35d284f0c9415254258eee1faa9e7c3b3279d4cae90f860d0a7a1c249959120a8470f141d88307239950861ba91e3876e478aa0fc967121950761b8807f0355506e309870909bd50661e293eca82f1dac3cd54158f46243c88694138ed61f2aa08c54102a9503e00980b4a81b1e4c71d53f3878a0dd49f9540b809e03928bec3c522f95026068802ca80f046c2825405879a0ec41ba91eb060e500e1ae82d70749500629893ff8e5a1d329fec78d27d54fee2f0863ea7f30c3c33b51e38796478a919c37124654fde2938500a7eb108c2fc53f38762103a9f8c76b235d4fbe34f877ca7db0dec20753eb8e56203a9f4cd7320c94f9e041813aa7cb1b9c38653e38bfa18aa9f0c72909f94f7e89a9064a7bb0f4c397880ea7b7168410553d9a2b22022892c58f0b1a0f14892522b860e48841a1834102c648aa9ebc7830f354f5612982a6a7a7090c15346d58d9e1b5433b53d18dc219da9e7c3c5081d240648088cb08554f3687881b0a7971bac33b53c98e5e20422ebc0f50bae08fa9e3c2b707554f1607a81eea787443430287caa6a707749a953c18796103a9dfc27f1fbd4ef634c8442a77714f469f53b988b2168a9dbc0f525fd4b7e301908925be156a9dac55b236f46dc3cb4833a21a20ca9d9c5c32763182c29e8640a75f0e140e953ad90ce254a9afd35f03dd4eae22b81192141462e1da918aa74f02c448b53678162150c36b85c3274e12444979366a7531a7421f53a78dae150c24a53a5860e45b29d1c4a309cd4e864a9939fa29618b29cec0f51c9d4e6e384870508854e6606380e4a72f1ef440853958b3a12529c9c44f09f94ab630791530ad21d8c21292aca723175425e52958e0a4a529c7c49b0bb54e3638485410e9d4e2e0288440a713110435153878b42073a9c2c5f509c94e0e34e8444a70303d40f9537f889613ca96ec5fd0b4e145421392dca5c74b8c2af537d888a1a64272537b84164de6088811700594dde07893758a4e127c97453738f6e0ed43f852659026499283cc52720f145ee04186c722f54dc63968922a5fb1184360846925f94dbe12a8076a6db02ac0e553698c4a16742c89368a6d70c4c3b05369902207f42fc53678b16167c0e853658d42250a9b1c5a103a5244e4748912a6c3064c0e9535f8b0213d29aec0e100594d6e2c985f88baf175c0f7535980d20a9a92ac81524a94d5e2ce8504a20f109c30191070ab94d5607a8930a6a70f0c93e535180a2110a9a7c72d09f94d368b3930ca697031c0745347833e4d1a9a4c8d508dd4d1e1f18204a61716dc3b1856f084a11d4985846ea68b16040d853438be6139a9a0c25b0f1e) (ReplayFast.packedGroup 6 0x2ed45128bd717ba0b3c5f08bc317c528965da8ba7144a179c1f5861f0b3618942c48bbb17822f245188bc317de0fb464982d1184e0cdc6338c1e97df320c1678cb09787188c30f8bc297932f041f586230c3e32241678cd919b62f0e3ef88269783328c65c4bbb97762fbc6118cb4976b2e9c51285e707d6187c2cd86250b122ed45e18bc1178e0fb45e48bbb066e0894633d52d044d308e192952a983f0facaa04bf385b60eb25e5c3eb162f187c3128b16977f1d441824bbb97762efc5e88c2705820b6c6114bbf85960b145eb82db18cd2eee5da8bc117760afc16d8bbe8bcf179c512ca25174d2c26195832d062e0cbc6258bf9193e33b43a8815d0d160c14876822a944b0fac5f945e7974e16642cd8a250bce335c64b8bcb183e0b2c5848c4a98a30faca854c1f992e2f2c1608c80961732a411547db8d221b622f3cba7144a0fac311861f0c4a2c2c60f8227044a179c61f88270fbe32922f3c0f1174e28945858c1f0bce0fac30f91050c46536455445e787d6187c3128225044e44142f485e70b32166c2ee8589070e0ee43ef87db0ad64c8c6528c3f18a20d8c11c832103a2054404f80ad09ca1d2422087270e421a8c4d2867698a317ac2f3823518a2097c16a817d02ee03644d2802c994b16642cd8589063e0cdc1b181d105c63292584c31f161155160ee927caa5f187c312952ea20b187c3128227044a02ac24b4c1f974e03c41f5861f0c4a441460f952fa1c6089a60fc3eb174e289458580f1220a2e2465b8c1f0c46187ca6cc3b5104d307e1f5862507721f6c6288c1f29b22aa2694c5b51a5132de34a8cb6a9b354bc54a4b898c3e18945c45105aa161d0c0aa4b0b974e289407883eb1616315c34d950b0c3e1894882804921c6091a882d50b0e82055265ac61f0b3618942c4951098af2f1c61882cb190d2c2e5e383eb1616315c65a4cb785422ee265ac5990b3632541938362994b05443a44c57aa16187c2cd86250b12315c171874902a2329464a4c578e861a5414a8155177301241234b8983720892585cc3105a2332a512ca2517922f0c1f68bc0944b289466d8a31992e0fb465b4a2587d6179c2cc861f0b3618942ee8cb5194644145dc83b50fbe089c112856b18ae0d84129831f06422c145cb8c3f02a253a42728a31144a2e241e083bf16152ee61f58bb8a20b328c2cc859b220932d61f586230c3e32e465a8826a1c702ac1124cb599121f7c1678cd89953016c4448845010d329e04588451111329619e9510992b17a42ee87f11771323e19083609773188c30f8826974f2ee46048ba7180530b618f832b06c12e9e1f582cb059e0b045fd8c1318020cac60283ed181a306c1c990e2974730c413f8ba6972f2e8c5cb8c2705062e7a5cbc28904fa2e5a5d1cc83185a09fc5d14c8d891602da645cca504fa30ca61bc1bb04492fce1bc954097df0514a854669844e052c0e842638cd2098c0164b1786f22c5a5c4cb8917de09f464784b117812fbe5e184b119512e265dd84b1187528c62cb85990b36162461b8c8b04fa329a512c5890b36187c312822503a217748a885e70c4628940a8814b29b22e241f68bc3196a2fcc6538a3119512e262ee858922a2188c64a8bef191a323c5e08a318ab212c45c44a258c46187c312822718060be451283bd1461315e2cc859b06ce0c5c1b242518d6e0942628c35906a20d1260fcc1f1906309c1358c50983f551460f827d18ad551613882691859550e0bb819aaa2716642cd951297332e646288b9f04da309a5cccb9904d209cc5cb4b99973209fc60f55418c3e1894112553f8bd617a489b553d8242016c043553b8c422ac2651cca3190d54e612982a4aa6f0e141125535aa163032a99c601127d54c61128c1aaa5f187c3118589156a2ae449f86010bfe17f455b8aaf15661de48a94b2d8bfa24fa584c2d506c52c1631186251606188c3128b09160a0f0c5964b098c4618941de83bf161154b60a281d0aa5716642cd82e106c5546602e9518aa530174127552788d61b22a91c6210c4a031ca91552590622192651c3ed1945548e09f8cacaa431a94364551f823e039a58bc22518111d56030951882c31d540b081d920e12c0e58b8b0307822c82a8ec8310495546e1bc81d2aa331ab412755178c3e18941128bfaaa2b0ddc9ea52a980c24aa2a89c37506c954460e88224aa1f1e0c498550d8b6218c29f1c5a727c5542e30f8625044d54262ff912e913b210c44e5507849e54163649503920e2252656c065023930fe61f8cad19060a046164c918b86190a61fcc3f19220a146134c3f84fa0a2c61f4d4385020a1c6a155018682159419f50bf807a10ac85f80dea9ff1a6c410870ca9fb432c221804b055d53ee24090caa9f32334423546587a25192a7bc5c3043645aaa7ac44b0a1e13d2a79c5c3043a073aa32c21328c953c608d91eaa9df086420654ed808a04fc9a547258e4a115427e54eb8c1e127c29387070876137a99bc613266d53a6242869300961112a73c5af0a1e18aaa72c163019e00b2a53c5af294d538e2d78630a26b15c42c0862b226a07c2a70c5bf013e05fc0e654df9bfe3d441688fe8a9bb012c34984850885536e02780eca9b3052c0a884e0a9af18443098942a5b7005c01280e49a671a6434e87ea9a53145496d4d279a520a0413a828d1a4d34a6694828704de)))) (q (q (ReplayFast.packedGroup 6 0x106c22647cf8d3a1f3a69bc60b2981349e0c994c299db032ca6d4ceb8b72518a673c3752249337e0cf9250925b188c49643c983260f225e6c5bb1799208e2e1882299b716f49074cd98f5e0efc9824ccd8f6e0ed48cc4cc186fa065ca794c338f460f0489748b1871a22c4457887d12d630ca65cd14303e532d6281850108ae525a5eac307048609045ea4cb19036103a3c5c21d296d0f2610783c88f0f1e2c3c391590e3a2032499c54f126532a685a861d0f52442c0ee85790bb532962cf858f0dae1cec24a4ca38f0647e264fc197274d325e035847908b132561a4833f0eb61df2649c1e30c4a1edc30985f89917126ca7a4c89a04a0fb48074c838b1a0d8a640c54109c131f62d3910898eb0e0c2064c6792d644343e34c61883e108c9424c5187960bc2625c5bb0c124532622c41f187f16fc0c0856898771f0c2fc4bdf8a8e2fe248ecd2717be247479f827f1a6d30ce0ee8c318786309e3fd8c238b0607c260fc07f0c51306e22580f50f064c3a609c019004e03940768c0d8a822fea602c39d0bf1300e3118551084230063c6922697fb1edc2fc49fb87864e024fac9fb0a1614544fa49fb93f6143c4f94bfb883e108ca0d4bf9883e108405685c5091d2fbe29a8be097cf107c211861323792f8e6fe8e17058637aa5f0c42308424f825efcd271a923d5c1368f8a97bb067c1b24bd786de52925eac35d04b2096c424909b07512f4608184a709fd2f3630485689797094c1eb83648f9f159422247c98f92172c3e74bc98d8254525d9c5cb0bb245ba5d4c2532a252e9e22284de9733166462b8b93144a2e5ca9f90ea944b321c5128c6e972f0f1c8754b058a1e2b2a223c0510d32111a2cccc870b3230c42cc8c57057e2e4c63790eb07ae54fa2ccc61f0c4a2c1460495370b312c5e39387210ced16665828c090b3254bc65a4599960a0c942cc4b0b899a432a2ccc5990b362c261298362960b2c5c5848b05048d2c2634d869f16152c160298049196a3022334cb270ed62caa2eec5dd0cd216642cd93a48bbb19a41f586230c3e2f2c1da88270bb9246e116891a928b1d444a245dd8bba099c33483871611179e03480b28bbb2c145cb866907d6188c30f85dd0bce0ed441382f3192d179e5828669060e17ac2f485e6972f19a42f585e906560c642f3c3a905aa0eb22eec669070e179c1f586230c3e2e5c41385dd076a01345c987d7060e0d1a582c669070e179c1f585970b32188c30f8b05002e0064022804f009a2e645cb8827076a2e4c37f87330e7a1f5c38286bf27f20d1a5cfc14d01c92c163348387160a17745cbccd716132c24195832d189600fc5fc45dd8cd20fac311861f104e0ed42ee8c87172619a41da85e70e1230c415f92b518dd2c1633483eb0c46187c1798b05104e0ed464345dd86320cc419985dc960b318464b826904e609d46258bb3196e339a334c3eb0c3e18945828379044a19a2518c237057a19bc01645dd8bd217743f883470e0a091a512c2bf186119a61f5862314622c1430f8c1b104e0d4433485e70bd2165c2cc85dd144a1fc499190eb0e661cf438487050dfe0bb435f94cd018e19dc5c4c01701d928961f58623160a187c60d882706661f5c5124b0587d619a4604950b0cd2302466b8b89160a094c2f3814102960bb439b82ac971328c42cd8599160a094c1b18309047219a42f3859701960b6c15e8c090cde31440a58077054a013c0164b0587d619a42f38cd7160a2e248758c95064e2e4e6658c87059a30c2582c66918122c141f58a310bce16642cd83632a560b8c5ee8ccd2a16053ca9d84ed19812e263348c0907d6542c518862507d60d643348c0919ae179c30f859b0b1205040a582ed0e66325419495109617325466b4b058cd230241f586690bce335c5828bc3172e052ca854b05987e013c123869b0d3e325252ac04f298d28c6518866905e6321a518c66907d616642cd8cb9160a28c495b429985321d22518c377160919a62f383eb146229545c981a30cd20cdc19d8181171230cc5d38be11802047c606814b02822ea45858bde9713179c1f58a31172619a419b8b9f172e2e246028bfb04fa300a5cfc62507d628c42cd85990bce2e4c334832106c6094c17182d52a56060419d83370346187c5e482270296047c0a78b9f17a231145e68c3a973f30045ea8b9f17ae2c2e01a8b0a97ab0afc5ea8c7d18ea2f36276953a97932f8c5fd4b9394aa179c1f585dd0b122f245f7831f06460c848a89541181a0d645f38bfb17fa00fc600822b110220c4125805d00c22e4ca918bcc980319e4346868b0d0e337c6758051088d2fbe52a8a310bce0fac2cc861f0b3618941128bef009e30341b1825305aa091c6018c010d360b0c6094bef87d6187c3128225181a187c31282250b32166c1b182d52a2e2f8e60182bf18012f866458c88979328c41f5861f0c4a08941b68c0497871a545e0c04f048d295651885e707d6166430f859b0c4a0eec1b2836104a60c84582866914aa0dac1128c048cd3187c2cd86250b1219a40e74bbb8296089a5dad20720c929563118a5514af0f041de8a6e94ab188c3128a55077e295a5d3c3eb2a6928c619585e707d6188c30f8379146243ac5d388271896320415f8c96974f0de41f5861f0c4a1f7ca984a3186560fac30f8625044a28965fd8c13059a300a2f3c3eb0bce) (q (ReplayFast.packedGroup 6 0x42a2b13c5ab0c06156a9a4c78319b224c49a491f49cdf38346a781211cdd58961eb92b8ac4702c4a1556218c0e4402854c7832a5615d485452a18f1e4a82af8c0f5093657c2b0fc8270e7658763c6961b87b64e5a23cc623032e1e341bc893308f2424ab0cc699087d585e0cb837f03a1512e303944aac2b181c89c56138eee1dc433b56118b6a180c213855b0f2611b29a4c96d0b02049c9a4560f92de23a49db53558f064d52b06c53120e54ed62d593b4ac171adc42556098b8214ac31f55f183ea4ce4af856078f1a58161f295e0a15342a43cd560381ea126c1e095f912de25c4474887d2be216040fa51f7877a44e48fb83f0ac030eacaffc6ef095157f62869088abf7426c2fc55f987824b5aafbc0f50936181c30e81dd077a1ea40f995dd10ee57d62bc88d8abe70ac41c755f18a1a13d29dbc51709364edaa98c2f7275943862dd90e0a75b1beca9883f6928310844a0445f88be233a946c54d0b724a343cd8449275957be1bb82532a2157b62dd948f2b5557ae3c18d70a51b16e43cd894b12a64234878855b251a06c2af4c82b10812d562138b54abcf1e341f28810a69b020407a844b269a33f2879c78d07ca4faa3cfc79f21e633f2ad7c36f0b721e0c1e095aeabcb094caf1c3770549578640c93eaabbf1cb43a450a790321ca42989433214e18faa79c25329e5577630e849b01ea1434a9781ef0aee236443b41098a660422aedc819234557663b18c4aabaf1b5c3a455d5857e3dd2ae9c5491a7d003e007886302dd574624d93aeab9f181cab055cd9236017444555cb85e60fda64ac3490d2e325241bc72b1021076e41b8892835f0dbc0c485b90c3a1e0c1e087a30ff6546c4b68971129221a443e879b19fa06bc3b581daaa3742d4893951aab93023c02e951daa3a20faae3c0af0929571647488f8ab87570c5a283c116b5570e1de83c3170155f6394957cab832df41de8b52ab7f02140d855bd86de35baaddc6b9055930ee338866f084630eaadcc5050e7613faadbc61d03ba1ea42564a0d94be020c50655b580ae4d92ad9c0811a4956c6699843eab5f1e6c4a490b5224e4c7493e52eb8a5e4baaad6c33d2196312aad5c5bb21c24b3c5e655a98902420c22155a78dce0af2960c47f258156962d591caab471cbc9cb55a18b1a163c1b055718b1e16341b194432ae1567e3ac87c2ab3b03d427a559b80ca02ca633c7a318cd3a3e7478f06ab331974336877c9d1f3a3c0d48d1eab2f097c1b2559583124f12633cc6725ad564e2c485f8ab23188c85d80cb0bf21eec15e558f84a60ba2ac6c6970d3215baac5d4432369562603c8158ab0f142ca585585819603a2ac1c81b0829560639982eaaaff096c156557d8a6a1402abdc6970ef955e63d887ee97932f243cb5577879640a2abac7832a694bb629a872d25d955ce28b844b2a5d46ae3638603084e46aaab8c259005955be3968502aadb0344178556b823200b2ab4c2a700924cea9acd359055d559e8459138aacb24249eb52518a5a49423c3c78727d532c61e78cb0aac722b41c755618f52512a274c58d09d14d669ac80b4aabf0dd4aad555d87864c1aaadc3cb081910461e78410a7fb0f3c40d93fcaab31bec06e84bca6db14b49b6555780d202da256d10d211a181c2d5876b0ab612b49d7508f8a2a109c847862aaaab1bec3e444ad895a1f1aaa9c233067d554605482410549553e3608490aa9b16e40d8879d00f21b041564265856e0ad4132554b8f2611d2aa4c2430691551e2ff9484aa831a7c3f8541f8786507a8b4d23722d25212a9dc58d0b1e2f2aa9bd08303990d7e1af8798aa6b06248fa5531a3ee1f22887c5c10a56443a80ccf010c7a4062855c3c12a5615d485548ff91fe24daa97c49b01ea07bc99c84f4a2270f048899523a16a449ca91552d85ee0fda6b8c3c11ae2176488a51c583ba0ef48e253918b964e42889c36f222554ae3c183c107ea471445a85d912cd548e1e0951ba60a176493e43ef877e0fbc66c55179dce3fbc31e8fe4a0eb0ef40c4954520ea33f2a89d0b5224e07cc2ec9304aa230f5c8ba550b8b720dbc3ce52af902a4abaa7fc35f0f8d53d636686d322b153ce39583e505e1536e8138fc10712400aa6cc4210aa2168a952d4c30a162b6a0bcc5bf02f24a92859d0b3055d530e284851515e146ae2d591aaa983041c12f93f8a92f0b2c70d4fc9861a51f27d5cfab059e0b047e44fab9fea0b247d54fdb9faa39942768fdaa907197433286d8a8fb06440b453878b1a4e1aa31c19500ed5136083936f88a64dbaa23c53525d5510e11c823506c5320e0cb8c8303a5506e7f18fed0ab23a729fcc45300ed4f860328045016d4ebe2a693a78c0623629d2c9b9137600b2048c181261d023e047800101214e060cb951a8f331e642b9879ea6db1cb49c951aba3561e7a995c19701564eba95bc3e50f1a065c1bf92b6a61f0e149b6530387ba51f2973c3bf24654a1610382090bca511a880c78307824402928c72d213d48ce3c186030ed64402913c607084e47ca907c19f23f30f8c10451bd8b1619028a1c547290544be29986410b16163c27f85f504051576301855ca24b0344a265109903e4caa883c5b9246544162d79302a1db16a48834ba987962ea2131c23504c5350e1428d429a931b9ca7f449d857e510a226c5a725cd107620e849c8837) (ReplayFast.packedGroup 6 0xf043c1800f07ea0fbca9590a9215622d445e85750312062c33e91272a26452c98287ff0b961eb43d5862d0cb220d61bc8ee48cb31a9438780f1151e298c536898d131e1b1c1838659150620d42a1908105fe3bec2768a888603003c1808b1f86da2ada180c839238e20e4180837907823c040078b1e860320e4007830110ea2ada180c2f314c5058617f816106012c7e17983d7163d2f2e9be84e09073003c580878d2c0a20e25c6c0a502fa072a549c53f1a7d20e60078839171a2a4c1b6836f167e4adc5474a93801e20e45c691e116b20ef40ee8d6f07e22a3c45a88ad179520e60078a9310722c025e5c3e52c7e359c3d082fd071920e6007883906da4adc55b483986f2003c41c9211158d2a4e0078a9316bb47845804a93801e2f2c54995bd16b92f2e5e5800f1d220ef45288af927be5512748c00f158d2f2e0078bcb02d62944563836f077a45225e5c00f02e2003c5e58377158e20e61de88389797003c56383bd14a22adcaa29075216a02144868ae12a8e343457541af8bee58fa0b8c36f14a1003e1f5800f02e21fd441395f912e2452cb2a896b211a06bc0d1927f1e122a1c7488ebf0b4a0e1c1838af71dfa18143b58bcb0ab53c260b5965315ed3afe1e095f912d644344b8914b2caa06bc93f83791e160db475f8253032e4e1c1b182fd0f463c6c1918f370ed62d4c0ee88b09d7f2c7459e8ceb8c0a278e3b59138835f57e44b8914b2caa278c1838efd046206bc52749e3abf225c48a5965513c656f452749e393c606bc53549fb8a82138a0b8c171001e2bfc4fd8171001e33ac1b692b7156933ae4fd8379242249fc0b8800f19d618143b591f7158933ae1f595c110730f94780417193f6003c1f5927f19d63afc9088307104e3bf42d89641121e423430081a302e2569457d4171914a0574453883902e205bc020844c9d7f33ac4fd8ac91e120db46758ebe9e1333ac93f85b12c822444484890f211a1804561876b2b4a1e640b58a870b8a2af43638ebfa56e2aa24fdd0d306de35bc75f8f09159251441b78d6f1352269cb1f87a10bc60f943c6872b101e16e4b20891122ce48dc0b5890f221a18043e587cd0ec61dac37989fb1a1a46ac2b78abd099e21b4b218aa8a8a30dbc6b7963f0f4216e4b20890f221a512c55f4f099d7e0dbc6b7800f15893afe1b78d6f0b72062418394512c8224444849167246e06c40198f091e163bf40ae88a5114e22a441c890702ea1dac2268f370f321e6c33f833308d21e1475f82870d915146007962d23922bfa9ddc2f31dcd4eb60f781b101e256229d4c86919f94a663bd843b0add1d863b98760a1a7434c0078a4f148633ae2d89641123222fc487910d121a22b430081dd19d546ae30785b12c82243c886878d0e5658fc3d085f30f721eec8d787cd0ec61bcc8a9856f09ca162c21d874321ef4a6433b50d39e1247245294bcb80822f2a784c00f2c5927ee52695bd1585003e00785c313f657e44b5908d27623c24546c605151a5692784d5f912d644343d1927f28962b9a4fdc00f0b8627ec78490d30aae170c5438ac902fa2064a2c9431157a1104a288abea1a71dac302913923ee25644b18369216a23ec885964b2b493c264fd800f24fe0de45618afb077a4adc1f28ab306da3c02675c3bd0f520e3c1f982c30f9927ee00785c313f64ec430285c324224e041bc8a8715da05acad288f511c633ac7849229015a2ae4511836d05f23b92784ca8702fa2bb42ab8f0915c611041b6842715723c849958517144533ae2a485310a86288c57a93b715c52f2e0ae82ff21a605ba546c16b150f0de487b49fb801e27ec9088afa93f749fc007442983ba27ea007c00f08520dbcb174429801e264c21493bb1499265617b83f28853003c4c98429149a34fc2988a49140e580c5254429801e264cafc896b221a1e8cae98428932718143b591008853512c543400fa35643ec29e94311a7e20645e5800f018b0dbc6b78ac8801f33ac4ca8993151a2a1453786050ed607741de913912b2258c85a8ca911f6442c0f980c52b4a156c0c5818d0852003a5e5d1ab0c1614f4320858f0b1a43ec69f8ceb286220649d4818915f61dac571879f15720ddc5e5479f86de0214363879ea75346aca18881914a54d36225846ca3575974576965d269a294c1b78afb0ed63c242a191ab2a62288a8d5d2f5275a0bcc55c4f0995f61dac571842723562ae41bb8f0927523c0a9a6d65d1a7e574c28385310a86294c5118af5269a2b8a946c5c12519598656e850915dd571621395c526fd597ea4780e6a7b310e4841948f27b20162853d0a70e5214c42f085e309fa1674404565d87d6206478d8bad07714dfe284937eacb71c74af3565984a61e341f28364acaf16c41e087830312548c5d99645921a591483856558b625902b29c6052b4959461eb8ac6ac9f10c4248564d8c0a44e28dec60b0a4a46f4435564b830e35b2b24c43b1895591e33b870109420adc37856458b9a18b2b21c72b29ea1d22b20c6010c59587eb0f91c8ac7f1cacaf3534d83124d32b1ec81928614cc62ba9330ac771cbcaf35639a38e2b1ab1bc5470e9d58d603885a2ac670f5c78f56318a922064323562f8f060f043d19114ac5b0facb13562b86da0be41fa52cd8a164b32b13d1e1104d568e3c683db2b455716ae29626ac53109cb1350a98782))) (q (ReplayFast.packedGroup 6 0xed48ed8a8116ff0f5c7864b7384e65462540c3c12bde4eec5a0495194ae254403d8a8114d647645488783238e24c41b680f122862982540c18906de29bcade95eb16b529be8ec807a94cb345cae48ec694af295c540895100f62e1448c88bf121a2dcc85a83b514ca29645374a6594ca0fc2537c547076a0c1c1eb9221074a075c0f281e7046e07cc078923502ae025c0518c13005929961e095ef07ee0bcc5324a5987da3b9a52bca8112a201ec5c2890d1232449c45f91d916fe295c2c190d306d20db452c8cd914a529668938a6f14b2544c3ff80af04a603c4387815302b20a94176853b19d9434e52b83f0970b16c4832862d149a17fc3bc914f14912dfe89390b5221629bc1e093050bb207c25bdc097034253025bac72f15dd2c8e11c823707492a064a88a8100f62dcc2d8836f2cae2dd45bd854716452dee8328afa964716c41b7890d122242d48b38b2303ae48ba5bac77921ba453c0b5923722ce2bb4488954696e7476c03d4b6d8ef24792540c36f0a8e2a046b78b4bacae2b22540c36f00f6204c3d88f0b24b23cac5408d6f1582142c55f4a81a4260cbc890495192a22b7c03d8a4720ca243485a81892cae442c55e91db15c5254603d895115022e140c4836f1ade2d2c66688132bd62e1a4a8cadd00f625444e98b5f8c221de49b9874119992c9e40987b124252c8e0c493ac92a301ec308877912a21c249b989d393a60dbc5234a7386da0dbc52e49d3948e35bc55e495180f62b64523965715c6204c3d89259254a3caa1edc10f26e101ee0078ad500f645bca7b83db12a2003c4e98acb0b561dac5918a731576484456b878327d21e5a539c5ab0ed618144f3894b121e1e5ca738acf093e29ca591c3790a8226b436086c7155602ac5c6930f2656056c157817701c20c94ab84a73821e1e0cabe8ad693cf1ea49e149d3a2d245ba4a8d16f24fe003c568407b80f6003c86991ab12a229cc5b689d316be170cb188b730f0616ac3b5860526562a1c591816b0d8e46dc8e549d38b8602b49c049d1820205624a8d0d322de170c2a486410bc258c48d5800f23924cac3039381150e01e404f8093015a05ac0bb8acb0b6a25448e5842711f2429459289e702062c9c36389d313a200b2593c5b5276a15fc2384b258896142423749e796f647dc59249518b6a27a44f38b7f164e00b43c186c702061e5c5ba89510a12429491f51f78d8e1e0c9da51c9a356003c3b58ad08207040c97451ababa6434e86983daa2d302b42e29380a1a745bc869800f159a065c0078379237645a28b7c07b001e29128a4c6990d2e4532869c07b001e49fc5224efd809a061260bc8eb10fe07ba03dc07b001e2b525a6c6f309bd20de6868335229d01ee5a6807b07b620dcb1e90fb0312003c56b878315964a2c2264b4d906e01ec1ed963d001e2b5c4a38aba906f01ec1ed8549001e20dc56b88190c8a51647958acd0bc62b2c2849259159d20de03d83db0a92003c4a38abb0ec2003c03d83db0f0634fc56685b9031218743038ad10ed6489c9468aca87b7003c569407b801e2b541ed800f00f61d861b8844dabde2aaa03dc5b92c82244431381a300f615041ed8909121a449c007962723922b5c3d1878324d21fe21edc5b92c82243485a800f0c4e068c03d860103122aecaa281dd127e0eec0f78ad701e21e3441b85e30bde17dc395854105de56440ab407b801e2914566807b089a2aec3b08acb001e2b342a383db06e24bd455543db9e163c14413850b0f7a0f6c3c693c9159d1d8600786012bde434a226c601001e2914a42841b921e0bfe88695ce80f745241b486010b62003c5668a450312521448789111212459c0d8807900f62b443b5844d2b6e1e643cd842515761b043c184912c3e2b5a03dc5b106d2003c52281890c0252144889167036201e44869127151205ac30e8b4d0b620da48b381b100f20ddc555807b15760c1c4d689ab08b6151c17f878d23921ef41ed93970ec21cdc38e843709210bfe48485b1104e2b5c60b8f2b1dfa1e0c3d187f9119e142c0ae82ff0f3a1a94451841a969b16f4300800f148a521448788dd121a42d40c481dd255607bc56b80f12c7e4bac2f1815302b22b3c2b480db169945a65689105159545260078acb0c020ddc869caab10da2912859c3cf2b0542a61bc819703964e1cac550818a82056a47bd2d711ee594a7e4c70f262d3e96a4481529e131bcc5f182c9059e3e92781c43d09c13b2e3b5928e9d7f14ec21884e09d2302bc36b90b328912d563b9932296a318048b74b4d884a141c8444a898c0245a2541c3772cb120e6ab1890c86030194016418d8b56505a0b8c32f0395003e1808839001e05c493f9229031a170c99593b32bde0f045108ac719b225cc45f83f30f062b1c95589310aea04ac5708a632691063641c87f507d6209c18083c11e3e094c7658171032e0ddc133800f1e3659440ee92ab0f5e062c0c688b104960bf4446836311464e1c181833b0ea23cda536c377261e02ac19b82a4931f0f044c6d1c119b105c60078171131a0fac41c87f506020ddc7858827001e49fc2e18b8d24524ec42208f03238e57bc4c74a6395f22b842138aea931f2d345aa8b50931b0c04af7883906020ddc0078253131a471c536498d8f060624a91894910d2553232cd43f26090fd60f28fc88603003c58f83011072) (q (ReplayFast.packedGroup 6 0x17d426f82e329d21d225adc09f1796108c2fa84a311f246d40e0819a968b05843e7807b0ad6040c56885fd135626b4594809f14e616d422d86130a8223e42c5858d0382499456b8783168a2f2c2fa84a3033642a25a2c9ad01c204fc85483f503362aec2fa941f09fe143c5674b298f9e0de40e5817d02ee065c5c394432702162c03d81030a822fec84080e1005a041c5904835906a25aa590c25f28c529be1c28b8c91f34e04543809f012605dc01684a301c22f2a23ac595032a460a1efc2490e1e0bb2081c07b1182040a0fbd06f03ed040e0b08a7314de2c845b783df02c21f3c0558b290d8e01e403d856b16fa27ac4f6847502d605dc87691b50a0e14245bb84a7020511d63e78379032e058403d856b16fa180c2138b810f0602ac59486c7276a1d8c03c85b5039e4e1c2c58b4508ea2344893918b11f12d161bc819713d627b4283850916ee2f448da830903360d841b185f505c213fa47ccb812b864c1c5a243df82c229bc5908b810f0629cc5b787cf00f615ac5be84270b6a116c0cb837903962e1c0b5817d0aba110447c908d214a252c5ad8b8507be2ca25c2c5b50d8e1e74236847508960a245bb85351fe52d6e2848b84964329cc0b08acd0f9e01ec59081610b6a17fc28a862b1222235405580790ad62b442138b5b08e92c863e7807b0ad605841bc8b2103952e1e2c69362970b511c5bb4b5b8d8e2aaa590c16b159a4b745684b0590924c6c0164a91832205dc0e64a7382c21f3c8b48aca94d70f5c88c4a57821e58924cfc3b5245520a683080ec8f9f01ec4cf8161148a06243e782671052295c56b482991822b4c2a089ad1356204c414938d1e562b3c36b8b04933f05844cf8ad7148a06243e7826714af4aac2268aba934745442b785bd2195267e52b8161159a29145699547121a42d40b0807b133e476c55d499fa42a55124a1c0f1257122a621e856e906b22bc1c748098d32250a3e7ca6f00f623040b08a4515a62aac3e78ad7031216e43c192ab25162aec56587b7076a151c7888809159a184c38487f10ec61de43cd93e915a120262dc818902c201ec4608ad32a8e142c4888acf22ce06c403c92ea8f9f29141b88aaa8f5701543e74739a132021a362c2d11ddd05863d5816087bf094c39c416180f60584362836f23b20f7c52988092bde290a404c783130626144608a4f0b6a24fc66c89310bf617f42ff897101e22934524914b0ef21504318815902ae143c04a80e1149647b424f91510b1613fa32cc9490cb2254a3d6c6a108891b1636287ab82c202ac1c28a728e730ab492082a48d8b0584af78a6f00f6230436287392226471c535473996b635bc54846c594de1b14b2b91c714851b165648d6f14a51746459889483e3143c57241c98ad24b3c8a8418b8a2a58420b0c07b07be174441a8b21118216d40e48387170a1e0c55a818b03e2538c486890f1222449c846890911aa4c142ec85cb0f5a1eac89a89a3133e15ac1838ab32c222abc30985410e124dcc77d876302c21e5c45486c50d8613ea0f8c7b708b6141c2878515134a26845588aaf0ad60ed424f87250c261c2427284df14fa038c9c1418b970a2c844608ab50f060e1c2da8a810e721b1436194e3121a42d489395130ffe4c14078870f0bb21eb43d581f10316268c4cf84fb07ae22a478082f1060a0d3477c47398a0e16d4540850f0a2a1b045588aaf0e12577a0e4c5d100f6230441a81c915722ad4554893f0ad617f455941c98ba2065c03d88c1106a0f7c31187b110261e3492c88090e461ce479881c906d21e4ca218f370eee1dc44d2871c8393065c59088c10b6a3c2c0e483f1117a452c3188ab48393306423584611a4a3c940e48c970b451ce640987391e562ad42878ab096430eec1de83c116422e168ed8ab896432284590483586da1744179883496334e7c45e4a818f0629ec3ce85cb274129ee3c192628f3f0ef41e08ac88ba301ec460879e88bf0dbc0c485b50c3a1e0ca9183c120e22524434927d0ba21e7467e845f10f11e7e53d8a6f07be1e7c5404a85878229b41f84a8194821b1c52982f321551e7e53783df00f61e7c55a965715711e7e43a808520ea2b2457f85b5031202140d8916712221e7c3b1887510da551c2fd8aed0e124dca53ed3230e061fc253dc36d06de29021efc3df14af230403d43f582ee0fd21efca5722d20f7a536c5b114f5295e03d8a5707be29b404f809301560ed41bc8eff06da27544eb8849245d29ee45a88bd0cb3449c8a5865894db0f7c0cb8a5727020de4183858d22d9299e11c823506cd295e1ef916914ad2996409872b0e1215043a54a5787be01ec2b591d914ce0da41b68a7b14ae2ccc05581a3023e094c5368a6494f72c640558a73a61e094ca138c8294cf01ec1ef91d90ad62af452b91c7170d295e5718b2d15b925464a783f09183183440f88c087bf254403d8a810c1a428c52b83b507be2a141e08b7e94af18348518a6714ae077489e8a850f06471c3d78cd9255624c41b48a73116225ac4b781870b0203c412982fd115e23a41b1838f0b1a0ac48b5864105da29ec28385330e1e13cc53e4a8192a22e145404b4f8ef243821efc3df169d2e1603d83b5103e3c6a5a7d18f0b1a4aba540c18912a201ec30690a315022af49558ae2950301ec89e895094af0ef41e0913d169d254652b895100f6) (ReplayFast.packedGroup 6 0x10644804a599e1a296477f4a39878e0af2516d58d0ade454426d85bd26a128365068a2d010a01fc51c4a0d941a29faad4c693088956962578463085556762e18646ab2313b428e43899e1a0e24769558b890a549aac4c0e50192080a5b2cb650a222ddaac1c01b002602daabeceb51dce09a47635571824a36aaab6cef51ca6048c6e0556b8036004c059556782ba05caab1c7510605554e1ab90e6912f03e44298896aa9b004c12355498d0208aaaa3c26b045554dea5794ed091d54c60cf84f72a5717dc10555278d261b622a2c5450b8218faa91c21b1921466e2db919aa8af0f44a2b4cc182d63302a7cc1df040553ae08d8229241d50ce40f94328a670874648410d8a660432082c195041a041410154df839656a469f47f382ba15643a881730fe61db2431c17310c610ba492c5590ea224920b7c15d02dd53166b28469206553062288492a967058c0f451bb832e46eaa3bc5fd0bfe2b9a8ddc219237535ce2d88d72a14708548515463a98a04e285bd0b721c1194641888732a521944181545f8cfe11a404794f9085551460e981cf00ca011ca72544f87a21052a26c4e10e82139aa23d38706c150fe0c9820f28bd50a62df817f2a6d509e0c99460a82f038c0ad53f780b600c4090808aa7eb19ec3539526a7df19fc48d842b118a22329f4c1c301654f9e346888304554dce2899372a75b47b48704dcba75a372a239d56d0579069e2db8581034e11ca8fdc5bf23f54f662de93d885770f149f08307074a0d7419f834104b609648f6877b0ee60aec33b53e1878a2f529efc27110c94f2637682bca78754349ddd12919b147564868919115a22fc1c683f105fa475211fc8e3224e08fa9dcc5b906de1e6a9dac069052602e29d9cf4f1ec209d479d53ada75a537c1658e24a75b0b441668dfe9b973dbc6e594dea71f1aec9dc53218f62183440a87ec93d7238c85a89eaa25f18642ff938e970b146c5c2457f87d601ea2bbc539086a137c270873d008a1242277c57709de236227bc78d102108fe27b823f0afe4c82086c10d225e08542f085e509fe167c10153a18d1e1b62294c72d0a514d26412945aa3770df48dd530f90364d222e4c5130bae243498785c8a52f064c1088208a4fb11a4215518f8e1e571283ac3bd03ba16c483a927d235642d40999296a123463c1a14957841e065c1be9091014e255a9cfc0eb1b754e0e0ee83bd03e54e061e09512a6fb4564b2d526183ba1ebc93086308baf238c85a85d6982f0be49f345c98c5e18c42e48c16a6e7180431745718a2648d44868570a6df02749b75371815e5132897c215225d4a7e1d9929ea4d30f4c93451218b4e44829b1c78926d515762d4855ca6bf04fc9f052f18c364bc2956c5b52559435601e90d497ab08cc5ea517b8b6a45ea619c6011865173e28885ce833b06640ce535786ee50a2920c29f24814d261e992690e564fac3dd874b0e0e469299cc60112414cae9ab880ea6371d342668746a5d71804ab396409863077489390b50f5e30c22b8c0f50a264bac31885cd0b9215c40f993392b392fce5f983a8982f15d460b530f8b9a18ba60bc0f5182e08fa87ec3c121f94bd628d94e2a5d7144c3179235121934b63a1873d09c5308e383874e9703144c07a85af1242112c4868b8111c634b23fed0b5224e1ff43ff85d9184525561e088b5117a2554893914b287e15f26e5c2cf1b9528b6516808116614b3e9318feea597108c20f84e6a58b1e8c3e652af9b1604b4735529f8f6e51da931c2cd1ee9036615a80d890d321a48b390b51222498a946c3812a9149a640d92c4a4c752142e6927ca4b316cc54452378d3a137a91ac8e3216a03d40fa81f30b024b2a917c18903e948ae2d996408cb316c432c522987ae320c8c34bb3976606242d887832a365912913d4830e9144661c29118a3931b448e45215809e56128fbc7b726e61d043f651e58e6e0bb2132c3d704a65224152835d055a0ba4189869504c9477e1bb82aca3ab0da41b051cb8a0e427a8e4c6cb0ced471625180d88eef29f43b886770eee29f28dbc55127e946ae0c4836f2389467e0dc82aca31f4fbc19f4b618a262d828c5d0451f860b0c7f65189832e0dfc58451838132585a8b7c6011aa145b6384853909bd45ae12f9510a2d308e4aa94529821e14a48a1c49f0a0144d62c6932ea24b06245eb48c9a1161f32431c863119144862fe855aa23302c484950ed8dae1232869c49f27ed2f261298bc906b92dbe2a78621093e149c3928b6ea15318848ef45d591c642d42ec85d526bd429621e8568a133127c9b650818c42127c293872520f21c1c3808b4497931d8c1938bc8a0df146c040929e9e0334348a7816b23a93bee02982a49a4b135426484fc822b0454ab54c8384c20bc260cc8c51251175e07a85d6969b10945a645d78bae160427b4523893e148c9c94bd1a24a0baa5c6c3cb27d92e16040813a970321ec85a88e9121a52cc27a4b7d8c421c945a249ed8a2617fc315890d216a238c4f64b6fa9d657ea5adc527093e1c94310844f26322d14383843320f12d1633b909b23112ca63c6944e93db126c4f5c0f526bd23e607892e88383113c1ed41618c26467a081c44b159d01ee03d87cf020629cc22d94f702c22ca45a289ed13d60de40cb856b0c2615043848b5b11f203842c681c1236a0c240cd836306c2))))) (q (q (q (ReplayFast.packedGroup 6 0xdc3428339063e3b947448ef31dc606a42ac87f382ba1fcc37d8862907720ec00582c31d0e344c65b8eec9d5f0cac7584e879b82002c688c2c31d6120ee3f3800b05863704758833906563b943c98ef28fcf002c1618ee68d071a9c2348685036f541448d400b9da6002c76a8685036e116c6e086831d5d10b6020842c8d071a0c19b80411d0d002e0db845b1b823abc85e826710763b443f38d11196e0a4c76c8ec10cf61a9c3648ed3124e0ce418f883110e63b7c767875100151f9e41d8ed11b823abc3f38edf06723b4a41dcdc11d5e0cac76947e79b823abc85e883b1b823abc85e8267036e116c02e87e71d0e00cc0d4808d107e2974767831f1da529760ae86508fcf37043f38eae8d070cdc19c8e871dbe1a0c21647e7866e3b4a341c3390fce3b7a0dbc1b71a22370475786f32d463b34b508ed30d062f0c85e8ed91daa0cdc1958469051a3a1c76881cb03522972341cdc11d5e3b4c19b82671b823abc37996a32d42013c76983391dbe06dc6888e8700661a0c76a87ad0aae0c7c1958ecf1da205740d4817310be194441dcec1052a5aba341cdc11d5e3b4c19c8edf0d061f9e41d831f1d9d1a0e0198dc11d5e3b4c19c8edf0d0610b486f84690df63b6414f8ed1063e06a43f98ece836f37047578ed306723b7c65b8ed906561f9a033c067036e02ca76bc26f0d4e0184a834bbf82ba2efa6e0c2c7059a3b326ded3e7125136be02593bc9b5b3b4c1628eb49b27364c5734da9949203745034d9381ba28723f3c7931da11f7e79b8f310f263c2a118d6a701d65ab447f8a3d0d361f7c19b8057009208c41608e871daa344409683391dbe156450e94ab0ada1f9c2de870d0cca090419586d92d5e3b42118c0eb2d5a28f447f8231067236fa118c0eb2d5a28f447f87df00ae5a9c6d48763046128f651e8da9057e369251ec2cb05823aba47fcdb105823b4a3efd6a70d36091c075833906563b5c6d78dbf1b5208c486586d70f2636e2118cdbf063e36b43a882310d360cdc6c98db500821a2441d90df085a23fc38687df1b8123fe22d8dbf1b6a1a246c9855908321b6c37086e51b7a3b745e6856d0b1623fc27e8db70a2e142428a8a3c91ff152c39f84eb1b7241a435288fe9dbb287428b8db70e82370276bd6a7063e1a6c19b8339048e5ab41608edf1d0e3b3c77086e11dba3b5c2ab85592d493b86743869b0e1a435476a90cb21ba4d9276bc32b2d5a0b04768831f1d9e5a9c19b8e871dbe3b5c3ef8ee09daf05743a8823100721a6c38686db2d62432c76a84190d1220ec86f84b102ea3b5c42f873f12061a9476c56b18dae5abe3c98ed8ad5b03acb538ecd1b560b147738eb106723bccb5690cb217a1b5c776832b0f263b92b56cee7058a3ac419c8ef31dd20b147588ee7066e3a2418f8ee31076437c2588eeb0e823bd2b55c66d0e195aa622d80b4ad4f5a8c07596a0ad4b4d9476a49458ab201040ae8944ad475a8c16782c91d995a8e76d82c11ddd5a866d58dbb058636a265cc2f719715a7e10d807aa71f097c9c7569d842a5a4ab4dd37912995a6685e856cad2f0834b495695842a446a9c9c76323f521de0c090e08ffb0f043fe452b8b8214ac9fd93928afb25ac43b87af0afa442aa55c05729554cf666f85f726795a4e085920ead2308a4113819326295a3e0408511026d5a361be878d06c947061e091c0aab3126caac568b8a264f0ab44c5ab23531dac3c191a8ad0f1ecc99147cf844a1f3a971c2132ce946863b592e289e746842795467842610325ebc36f26622f5a995d46726554f660c193d8ad0b0e04206530b808a02d400d80e6834f4c2c0b581ab035a1e4c0d356838c2217e2b40c1e303260834102567f8de64b12b3ec19307ba4c5296fc5b50ed64b7ab3dc0a503a159e605581d0acef0a54176567582164c0a42dc85b117959ce0ee8b50ace317d42f2853b086a038c270566f899e52ba98ec193263959b611c823506b949f633f927cacd7078c3de83e107551ffe3c187fe9ae70db436387831ae559a61f4811b102217cc2fb85050b3e082a8d8c6050ed646c2b33c3711fa147063d191c1260959969bc82db28e92f4612994f30e562f42937d26f0c59598e85d86e701de0af2b2ec2af055a090412a8b04acb703240735659847208dc1d756539b5604846894089919a211c0444c018c463002a22d4451d6159461648f42a88b3b341628daa9e8f08d411b82ec88eb064423a4a6d94da0fca24ecf47288a12747d34f479ea23dbc1618f46ac9707841015645a0961e4c82054258e0a5092b21c71f272558f6108959c8f2316d428888d522ce48fc3c8919aa8330ec4a0c562f88163b9aa2cc82528b158b64129430a11716bc28a95cf211652c2b13c3cb041e1052458c7af03ba0f0c45851958b62465258ccb1907e5475648690b503ba0ef4885818723a9587e0d78cdeac0b094c17652f7a5ee19da98ec2110b864c7494b560381e2483a98ed45104094b96886916e92ab16c49728cd8929f22d44aa894f224e15cc98e55fb8f060dbc88a53dba08e3dd41638fc4a4c34984618890ca46f4f6c40851098a7a1c2440f860d0fde1fac88485f3246d574e1b791c6a2830f043fe9140ab930c1c1d755c587ba082aae1c7070ced570684181c8ab6f182484195aaab1b067c53f51738a1652c4897890c94ff08148b9820a9203) (q (ReplayFast.packedGroup 6 0x414a4bec9852352006401080b517a202e4278882512fa273410b899c939b006401080b5083e00ac01394b713624e944bb8427010234624bec9cd13e625f410b95b2817313c44db80b9043e46a45e88985136a06240ee89b12ae625da05ccc13003213c4a2c81eb136e009c01080b9023a02d4a1a89768173304c2789459104a0064010854902b602e41bd8ee2982713c4b1694cc98030f4caf049f98ed627e25fcc8251921278e1e884f189e226b44f189b695031dac3e54a738c12576a4f1cc011cde29cc2de8627003200ac0138021130a4e942fe94d92a0e25544ce89631396496c4f189c294e7189c22d898506de2a043c68bf9044a267483a8a7312ed2a062d8841f0842272c60983bf1502151c88b51a9883e006421080210b8243b42a196d69cdf107c00c8421004226fc4c285c121da150c1b7848f016635bc4ce90a3042a182cb189353136930062a884210b8a2f7c6008c13137e272c90f8bd1138646a44da4c1392ee5a2c4e544f1935a26dc27889b11826112c00c8027004225dc5e8851101ce26d424d9281139633648d4896f138623a440f93b709ea2674078924b016a261473780810246340a940cbd10c3e0e1c40c937f0c1a1ec4940537f936a25dc20f802120b22f34625927b2626261419d80811ac941664e1841f0ce219844dd877d28a532a620f907320aa109c4dd4c13870e107c33886610a92304c40c8e8920e626144dd836f1952270c3be876b20be4164b26846106bd32a630f8ca89827304c9a9c549139633644b8887d2352270c936881f133a3a249a98984a35333644b5910d083e0064015802700424b9c3038d512bb24e92609c11f0c3e0e1c00c85510056009c0108c13130a16dc4da89cb0c16279c1b783bf1876270c8d481e915264e92767c3bf236132a6936860d0f623b3a5e8c41f0032108c0139594931b0efc17b898c89e326c44df84f1136e26b42d79587121a238c9bf870f191603c489385ff093633644e590f3224e33644e58813138632a4a98899c89e326dc4d689bf09e22f42b6ecfc51fde0b0c8234bd18a1e16bc4bb8631278624444e588d5243626941c383e50f1a2f42278c50f070e107c3378027136a30342a082bd0772270c3d4860109e240ec7de96cd104e0e2c1f49024997b0fa408582ee89e3186481d902b197a3f947de882705820b0c3958e21206e1f3481c873d12b240d42ed846909e21f9409f8e78adb7183c62256d98aa210842df8c00adaf02cc24756d5857a0bba549c21515255b4e2a482151a7d5b465e6833d18955b3e3138224aa630f9ca98528197563b3a3e5c7cb221a4a02541c19f15055656305853d01ca1382876c41f084217042a190ecaa5f07740c4952ea11f0f9c5d5819f2a55275e040807f13ad3d262d3908e9bd70774aca4dcd9bd63d4c7a482c11b995b360ee899cabbb0624aee4c13936a53dc4bb4be798262f9a502c7af0f5228128eac3e523a95b2e24d89b4a9b3451c85a890d29b1541e8a594d9a0ca26fa5fdc7b7236d279e29e8bfa929706343b589e7129546de31281e3236d46862d891a0a8c708748e8527b8c12311270bc5bf2a0d3806109969297f318940cf94d893eb141c5fc89f48bd317bc2f485a29bdf16bc93d4deb9bd60b2c1628fa89bd7380415f8dee9b9337246f582c71c2d1c6ea31862a8e331edcb65464f8e32193c38d56cba39a1fbab64c60b0c7d5b1e0a780eaad8b183431f56c385b6103ab60c1231cf95afe0c08d0cad7b048c678524f8896109c24d8b25249e13d2b5dc383233b06048ce51298f5e4c1489494b4a47b0eec8ca4573ac8215cc96a4ce399c62362902d23d24093cf669582731e795196109810b2cea519417482f103c24ac2891c3b522455ae624a8491086a2502b5bc11b26e95ad61bd80baad67207c46b56b186220ea2b57c26b1fad5a1e3b89686ad5b30c48e392ab11a223d42c096109ae306246b8512582d64492ae4d1eb03c658743de82df2b915a9e2fa84dead4b4ff4b51c3e7033e06bc53f50a79032429ab50c36d1fbd56763c4831306c1541e0c0856ca23f1ff488f55058b8608449d8546d80aa4b029e2c5c3043658c29b2c193041a457a93ed1b11439494e0858202a48f0efc4c6511d8e5e4cf286cc04d22ae06122e9c5e52265173e2e788cf0ba64f12836c5d3119d41a622092fb03953e3e11a8233054d007e00f8025023a3d1a7c2c55528d93c2e07195a89dd341b41d746f18bc61bc2771c3cb08293b8688e82ee9dbf0adc1d74edd8426105276cc03724f93b56055822698471b446114ed19f1e0a047c2444180aa11025b7c60f16dd104e1d984129d9f009c01581e9236d3b36348877d1d83199c36c4e8984365672743c31906cd37063f7832f0fd13446a5b924720e5225e30887b124a520ee2a190728fcf567c3e1875f0689023602890d880173704005808d1a211eb634993508567030c2768897056505ce41f8086811b20ec00582c31dd21f9c743800b0586015c85e83370672099c18f8ee51de63a24771815d0f263bb415082951a263b0c0d4803314ba017441f885f011a05cc22d85570f593abe0d4803301193a1e00582c31b823abc773486386ae168a0dbc6a5036d20ee00582c31b821f9c757800b1b8220ec688408980b600dc34284632b4a04a404447f38ab21a143f9483b90761f9c00582c3066e) (ReplayFast.packedGroup 6 0x9c3308021130e087c1e3898b18963c8c21393a493171df45e683b1066a10324c3c8eb0baa26d44db897d136214242258987017218a44df9463130a06242dc81eb0c3200640138021023a25dc05a80f501024c343c88b8f119d25f6475862912fa26fa314c55d0baa26d43148985136e270c4bf85b12b0e243c886955492ff107c3b1876b1c2e26ea314c5b1136e17544da855d1386561c48889090a16181c05c8987083e00640158421004e00840d1818912fe262c4d88547289226941b8862900f2123c24885bd13ed262e0d189e692ff189c2ea89b5130e07ac4db841f0032009c010811d12ee088c07380f51316394c6bd8e4d096e1d0472845d58aba270c4c381eb136e009c010897f137e18042ea8985031227d408e8977044603d42898b811c9e14e44d849f58aba270c4bf89bf130e1754b2a891122ce24244c281890b6226dc20f80190056009c01089f50a0e143c4d89449134a0dc454481b102d601e4686849113ef4e94360876b0f3127d62ae89c312fe26fc2ea80b913ea1d8c3b589bb229e279c4d849f58aba23ac4bf89bf0baa261405c89e713620dd429d841f084610844fa860f0b7a1384247814b23a127d633886610efa40741b889d693cf270c4c2860110da275a2eac8eb12fe02e4b6d85d5096b0f1c25a45d58aba270c0108027005600649d2876b137e261c4db89772caa03d4289890d0baa46ba4bfc97f11d723ac4d649d985ee4702475c8eb0aba02e44c389bf138627645d689ca93b3470417989d7abde2692475c55d0172261c2d889ad1386590448691272bf247844e5455d8aba02e44d6882106ea4f3a2aec0b9130e26dc475855c939b183432296c51243170c11048eb903e487c4f389b51362142447589770a9232a2475c92103ae03d49db88eb10fe07cc96183c1139515764c380b9139a272c1e083b507d607ac2ae822716fd157605c8987139a26fc4e585b117ce0c1c1da83eb03d601ec11283790ad62f7c4fa94770c62243c846855d13e657bc6b989d88abb26c44dd855d232e58a24e6d1db0171261e05c899d22ba267488d8987139a50141144987933a078c4e6841f1242446c1ec91eb042a261c5e68c4b06760ca419a940293130b5c8ba4987936e2f448d489c30032008405a86710cc21df44eb863d130e262450e89fd13ee14348c24989931226d24ebc019004202d433886610efa26144dd876b1aee25dcaf789d693b72f3419a8c4a939b267405c8d47137e26744ed89cc93e30da46b649e9a29a0cf42b449e3864a0c9c2b749dba80a02e24e6c99d139a02e605c89a8939b47844e589db13c616c44f485bd139a5b6c62285fb0c5a243c88689c3136a1e8ca2549cd883e10844f8911b139a47aa4f8c62713d527a631389db22ba25dc4f489eb8452446a4f4c5b1136e144c318890d11c65b6c8f580f11362322c4da49e38c222fea4edc9db236e1e845fd89c327e226ea4edc9e30bf647844db9201139627a44e1858f03c6189c4ed83dd0b8a29fa4f4d1e12402272c4f489f113cb1e8c9f849e393c6189c900861493c717ec8f089b70846154464989e3139627e44f489f113d627924fcc9db138527b61bc951093d75054a7349db8f4646bc4e7876b0a1e35ccaf789da93c714e488d8421083e123c246862722ba19c433084230aa2324c3be8229038606e41838cb70689273e4fc89f6939b05240a2848e93231e8c8d74981860e0dd4848497f8c1646e45e8497d8b82107c00c8421004251648768543091e087c10e80b292c3087ca2e49218c3e108c2a8860d17f9237e05690929183538c3fe890c902f237c4b0944a89e35a4498144b587060ec4a7740b9817226fc25a85ff0c0226d45f389c2896b12d44c284f1136e24844bb8513254e243485a8deb133a0f444608977130a144c953890d102e244446a912711c60e1c00c80210f061fe4387897d01e225fc1758253016626941b88c1f00fe486c2c087e5136213d429c96ca92ff0e1c3378027057925f633780272da92486700899d127e23069fe89ca896b13c44db84b517be23042d889b10a1e24844e5878312fa507ca13899c92fb17fc30089b5181a270a490c21906fa42ca460c0b9137d12d627889b712ee12d49fe899d26aa272a25ac4b509e2278c693897d0bca107c00c8423004e26d4072944c896b02e44db84b50b8a23040ee89bf0b6217fc49f89ed18062602460c0b9137e230400c8027136e126c2788619005600842d89587121e267440b91330bca075c9d78c4527490f561ea8d26902f1ebc3d489cb102e270a460c4f1041e267225ac4ab017213c44db80270042152c460820f2d9a04744ce8019004e12ac073849b083e25dc28680f513d6362c73f890d096a26c449089be918312ac05c854b136e107c0138021118226440f5811d131625fc4bd850b22ed26464ce89b709e202e4460897d1042206c5028557095618542d5854d070e15444ce86251876075c8b989be918312ac05c854b118226dc013802103d604744bb898b8a1a4e72460c8c109e125f6278837d2c4d23064dd8c450ba6267205cc4f1104a02e410e962d28b226d4278878b104641644d840b989e220944db86710cc202e44be821f28ba516c2a488c1296e191c3be858f136a2624a3089ce931326c420f8509084e414c3b589c2930f107c4c489871322262c284876b084e))) (q (ReplayFast.packedGroup 6 0x16c421901f1f423aac82181a9063e021c8048a5d107d210e02d80c1025a13b407c88510d6e210c5b98e511d2a06a47c84d0b8fca35d469c8d0b025603046c0c06109da35ae67a87549a831d0c65b815505aa1cf439b80571a5a35043f28d751ad6357c685812b09620e4c2768a3b217614026a0cd41051209cc7c8832b1f31350602b802f1a823a0c754903720a2416c7cf80c100c21d5418f8419045a223480381d582ba07526a0c12d17c6415c7ce8e8116e6017469dc0c109da33d6449885301f12f8e23184b114521b5c51a47398e6e1cf43a1817305da3bb434a8cb7052a055485e82471a5a00bc029835106b23c1c39c82cf05823eac7e58d411cc612c4095828914511ce667a828917c606a439c82c31b0237cc0448df08e7338d46fa8e2f1b1a383c095822f0186106402d815d0e712f8e7768d971b3d05ce16d82e102e63bb465b8d3b1bae33d45f18d971b3e0cdc7124d97858637b419b8d9699eb33d41618cfe97c709cc5f14dd79bae0b0c6f14be380663bb402e8be3058637cc6f68df702662dcc4498845010e06a41958f0897c701740198eed1c6a38f40998b7311263894422808703520cac5f14d3b82e63bb465b82cf05823f2c6a08f831f9a3f04098803100ba2dcc139833711263a6c4228ebf010e118c0d48fab1e0e194614f90bc82e73c843288e071ff23e345ef8f59196e0cdc6a58ea1025e01740198e0717be3d64790831f065605cc7e746519e42382c5ef82c91e863dfc7d68cb7066e34ec74b8033025e017418f832b1f4605ce778815d04ee06a432881729c173c847048de91bb20b1c3568dc7196e0cdc67b8d991e420c7c19c832b1bf6382c778815d0ea209dca9490c506053c867f48dff05923e9a783cf0917c60b047db4ef19e123f62776ceed05960b3c1608f4a9ddb37146e882bf1be9371616182cd1b893b4616582cf18810aaead682aa9d930db455c4ec58bc213f2761c90922ce4912602c9cd044d0e7e1cf8c049d7f00c4097808a91df36e423188c711de56426b4c7891ad13aee0b28184947b28f4a224eb98c0216c4a1e9316929f1dacb14457b8782253a277c57b09dd2f865f0930e9d6700dc9f74ead806e517a747c03f27cd39fe1de92609cdf16dc8374e5397ce499268cc6051a313946018953c8d07181c341494583d65b3a344c6891289104e41084129c9b065cb464dcf8b7656da6dcc6852b4936d62ff8f48894b1294b21442d8d1210b26d3c0492769369630694329aef1f140074d7381ae57fa5f0cbe101712fbe5f780b898c3318405c4bc986ee2f226b6cf4724511dde309877694fb184c53e4bd586ee2f5268cc5ab23e5343e1da91f688f3060423c4cf18c4e4a92654c61322d9324e057949c94d71e3c5354c8b8c1e3afa622c6092bd930ee8e485390e92137c2198b16983f09841b24c138326538407f4c0d808a4e625fec7bf26c52f7e16882c51f5d2e7e02280cb173d2e3e19c969894df014422384db29224ef2455c2cd059e36922e9c60f21490fe67aa82cf1b9d0dce1b9840707f22c421b9c37307a251921b9ca6f06e6174ca2783fd11560af437380eb171e3ab4761827d1d892e3e5c78eb104e23aca5c7c26904d63f641688dfc94df0f4418f835c8ba7174c537427997be2e3c9d9827104f23d5a5efcbdf1da209f41428f8a97bf3cec79c828b1e7d2e3e134826f2d5d29be53783d1170308dca3a88ab1462008408b909694df2e041b982672176004c15e83d10dce139c27290bd009629ba5c0c3732176032c87583d128ca03940288045009e137c537c4150e8624724fec6250bf2165410249f98dce4392455c2370026009c068909686e70dcc1e8947513f2034408b8a3106f622ac1538049055922ae1e889f901e2046c08580d128ea045c51882bd0dce0dcc85d88ab05be0edc1bd84150d822e0418f82a514de5544191819f267a44c403c804500961d0c1b284e50ade1dfca1d8b8f13fa2bac3b58ae693fb27f4a3b92a52962243c48c910d10ba2f7c09b8f27096e3c825efca212ac2284a5c7cb8f13fa4a947944b8f95d62ba457686010f461f2a5c0c3d106e60dec1ae49fd943e2bc406e850d13f922ae1c0882508290dce4fc80d1057a1b9c332865d07a251d408b8a3102160b7c85d8b8110420dcc36c8b8f156e28444558aae971f44c42bb48ab8956037437d939e8d071434aac437386e63cbc79986831de10dce203802f07d60dcc4558ec31dca3bb43568865111a220caa48eb10f260ce477948ab859a0b3c3418ebb009e36e2341c2cf059a22ac7568da500a2011468786831d7122ae02b8049009e36d46d3868319e10dce0178ec91dde3c1c79686ad27be22344488883115655241b98ebd00923a3a5c0c3d116230dd420a4a898ada1852502cffd1c720b3c82e49fd9c0a373c1668e3493f30f4431282070bca17c42fb906b05e127de35b824a93eb051c510445988b611624f3cb130ed62c424dbd1910b4245524d2c72f2cd1262e1f4872f02364cacb348803246d261e397819307d2046cb34820b0b3a4b4a4c0c385054925f61c2967891d70e0c1d880190ce21984a118307188a1df41a095ef048d18a63b1876b1c2e28722eac3b11301157610f91d08173157420f89c30c5226fc05c87630ed6312c4dd40b991d625f44d880b90aba175431489bf136a107c00c86710056) (q (ReplayFast.packedGroup 6 0xb0412882370dd620bc3f08bf11956328418f833905be0b6464c8cb317b23154421c15d04ea4aa48629562905f154c2a886af0d2a19da3f0c36905821ce4128476d859630ba39cc5930b2a0b6416e83648d6f0c7c18b8c2a807700ec01c8be88d570c9c18f8cce8d530804112468b84ea30f232ac5930b2a0d8a30bcba106562e92135cc5918be0ce460e425184a230841358cb70c2d194e024829d27d1185e1288c2118da0ce463f8c7706561e4c635426b84a23084636826b065631aa135c61718ee09446108c6d067209aa30bcb9b04a230846368369066e2fb40d485870b2a074463282890a9e185c5de8653052a297c19c8c7f0ab242f46384653989a01740188c65025a0a240d48087107e31941448c6d04a2308418f8a5d18d1185e1288c2106d231b42c9859517860a5418f83628b0b20c45b9451d828a566a238c04b10110e9e35783a687f30e1c5df429b88d23aca128c25118d631b414d832f18fd0a6e632825118d60b2c1668bbd18f20a6c140826904fe31dc6268b9b046a1ad418083a706a20bba14dcc6d04a231ac14d840517fd0a6e14d868b18da0944635822b1102221c439888f08e21f1418b832d18d20fe45f644718a9e111c6388317065a31a45f687510ab21db21fcd2bf177d0e9e2a985510d1e4f4214dc54f008600ec6388447177909465ff8c6504fa0944626854f074e0fe40348173008a052c5f6803f059a03ac63c84ab09aa111c6398c710d1a08ac44488cb0856116c23080b7053631da1fcc3a718ca09f45cd80350a9e0b3463c844707f231c4639868d08c608ac44488cb108a10ac20e84ab17a60504075441d80b6049c04543f989aa5b1a135c79318fd0946128888110621074135886504961ab40308c7b05ce2f4a0b9c54f0aaa011c0b9425184a2153c1fc441d84920da42c9859506c90fe6346868718e231e422383a7977a0b2c6324251aa8e00bc01a803f17362fb41288bfe860301142a88555018e0c02128c54f0aaa05ce0dc818482bf161cac940bf88560e9c28e405f8e861cf439b8173017e017c7038fff1ff239b4060812509da057c7fa825107f2372c7ac83fd17be0e4c85d84e50fc20ee21fcccb7217a352c133829500b635ac7c64251818253746a5805b01f2214435b82511eb242f436b90ca84a32f7c16a8f8d04da1d520afc7370e7a1d0c0b980bf00be39b47fc8fff09da381c09280c10776109401e84b11a5a057c65b8dcb1eb20ff45ef868d05aa0e4c7c690bb00c2140407c8b6b10a2215435b88c711e61d54217851f04d644aa0afce071ff212c47368fff09da04940aa8d4b1476118c84f8a3480bf02fc39b873d0e8605cc02f8ffb1cd6381416482d11fca3eb47aa839305aa42ec65b8337000a3e24280815f02aa3a7c018805d024234b47f984b714760944133829f0eaa34e47ed4251865628a413b8fda80bf02fc39b873d0e8605cc02f8d8305920b447338e5f1caa0e4c16a90bb196e396c0aa8d07025e057c7348d2d17c609dc1958e6482bf1a54128405f817e1cdc39e874300be382416482d11fd63ec47ad839321761a5465b8d4d02be3fdc128d0bd00ae1b5c679844482bf049406084b30d0a118c85f405f84a2017c6ec82d51bd20b1c6e38695196e0a5485e824719ee380c0178063825223ba02fc4ed0dba1b041dd82c905a212cc060812500c62144427885507f2242c20e88f3116625ac4b6851f0a3a210c38b864f11aa185c32486530caa1aac35486fd0c021e8c2c288cf11b2017c0af882f007a00c42384585989e0b546314063824a030425984ed01f203ec000805b00c6017c39c8585141624da2c2c4b30dba1c5c32786a90b0a210c4768a0b9056037a421c51f0b5e14722c2c61d0b0a219c43f8971263d1ce66128cb717390fe636e884f10aa242c45987170c9e192435492d50df902fe39b873d0e8605cc39c82d5108602fc1668a0b07f235f46e98dc304a31b7427680610d5a1c5c128893894171d0c39b8cb71416362c0028e371bc23884139805d16e6049c19b88931b3a2114019808703520cac70a4a0b996e1d0c39e87371416361c6bf8cef1b1e0cdc1c9827300ba2dcc0998d79217622344498033118a21146dc808b1b12116c67c4a0b8e8632dc0aa873d0e6e04ac5058de51c4e340419b839304e6368485d8a370dae0a7c70c81a9011238c467cd0c919e7432c30784e4946f1cdc85e8d2d1c6212bc5144a0b825632dc34a86dd1416099c85e8247005e28dc139827119f60cac67c4a3799e6377c477c4af11dd282e2768743196e055439b8d0b19e6377419b83931b2a42ec2808a2b0dae0a7c51b8ddb08c606a46ef8a0b1a7743240cb89169a171ab43aa8cff8ba21c5a05fce351c7a378c6c6812b09da01843568d0b196e33fc5b98893112a214c45980f90e2e02fc36d82bd07263892685c6ad00c2372c6e8839304d21d54449889510a622cc07c8717017e1b6c15e48438e720b5439b873d0e8605cc16582cf10863d0472c8f791ef6018435680c1024a13b407c825110a1210e16a87430e7a1cdc34a8cb71086014c19b8247206e3e646af90431cf6099c095805d1a761d52421ccb70d2a0b543a1873d0e6e35041238267053e342c018812d1aea016c4218ea920b63e7c80d87551a7306a469c4d759cea39747238e85035201745b98d398d7a021a421c12d0062) (ReplayFast.packedGroup 6 0xace36f82b2989f108462780b898d343341264c658e5a02e458b4b89804a2e2230cc6192ba1318e7f68e2905823f0a62fc2c11c5531762f9872524e92f1e6438c6f05822f1a62dcf2118b631741608e2498bb3f0462dc2cf058637b262ac023002a03b2629c54f2d05313e29a84fe989b032c5184bf1a6f2425a5f5cbeb17e13126ad09152988720c4a8c4c418016310c6208eee988f01140764c4380163b6a620c2bf1d7922ae17e835c8d8b1b144558ebd059636ea362ceb10d8a36aa61ec045181a56225c8ceed172130e608d80b8986b10d46544c2d832e07442c68360984b094c6124c2b82ce07a2612c2a5184a052c02290ee98530afc1658df897ff2ffc7ae4b9197220b4661482d12ca130a66e382c71bd12fc65f88f52984b0a94174814b1819308600a816721ad1ac635d86b104f13076011801501c92ffe7d982c51c192fde1688e0c97e33fc41638fa897db37547ae82c11e992fae5f58f77057e3f1a5f5c2c328f52fa62ca859306c1175e2eb8af497bf0144ad44bd98266049c9574bd39efa0b341658e40979f196c9684bbfa00210247774bbd879e39325d8c3832d692ebe10c809f03952e861838b9d84be0d725cdc7b7076a2c125cacb9505060a247ab4b959fae09fc7b041f789fa13fc38780f103ee13e25c8ceed1eb23ebc1628e06967718143d1836f0f064a0a59cc3f3116a22f459bd127229615ca598c38506852cbe75d83408593372416482d11e89297e83090f494bb0e14b3d495183ba0ef44a84a3b833e0f8c9bd4a37a3da343251acc4b22c64382203c407080a3bd2237c5b711aa459c9a2846e945328a409581331a0928a668981291c911af604386bd2a31282e30984e4926f00c4ae6492580ba246c2358033111523bea768d64918f1dec8a8438987123bda447c235046e0baa443c7b90f761c74a45487384b60d92432c6bb06cd217e11986a121924a8433b484386f64f52417d1490e8e1a463498691229920263c693dc8fc30844648476d844a3c6a35bca9504222ad2355c2f9240d1a2e0c982110409185e2a282208bdf17dc66f4551833e042c10543f985f22882195c3e3263909ae1ee937a80970de40e8403b838602ea01cc0390076012c3f082c104a20b2c768876d17d2310c135882f07f230d4366832a87f320bc35a8c1d0a9e53a45ca812d16e60174446889311462114045808708b606a4ad48c2b0d6e004c1978c292b4e0fe4623432b905e036c21288090bda16442ef85870e7a1cfc365863f09fa30e42708b39166e143c597426b8582094401c8ed10dce1f841658be9009608dc2a985510b22164c135832b0cee17bc35f432b859600e416082510fc2012c768826b065630d45f4854f0d2e311c2ac8ab28bdf0cac61a8c430dce08dc2f685530aa2153c2c882d70a0a2f3c13086770d2e311c2ac8b3b09da30e43a08c4886571b9c11b85530aa216442c9869921ed09ae01c951483b701840ed403984d600e402587e1058209442f885ef0a9e16442c985870656222485e8bf519861a6c4408cbb048e1afc00980492b4e2e94a6082d508d20ea459885590d550cae1358889048609ac01c87e1058209442a9854f0b22164c44086bf05220cac3be87d719a50cae1358039198632843c98cce84d700e43f082c104a2036c2c8859306720cac167826b1102526c30b426b84d6339230bd0bd06560ce42f885ed0b22164c2ca85df0b0e1b9c34d8881048e1afc009804905ae569c0e882d5076a0ec4105870d2822138411087410fbd09ae6748793195d00e6025826b0c2e0c7c19c832b196e0b3c2c3859503a2036c23f854f17ee2ec466e8c9d19d232bc01c85590352559c52f885f052a297462e4617911209ae34a804b0582094411b80db0bda154c2a885df0dce220465b86cd23921cfc85e824709c2004c38695a7076a2e9465d8cbf08c612c4597404b809609c4167826b1da2331c1958cae84d70bd4025827304d209c413382c104a2153c135803b17d21a2c6158b950eda0c5c1978c29188e53a434786e701b617b42a785df186a202449285590f8a2874640870c84d7532430b404b8096099c160825117d6210c11d82cf217a31641358c5d18b60c7c373869b21aa314a421c84300970b04128887300961ad4768882f846e154c2a8882e901312c425b8c390e7e3102025c88710e621943f082c104a2223c1658ed105ea0b5c6218c3d179e0a2c61586b7065e30a4623815d2ac6229c46588f1101230d434c804a90131b1c216404b8a9e012c222880908b6120425595911871223e447828104fe2eba447cb95051a30f2443c76d10e70b04128887311020b544438889859e331a443c5930b2a30b223fc5ed0a9e177cada90c908fe1392440c2370aa61544373869b0ced21ce35a887305120a34655832b198521ce35a8873175e0a2c30b48738cb6099c5dc486585820944432826710e62e441448bf106562fd2439c2370aa215540248069005a553434d82cf17ed20be37392388fc31f84417886585962fa2417c2c104a20b7c417468b84d21a2a427c275255120be3f082c104a220bc16c884385963072417c7e10582094439c8237105e0b2c61e83a71da120be3b68317065e20bc1658bce905f0b2c6148843188d1f863f0832b06660c641608251046e1bac41782df05b2326c6678bf519862f6c4218c588fc3)))) (q (q (ReplayFast.packedGroup 6 0x143440ec0dd1c712026526818915ba0ecc5d68afb104a29343c1928b28322aca0fbcaf903ee28744048a4d0766207446f4809954207743d480ff15ce181c52695dd15de251c4048afa83ef2a8457c8a4d03120ecc07f8ae7043e20948dc854928b2191c2f085e30b1607dc9348afa83ef07743d486070c3a0f0c3c192d703ee25ac57796610936338a2aec55d076529a64ff84fc9403085c1e8811b2509267e28b87e48f8f0dd4412821f1dc5141641283752781106e08790bb05dd0ece20d83b30836501457c841b23e22bec3d18a4d15ee16cc07f8d13121e44345508ae70bfe0ec418383752bde1bec55987c706e21d8c8f3925887670ecc41683c7060e0dd489d917523d227fc4cf82b704c20b5c16c85050172584a4ffc5f30bea0ea220dc41b28422be220dcac315ee293407f8ae716a22a847008a1d0836418a07fc0ff104a27fc29e8ce72d9127fe07f8d2717de03fcb168217161a29a40c4882520fa2d2429e96c90b1e16341ba93fd07962d5c1b2878304a64a2c58d40ff97de12ac07f8b5315164a7c1fa83b1070628044ff83c7032e0c1c89d8ba11b292a2e25580ff17de2d4c8e884ab01fe2fbc5a9940515152cf680982cd1ebd2a2e25580ff17de2d4c54582230a824fcc2058409080657bc89d91750a522cf416c82d717160dc48078d8920292fbe6e38bef1a4f170c10e93b097df371cb168dc7042e349c5f74dc7895603fc57b48ab87a2473a1c8c2b105ae22ac1c84be18a7a2f826b3c0811aca2e3405d4bdf8e9e137c5ef84e49a9f0df41e6966d1a9d237e46f8afa9aaf0f2c7f04d2791be293261dc3c32aed237eaba8aa08b93557457d40ff95ce03fc2e445af879653ba07fc9b91376237c69385b10b5e496c1f38af901fe18043d48a1d2c82243c488910d11aa359c3e6830b0de658fcb5b92b70bc617cc3dd8aef156630ec90d8adc8b5f237c2d885af15a21e344dc8d571ca62be26abcaa10f1a1ea48ea96409a4f16bc46f8627149a5a8c2d78ad11aae2a8246fc5af15a22bec1df8dc719b225c44b9914b117e237c50e92f52c564f0c56e8ab30a261714058942b15dd237e46f8aa11a4e371a46fcafb0f0616bc56883bf126203c446f8a1d0ae24dd457748df9b8e16bc5688afb06f21e0c49880f11cfe065c4dc89bb0a522bbc2878add015a237c5bd941102fa05dc9ae4dc78b5e2b4457d83bf0f5e57ec5264d27937226ec6d545af9b922a841e68dc706fa065c10789bb1372349c10494510b1a0d94a108af912ae2b742d786011c02287428d862b12222354b5b825315de486c5594dc997de5084a998af89b8f2fbca108af9149a2d4455083cd0b6618044dc89bb1c022874b20890d1222449c46a83752d6e4c5c577870f0a26371c29c8dc91566094c89f955125720c249bc4dc986ea0dc417a8fd49b8f293450e8add10da02045598def04a64ae4360956905592d465a88befa7fa2bea5a8c1dd07862d4207fcbef01fd370ea3a9379041136ee2f185f309c1368616f8154910f0df48f1477787ce221c5d545c995ce17245618dbb15a2065c6d08a1d0eee2be4b2a8919117e57bc559836d2a591dde4dc89bb0eed36864dc89bb1b4136ee57385c915860df41eb8197253e0ec46c6c3f5060e2e8489d8361056a1e246c693a49b57150492f40ff841a150407f809f282d368606c8da084cb094ca9d913f01560c441328efb2c2d36861eb83f5060e475a06cc0e10946079c08080d89b3b0e141208d9c9b3f1c04ae14d9d814a0a923bbc7b707ae0c1c1da8a6b074a0adc3bb41618e12184c2a081611e16137a6cbc2271e3536561b082b50f12363e0168d8d82fa17526bfc50501712dd629c95d68b93189c5738ac31afe482c5268ad10c4e0894550965700f62bec50e961d0e1e17245ba4d7fa80a35fc8f88afa9aff29342d9929f15f2189cb20891122ce24244869127154206241e28783262e1c3c1838375076247448ba913b2bde47a411182d71566248c2a083711afe2bba6c5c36b2b95308e29c8c229b1313b47384d7f83621e741468fda9afb03849264d79ac5e3fba6bac659277135ae10a91930a921794323858f24a51e4699d956c8b9f03d40c4861d0b6e0204288844b261a1e442e74d5783460fac4a2907500f628726a7c2112365205e40b86829a9b35cc1cf4d4b8c1246e26a0d0cb13d127762e18211032607324eac60b215120b611b8239105925e61198235295a124448e897913aa146c4ee4d398a2a538a698c159008a055a627cc4f290e0562689d4770c5934061ee8d009a0b0f8c680c72d292933e62d9926e85930b247db8dc9058a3d8a679cf731fda0b2c71441bf8b7e06fcae04ce98a9e523c4144c9d993a3daa672c65f1d8133761c08a54995709d46554cb38022006c0764caf80ba1a9ca394caba19a4aa2650c58b0b1a1afa627c423189d317e7f7888598be3f1242acc6505d521464288f651eba0a24698485190a2355c13e8d4e90a30a0c9df464b90a2215444288b3045619243258716993b3ef415f8fe499333ad4648ced3057e3b9a640cfc52baa3fba63fc421084613f405c4c7b853e2f0a63ccfd11c260b3c8094397861a0e5a63bc421084602e429a934e98e7032c87593c90fdd104e20982bc988f032c6234c71884a553a637d1cd0fd931b611b8c6498d71d2c357874e8edf18443d9876f0fd9) (q (ReplayFast.packedGroup 6 0xd7e3b5835e9f53411cb0c90329f4f0efc54b4fa384423c6a7d0c60725893e7e3b1961491df39f44778e2a9f3b0ce419b89a29f2342ec26f84e500a2111432e90e89f1b1bb43e14a818f061e8c5404f8ba2c61b4c9ac4f898b863dfa7c1cbcd0b761824a6f4f7f83264a227bdd07b0fe24f2424e4f7980163c527bbc4a1217628e44ff4f639dce36c41658eb49ec3011498480e49eb70f34a334f598cbe5aaa60fc78f183d3d5e8348e3292d324544a7419181c225a40c881951af93d563d190e1216e1d8cab2895e9e9b209446b4f4b8f120c4c8bc4ef187c6064c8988ef09e930f44a2b811b29453d1e1798fee9e8b384c7e882cb1ebd21ce3c788729e87014426f4f418332077c53f4f3f863e44fa6f0c37f0b7e37848e9426586fe0f5c1324f338e1e3c2a689c31f066e344c8c44eef83260f8c997858d14ba0de4b368f3b1dde3cca79dc17706124b2279ccd450242399a799d1832d353bbe1bc83e3032605f40bb8dd71dde4de4b4d859d03722c82797cddf2d353cb6356824f0ba21c523f9c0410fe53c9e3c98fe69e47183c8fd41bb8376467a735c7bb0bc65b642df81811cd53c868a990ca9e17150438487489153060c30788a88fd34e340b08c6b0be612843f449cd903e14c44e64f0987c659b461c47e9ac2649ac3f44c39a52e30e498e4f0784ae2152781c5ab0ed6157a546c96311f62a3277dcd9f09bd3bd6911879a961b2c343f04ef1a8523bbe0c98eee9d0b3a1443d4eef87c6370a776c5bb2d653b6e1e08a7a9827083460947178d5a1c5a734c3771db532d663f8cb49be703847344dc5841a37ca680c11b1a010b466e282d080c700dc0314dc5859e3712774c14127312e3e19b8b8e9dc709ec9fa4ddf8842377a5fcc21d17f120261c188088f7f1efc9b54c0d827e30322a8c3e30aa136e601b8db89dc3087c9a44ad181fe2b420bfc5bf02fd129629684a49b7b3634b2e41a78b6a069a582cb2316090aee1bb82ba807f00fc6de4edf84f606da23ac59b08e93b6e1d893e09daf1434a974ed58d023b5a2bec3c30af93b4e28492de9da308dcb324ec1a85a594c09396bc9d7747ec197919c9d67032cb2f4eb18776219630491fb0ee61dec0c085bb0c3e153c0cb8379060e3a04025917510ca420c03488489d5749ec754c6090b76065c8fd818106f21dec3b9804b21062e8618383d7174229ac46f8e8110913a86686833b229d393639b8e4c9cab31946418e54962f34bc535909b16aa096e84d8b172c8d0966183837706ba096c12c88491c6d3a7e0f186090b76187c2a78307033e0f6474088651d371efc5aa4e9787ba2752084cb6f0bee078c08482209cb713b468548659cb61e3c4324e9583ce128c5a24e8591d23942741c72b07d2223a025c19700953a06b368e71164538f696c8e3c9ceb1decb244e71865a39c22e9c1830ba539c619790e0934b1e344d249d582361cb42989494821314fc304854f093e275408481e51afa3c0c4244e6d87c640a2735c8c70ced074e1f8836903a539a62a090c29ca3126c7284e63a5724ac4ac74ddf8cc219c46ef480d87d21cac085880c997b1cac65e4811a2b2204272fc7c50771225e40988969aff10842118d7e9cbb068412c83629cb7426c77486769cb34eac42489d491bf0c1ca8883d7046a237a72acc651dc1394628492fe9c9b3e3c63282e327a505fe0bf85d29c8f4fec9744e3d83c60f74b2c937a9c6f426c97b4e358a1638d4a354439887215b271ac9130c5d38c602b849089ff13fc05c4e2f886e15b270cc235046e0ba2707c49f17bd382e2a48e889c132c343204df18b5214249274105820a37c2701d10d2cfd37de92e86409beb02e4a444df18436064c896810d017237c26f9c38501564d82195c379065537c68da802d02fa27726f6c14f0e9137466e883409bd3098442a4de582fa039a6f1c5c52c45378676a96169bbf319421194070171376e86484e29bb3109c8194dd7832637561f1836106ca0c2412f969a9ba7067c102443389c6139421993249ba348b419f45258a4a21aa6e4c11b2cf9371e1148f1a9b2b0f8cac64d8d846a08cc152455fa872157a6c4c1e307ba29fa6a7c6d72c6d300e2e18c03032e1e34a2183e72639349e40c88d69a2716342d0897c99c740a41f6901694bb05f452e4bef87ce57225eec60b0a4a4a6a5d7c78d07ce2f725abc3e9223a51d405c8bf096a73a2c78785591e310f861f0915496a30a545a4c3e905e12036407880d0b4254aa1f0c3e10b424c5258dc4c309a617e2014c239002e00a4119818506891c7639780b90e392c362f282028bdf17bc5d549578a7e5b22345c7e10bca1a2a42dc36b00fe0fdc42d8134910f1d2431e87468c2f094c1bf80ab0559172630b942e85ff067c2a8810b16f659c44a641f783d608846bb40ff83ee03fc4438af881ff03fc57381f705fe2a841e48ac3137226ec6a7895715ee422c56e42ff83ee221c17f91d105fe4fcc20483c503ee065c1be8d8c85ff2b0c07f8ae715f24ff417f85c895170f1418385d514031e241b048dfa1363b7c33b480982fa2eba2aed55d05ff0bfc4b543b386fa4f020fbc3b303ee085ca2c8add104a03fc57383d11402513c9428aef2cc20dec078810b09362acc50e92ff11ce235490d41f7a8422a840fb8ac30aba28741d9882501fe2b9c40491a30a8617849b68aef01d6) (ReplayFast.packedGroup 6 0x11c47cd4c8d806e19fc20e94712a4112267ba86811aca3fbc13f8035298a107441f8847190220c4483884f2a4211f67cd82d92091019e03380b708fa12244314717808a053464645d196e6174438b4ccd85ae3e6a1d9c0c1076530ee39a9048876704941d948ed8182213c0308cf48a8b054478d4481851a04b41608fc5006211a433f9521195e24ac7cd884527ee11c616b8e7c87671184258867f217d0ace1d98481056626fc57489bd08e23fbc2a288ed015e025c051813f156a212461d8a551eea0a0482086d10e6235b261dc5472076411cb1b84af29ba40ca476c4810a8a151c7f78471056626f44df8d6511da30ec36b94490e9a111c34c8a6f0dc211443b7c6770ede1c3261dcab514aa09fc7ba48ed9aca12042a285471fde11c415983b31a9e1d2c55a827f04e60a247ba8f9b202e33b417183190749151623882b3137a2ba42408adf0a8a053409f80452076530c47693bd20661184820873118aa32d2476d03b208e1d3c25788ec971b1a649a845459aca120423882b315be1514492c46b08c64104476c7ad206515165d5903a88e30acc57484811c5611c42a280af156a3fbc2a3903b096240cca6e9041050242f47ba454588e238ac1598ae909020ecc2a3903b02aa12c48198c5f297223b4ada87b7233111c671582b315d20ecc56f8fef18be52e416790cb208e40cc373869b084e1c346668af6887f12cc25890471b5e40ca159c481023e0ecc1c385491c1641cc81d843f0a8a5174238814b02823fbc6b28e7d00b643647538b8d1f8a527c159904905c63e6c1398925058641043989046971b120421f945d08e2052c6b2854920e6382c86c8ea70066050473e8fef08b6032c67680ed1eea014413f8b8d206511c6240843f28ba087c2a4903b20e638ac61d80af08e23fbc56682f3155d30ee240843f243e15241d98fef02aa2214476c2df0e961d3415b868f0e19122e41588ec887f120421f8d65183612042a49073087e359497d9033207638ac2458ad908c2410465b94b8887f3fbc2408549207641cc705843f1c564e2c819803708c6291c56e90d91d4e06a42ac8f1b202e412c10f814106662b2c73e8f7505e62e367478841083910fe2408549207641cc5c6848b15b211ac231904120661b4c21f4c1b82963c6a5d5c14f1e352e362408e8909162b645248085155d12067d78fef07662eac0758e2b0902286462f94b9059e012482386e70d361c3490f939b199a285c5c69032890303ac7158bab1fde0ecc477812320763c6c73e863500ca150c29884810fc2047415a8884890303ac05a8049297111c624084b1208e11c48194bab9fde35940758e2b025a286462f94b9059e411c34d86e70e1a487c50b848b2196391a5c6c4271439120625984b7207612048194a0d942229040408aac891741cc245903a90f71e8c40b480d88b6152a245c4b309623ea21d9c3b30916335478d821704223fbc5c6880d040240a4879887b1446284c1df8a1490f73c6c10b82111fde2e344068201205243cc08888ef207618d431c887b141a0ddc6714a0d9f5a2b3243dc0bb1aca04b471594af01ce597c819804f141a3dd47db827f15560efc554480d9cfa20345098a15211e21ec5114b8d9fde3c6c10b91a30a86178c81d8bab11de288c509887b1429203609381231875122e2458ac507663c6c1098ad3101a306a245c3b3143e3fbc477903b1cda3c6c10081170236152c2458ad304520be4671837f1569122e50f8fef041e103c527848b171a2ad2245c07f1aca122c3298fd69cdb3fbc50f89bd137e0ecc73e812702463594715804501ce596c0118a3a9c8f1cfc6684d69808a566a66ac2151e353346a629040987735949858e2a961b064c5864c1b95fe21ee1df8e6c87670ecc60d8c3b10f63e8c6888cd119aa581c6b389231ad2290c8898ac89ad30774ade8a4914a6292c52687af0afa126c9d34923a5da043c39689230bc2162c9244d6795763f2c522487bac0e382c2e18d671f6635a443d8a13157e2b0446cc50d246a22d44ca487b8b86382c6688cd503ba21ec5118a1914361ebc458857d238e126c30c82fd06d20db446c8a1d142217ec0c08c9f1a8254045e6487b90f62bb49aa8ae490f7391c81d85431dae126c07a938310f621fc474897325fe33645714ed795ea0bdc4c74e478a1a23bc4c78af49ad314c4396903b0c7e178428080f11fde23bc511950f1425359e55d8a1515ae1e0caae897110fa10a44988acf01e214c47234c3b98360ecc5698ac5077a07744de89bf2b7a3c6c5278227032e43cc57f87af11621e0c2be91c705fa24c4457836906da03c41c78ab50562185c1298b090da60bb43908d6898370ecc54c8aa3152e581c55383bf0f5e4c144b988bf2bf628fc7058995141d0ece9fe8cd119aa3c6c1d9821d043e359c7f78fdb11de40ec2a185311dae30ec5218abd158206242dc8c1a9daf294c5768ac915ea2b8c2258ed69fb7288c5099575140d359e10f821d147e283c7f788ef2076150c6b38a9a91df04c4095813311dd0ece9fe8aff158a2a8c95581890766293a7ecd68915d53f5e82082811ee93f3e530808116653f3654e8a9b084e2a8222fcac9157a57ec2ec845e9f9755d456b4fc7877e57ea7dbcaed084e2b8a7d9c79f15760f0c56b4fb1942a03d45674faf95d2287c7d6c0eb01ba38aa7d5c76b15a1))) (q (ReplayFast.packedGroup 6 0x2216099812d1c41119e2338d5b025634222f3c0490bcd212e69783628a4b14942c58d36908300c4045476784222c3237ec0391789001667d813100091ab63568cfb02463422356c127025a361a347c6dd1cb51a160998f108c93333c65d855917e917462e88d5d051240422e8c28d0516354a2a2c2cd2079019e0348045029a019a27dc4fb1a560a347b644fb850209fc6ae42699e7a09fc1348d34890b3ad41668f148903116c221447d88d23232238c45b08c61eb481744678266049c73c442b8d5a33fca8c42b3846e426c9e4424d829e3c520b7c48509c503e602d812901f100f6b229016800309342558fef02de0acc01e903b08ce11f4024869b08e24104123826705260a747cd80012066136c715888502620b7c73e884f1062226c17d82dd19c50006353867f08c20002127c6a700031b244938929106223141278001085511f6233803d20760acc1268f7508e24104a5c8c8105b20b7c26d8f9b1cfa40cc2308ed488e30acc3988467807a40ec159816f049a31fc2338cb70e99119e8248fef0956334c66b8f752972320426d903300861a342339041050210fe230843f0855119e26e84c921d60e7c2338c0d05e1119e347823700d20b5c02290eb109235b201ec2b302de3fbc12684ab099a13548198e2b007a119c024869b110a32dc123904105263e6c238904905be39f4060812308fa213a238c16f08ce0acc34d8049048e0a4c7cd8267049a135471584cd206600f47f784ab08e239f406081230eaa11f6b0580de88e305bc23382b30d360124123824d09aa3fbc44280d12bde569a233c2b3049a1354a5c42b385661d3c8238fef02de119c5cf96dc856705bc65b8cd482df3fbc12684ab1aca0acc0b78471207604cc23e8e2b110a1204820828d08d613ec73e82d7126e3e6a27dc03101824fdcaf480de890335941268fef056605bc238903b08fa38ac0188885026612ac2408f9b00ba09cc27d904905be39f406080df13ee212a27dc27300ba093423e8e2b006204cc2558b73111a224c418882b108a226c06f8ebf05f603042318e7d20660b6c85e829f19c51206373869b04661ad414a87312a9a42f463f95a705aa19dc18789ff239a138223ec1330956136c52a903304ce00dc231847d208219fc7568caf1f360a4480b964503520cf475344719876093426a8e2b099a40cc240847088fb00dc13382951f360174045883f108220c4462842b0c92093a238c73f208105be7f7904702de119e1678e2a82df411c1598d651fde5b74065847d207605bc37582d9057a0b747cd84672082246ca818ee282df359423e903b0266093425590490dba05bc85e826709f6410433d846b2a42249c495883111e22dccac8847089f7099c0998c7b052a3e6c5b985d1106213b444d8e7d05f60b6c671447d8196359412684ab099e40cc0b790490dd60b6415e82dd1f360a6c820846798f645d20b7d0330d0a359412684ab02de410414694c51db210fe60c952082df1b7401b8685083209342558bc318f60a5480b8f9b045a2dcc356888d112a13ec4858861118a22cc37e842b085e1c543b384670c0a412c2af8327035205bc80242b39aca093466a94b91fde3dd413f80350956135426d903b206604cc3468463085632044668847083a022c73e805d1999093623e8cf505663fbc52b869b00922eac126903b11de10fc12380af1432142c3a6872d143510fe4928e2b049a40ec5d5904114ae11f4865843f2066118456c424d9756410423e8a57009233d434d94fb206619fc2a2845b0e6a091c824826705261a943648f9b124e20c4126454588fa151467a8a570d363fbc23e8049048e0a4c7cd8bab20820a7460d8e2b0566189c2a584eb18de0b044768fc51cfa5b0c16d8ce3142931be23e8a57009233d434d8247053a306c7158fef024639f444280dd05ee5b0c5664c1b829a03aa5d5ca57196e11f252bd4b9124b11f460d80ea8edf070c114447d9aca33d47f7847d124a38ac52b903b175631bc248841f2b6a16f424a84510ede1b9c4424c6f9aca11f44928e2b14ae40ec5d58cf50d3608cc7f78e6d02aa1cc463f88850dce034438686cb2392569c93a82db061e584c6374e6da0762eac7f7812d19ea1a6c50c84b12066015c36b82469757432c81984b108c62b6252bca570a8e35947f7847d124a38ac0968a571d1241041468cf50d3625dc5088735110a412437384810e1a40ccada90dd0ede0cc4abf4a579aca3fbc4928e2b19ea11f486590331d12410439a84812091249623e8fef1aca33d4676804f14aa3f14a6692f31cfa249452b903b1756124453795b508a21dbc370874c8edf1a6c119876e97571cc414a90491f361b7c27685d094af2eac075492588fa013c07680cd01d635941598bab2076249456c8489a5da33c223ed4b91aca39b4244847d20763fbc7ba827f056632045c48c5519665334065802d00a251240e08aaf0a162ac223ec45b19ea52e47f78f7504fe00d40a18e7d083a20fc4238831120e1cfc8208681109e548423e8c80891352e4244903b1aca0acc4928ad919e24ffc244903b1aca24941598ad919e23fbc7ba827f155a39b467a87311902295c87544899cda33d424494b89d131cfc67a4489971a050c73e873f09124102736c0eb297133d667a8e479c56411c1678fee99eb335467696dc99ab3fbc931904688e3) (q (ReplayFast.packedGroup 6 0x1b0c40f8819104a541429e817115aa1bd473a8e9f07711bde412881f07711bd63d1878315a216ac3b586051f462a044b1895f0d8223ec484855b031a10941b484911d1e1b04212849115964bf455546c382e22064412881f0d862b5c37b86f50b861e0237bcad715322b5437b86090b761e0c4d68a451ace2b342dc86fb1f42257c484844d1d360dc43ce879b0d821b1c3b18acb21c2312c2a193d9092a0cb421b859f17411bde56885ad14891b0e0b88819104a2b5c40f8825103205c436185c30dee1e060c0804a8def1b0c37acad515a2170c2af816b00951b0e56b8a450b5a2b4429e8d3f04421b0c1dc46338a7a318412cc73318fd040e05c810307760962081c1030c651b0e29480d901720f5c2dd85d31cea3a041838b168c671e8c3c1861b25ae41c4836896c8b5b16e456a87a30ed63e8c4af8a991212359c3b093d683a7573c87c868282e32064412881f0b5a1b0c0e98d7702e227745534171903e209440c85ad0d86074c2e186f70c66277437a818102e247ea37bc5c31a7e277437acd771542157c0b5922483a7170c9d88b0115d61bd428385430a9214c45708af30896074c4ee8aa483a728841e092352be222d40c381d28deb2774552969f1602170c42d46c38b5a206440f8ff31d4e27144e48a5320022bb43038d150a86152439d87410e862b8c51180811a3e348468e86f70dea1b0c38a8939123e1d943c087a512b64ee268acff314a60dbc6bb8aa71a7e2bec3b58d1524ce288a68acd23065e3b9468a81331e0940066bb8aa70a7a43ec69f8afb0ed6499c529836f14462214691832f1a293a9e40f8825103216b47f98ea722360ee2753cd77147e3ffc69f85430a922a6c7538a0e9d9f29347678a429fff28fc7fdcb3b15413fce5808a511f963f761b791c722362b1a4b4c9692b9d348e7948ef30266348a75fd10d28953a9e17b91809203181c57345ad9032209440f863d0c7616b410d821110b6288c58083b905ee012c1bc818106762bec3b58fdd06da3fca42dc6f907721e14025816b0302157c3d3c9d91541157e2d5876b0c0a157a3c2cffb1d7d1be65528a21078227041dc83f505ee45041f9870f116a4e0407880f515e6012c0be8cb48b5b18dc31d863d1032209440f8ea7042a0ee47fb885b1ff2288c4e289cb23d605b457d8e9f0d2245244638e750e920cdc07582df172105b61b7952d1172459c48488b7221a42342dc876b0c0a16b40c68fa326621f24aaa855b02da1e143c087a723361be44804ff9842a47ac0ff8ff905ee3fee17995ef14213fe61b78b3b0f0616e477a83f70ec622d445b88b9224e443448493172a161c3c3608c7f0e921bcc7d0830717fa3fe48a48e9e9ff326e45738a6b1b3d216e5808a2105ee1e0c1b783f711722424a8586c123d603c40f195ef0222216a7fbca5114a6260c4c28a071d2e1e8c17b8a4b102e29248f595ef01e2044408b8a4106da2574a968a47116e28dc8868fa314993a9e31b863b1032209440f8d4384420ee47eb8fcb1fb62a9c0c48ff115f63fd41b785b907ee487445c816b121243843b18339065e1e647a786c11a860abc7534ff1938a3fc47fac2f31fe757bc55c4ff186de16b40b686050ed616e41fb8f391dea22dc45c87850f02423488689090ab63e8caaa87990cfe11a43d389009fb70dbc2dc87830f462cecafd83c1154257bc54a82f30ace0fdc77a8a9b116e1d8c886914f28962a727e5c36f16023f2c5524fd794a2294c51f91c105e657bc5204cef825604c46774d83825e360a7e5c1892bd53f16566894f15953ebe10889dd8b862774196936090b70dbc1fb88b922ce24244e08a21156e507442d924502d60374570819b2d722baa7d6cab7154a0db41e0938122c13ea652881f7147d3e8e30294129e7b294c8d88a4c9daf288c5108ed7140d3ce62dc836f03124832771c51715c53b661b6878324ee2b84afc8a9a9dab3b542814ed796762872747c6c71d1e0dc45384ed58a02162c2f086409d7f288c51091c1141d3a9e10a8ab9156e470454a4e8f96c62da45b38ca38c0a1dac2d58ca29d1316ac5404e6d89aa03aa6d6c11b0a9534be4928d2e9b0f196c6c3486386aa218a6cdc69b0e1920be2c6882e9b0f19943864b778a1a14645bb4d5b983a07a269bcfbb1d3215647e14d2fa06a356c234902a99eb34bc67a8d369adb0b047104199833253e227fc421084613fa697cd2f1b0d34de73381251fc934be6ff812b1c4133fe00d940e99eb04c40918e7899c70e7c1784cd787ba0bc266acc2f190a0b2c5e24cd3818e4cd237ec6fd190923c66cd8e1f0ab238a2002c0051a8a37fc0978fe48ba34a5492b426d9b5a36c2134c26d04d23e1a147c5d11fce3f441478d4489f713ec7a88d45050e3f9a233c46711e23512666c2251e29242e008801b01c91ab6356890a991b1b747964c6f9cf60b0c7304c3b829646b260dd0cd16e53066065940a9757020468b48f191e23f925a9c14b1e292c362f296a684db09a41368f50908301744204a5796a603fa13bcddd1c2609dc67d49f78bc6434249bc5e3268524ae2f293849253064c10542078452081a492c925205a11ac6ac492588c2118c6ae426d84da3512485cf391bfd23c60948e66910b294c0408ae28b4707140da85a287f30fe456a4005910a0012477cfab15a923b63e1959f0ebe0d0a462d2d90415) (ReplayFast.packedGroup 6 0x20428883fb080a0d8485c932f01750b261db821715c22a6c1d88abd128e3004571413d8d46182c081907d2d661c2429e85bb1c1e040ca1886a30a7a3014b5985bb0c1641f409e858f0b1a2b2c5228a15159e144489182c906e21e9455542c9942a291456580810e121d147c882c88e8b1c245ef413d820650c4351853d180a5acc2c6907d224604f45218a07148e292c2888745228a294a3a2c3bf07c6413a09ec1030d46448ca18853d180a0dbc09e92550d8504f608186a3286214f460296b30b1a45141b7810322465acc2dd907d0dea04f48e38745158504f657a85110102040cb5985bb0a7a1c24305907d1f220bdc1648a0b09be036c212813d08de215a164c5f3094637046aa81b305911d1683e836f0dea14f4a96808106de1c2445a88b9224e24248b3919b0356160c998950b0ec61564360921308de1d143d085110e1e1fe457a477f8b1a21ba37bc7a31d9e57ec59d83bf15851a8e1dc81032862088429e907311ae2f44305907d03c6163c2c691eb07b2299c18395a106ce0cbc16b87bf075e17cc5358d9f17bd1a4699f93108bb32b1c58095d314a101ae03590a0886f181448041f38abe328c7d1854d037f112c0d2883282e31ebc1c741359d7e22da081c82502e201e408188190dee04d40df81f3154e5a7c5298ff51e7107ce42c81bf8206206440f813516021bdc4128171144606fc5538d7703ee18dc0e181b5139607cc7548afa83e70bdc30285ab0ed610dc4ca88b5116e42d4846910d0ab63e8c3e49555084a17643798aed20f207cc07a8af4886f0c1c1dd83610efe57bc7648ef4837f040c40c881f026a2c0437b81711a8e288c4e289cb14a605b457d85bb0c12420c74f91eb2b364cec8a4877b0d22090c21b86a2826b1bdc40c881f020620940b88783026a1e1445d81bf151b1e8c5468a3f1ffe16ec3048fda951b0f04afd8fd6917704d442cd6950ded1e1609a86f71032207c08188252d2a2a94b4f87619f96294209ac7610206207c3c28a51103228847e586f723d603c47ee863d03c616e41b789c313821e0c0b88079060e0bdc1fb8ef5117222ec3b1916710b22ff40d5813502d603740cd8aeb033e078c51d8a6b1b3e4cb23b0c6f70ec2446c31b863b0c7a1e1440c881f02063fe47fb47618f0a040c41281f704421d847ff47858dee207c08187851442351c55283d707820de417b95ef22820fcc55b8fad0e1e22d445c836d01e203d4893890920322bcc8e58ed88f0b1bdc6a38819103e040c3c2886523623aac3d3486586f20c1c6a383bb07820d744ce825310ca2a54550836d194510a65638b0106f210a47848aa48853288466c8973117e25c443e896b115e1e0c1df87af03ba24c4214962b071e03c45798ab705622a3274dc5b906de33ac4a589630b064f3272fca53018a2a9a0dfd69f015602b4a7b81bf152a3f34550836d1a312e8666c8973117e25c443e896b115e0efc5508a1d03ba07cc1c7962b085203c41588ab315de2a36129872d05d91d862dd8d3f27622a32089c6091f3e47ea081c8250206207c56a41099d362e82081ce5f104a0424522881915ae26b44d5810302e21d8456885bb0c125b4c50a8eb1159a181c37d92c512c623843418acf1d3e47ac08988c700ca47b2758c825020604240b88a451cbe1d8456896d30c1216ec84181e3135a26ac7508cff016a4b6400e826a8ec3206456b876119450426412881915ae1e8c0818ea702122b42546c6091f3a16ec0b890830a861d0c7aa41098422170c5468fa28207209454c881915ae3ac452281890b72359c3d1817100f2040c56686070df61f344b190f10ec206c2081c825153220647588d6715ae1f1452285ad15a218242dd8e9b02e2420c2a781890b7226b44d5861f1d4239d49d88acb0212159c0818aaa9d63209440c8ad7153226b47c1860923f61d8c7c58acd0c0e35444ac912718624b5c7588aba9f17209454c881915ae3e0c30491fb0ef61dcc19785c302e2420cb4f89ad276206d47c58ba115753e2e3c1893101e24dd47d84f838b861e8c7d58ad10b561814651855f15023e8c1b4816b0d8225644b19127186223ec96b8abb0ab60eec2268a87060e1094363863d23d212345654f559b9e02ec19693589cbf209472f4c979596159c22645a3992e168a753c1930422182475d41bf843653dc0568609037e3a9a22ec54d0c0a328c3b5855f1f462a040d2895912c623f447d845c9e7f44fc782c31f10853a9e2e186090302231c7c14e8f994603fa740d27f01fd376e3d48ac88053198c339877d0051348e79f95389a430c9c89f4d1f8b864d8268ed575158d0d7e1af8fa2906b1ebc41a4d15a21a3e8a647d69d16250b266ed82c897e351d45f84c618a6e593a5cec18125592c5e7508a9a93bb4c8c185832f06c127261f58fa892bf0cb4647495b865a0c8489f4939ad2a288248fd5ef156d216e57691c7157d1e961f1932e8deb2b8c8e38abc8d87288c8e38a128c673ecc6b7845e82e305c440c882515ae1b0c7d78171104a1b0c40f88190c661e9437a96d30c123e742dd8acd0c0e291442d833b06420cb40bd8c4b123e060c7c58acb0ace2aaa48fc19f135626b49ec83e3173a5a6a42dc5b90f461e0c8708f550ec60cbc1b887cb23fa2aaa37ac7a30dea2b442a18fa3122a3f123d2c81f104a05c456a463382e220644128ad70c66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e240a3816b1e06288a0dfc217002200a408184bb12c204343b581bf0a4a2b245719139122a58a2292c76b0f46328c6a8836912b2449c98283bb1db906fe3b585ab0a9a2bb45248ad915ca186c3c18f03194606fc6a844bb8b5600a40818a1914462a0465186fb0d820da43ef8f3513f208c2214c33b0022040c214963d0d161d9c7d783bb028e49f4511442986761f14008969d080b3b5c50a433b8022040c202833b076e35ac51044058206492cb1e876713ea3eba19dc011065a5a7450a8a0706de1b0a197c5d915a90cb600883b5127105b68a493e4802305b4081832d296e0edc202821720e61e2c08f8029076203ac19780dd0a8614c408f80290206386c70684291c8a0cecad58dcf0022004c681811d1b2110a683987630f26312c870946d1c750cbe5248aed15d62a744a38abe865b00a40b6832d020614cc2fd80ff065e12ec08f80eb0ed6208c21444bb95da3304781432f82da0cb4411802902062bac08f838301d6037410e882328b2298c7ab432d82da0edc0b680ff065a0cbc08f8029160203ac25d432d82da03fc197816d065a047c01483b101d612ec68e8a50865b0cbc0b6811f0052040c075832d09771dac214c0290206037425d432d823e03ac5288aa5042e0374a2c832d15c10cbe0b683b700522bb4197802902da2924aba83b1157d0cbe0148aed00522b9c0b6810315d62a74651821706d2513a0b6c32f15ae05b4214856b0a4914fe0dc95c08a4b05b40818429065e047c01483b501d6170cb628507231a18343c1811f159a2aec568880101ba47d44988c3106f216047d888d111ea386cb049611159510a60b6810308520cbc014811f020603ac5668ad501ba3eac25dc6fb1c8a3904acc90e4885300a483985c30a8612ea197c16d065e170c014842909770604220cdcf009510a6081883a865f05b4214832f00522bb40818afb00523edc2e1811f01d60374719844125f6012a197c429065e0ed425d898d158512ee0b681032496047c4e681032496170c29296c50a0e180c17b80dd248e2a5c5608abd0782126c91a842711b612ea292c029131a2afa197c42902da047c014832f0a4a14fc3418af915861e8c5d046838e8a2b845528ac70a2e5ab229fc10302da00a419784290d161d9c7d783bb0a7e0cae4dc89bb065514fe03c80f123622b846f8811b15e514960b684291a8e14943d38af88a4b149429886830b86040c014832f023e2b84531851720aa4bec37c45258052149429f868390ca46c229fc53f15c110a690f84290206468c2a185e126da040c57d8b010ed600a4576811f15ea143482f959921ca03ac5024429a43e040c0b6811f00520cbc341842915f22b0c3d185432c7a2e82214c16d023e1a2421487458c061dac9739101152d1a2608185432c791a0e0b6868315f2351c3d34683805205b4081832f2346150c2f0963d023e03ac06e8e3926da1434292caf313262a7a197c5c315d62b9c21b876b062f3c0c651910102d60da47bf8a9c82db05b45228029023e03ac0b6852502060c5c06e832f20e62d3c3bc8e710306312c7228e1b25825032197c1030052047c07580dd15a2487c565832d8102109c68192fb1c650c5e0148acd02db05b418b8a53131a290a18bc16d0a4a00a41b7885b0f8a037417b811f01d6040c1fb8e1b11720cbc19683171c8a368c7088689243e1bd4040851708dd14961dc816d82da2b5c014816d0a4a040c3a286fb1f4225644b1912711c223ec98b86830e1e2b3c298852b20e63f14568474580522b32292c16d076a2b520b6c525023e00a408187450f8a07dc419880b15ea27140b6853120e62bea405c81d101520ce08f8fa91d2e292a40ec7a3101f0dbc09ac1352a59202e54e8e9715c91d1629283b515e62944a788fca8a4b0ed429280290a7f0bdcaf7853f06da486c93883f68a7f2abc55c887b156d14961da8029020614948d185430c1214fc286853f023e03ac40e453f95d629245768b3b15cd149656c8ae310f62b82014c1030052170c46b44f983ba2aea014c029020614fc839945b043e08544ab858d09f214941da858f1306394c319ca45147e290c52991c711620da41b682fd16122902292ca3f148a2934528876b0c0a4404529886f077113e60148745076a040c29f90730c662b442a6913d28b6085410f8a990312187483e8acb1576255c2d28fb315ae55143c187af10f221fc4678973089613e42928ace8c67255c2c6945b043e41f41b7880b0c6635bc4d38e528c670dbc319480b92ae1634a2d8215152e26648e38e53154d1dfe54c8fff154d149638785248e8b00a4081945b043e0ee43a2810300521dfc4ab47458e8a040c014945b042a087c29f83b90f0b040c839878515a22a3457d47858f0a202c2d68ad690172a347f8478595322a345534745820600a4a2d821f042a255c29f907315f21d142c683b9020621ba3a2cfcb0b5a2e0a351cb790b9e2c4a164c19f0f4900a60148103027b1cb42924029805204f45038a4b0592294c4c18be08593040c83e8a470a2258b429e821707f6413c51f83c30762290a014c0b9027a182c081907d2c5a3d3429e8217080a0edc1fd858d0b1e16ec16486a31016203c2f987b90e462f7c0148d9e8d4703fc2a683b70b721a8c5078a211436288c0c486050ed6112c97846a3876e1a8c5798a9f15ea251c1d88ac08d47) (q (ReplayFast.packedGroup 6 0x2e3c18f869b01fe0d743a787472aae141c296870f27c624342eb8a228fcf18cc0d38ab90e2601f41b981b9032e08641c187a9070e18043f386f308751c4e1b983fb081201f41c187128a6728f4ad386c486e714cc03e41a78c02069c49f83fb081201f410c837307060e1c0cb881d037220bc37987e7196e1d3c3a385070e1e3ae23f3c3fb0812208c61287e6905f18043d4843a90473df45e98bf7177d1f9eb368633121603ac02281b3181a02dc0658c2305de1c8463287e70f12277240ec3830e26348c54a41a780fa0e0c30083cb24fe1c4407f8361034e207483286c51c06243a40ec3830796105460681b301960bbc3998c40834f01f41c183cb0f9e0d8493f80ff2cda1ea41c38809072202e40d3948902ae141c9f18d15121d1f3e0cb81770612511a1b0c197066e0c7ca2341a780fa0e0c0cb83cb034e0e1c12991bb0e224d7c0a6876907220d823b4c2ef21d6489c8744361817246ec4048383032e0f2c0d3826104be10543d483870e661c8439b85ad24fe59b40cb8633270e1f9c1b089dd06120c8c33b8d7d27111d9618f829306b91c4e4288337063e30b2388c197170e257c0e546b997fe30a45f6441b8d721d321b9c07d07060e1c3008193041e1d8407f9065121e4434962800b046e50fc1e88ddf1b860b5c0be837286432fc45c08233111e1ccc5c841ef832630f499381ca834f0d741b28321270d01f61c383b900fa18cc20d87110b665904486890f216a4434ae781ef034e288a0f7caa715da07740c48deb03de4ddc57a41a787960dd403e86330e2216ccb20890f221a573c488916711aa1ea438d83870c020e445768af50ed603fc750860f080a2b8c436850f1572069c03c95388e2301f43198a5289772e14167968e8837106c95f442f9d422b8a20dc07d0c66380452985b32c82243c88695cf1222459c46a87a90e36288c57696b715ea144c3b580ff1d42183c5718885034d01f61c3807d07710b164ac8b3712c5082685d82d727924d6c1b2407d8c02004403e8409127e08241118a3f0b665904486890f224e443496295cf0de62a742a08fc90e9508261ba807d07f659b420487a90c0200441098ddf041216ccb20871b121a243c4889127221a242496295cf0de61e0c9f8931701fe1c3c3a587470d821e741b882c5155e4ae436b8dac858b1d8c0cf83752cda149475084291baa16343e7929284130dd41fd966d1bbe084c0cf8a070c7259548d7876b149224443b180ff2d6e149446a860f1d42292c6ea90870b1a486c8a8895b148101f63d4860104120f2c40e85b3127e4fc407f807d141e18e4b20871b153a12ec488860f0a360204162407d8f524fc4300893f1336265c2d9838707222a7c20d890d121e2444893910d11aa4c5c8b792c52b9e1c3c38987110eca1da43798a9d0976240c2a0850f11861d243608def00fa10bc9a6441ba9ce561c25d43918e5a106c976420986ea1ea430083cd033e44cc104966d03ae377cb498bf10236208c2d99641121a243c456910d258a0e4400548238c02281c52585b10a26074c3158a49121e1494972481d8c0224fc51f480b844a1a0a400ca4f128e2a8a3efc5e523b91f3e4ad91528af722d42bd90b5224e17342e58c268f4f2944aba8aa48f173bbc54b4785843249fa3bfc7630ed63c8c57d476783265aea3b0c19323391d1611b940912991c6e30088708873153c2df818108724e3a37cc9451aed1bde2ff80dd0e351a8e17b8b188c6b18d45874689887646bc37d87631f563c8c566468395a635dc5514639acaa243c46e86010df6037428c9391087518d63b18f2313cd18ce9fe91e1077117260f587ce8abb1d8c3b5855c8b5b05ac0c08c7d01fd157679180fe8a673b2c74045258ec61dac45480fe88bf020422f44398b7a10e225dcb171539117e28d81a688772324b2a440586720cdc18f8c4887a71cac1e9888f080910a63bd860f065a10ec19095a12299101640d872b24d20f4c9f587870bc620ba19dc5bd1c5d0cb63079298858b23548b381a6837f1bec71f416d96ce28cc3518a7682070de40cb817d014e0742008d6070021031629f804a80ff01fc5068083148d01fe0d1807f141900a63d187af158d00460088029020605b406283b7076206fc1628961043e352c1f58ad1065a2bb4564896915c50cb61f58ad10ed610dc3d18d51194625641b4912722b64c12162ca19141e288c2ae8a12837f28845528b01158e55d47058a50818b0b140b680110052040c0629073296e18242a48a19141e288c50a82210c0e4e4c88040c5858a05b40088103018a382c5078a23142a264c50e40c5858a1f140b6877f037e01ec19d832d0dee0314529433b948a2b5c2d68ad0865b1f147eb87850c7218d40a88d42858b05b4008833b058a15ac196433b82da00440148103058a0cb430683b52a46284c50c8a0f1446287450a81dd0f5e15f430c89cd14350cb6510969f15490b160b68103058a0ed41968d6715310cb672f860d0b9249242c6858f0c660dbc8e38a970782117a162c76115a906fe0b680110206283c5118a150442281c20283c1231a56f41da85c108bd05b60088029020606fc83994b70b7618247538f9d1ce2085410b8a19142a281c1b786c31eca0ed419696c71c361bec162902102da3ee20dfc0110052040c19d843708520fac1d88ad1037e0e0cb1e87671f5e) (ReplayFast.packedGroup 6 0x4dc4e089c302e2073c55283c103b20fcc17982f7156e099451041d9878215ea0e7c00b026e270c1f580910c66004441381cf14420bdc1bc8eef2d422ada0b8c45f026f002c56a813700160ec40b88ac703a7288455283c30f0624fc2b889310bfe2bcc078937515d505c600583b1026e02444e089c300522b1c55283c32aba07744b588af02e20e3415882fd043220241c183b1079646ec3e7913f0e220d8420a8dcd17d652240a687330ed104de005813707622b5209bc1370771073eb4b8090826f02440c9943f041e0e0c1e89461289e0c8c08880b903de0c840be81cb009214ca048c091001618cc5288fcb001602441f586330022067c6c4832e8123002c56a800b07622b1c00587a700160ec45638e0100160f2c1ba83b10f5e29445108783012203ac57585ff0a32418c06e9129121a243c4888919224e237442e87f90e1e073c07f813715c216f483f8af3093612f437981d310461d1c36b8b8e83a70dd41e5966d1bbe0ec4204832122624f6209bcec301022adc4a18136839f2bac831890d01ba067c31283cb002215342ab8615039e41fc579912f03ae0e2c9a3820b081204441048df8839f155c57590631222235428c85b315c2298c6da80812a9611ba048c7831c02002c51085b3033e0dd41e5966d2d6e2bcc2898631121a2444893890911aa1fe438781cf15c2486c0488ab70bfa1e944ad8bc901fe16348a941cf8a72073ca408ffd05ea2ada0e7cddf079610248998bf1226217d42bb40918b66144c318891111aa0f2c1ba800b10da020455b923f227e1b04782400b8122002c319801115fd05fe2dc83712b7d02463d1800b002202440bf880b15462b4c3c186830782089c8d8911515ee0db40cb85bf030225f455a417f8022002c04889bd137e1e8c1dc81e3039e287c389819307ea37241ee826b15e205f440b8ae902fe0de47778307185a2bdc053831e839f02448ae83b8832357ec52740918762002c0088ac501221e8c005801103222a8c0ee83c32aba25ac457910d02e2573c7d18ae901fe15742df81810f92454c16182c706723d741fe8f528323004400588010123002c04881910706083c3b080ff032600444df855f02d6073c2e28eef063d06460c88011149e004450f83d103b210240f980ff05a203ac57480dd03a6383457882f502361cb495c8ab483e70dd4008860519463a241b886c11e7e2ad20ecc37500220f442dc8783137e26f43d1861b226244cc1918bf1082a17d457881d315d207642bb80ff03e62b7a191c72d1e910b4620483d106ea59b46ef819f0c1e3a84214840503b237543c7878918ca367c33b88230e8e3094a4141d98306174c21e95a1064615ba048c00b0122064600883b11589024600581d91c0208641c187a3002226f44df8aa303ba0f0caae896b115e44340b895cf1f460ac457480ff0aba16fc04881910f922e3c168431f8c0a004456f831f15690766700800b076200445278ac52aea2a8a03ec49925da2bc2005c63300fa002c0ec8ac92caa246445f8ff52bde3b241fb41d98c66002c0ec83b115ad0c161f586f883b30fec005c305058a07641d8800b0f461804344430583b20d1418295ef152a59541799278860b07641d8800b0f460d14300843b235e1bec31a42c5878246520ecc00b00fa0ee43d18601087646bc37d855d157d002e1a2807d075e149400883eb044a17743d186010b5a0f04619911116720b140eb81d9258a512c16682cf00160e4c1cc8395181636cc75b8ef9066e33b43a883051d1a229c46585d721be3c722ebc4d9011916b651f85b32c822464af788bf1b162a52292c3af07d60d1403e86f9152d0ebe1a28601075e14941d88a99148a28540c494851222459c883844c8a4b01f41a283af077200443d1860104462a5c5218a13031252142d9890d121e244438d8375224e44348b392c507961bcc37d89e5157e03fc98b8525220e10143878aa90d8a4e6495c43af868a00441d783b10b922a621d7c07d068a0ee43d18601152e290c0c494850b661e0c9f8843b121a03fc37986fb224e2afc98b85290a823a843878ac1157a1d2c28791a7081230421a2c6010c6600441a285ad0762078c2eb876526ca288c31c8aed0b621dfc35191af07761e842788379060e26241d747658b5a0ec41a2863315ad175e2d683b1002227ac8ae85ad868a0fee03e863315910d16319801107f60fac2d685d7104e0fd40c981e306f247ac1ec83071e9645e4ad0966d22ea1e3caf78ddf26f60b9416b88df02fa040c1d782450bc60d144638ecd0d2e1d1a2ebc5d70b5a0fec1f58713802227aa2ebd15d0b5b0fec22fc3eb07710fee3d1863300220fec22f83b1104e16b42df81810bae28548d786390ec6454c56645d78b7e064c6e2820d2d0244b45c78ebb29c20e4c30780ed0d7116b6008845f0762482a22fc3b907f6117c107876688bf0fec3d1807d0c0238045218a132caa46bc21d86fb12222afc46a91671d42183c22f8abc87f727945684373927e2a6218fc6c71d1101f61c3807d0771069e2898b6a80fb0dcc1fd807d0706069c18f876500fa069c18f8099014a0dcc1c183fb2cda0e1c129913f2a2a0c2418586d310aa319451880d125710c7e0d3807d032e0dcc1fd87a90b5a44d4b0b41a78c66069c03e8373041e086455383fb08120e0c55c8713038a1f9c65b8bb90092))) (q (ReplayFast.packedGroup 6 0x15ec15a8d8e8ceb151ca2a467380fa5a121cbc07d072d198e0248047069110a61e3807d068610a41a4830f061a09045829489012a09541c582f105d21abc9e546398c4e18d611191d08c6701f478d463184320e0c310c07d2ab518562df891714ba52ea2f3d1a102d6064c1ec8379060e15ec00545dd873209ac79d819307c60cbc0bf969b0b3a026c59045d1847208cc1a04407880e35e22d6c2390cc608cc339877d068110ce10784328b330544246457b861628022bcc5190ded157671d8e1b0f2639122a8d0bd13c514fe12b82d9102114ce16c82d72a6110ee300843a8a4b16fc29f44ff8192356a25dc8130ba10a5e2518f7680cf0a5c033448780fa2f520cec4ff033911f603e920488df050c669445f851a11f221ec67b2a4110ce03e88aa885f01f4598442980fa4a3220ac2111a3d101614985e687fb04fc6b443fb80fa2db21f9c07d22750fc603e942487a3004488443b997520e321dac07d2a7d0ec603e9198868f01f41a3434380fa0d0a1a4c07d06910d0603e8340867f01f419f43af89b62e321ccc6751bbd0e560089320872701f48b4439180fa2e621c6c07d0b310e2e03e8dbc86e7386472a4361883e217a1a2c07d23dd0ce60128e94866f4b2c219432f86f2375a191c09525790c860118c20863f04bc5f142ff80fa29f2168c07d1ba10b1e13d8cae8577141c4bc400b80164242104c07d057507de03e8c9483e717fc71a41ef8022545a0e7c3eb03ed06466ef8daa82ff046c05c9378826f1f049e34103a882569c6e5407d8016476400881370016040c57483b5158a0edc5698aff0c361ebc0c88aa303ba05fc2b58af719b2491c4b582f70c324ebc03e8a1e8323004409b800b076e2b4c0c88a1f05ee0ed4562924715fd0646b4b817e82e35a5c527410380164764008800b026e0ed456283b715a62bfc081898d143d040e008800b026e0ed45628aff076e2b4c3848613137a26fc2a08df302fe15ac6d58aa30f06491c49882f32d0e040c0788ab502e23e4412991e50c2d05fe0058011026e0ed45628aff0f5e0edc56983bf0321040e05685c5002204dc4de89bf16f6040c8b8804a82e300440058137137a26fc30987090a821fa209bc00b23b205c400583b5039e04dc1bc82c705ee0bcc5098209155104de0058171076a073c56485dd1486595c54b817f05ee0bcc5098aa90aa2042c1f185e5026d05fe0b8800b076a2b245219657152e0dbc2d8817f07ee22f48a5950d0c5a17fc55f8ea12d6e1bd42878ac0839f05c400581ef0ad60de40e781f305ee0bcc5118ab9041302ac689953883e7471c4aa93c306da17f4a3b8ab305ee2874294861715de1b5c2878adc839f002c0f7856b02e2073c1f988bd229641945368afa839f002c0f7856b02e20efc0e789cb15f63bbc8329279157107be0b881f305a208244868919224e22fc66c81ef07e108262d8817100160ed400882090c6218b42e585ff05fe0dbcafd885b1d420bdc37a86c30a1e14a457a42ff8b6218b42ff8631002205c41048a4905ee3a845038a470a52143c52542d182e2002c1da83b700220eec1df81cf07da271c4e58f411b2a0bdc17981e10d862ae4a4383771a4507ce0b881f3117a452c16882ff06ee491c52991ab06de2a9c1f18fd285ff05c40f988bd22960b440088209117216c49238b1914a62ae42ff8ec3085e2bb2168c011001605c410483b5077e073c52985b306de543431685ff15da5adc7508af50a1e1bd2104c48704110b1e00583b502e215ac5619065123222fc1fb836d155216c42fe8b1913521e7c3c5426b8b8a040a104d0650c5a2bec52685cb1f8d07ce1f983f7077e07be1b78a52839f0efc1de8aa682ff290c561836f176905c600583b702e2476456b417180160edc0b88a9902fe15ac56885fd076a24fc55d417180160ed41db8abb24b62b5c3d7817f032615ac56885fd0b4e15340b88a15135a0f8c7778aab05ea52d448888d5039e2b3428c86f7127a03c4565820b20fe075c8b98ace839f002c1db9687135626b41f1819306f2307c9358eef15563cec50a86132d6e2b3c90d8acb0a721714081843312165a6a0bfc00b23b2002c1db8a45076a2b5c0e7800b076a0edc55d8ad70f5e002c1db801102e208a450a89ab135a067ca75920f07c636546e18acf01e2075c2fa85132a1a2434488891911aa21740bf8acd01d603745db912e82ff002c1db870902fe30d4565417f80160edc00881710452291450a8b8524365a3c25d82cb1556090475e41718016476400583b702e215ac56885fd076a2aec56b893f2d2e2a620b8c00b23b2002c1db8171159a17fc1da8abb15ae0dcc00583b5076e2aec56b87af02e22b342ff8a4500221e0ca5a9129121a243c48883bb0216365489391671e820e442f281d703c21fe4567870f225e186417882ef257215e4568825f14622aac0bf93d9159505c60058a6500160edc52283b515ae05c40e7ca991f662eca0b8c00b076e2b5c1da8abb0f5e29140088783021614a456781711d422b2c28794e3121a24448938ec3260e1fe455583bb257505c656b878315761ebc4d589ad15a217f4a5a9129121a0eec6ca912705fe17d43fc81611e6504deac792b90be217dc83540918c4214a41ed853525da043c2c885e10be6055c698882880170044048800b15f90246319809100162c02048c0910016) (q (ReplayFast.packedGroup 6 0x6fc41389bf0f9e16c463f85070c56243c88696150ff236d4b0e89e08ff358744ef47cf8f0a17f43008a028f4f1e1400c802b004e00844e1876b274906fe1138f3681d326fc3d28c770172108c9b6852701d203fc88289b481d319c433087850efa0064337802712f6273c29380e90e1a27cc06e81be8f4b1e144e1478b93120fca3c2c7610f161e1400c802b004e00844e593a5133a26fc0c187a512ee26b403d911f0e1e31fc0a48d7e8f4b17f449f9065135224640c188bf135a0f04b1589d68ec302e429887608f1750843c280b90f1626fc306810d17f625dc4e589ad131a26a23c5c785003200ac013802113964e942fe89ad12aa48044d447858f6258ec05c477fab6626c23b3c0b5175626c2293c0b90a4e1d863968c7e8e5f0504063932728160d1a38dc4a1219e137a35dc3770f1519d61eb83f28cbf097c6284639878620d498346358e5654c22eac60112a116be1f982d922e9169e03e8f108aa34cb4b5c43cf86f206042df8e1722a60d241e78c9f219512d615a8e3c886701f47104411abf256bc4b6876322ce449487041c983020722203c2c31f7e3f0c3c98fb4876b01d4431433b81c2128c50541d383a6048c0958e1483a739cc0988d84835b301440f822683070dd48f1807d067610440e98183035a2b1c03e87a719622c0219dd3fd0306074c5288ab700fa0cec1b88a2105ea3f420e9c43327fa060c0d68ac700fa16bc0e9433b835a060c563807d16023d6c3d341ada84206b2168c40b080d06b6af783750359082603e840e835b060c0d692e304120f141838ce7284647a416890bd0aa203fc5528a51156e17f40c4886d06e22b8433a929c85a30f14183917507e659b40d6833f068205ac3b1893b067603fa104c4b5035b0f143138375280a0fcc8ba82d705b235fc0d68635078a1edc1cb968706ea0c1c5f4807d16460ed48ba83f319ce15ac0cb80ff0d76169c2fe9065121e4234168916b056e2e6c1228676835b5014313863504121a220c1d3fd030603fc0d6876b0b4e20b483241ad830603fc3b583c506ea45d41f9818301fe169c3009065121e4234af782d7060e0b4488681ad0f8a24ec890816b0baa197c5e08bb902aa50442a3916f1f6d086639987b905dd06b603e81ad043210461ba83cd0c721e8210cc411030603fc832891122ce242410c81ad08661cbc3d4871a8e5f290c554876b0efd1c6e0c193f101fd104610c818301fe3b2c5094219a80a06b6313807d06ea06b411184110c4e06b411191d106ea01f43b341ada7fa065c0c180ff0ed6060c07f9065121e44342d387c5127605ac41183751515060e1ba807d035a3d6c1ba81ad079a060c10c8639848609040cf857b2cda0e64129913f18ca21541788309022e1d1210cc1ad03060f341ba807d0f41060e1ba81ad0c7208640c1463990361d8210cc1ad086650141e683750aa2183c03e9655121e443410c87a92b9e10ec37986388aa320042a895a08c7303ac5578a4906e231e210cca131552290c17a9666830706b4a0283750b625954487910d00fa180441187630692060c40586f3258a376c3e641ad8c7208649fe87850e5e08cc0d6824304821e941dd837504a644fc38d82f106121ee20d6c21927fa18e43c285b106ea01f430096550f9e1e94486890f12221fe41b8886d0776449c886890922ce10344088aa715920624ae78aed035a2b8a408c783262e4b143ce870f0de61b046f68c788e5f08649fe86390f0a0dd403e872f0f4a0eec3d0d3ed081a210c612873d1b951cbe10c93fd0c721e141ba807d0c021f3c3fc83711dfe2074217cfd1102e3d7c39e82812021086631c837500fa1cbc9fe85b10ece16fc64f8181043210e4417842e8ecf189c1118767081a0eec3d0472f86ea1cbc0cb85bf030208640e883cf0ef62ee2397c63906ea01f430087c50c4e088c20883930e5e20443e742198c720dd410c8181069216c4417d6550ec620b6487910d104745bc9758ac88c7301f41e28b2307e60dd48ba87c504120cec31c448585ae13a2203c485080d20767ef88511eca052ca4b4817967a3f42408c37105ea3b92405cdcb21de1272404c4310a72123a2ccc599092510e61938438900342f44f447f9952a2aa449f8ab88fd3298458e9575160d1f9e3eb83408f9f290c51f893f14a51f0600a802b02ca212a3dcc10f1be91e968ca87a19592294cb398aa68f1f1ee45aa43d19dda0f423c5c30906b91dfe1b89331220d074e0e98b008ed33a4c7b485591ee509663a082588ecf088c91e840c8ecb0d240b283408ec32ebc84782e516510e4e509839314451d46184833e8e5f2ad455b8aa9157254cc54a46f7a31e2ac21c9ca072aea283a1c1c331134506363c187a30ed653fc0c64209870606041c985bf060e508c475804b067e231c1048bb8879f0d241e783428c4716cc0c4883d290910e61928f210ad90f3e192969886770c1c8b582b5056e098463b8344843349fc10c8383079e2ef40cb857b03020e4c2df86230a9e1aec73584f700961e3483b96d90dee4adc397877b067610e405b471b86ea59b46328773061644fc23e471380fa557a388cd0d16f605ec51b8d7d0946322a0d6c5bd1a1a10c48a7853b02d606b237bcc1f26f91bd603e8c74835b06b4194807925651b161678fe48d871714025468980fa20b41e383f50706065c475916b07e6) (ReplayFast.packedGroup 6 0x4ccc3cd879d0e1e1d8c360888727b21c4462588010f0d2626552821b147e2cec4c2d607154d1a462a48d3f00220fac9d896310c82178c2f2807b153a2a945508aa725ce5a2454b83bb226d02d616f815680d701ac34880b480d7019403549838ebe1f0a4bfc1b9045125e65738a1d0a3214345c5471d8256049467b412982521c72442d2af0266360a143cb95110a0a1c7a7497789a2440a1a8c35105dd25863c68366910b0a345ca48179dd636dc0918e4e8f4b1e94b0d435186a20bb23c3d0cf0d321c3238ecbd9255e0484702433b83c60f74a3440d98cca128440b401d8216150400e870901b205544fd89f7217a0fec4bb40d9803a08cc2a087090216207412a80d90d420cec3d987f90d9a3194785433b803a03642a087090216207412a84c704660cec42b8613110a0fec9b790c881b3150400e87090216207412a82330676215c06c814b0c26137c01384a1040608cc19988590d9a258478542558c2642f4123807d004e5502101c07d0fe103662a0810b103a08cc38e8203217a531c586401d81b200742a0810b103a08cc16c878710ae0b8c45d87670bca17d412a90bd298e137a3c3c0e103c2471206cc5410466042c40e80d90046078443c40d9803a1c8406c810b057a0f8c17440d98a82042c40e823303c60f7406c88ba803b1504085881d04661e1c38e8213003a25e40aa829319ad25e608582330a8220743c3871d0426007410a820d01c2215c6c4471d8a82055c070871c803b1504119810b103a1e1c00e897901c21c7410a897b21d658124bdc8270e9525e62a0810b003a05540ab8cb7042a209c3a6481d809e01240aa4787a98e091c391c6950e911c760cc8c4e803b15040858979003a1cac3a48b511785007607180e10216150411986250d361374a6384c9103a1ccc391871d0f0e1e142a988850bf200740fe8c4e903b08cc34d87010f4a531c42b810b0a8225ec4bf8983100a20743a64983821615041198885003a025403b9369189d25fe085854104661894149829502b21d340fe8805110a17e412e855310f525ee97088ba92f3042c2a08155009232dc3958b490e920a4ca634977815e43224b4c6bf0ced258636695ba92bf0cf419392c892af209c62f48858c4a3e14119802d110a255a4adc5f30bc6013c4abc05709c110fe33f843e929b19fc23482c6928f20743a34945a2921c324a1c15721c6055249ec2f71fdd24e60cf92a08eeb00446998775189524c63dc82ec878b0f141f941cb8be217ac2fb80c9297a06cc0e5492d80fa459418e840e85d711cc175491586da0fba46fc3d72b2d15b62b688de9207592c016490184a2321415f8c2e91f73dec065849c91e30edc00048db860e569a203c8db2316101c475d0130f2640f2470cc63283623c41608e990ab23eea46fc8d101fd236e8c58f271fa12346a0d88f1059e3a9481785592089233e81b8f6b059a3f92465c1dd0c712326653822a918f3c5475a82cd1dcd23162048c40917b1bac33b47618ce212d60c187c70c62293c3b084b51c022a8c45e8ab506e206243c1928b15be3c0474748bd8f8e18c45278783070254d48be8ac4896b1f1c57e4019803212d208ac019022910a600c84288c2b006430a471180321c423a2c0190e8914fe00c853e87a700641e944bb803212ea159c019056522ee00c88c484cb006413248ad80323bc2455c0191c6d0dce00c83729153006477d433980320ce2453c0191d3d042600c810884b7006412d489780323962197c019065d223e00c923a910b00646be487f8032317243dc0191b3d0c8e00c83228eef00643bb4879803228ea438c01926f51e1e00c878690df00646094865803249aa42fc019290d216e00c8896871700641c548598032584a42bc01925b1214600c8ed088eb006423a484b80322c12424c0191cd1210e00c93ac907b00648e4483b8032420241ac01916b520ce00c8b44905f00645be482d80322dba17fc01905fd208e00c8fa4903b0064a7a44878032121a40bc019266d204600c94e49003006442446d580321b523fcc01924e91fa600c91b48f9f00648f6434580320d123d3c019230d1e9600c91a48f0b00648ac477f8032426a3b3c01912991c0e00c87028cef006433b402d803200b23b0c1830f8e2bfa338c1830f8e2ba2337c371031919860c18ab48a8b3db42a28fe68a4f361c9d0442385b60562210caa50df62a72036c0190b3616540368849215a00b220fce451c6615646d142598fd22d020dfc07d1f7d03a6964817e817308dc11c801107760e941df89a6805708dc1199440804f178ca3f4021803208dca044019884202e41ed807d0032009c0df80e90172108c0158421004209645188b5f269d096600c8027037e2f9c073841f04b2317a20fc019004e06fc5f380e718b50e664108c5e837f270c63b839901720064211802112ee06fc4df85b10c02107c03e85271352255497589cb12fe24b44c282290ecd149e1cc89ac883f02e4ad180b9083e37240df839918ee089c4d68d771339107e0df8399104e31dc4bb80b90032108c010898504524db405a877e837f31dc1cc80e90172108c210927b037e14c469f95b9023608821ccc527030619bc330870d299a26fc074841f00225b446e541bf81d2583405c40e98ec21e9c29389b507321e14074842101720f6c396842326da1e9433886610efa)))) (q (q (ReplayFast.packedGroup 6 0x30427680df0916147a1fec0110a7a3f9440c83fd1cce20ec39984db1fd6434c4ed84ed15ea2cec577483b808a0044405814b118d20be1f5860b0a7a00440248bb9217a0ccc19894c71cea138c26f84a3281600740a5941b00f62a8240bc0111fa11e6e87490bb0cba2e9a20dc6b508350d6e1ad938e8ef70e8c7c6471d85ba1d2237acc2f198e0b34642469195ce145c5b145db96e2145c5b341d39b7e3ca40988ef2824b074c6fe8e65024a3f522a6c0650041129e40b84a71af604c472444a7825655c222aca291dd6393c0938d1a86cf18fc4908644843b1a4455341edad1227c447b408390861dec45340598a621cb402c85010dde129c0418d010579020e2a680830a621cb402c8997104a207c28084a70a06115c2cf858b21a63b5492890a7046e1bd42ed81ed154e2a7455092e71312261454b8367152907b62ed90a70e5a016492885311daa434c28184570a02129c4cb881f0106153437a84990892087410d871d08aa1e6c5238a5303da293222ac79b14910876396805921a6429c92885311daa140c22b8501094e265c40f88250106153437a85db086e30ec03c84990892167c2c58011046e20bc5768ae70782115410e836d03ba2abc1b38abe905f20bc5718add078248ca417c82f14462bec28b85b5084e234c4a7482f99ea07b450e45db80b2494439690d30106429c2988ed50a06115c28084a7132e207c2a686f525f600445758ae114c6176c10d8a210a2e40aa2edcaa50e3a176a37ac2370de9176e3cd8a508a9b020c298872d00b2265c412881f1daa140424c85e10a06115c224858b21a649448538acd15ae2b2c56a8783105e2a640f68ad10a4a421452295352c4a2aea0f6c5b50f061e8c30d86070a9a253c47a91270bb623f40f692d6905f14c468247c18bea4a8a37ac7cf1b9d149e37a90ba843b1e0c3d1861d25ae41c4afa896a8107187c853872d00b2434c29885030b1614042f085f31daa265c40f88250106085410d815524a2115c253821d0e3a29141b885268e3b0db43c3871d148e294c52885b50d8e1e8c76d471d90ea2b8c76188b91b15087610d8215043a1c743c3c787147d1c7611b879b1492291c5298a512bf225ac846894f0e3a29323cdd5bd22262b24b128ab8843b33b410e861f0a4d1c763e78c448a4f2b3456b8ad50c0e1bec674818d15a108761b495391555020e298872d00b2265c4128ed50a02129c2fa85030b16434c928821d0a4e020c50892a3025208846f2804a81070db40414527843a14c43968059132e209486992510a4e020e50a8acd15962aac041899e8a4f14c43968059132e207c28090d3214e004407585270776275431486f5860e27fa334c7a3026918a63cf8a970f362a92293c21d0a621cb402c8997103e49448538129142e28445118a210b6a1b1c3d18a7a88ab3f6457643679d2e08841fa8a5d00590876298872d00b21404253850308ae16742c58237043a094c1bf96170f8254e4029802c825304a43f2871d117a341a10ec5310e5a01644cb88251daa14042fa92a3044104a609488848233357c6a282cd1a550166298872d08aa0b5c16d810f01a208dc41d86e72b4e0164435860b093e1c1c2cf859d105e0e841b3405981a2043c22a883b2b4e14c4396811b05ae0b6c08c801100b2087411088250a561d34a0c852727421834392892d13fd087607580111ec5016607580d11076569c373853100220fd40108d9d00b2369469f86f50e1a1a5c34c8cf30cd208743148a208cd355f4334421d85ee3b9a02cc17d01d608744e6870d0d2e1a641a481c300b120ee0088dcb101603ac0289286906b1dcc43b44558a621cb406884552b4e1d2439182d705b60bac33284a526321b642cf859d053e0d92416c16706851156298872d0e460b6c087811901a2004415b882d08aa20d4386881f2d8a1edc30687ed0b160c9c53448358a621cb43918011046e20d42f085e50e4a1e9a41ac72d0a621d2465b874b104a0464087882d056e1c8c16d8011046e20d42f989ff064e20ec1cb8020907700440298057295623440028a1c906b046c08781190e5a14c4392936d09fa20bc36c858b0b3e200414f864100a6074411047238d361c8a22ac23710d6182c5ee849f0b22115434d84e10566015c44b482d846e013c90a88010c1620b441a90c91075265e28185010b164fea037c0c700de00b221fc037087d265602e888b16e50eb640083ac93271b34abf48bd97b233ba357c6af11791e261588a3f07d64e0c88580f1030e094c89f960506c61e247268d108f370fac3e2807d0f52471c5538993154616c4b2091af12321d8c3b588bf15420fdcb1f85e323f628fc1128eff0f360ddc50782f91529264e8e38aa70f8a01f48538819153e3c6c80b89930b86086c0e18d27141e359454e850d2076150c54d808306fe2a524c9c3eb1a2208844c48aa0930b0db4443cca313091e6e3488aa70f3616ecb18479b80fa2a94551922b123222fc1b78eff07ee0ddc1798a948d230dbc55287f50f0e1e6c59d8aa1110e16ec348479b8fea1e1c55288870f363fea443c7f507d6209c319479b86de2a9450787f50f0e1e8c2dd93b1026a2a723c3caa706de471c54b95ef07d62a9c1b78aa5238e2a5c0d1822504422cec55085bb0c1216e454a85671536362c5bd86090a9e187c5528783133222d445c91271212) (q (ReplayFast.packedGroup 6 0x471c0e74015810201ac002960707a204f4a7b9505141e288451183c12bf247043d191b112d60bcc50e910d14220604af78015216e284c3e485cd058618e209ec08100d6581c1e8813d14a2294c0b78201042a2a4c9d88f3d0b1e0eec1df9067148508065288a530f4628fc1e095f9238244044b582f30b9a22bc8868a410f9257bc161838f148505be040806b027a581c529878307a229443d1853d0ed6293469f96d30f0e0f04afc91c1222a25c4179836910fa2904af78a4303ba22c431c82fd0f1104f60028a06810300143058ee117f2281a035ca45000a53dc50a40158ec61dac1e78a1c800b14f40028d3f07a2581c09e816d2a0a00540358a7514ee18143b58a790f061e8c87d8a71276216942c687cb0d8e0b2452d406b802a001487d853d027a05b4a828acb21f6047c00880811e22345c288806b159d005600293b10b1e43ec29e8d3f07a2581c09e95050022457c2ec801514a6290c1df8f3c802b3c44b5b83fd167608f45644005802a001409e95050a7a004408f8cf51ec2119a00ac005027a182c29e80110b8241f40b783450026005c00a84350aee0804b5c848d0bea1324024859f2b8a040a1a2c005027a14f40088345023e039467a434583c24a8a100c01304010c46128830f990a0b0c663416fa0fa001409e860b0a7a004436b873d023e05bc5e1880b0f8215da0b7c16f0251080600b80150aa1001609e82012a0a047c305853d00220c3c9cc80050a3a07fc18885c120fa51040688337068a0af219bc2370cca19b43738336868b4e64a2080d1046e05fc40583970e0e1cf484a82b28623047c9cc831100ff047c03f431199f634ac1658d4483ff42f4a6384e2800b047c09e830f273207fc0fd8201068a541430580110c3e00ac002880b28821c1c38082d701a20b7cad381171e5e1554217863b0e7a0aa499d831113fe24e4419442f802200ac305853d20fa1d345e586cd13fe0c5443d4005823e04f418793990402541429e8011000a4cec202907d085e04f4a82830f023e00449cc853d000a101403282010d760082217d58118b50c3e09e81fb040210bc229801700260f44b03811f0a7a004430f830f08ba1c0443d855306c2040c86389830eb21cba1b0c04f06c1117662d940b09390c3e00b83a507560c3c4ad887b0939114e00b86670cb637a2218c6670cb63c1a217c13d03f60804009801703fe182c29e80110862149c2728707085e569a218c13d03f6080400b81ff0c1614f400880510a4e137c38390eb085f1e9c1838a6a86c3012400243458b76174c2a7813d023e182c008861f27320d141b094412da2436c62d43618a9e187c2fc80112176045cb58884a868b047c9cc853d027a541430580110be627dc27087070e0210c499d834501a20af41d18a6b05650d16002944082db085cb16413d868a05b408f813d0a7a016484c849f0e4a182c008836125361384a2090c9106a00ac43d4361893e14f484c805906c2434c2e188d70c1600449cc8c0d00a2013c26f8c9d0e7a24921b0c5c311ae14f424f87250c16004438f873320f2139424e92db0d42432441a8676868b05b484c8a9b02da127c29e88f9068a05b484c860b06c22fe4523436182da016484c960707a22b841b08b692a1e19d45a1436193b22b8a1a2c16d023e068c09ec13d104a1cb411091bc80d7127c305806a84d71e0c3d1861b0b6e11720f7d525124d05b6b03848b04d62a9c54c816d131a2a5a0b6c62702da047c245826b2c0e2a641e880bb0b864ec40f7836d2bde1ada0f7c16d091609ac54c82f7023e581c1e880bb153e221c55096bf153614440f7426b868a047c29e860b06ce09ac07a960700222b5c4d5950f15760f5c18383f3089a27fc15a82f512ba2b2c87d857704420de41fa916b00590d1608f853d0c160d9c13580f502da581c22983d707e60adc15a8011060e27fc0b695ef1646047cb03860b0a7a0f4430f80bb13b2170c0cb8379157229ac8b5959d17d20db421788a9068a0d82229c79f13b22b240ee8cb884d705b4135848b13b22b3a135d60715e905b61e88af307a22a940b680f50916047cb0383d115c22c0487d950f0442114c4f78b4707ae0fd413589ed07e6097c15a802c88a7543c1e08ac72a2622d4b15891e82db05b41e88aa482db1444b03853d07a2004407a816d1602543c1e08ac707ae40920b6c0f507a205b43058bf92c0e2e0ca878b472bde2cac17a895c82db0f44008853d08a6116c08f848b139205b2245c0110a09114e07a851108b6047c04087e519fe32b473c40bb817627221fecaef0a222b7211ec7a906de3e8c74d89650266485a084c077005902ce29e83d115722c04529836f0b7202cc11e810915f61dac3028d8b116e22e484689090ab631c43cc4109a0fa17040088e750ba620dc63088091a1a453c218873d1a5a167c229817b067a12740848c4c847b294c55c860b15c608f42dd8566847b0f440598ab914a62b8c04286c70022357457d8b0115722b8c529876b010a3b346b140b394a60f445808ab9002202cc7a341cf9426287473a88a68177073c10e40b3903214f41e8823d15720dbc59d8783156635c42dd8d3f0ba61e1c10a91c7017602cc554883722d508f6179836b102e20bc179836b102e14f425580110c4e3f947a8823d07fa372ca208dff0e661cf47f58fe7299e3e1c16b8cf51cce) (ReplayFast.packedGroup 6 0x2894a20890104321f5c41282bb06b218c440d86970e661d8c379870d219e17ec0c183ef15fe319c5478b150f0654d41e28b5887df0eec17783750282556a1acc0eb0ee64b6c43d42bb80fa0f443a08c9d0e7a209410c8901288228942f285f706b252f41f784db0d2e1c0409a8d0d0ee60cfc43d8bb105750fbe075944086b30d6403e9441019231541e281e886b3206c1e882190fae12d215fd44104b33bf415f421986ea0f4410c807d288203ac38084dd1042206c4808a2506920d04a5e83c51305086610c8375069108663e3863107a20864200834110361cf41e3835903060a9c13c8258843301f48e7807d288201341e8840b0ba21d9410c42bfa88203fc223941b1a6e0afc3b443d1918a12721e7c46b08c638b21d8c55502c6436a1c9cc0f17ca156460a438fa79217e2084c5950b221554084438b8b16163c03b43738d360d16029824686573d64abd43218dce366a18bc6e714710c4e39484ba85fb35cca49849c855759042b9857525dd036632e80d884d70f5c2d74019846e006211ec3cb1cc508763358430840300dc4a641a18342237a0e7ce830eed07263af877a80df08d4037418d846e1aba0b7c04f08dd05b628586c7084e16c4a3c413787ae2c8c3bf83a9026e0c4c33b413584721d6c33b41218f62204c1d84113800a0aaa082c397071503163c78e6a81730f5c1b940838aaa0c8200ac53102360052008c02900d6004449e406b80521fd403580831c1602e46b580bb843a28fa05cc0290a9241cc70583eb000a0044936921f2b622a7454d8fcd20aa14244918a9e810701ac01480050022283c0418a21243e02e450e95b1002200a490f8a17000a376450c40b9a43e001401487750ef228d2041c0290172281c1b78975000a28648e380bb0106287205dc6070df6063205cc5c324961f8434581930422288430483bb03da2872035c06b22260f040f580290a9241cc7058a4d000a29241f580110172487cad88a47084e41542848923149502e652691b114a101ae88983c103d600145038a1900d6284c3d781dd186215f44ac80bb1442044c05c40bb800a28641f5856b139a287430c8a1a80d7444c50385c3000a28641e081eb00520fac03580b90c1206048d18440817349f4510406b800a004430f860d243e15ac4e695b1142e28740758427209a338403540b39d0a48ba035cd4d18bd011e0c483c12a364ea2014c06b103e0014059804710ee05bc3b18d3f042202e405d80c526ce00a41b68104818b060430485c30189041655b9621152900a601487f50c521e0c88a40bb86f202ca05cc0b31d56011e05985c3103e0fac05c89c1008e0fd405d85492d3e086c3208aa50bca041205dc0b3008e207c05c80bb1a8e2a9205dc81f0172288403583c10176236457940bb808e016433a404787d6207c05c8af90b5602cc035861b158e00a466c896b12da25bc46e88d511d202ec5108121008e2a940ee93af0c32543c24c88f915e5048657c8603000a141c298854315e62b84531849b25fe2c9409095fc808f02cc0c98211103e02e44e085c31c120de420a8f89008e05dc0bf40bb903e170c2a4969f043637dc55240b9816602ec05c91b1065502e61dd80b906f230e205dc0bb07822a844c28a952bde3e9a05dc7a300d604d496b40b380d602cc05d87a302da0724b698a3f026a57e20e4c16d000a00445038da905ee03ac6ff416f8b76182400280110a921d042a18d41093a3acc6e5416d82da02ec3d195fa82db02ec3d180b300d6207c3fa83c101720efc10e96d3101e020e0418a12817702cc40f8a51103e0dbcb1c881f123e0fac40f836f00d61fd443a821d2da60fe41f780ba816701ac40f87f5002202cc0b68a5102de2adc43a821d0392245405d41c9956e0facb4e83f882df29441b787f506ee57bc5638cd912e221f48a3821d07c6402a0b6c0b3236202cc035881f15f24b5c3d181359d7e25aa059c3bf078201ac05d87a301662a845268ac32d2a0dbc09a8a1c8177207c0028aa5158e446cb4a8e970c7a288457980eb05ee143406e8e0481670efc0598b3b148502ce2af816b0782207c1838b3b194628fc1b48f4b001501ae40f800500d62b9c575843701662cec52440b395d61dac2e1831680d701ac2a18d3f103e001457580b31492086c1088a19153a0f04afc8973117e21dcb158aaf070a4d9a059c005103e2bac4d9836f0822471c54e8abf010747ac08b8111010501ae2dd8609103e0014575806b1aee2a740598a4906de471c88d8abe816735dc54e819328520722035c0050b76182403585250f0101ae0028ad90b761824524836f0ace471c55795ef157d00563968996800b02cc035801503460014b038a151e9a05b46738392816701ac30583d123722b5405980150176182c8dc806b02de2b4430281890f0647d429e801115760c1c1eb844d13fe0dc43378b4d1a3105be05980bb002a06243c1860b237247d403585bb13562aec3888c968177182c8dc806b01762b44b698a98827b1ee495c40bb8c1646e403583d1191e02cc30591b900d6005405d90a3153102ee1358aca81670014b038a2300d6581c30591b915ad0206399873d10f64d042cf887280d700540d1960707a20204059806b043a56f4af78ac881030f44b03801506de1e0c0358d71043901aeb4e801503460014b0383d11442288c05d836f1676))) (q (ReplayFast.packedGroup 6 0x1ef49e4416580fa12746e580cb02ca23ec30990f50691059603e849d0aa60e6c20683a10746372c06586f5172608e41a48165009a4c9c87a802d0c62052c0a084ab0bae2cbc307914d0b1a0e2c16c93970ec1154e03e849d1b960d2406592b1047205940269327189a1ee432f40b5816a1d222a8c73b1b4114f616b81548a7716442a989688a6f201cb1a452781e21d9a292c7090431147ea1087608a3b122c0c18ac48a0b030407b44ff85aa1c2a27cc4f9153113961f3819f12c112c603e8e2a893f0bdc17983ab80d62ae200cc07d03c60f741cb801907550a1e918828689331a5c87587330f49124e06a90b0890f3c3c78b8d171e263b9c22f8e4a85d3019403482e925620bc223fc233046e1272237d6010bf1114e6e5880b1e8603aa220c8650fe110de40a9578886b0124718407f80fe281c50b80851419045608a8cb48863013c9a54077a7f201dc3599526882b1edc9e4440996ee2ba2202ca1501ba2b321fec72d0236140a15bc237056e1e921f9c00501d50f4e5e08bb919f5076e51081db14450f3e2f086f0874f1ef41d1882727b50dce993834884ab013c12a433796ca146c5b0430f809e0aea14dcfe31a8a3f9c14d8f868603581c128c06b144508c6032802c83b718041f5862700fa076c1138a0f078224fc5bf8a1283b718040ed89551425076e8f583d903b60fcc16b89ec83b71f143fa83eb0c4e209c03e95ef1e8e2822084c099005900e603e810904a200e2084c10906020c3c2c88587092a0ccc01c80570a9e56d435082330bda154c2aa85930bbe42f40ed809d052602c4118802118320cdc27286770fae1afcb64841507a50c3e08480390a9e1a842a9877c8603042419e80390a9e56d4267842e821300e408486510072015c35081090576153cada85910b0e42f41c2829d03b612546038537045104260848301061e00e42a795b5217a0c940ed8311183210ba187c3010a9e00e4ada85910b26161c2668495217a08c414988810e721afa180c1090a9e00e41928301088e10ba180c55502120c1c01c80570b26165423f8311217a31349b782db265d094636b90bc8463153c1288311088e10220edc5910b0e14ecae3416f85aa316a084c03900ae08cc2aa8593217a05bc18881db02122f120b7c039068642f402b854f2b6a15542c88587088e1334204825111021b3c24a80b1030904260658e5d005900e6084803900fa05bc1b9822f83b62f120b7c58700720cc40b7859109260c94149865483b72224642416f8072014c2c985950d2a490412341098072014c03e83fd046616442c3816f0622485406583cf02860534084849302e70a545e1416f80720ff42c8858702de124c2468173029a4854118416f80721b5c1b94039885a1014193807d007205bc128842f061e08cc180822f14aa32dc1498bf51976330c64d8bdb18b2010420c815d0186076c4274039807205be218842e807310142c38591091e124c01c869f00fa08cc5e2831117820e9c0b79676880b101403e8cce880b1014216c07d1909101603e8cbb085e01f422d8bf50c9210b402088cd108e10141e7814f180d101603e82330a9e16442c38a1d080a123c65f830102562f6a202c54f143a10c4027807d07fa116c2ca831126960bd452a873517b6107488c82ed080a2e92218c3fd19d910be03e86fc882f01f432444158be2165416e94d30819104e1288409978a0b0464243fd8a720f3a1e9c229180d0f3e2c88587091e0ede65b848c8733153cb3183d31f1909b612b8472843f06fc1608fe6843309b410c83b7079e0e6403e94410d361c341fe821f042618c462f867108061d04204441183062bf2204c07d18be206ca2083810962102485e805708861294208818315fe2a8c3c19535090e2b12208ca4f0a16292a204cfe305823eea1fec48b03062ba406e8a1e873308641db807d07310f3e03e83b704320f3c39e8c5e879f0ff410c83b7079e0dec7098e2308121e4c6908c62881308641db826d0806317a1e7c3b704da086403e83cf0816317a1e7c219076e0ff42048bb900fa42f40c183cb081e20943a0873d092233ec1c0828f079e2cca204c69b07fb0edc13682192882102435c43c588120fe21dbc6e704da08641e28409076e1c3434d83ee878b0f146a486e70d3623c438643c58dce09b410c83c510421cf4386869707f333cca6a87932972102c7a243ef80fa52e21acc07d1ec509b603e826d0dce0d64386869b04323d8a1acc26d0dce104c1ac83b700261c1415d8821078b0864a5c4359876e20848bf426d80fa0864136874118bd09b61ac826d06f61a6c5dc821902b608c21c0cfbd1ada3f921acc07d081a0eec10c88ff1aad09b603e826c85770e0412340cf9002033c408882d03d109b613682198576303462383590e66086452a829305d90d6615d80eb0296311c03e841719ba320215dc07d00020864a108d9b0dc203ac02780ed25e633b43a089d108060bba10cc07d17120dd4a108d871eb208640758f5b03ee320210cc6e7256a19dc0268697069107de1e882190fae206c0fb82bb1b0e12ac3b081f705760f4403e82190fae206c1e294411b0e199c3328901144a1f0c27f90c683ef0f4440d82190d2e1f5c03e8901288228943be832b0eb21d6c26e90c7096a52f40fb8401074a13fa15dc07d07a2206c10c87d728820d6425a83d100fa) (q (ReplayFast.packedGroup 6 0xcf40d08901144a1a5cabd817b04c6031c05c82ee84c719ac026932704c624c2177c0c720c20bbc40287c283431a5c11b86e70e1a135426484dd0342126406593270342001425a8826834308dc87480cb009a0cf4993838f04b61d5c026833d07220cd441981a110010e3e11b86670e4e106c3be854f072205ec1cf87b905e10dee1c68c5283e301f4384804f01da03341f5838d14aa2e2438286ff075e0dec56c81f1071e1cf439987dd1a5e20a414983938b2614ea1c7c07d15b240ec28792ed15c907c603e87090e0a1f4c43f81f120750df6384804f01da0324292838d01d62954119870500721b5ca2480af0a8e535c537808d08a21fe21bdc07d0e1203b406692f318aa03ac1d7837b06fa1f4c39987dd196a20a46788cbe86fb01f4244903a86f701f43a087350e7e05348198fef1cfa4104824845f1ac90dce03e903a869f01f46378e668697013c9cc434780fa3c4a18bc07d1ef107a603e8c9880ff01f4b6e402780fa127403e82bf01d6001418b80cb264e03941a3834900a20d2c03f802723fe2c340f482bb045224a416f874b09ee209a0f4c07d044e231a03fc07d057e032c0d981190dea2e4c9938347183a0d241a580eb000a0c5c269853911f60dcc1d081e9033e0d3c997837900fd0dce03e84d3019607bc1d38b1a862f01f46e5807d0636032c18b8000863701f424e431786e60b462058040857f01f46e542bb80fa231a143c07d1c8d09664898d388463011406382308473089400e8228845b16349ca421f899e0144ac240ef857a567c85d80ee820b0ab412b82af04861dfc082421790261faa107c29d177107be85d838e81f70e7c1c7400981f6002407e41d59fda0b3c71441d1893a316c5e08bc30d3e101a0e6c2c31f7e0a2c7da40f3843e388a045c81b0a3d010603e8ee7039a022c03e8041172e473a020c041039a022c065807d118e301c676940b0c62007460480f30662103451c86ed0dde074477e81631636108a0e8c60f02f60e7ca6540f3839a022c03e88c719da18841bd830f217a0ccc1968a5680830734045807d0082231c8e890ea8083022c0e6807d03a20104200830f0632197435090e913fe47346768b9f09bd0106065840d147219745e0829304ce32dc37580450db60fac7898eff1e2e3b1c11682db1c9632ac42780611cb6342c0798793023e22347888f192b0a133c19e83271e1e3a2c77b8419008207520e8cb9719ba1032045c1cd00fa3de410c84db09aa12ac7738c911d6a3c447878a5519ba099c206808b1a2e0a841498f131d8e19fc23086a703de1b22045c26700fa3c44342803708c60744763805d2a3a022a0e8c26700fa0a54789843f05c63c5a0e6c07d02ce01f46038c0902ca04d47b1869b04320a5c0e6874103a20f2c8e641d1873e138420680570575073603e81651ec61a6cad38013048e0f2c339416791fe3b9a0b2cf151dce0b3c6d8415fab6a43ec8644135826a059c0418081009e08e4064802d0bee0864193832514aa3374485801d085207a209ac08101060864193832509ba28b426d84c914aa337403e8307077203fc32485f9219e206c41088ec81030f2c0418135217a0c6410c82390616020209ac083043204d419283270d3608e403e80ff11c21b9c18586770e661b9c18383cb04c20baa09ac60f13c5020e03e808302be51046e586e70aa61f5c10c87330d2e0c7409a84ab10361cf44128741179e07343078c3f06520e6c2b483170b1616342c7840d0d7e0b5c10587610445057e041807d02ca074418e815e83a301f4463816580fa100c0b2821901d6206c10987c71ece0c1c0c181cb954614741e18afe82cb0c1c0b241c9894207220b2c07d02ca127406586f51726102c20180830eb608e485d90e9279207242f2816703d207ec109943f042e060c6128453036604643a185390a8a0a1c7e78a10839319742fc80d90c1e1df20b2c08300fa1f5c26e84db09aa0c1c8758a2512020594863871b1036567a0b2d0eb03ee1ccc20181fb05dd020e0b2821900fa020c2a7860f0392100c0e5862504260744a2084db145a0134a5e914d273217dc97c41d18392072c205840302ca0864041860f0aa607348a6858f090a082a0e5c08302ca07dc0e581cd8aa60864307854f00fa136c2628c57039a17e20e5c16503ee0864041860f229a16240e581cd8fa60e8c3af83988397020c0b282190c1e45342c481f70a9e0c1cb3141c982ca0864041807d03960724aad41cb89b63d8a0e4c60f063615ba041c16500fa07240e5808302bf10345cb83cd03ed020e0b282190396136c26484dd039203fc0af807d039a07dc87583a30aa6302404185f91dfa0e4a0e6c40102ca08640e584c909ba07240af807d28ea0afc2a990eb074627f20e5c3590393057c0b2840b03920b441a441c982be059403e81f72882084c60e825882bf059410c815f09ba135c696807d078a3d8a0afc16500fa057ca2081cb0fa6206c0e441cb80fa059410c81cb02be315c66a90db1ec634b41fc415f82ca072c10c84c9041e43ac06583a302be0744863859b039907462ca81cd8c6206cc99381cd08160742107c21909aa136c0e5807d144a07dc480871b07920f5486387d31305072e318807d0bca154c0fb9441041e0df40e545538bee17ac2f885e50742598a1cdc0cb26010b46a6888da82cb01f416881648717) (ReplayFast.packedGroup 6 0x151c8658dca839701f40e581511e29072e03e83390e92072c65b8dca867301f416382d916a6316a163c07d1f320b1c6af8b5300fa0ce48178033217a372a19cc07d1f320ce403e903d058e357c7f483a71cf604fc0a28147016a316a1d3c07d04ea19fc35382c71abe047c030884f1956224c44a83eb10a6241c3648461206e05340a88e2500f6141219cc07d1f320b1c6af808f067212746238dca867301f47cc82c7196e357a163c07d058e09cc7f442c780fa00cc0478339058e116c1d3902f21960f0c81e846b206e09346e543c380fa023c86587ad1b950e9e03e811f0402118c81e83b3206d0ce603e8037006a40bc85e8f6e858f01f408f82c72b9a40f2163c07d023e3fa44ca83a6806701f4047811f04ce00cc7b78dcb058e40f436986d707664d4481b902f0d1a010c19c8d5f08c60ee40a08e7b00b623221dcc07d1e290ce603e803306710b1e03e80331b962d4c03e86c1058e39ec0198dcb093a032c7f4808f1abe0aa416c904308be40bc1b8c05101d90b1e03e80330762372a019c07d011e047c1638d5f006640f41b8829104923e62019c07d058e357c0198c5b1c4a3fa4133808f023e1b5c14a90cb1f3240bc1d9903702aa118c16f88412086161441f43b380fa0e6e3a1904686e301f41638d5f0066316c7f4808f0d820ab416b8e7b02aa151c82390cb0aa20e6a163c07d0066389404780af0542432c81e902f00fa3c540a281511cf60ecc81b41cb80fa2d4a019c07d00662d4c6af403380fa0ee481e811f006640bc10083711f3100ce03e83c30772023c08f90cb08b6151c3a48033058e39ea019c07d207a3fa41338cab1f320a4416c83290066072a1b8c07d077240f47f483c50286411c73d873b06e10f1603e8037077240f423483c31fd2099c08f874906520b9473d43c380fa0ee47f4808f023e09247cc829120260fb478a9027029e0b8c3a4424980fa01e481e826704921a9c100891b055a40bc44a90cb120e116c19986c90cfa41121dcc07d1fd2099c047811f0dae32dc14a87ad1abe3e64817805d006e411c39b8743208640dc5b9846311150e9e8218737208d0e6e817837188be410a194c2fb113a1072163c07d011e0b1c62d849d009e4bca163c07d1fd2099c047811f05be410c16b8f991836357c6238145028e372c15080b4811f01f408f80050a82411c81b808f1ede0dc46af8035058e0e6c19481a31fd2127413f81d50e6e0e9c1d8c1411e290e9e03e90431cf6016c2768009810e20fc4228831109a241444f87550012193c17d8f9907820e8e16a9026873701f40478dca858f01f40478dcb00fa07ac0478f6f06e2357c01a8541206e411c08f8fe9093a0e6c13f81411cf6075439b904309da192c00441d580fa00d481b903d0e9211ac34082c703a90e6e2a0926686e301f4047833996a6372a047c07d003a0014255811f0672357c04790bd205e27ec5e18329207a068c756828d1fd1023e03e83391abe00742a09037000a411c255811f04ce3fa41b8832903460e6481784631d5a023c81e883f0e6e0a54418904316e63e621ccc5410466038c0708d3b071f2dd436b8ca5218244640bb894086e301f419c8005208e15046638ccb18b627ec49589f70aa2504402b86a10e922dd406895a90c1e0fec0f782b7030a25ea19cc01d000a0ce40558328867301f4024854116a607fa19ac07d04e60bba194c07d030a3332138c27118d1061603e8185208d0bbe16b8f9883ab0b647cc41cb880e0cf4752418580fa0104201902705a2404c4108825030a072c0ea808307a2372c19f80cb055f013425a80ec839701f4412847f1fd20b4402084030306287c17a8ab503960b243d08253227e1d74120824310aa1aec14bcc6d02fe4ae20e5c07d0082100c8138185104a3fa40c18a1f05ea2ad4af781ca83ab084c318829703aa104214bc18315fd07563d1843b0396293c1b888491569061603e881b208d04a603e81d5208903be002832081730fac114800f2d46283a040c07d297d015603e8697067a02e4015944118ae335437382ef0e1a0e3c1cd80ef06520a5c040839f066a103c2068bcf0efa1d0439e873307321dfc19c87570f5601541d88523128206142d190c0810301f419e80b9071e03bca5c807d0102010420191cc81df01f41cd838f067a02e4a2086e70d2e0bbc386800519aa315c015876302d6040c06880ef09a203fca6883350c623d141f7873d008253540dc893b055e48c40948a2e873701f419e80b928821b9c17786970e1a0e3c2b2856329720e6603e874101020a5c270439180fa34ba1c7c07d067a02e4a2086e705de52e43a086970e1a335462b802b071e040c1c880ef0bc60014b1f882681df1b9c34b966301de2f3c3c243918aca158c1cd438f80fa0cf405c94410dce0bbca5c87330d2e1c3400282b7104d0bbe03e833d01721f5ca5c41f780fa089c7b141a180fa320205cc1a100fa0cf405c8c80834301340d08709256902e603e833d0fae0684512890105de02e40fb42ef8fae1a5c33686e30e02297c2b1877c83ef1cf419e81f7066a098a0fbc07d0fae1a5c38684dd067a06844808a250cee1d64a5e82ef03ee084c02042ef80fa1f5c0d0833d0d2e1c34264890109ba289433b87590bf252f48308757000a209c8df8cbd2965098e11a8f8f04f2268205cc07d1b0e137433386650e66))))) (q (q (q (ReplayFast.packedGroup 6 0x6140014035870e0af2001c07d1e2a00340198a15001a00cc50f807d1fd2411c0068003208600cc01a8a070e761cdc3969037044e0bcc5088a1b0a1e285c058822d059100d601981a3045100c60ed8a1e801b01f40019043001a1cec823400980fa013c004400d80fa00347f49037026238940958e7b0266357c00294ec801b01f400190431fd240dc0958e7b0266357c78a82e7204e061401990470ede08a4113901307da1cdc81e828b155602c403883fd066d002616f849c800701f4001800d206e016c01a870f00661d243a58cb7052a2f0c6af90bd1c4a34b418f902e800701f4006805b006a1c3c7cc8fe9006200ec0328d5f1836000c81383ed20260a7c3a4400380fa000c01a803305b60d2c62d400380fa01946af8f990076003481b805b1cf6396c6c086df000603047e080091c49019603e8f99007600c47f480350e1e32dc14e903d202601bc81380691cf60bb4158806480d301f403482db18b501be1f6827080d301a401a403b80fa3fa40069037006a00cc098812b06c238949cc8e7a806301f47f4800d206e016c01a8033217a40bc0188131025604cc7128e7b1abe0f4c218935f178619e4255845b049e40f2018c07d006a42f4817800d206e3fa402d870f0e921c8c65b82471abe00bc2318994801b01f401d8d5f1fd200340968e25024e39ec01a804f00664e62006c05b006628440198185142a01f4823874300fa3fa4006901307da409c01d8d5f006640f415682e11cf6117c817803100cf133c075403180fa05ba006c07d0076357c7f4805b006a019c14f8291207a3e641008b73205e2234449882b10c2211404782491c4a12ac19880311082037c752845b001a43242ab817480cf016c0198a10807701f401a803b18b6019c034c03300924e62033c07d0076316c01a8cc719960f7c7cc829300ce074201dc07d006a3fa465b903d00760a7480980690f264112034c07d006a0ac465b903d053a404c1498f9900ca39ec19382db227d019603e86a500b600d411d8cc51992213c030888d1122225441888a3120e22cc44d8793208a0cf475283272006057445283030c9a195c3a995211a161c543ca844b1196019447e8867113225c41698cd902460bea032c1a5031d00ee03e870f006a32dc81e80491fd2016c01982470cba19e434f90450772019473d80691f32213c44a88eb120e00ec22d952080d301f40198035196e0124123869f208a01a432988ea80cb0194010959b05ae0b6c1fa847280b700d402d8033183201f4061901300de1c3c1a840c380fa00d402d8fe904ce0a2c07c405b80fa3fa401a80c31abe03dc809828b00b503de03e80350186357c0378e7b1fd23894091807d066638947f4826700662ee419890bd05e6234450e832d030a1012061c07d00de39ec7f48e25024600cc144901305e60dd450a406f80fa00d40618d5f00de3fa419a8c5a80df01f47f4807d009e031c1338033198e332c144828d04e6404c81e8f990d2a01bc35a833106ae0d540cd86d908f6427458680e6818701f401a826701863fa40638233046203dc07ccbc3207903de03e803304ce0124acd8065016e17146638ccb051609d48098f9905c2070ca3a8863089e32b2061c03500fa3fa462d82d71f3209d402dccb7207900d603e8f6f00b6030c01a80f91abe01946e5807d04ce331c6658717207a09bc14280f71f3103e603e827f1fd100d603e80c3093a372c01a8b9f1abd00d603e80f91f32016c6e58fe901863dbc019803516e62234b378883205e1a3411540f980fa016c16b849c818701f406180f91abd030e03e8fe900fa016c24e82ef00fa016c6e58f6f04fe40dc0998035006626542319329205d016e03e8f6f057e3fa424e80fd1abe00d413f81cb001301f47f490371cf6049c065870f198e332c00481a92026016c7cc89951cb611ac23186db207a40bc15e80c309b2131c671405b80fa3fa481b8e7b09da049c387803300b6450c075405b853228aa004c07d206e13b4093805b001106a603e803303524c9c75241cb80fa3fa473d80fd1abe0afc019849d043e40bc22f839b207903f603e80f9857e0114019880a81ef019c80940c380fa11c2047c07d207a080481784cf049242f203ac27300ba1af2039c273132900ce03e8fe900fa072c6af8073205e01d481b8463006e0b1c019811f011e39ec0aa80c301f2411a061c07d1abe016c817903708c600dc81e84910e920a3420e82e305b21cac41f90271f822cd442680c306520f0407b40f980fa016c39b904309da0f1420e883f108e2114426890511e6227c07e80f90c9e148417d80c3150a0fb41d18fc0811f01f403a81cb058e0ec41d3407580fa01cc81781cb1abe0ecc823903d0e763fa4821845f1cf6052478a407380fa0f0c81e833900a2072c6af82c7046a00cc7f4828d00e601d4126874f0e920b4417282e305b21cac1aa834d204e1d9c1d294db160501d619c808f196501ce03e81cb1abe0f0c19c82c70066023c08f8ccb079201d4039824d07963dbc0ea849c8797432cada822d1265093603e824d06710f2603e8051046a42f424e80cb005a1d944978750878701f4047833900a2331c66582c7078611dc24180330792218c11a915700fa00b406581d08793097c16343c580fa0a2413f901318f63dba19cc1cb058e0ce41d3c07d0a7a316a19cc07d011e) (q (ReplayFast.packedGroup 6 0x1d0c147404189161982001c48b010605dc0e6800104a2013407f817b0d3e2ee42a8867105a2010410c82f10292000c01984b304ed03fe0bd82190916020c0bb81cd00020104104833301fd05ee245855b010505de041817702f601342458001078e01040a781a5061e0c64350842304a2131426f8cec834b020c0bb804d091600041e3804102f6053c135874882f701342458001078e01040a5823314aa337408241778916000404188491785020e24585590002020c0bd817727e505ee00080830f6e0e5c0268631057e0fec77e81cb0412122418e83cc81070004026817b06360afc06591f1034a0b4404182af067d06960d4817b834a037a020c041162101360bd80df05a2020c026418d826a01560c683a4809b0cfc1a08055057e0134274418fa17a0cc4199850482f7122c0009405079205ec34f848b01be063c1938bb9067a0b443898c2d044505ee24580df031e00040bd81cd084505ee24580df05a20f241ff818f00021c4c85e82330aca15bc70b914d02f65284111858f10e11596245856500025084344456580021c4ca02822287ff014c0e6834281ff42f41ff8331084614142b780fe8ac7295418b44c1898242ec24c455f8b3e168435f43c98916156a0c2c1850791156e42480008ab30f1c00041cd860e000203ec07d0399059e03e816682cb01f40b2455380fa1db2209c07d0825121e03e848681e701f4079447f80fa11fa2a2c07d0de914f603e8f44870301f41c0429b80fa0a6a237c07d08dd110603e84408a7701f45e3431180fa0c4209bc07d026d0bf603e82fc88cf01f4233411980fa046222ec07d08b90eb603e83ac8a4b01f4480452380fa23ea290c07d18e5101e03e84068a3f01f4668451d80fa233a282c07d11a10cee03e833a84ef01f413b44ff80fa255a27dc07d0a8900ae03e802a820701f408144f780fa47fa274c07d101500f603e803c89bb01f466a428f80fa0a3a26bc07d09f5134e03e86ac899301f493944c580fa27fa25ac07d18bd128603e8c78893b01f4679449980fa316a1c4c07d0711122603e8718890b01f442d448380fa59aa23dc07d17e511c603e8a5888d701f4ad8445f80fa315a229c07d144910fe03e8c88887701f45d1443780fa5352218c07d18c510a603e9440884701f48e6441d80fa24d220dc07d1bb9106603e8e22882301f47cb440f80fa3db2206c07d1c3d102e03e8e76880701f4806440180fa408a1fec07d20650fe603e8d5887d701f47dd43df80fa3f8a1eac07d1e1d0f4e03e8f9287a301f481543cd80fa1faa1e5c07d0fdd0f2603e9036878b01f481843c380fa40e21dcc07d1fd50ece03e8d60876301f481f43a980fa389a1d3c07d185d0e9603e8f74874701f47b8439b80fa3da21bac07d1d690d8603e8d2a86a301f47af434b80fa3a7219cc07d190d0cde03e8fe0866b01f4786432d80fa3a8a194c07d17490c9603e83a8863f01f47f3430b80fa4042181c07d1f0d0bee03e8f5085df01f47f242e780fa3e52172c07d19f50b4e03e8f6a859301f476342c780fa34d214cc07d1dcd0a5e03e8d16850b01f4807427180fa37fa137c07d1a8909a603e8e5684a301f41d2424f80fa3ef2126c07d1cc1092603e8f80847b01f469e423b80fa342211ac07d1c9508c603e8fd0845f01f46a9422b80fa402a10bc07d1ccd084e03e904083ab01f47cd41d180fa35920e4c2cf00190636166800c824b1e4c09240038006061603e86c51c41060e03e822e827b01f480b400b80fa3872000c07d01be063c0e8813d008207240ea9421000211fc168818300fa067c2bd8c1f18f242f40c2835d2b420b5c12f84ff04161d142f2805313d2002a0c2d0bd030a0c9c1928129031a1e4c34a81da8307067c2bd8241227e090c1848296827b01f40e4813d2842074400980df031e090415e86650cba012402b805305a2000402081d518f206140c1818d064e56641ae95a1185a0b5c2e98223103a19c43a186fb051e2cfa0c6c07d030a04a42b688d10f2603fc0ed85bd0db104f603e800101be01040c781c903a207541688c79030a11fc1098d2102521e4c0ed869505420a541ae935709d21aec1859617031a04f4111421380fa037c1688001008207240e881d518f2061412386950d3e04a4100c79303b701f471182cf1fcd07560278ee921d2032c32e823d178107460e4800101be063c02082d100fa316c02781d100fa316c774958e8393000406f81c90397020c168833e839301f424e8dcb21d21bb433680cb17261bd423f804105a2013499390f50c62084ca5981ef0392183c59741a980fa4b3c0c2408b80fa3fbcb608e2a800301f40458000826b01f47f7408b834a1cf43a08219026a063c16884ab011644fc03e869b298e2ee485e843506c20a3c6978a26834b04d4168834100aa0cfa0cdc07d0c261fe40cd87710fd9066e03e87f90e0648220c7c403008105de16881350fcd05d603e903482df1c2418d415d80fa371a091c07d2051042603e8d9681fb01f477f40f980fa301a07bc3930bf1037e03e8000803f1cac00f84ba8077122cb03803a81871fe43c28826818301f4134408f82ee21c2030c061191901c603e847f100a251a034c07d042d01961fa810880b701f4032400d801a00cc0c28a1500fa000c006803300d6016c51140658c1a10da02dc819208d00ee1288a148007) (ReplayFast.packedGroup 6 0x18044aa8abc830f0f5c2384139827207ac8f081ce82732a6c0f181391316476c0898ae08273000456f8187142e2a6c2d883dd09e203c408d8adb0226144c570950d0f6e0cec48c82f70af2217456c81390e1213dc06d8327057d073e000818715be2b8c54d8a17044e595c0ec83c1148e58ac1eb813d06fe11c20c3d15d15c6000456f89af153617241e09195111e2b82089c1131536061c00081cf2d462b8a0e7c00115be18044aa920b1579061e56f86010326061c571837912aa465455e83bb0f164c520c3cadf030e2b742df854f032618944d78adb0f1a0f9c9c7886f175e285c1b4837f26e61aac09e418795be1f142ab81870bce2af20c3c76b251e2b7a089c61f02262a6c56e81cf148e170c1088193030e17bc9078cdf267a17c429b4187832608442e18ae3030e07b41dd868a839f2b740e7801115c5073e1b78bef157a1ea4675894b06be258c4b2858321e222fc1b78cfd07ee0a340d5ca830279044e0898609148e26bc54d821103261f84a148b57030d044e54d81131032061e0148ae2822700140e785bb0c12190c10a8a1706de088c0b5836f0b7618242a7861f1212459ca1b941d17ae52940d586c1027a1d8c0c3807906ee3504089835b0681073e2dd86090c86085450b836f0b722f3487087630d3a088c48493d7039e2b8a111c8b92a5908660008228827b08641118ab9046e2aa49dd828f04ee04f455a90650ad62aca147c0010432088c55c823715520efc09e8ab5156e180449f8a9507c6209c0914277843229041b782191482088c55c823715520efc87f813d156a16cc10c8223157208dc55483bf20ca4a443168ab30bfe2abc13b8aad229e1d8c3c18d7484ef04f455a92f50a1e28442948ab0846f000410c8223157204f41eb823704962a54112826b87820cd2125c001241508de00083d7027a268411b8ab704960c1c1bc9221111e56848b58801044e05f4543424b846e480455b423780020f5c10c8223027a1f1411b8a952d02284417b8827026908de10c8223157204f41628ab48447000410c91d9156e088c09e8ab50df25a8c54a4223a3b204f455a85b1156e48441bc8aa925d61d8c3b58ab30b7e060470b8343069211e421c421980022aaa09ec001027a2aac40f8219093e04d210cc005155e04f490f8aad13420e5402d848509760c4c3b186f7156504f6111813d214e2ac209ec00115562adc11182371552001440c8219155e04f41b78a4118064f1454a95f71421088e0008223155508de0008aab175a088e0088ab884330da40008aab156e088c10c8aa8844700040028aaf15562eb455c866907550866b0391c71571082639e873f031507c6177826f08c60f7a0eac469083107460228049057d07362f281e32cc5072e000822506b106a600087bd0f6e209c06f41a7857e43a418d41a580022eea084c0010211066e09a812d0961062e1fe81d108c60dca0aec00102b905ee00084090a32069a0bbc0010aa502d615f80b50931052616781350e860c7c15f854721960f7c0a48ad908d209bc0a8816482930afc25584b3029252640c2417180022b320b7c001000a2064043811f0a9206142598aed00d62b3205ac15b196e02d2043c0011032001401d80dd15da00a4202405f8a0e00ec40f8819000a126421487230e1a129486596d12b3210c402f804d00523b8a02fc0010bb61dac348404d800a20640148aec8017000456f8ad300662a8c3fa804d156a0db4363800b215501360008ad300662a8c2e487f5137a09940059247158900ce0858033009a47ac562404d8002471c569403380022b4c1b781708017000401985c90106209c2b58af70b562bfc3c183c105e62ad44de8265158a30c44a4800a8067000417985c90106209c0198ab9134205ea019c0010b62172404188270ad6021c01980ab070a363402f804c810f25244a9914b0c5a41942e685cb21fa2bea02fc78315f609942fe89511591013600085c9006616c4026879c806700041f68083104e021c32c87830b9216c4005c001070a02ac4c98d8d104e185cb4395e50d821cf439b86d30cee1e5c01980c30ec60b3c22082ff079e33b402f800a810f00042e480ab070a36342b585b115f6099430b899320ca2b2436086d70da61fe4486890f12222b8c85a908d1212235488585810b06062c3cb8aed0ec613da041c00101fe047c2e481a305e6020c55c819704a60dfc30b80ab054a1b5c0ea81d100ba092c4498917108a4324043803707f9020e00080ff02de16c417985c900f60f048ca808306d205dc4d08ab702f715ac4478ab3165a2aa20bbc0ab02ee065caf78917158e2cb457c4177815607446c683c10246068c2b583f102ee05ec2a0870918d6066a0bdc11f28ee3a44316846b121a0ff43fe803700ea0b540ea4177896a01fc0d0814f06fa07c20b7c00105e603fc2e48aff156a57bc30b8ac52a1e232c07882b12c0a1cc403f40ff800207ac08440838002172454282f3156a0e1409e404d8d82185a020c001044a059a001c233046e05ba000c00109161562000c48b0002000c0418177039a1314211804d0a82138442490bc8007122c0418177039a013410c817b217a03fc16886710942000c23e86950cc201340208033029312dc16783de8083106414582708007013407f82d109160004041817b039a094434f82471772010400182d7103a))) (q (ReplayFast.packedGroup 6 0x115c306873d00f614ac4cb9073028a02d405d81b9262502ee15082a301760d2205ac53100be1cf43988997000a53b403d81450bc213f422b852b016e012405a40bb85460a84857833e802b0004298805f0e7a18fc2c5801507b60d9a03dc6470c8a162c7624077923a0aa409e405f8a62017c887801f000a01ec03b80b480f7432c1c840778a62017c887801f075e0e4202fc05f28021ccc29883f3027e052c76a405f80be5004399881f0c7618dc05a802b0a62001430f869b0092083c077870d08261b942529319219e14046a0845703f60cac067405f81be017c34d80b480bf14c43998077007636940028d3f0656074c38686e7085203cc107805f0f260a1203bc001214e14c4002810d00ee1ccc40f80b50d361c345dc820f01de1b9425280ab29fa1404b688145065610c403d80bb13cd02d602c842880ef00040868e0b124501c6114801e806300040188a14803b0004002810900e2136c384801d104e0fba00ec00100ae42f4038870909b60364084801d0bee17ac2f885e5000a209c27f80d5039a598c0f28801073a05dc04c8385016a041436b90c880e30004084801d0bee0014038892b057e14e43508057088a0fec413828680e300740028051099e060418d819502c201dc0b1874900e2078c0ef81a7189a1994ac5810b02b207f412f82f080e30004038416380020c6c06492b103c601c203bc01d032a058409e8181063603640b182df00ed058e0c0819501b201440c881631dd20aea03bc5e50bee014423a831b01924ac416c81e510021fa403b891c82c700040c0801d099e06540b080d90bca17dc0288475035204f418d80c90bd617c400287490d2606bc0b194b30fd20e840ac81bd186e1ac41a087db213a1d5c12d41af8e920c6c2f585f1035e079440083a10fd20cfc0ac8077038e0ed20d7c5eb0be2069c61582f10cca554c19f41a9863603242fa85eb0be2179416e839f0e92069ca598c2b0cca0cfc1a990e682c300740ca81810636032400281a9028206bc0b0814b05b226020b0c001030206540d48005003a042406485f5028206bc10685e5099e1d244bd8b750a4605843d58de0835f000418d822503c64ac496341a983020aea0cac01d019248620c0c01d019201440728001217a007406484cf00a2036408485f70bea179400281810e42065487482df03ca2004627823908ea02d49b890c8832b000485e8005062e052c11c839900fd060600080050e9225ec5ba83fb02c104260d7801c81b311fc26d802a816b065430a4071844a0aea00ec001000a0a3c084801d0d321c0438480df0e6600ac05a80710186209c402821d0f7a2014401853f08e502d6000828f003a037c01587330e121c0434c8109000a0acc21480c30352209c12b880508e501c600082a5071a436a036cca12129007600082c5003a14e4002828f0212150426582a5071a12fc2fc828721921a843a1873b0932000411980c300da209c157856b082a095c67f82ad19420cc48a8406d8dda01c43de826c803b0004162838d054a015c1198109051e00144fb80d9003a02d424c825d044a250c05580d1071e432430791fb0302245c0f7832728fa01b206cc0d904bb0a3c14340d980020a3c00280d9044e059206cc001051e27dc162838d054a015c119810905aa13dc50580d910b20fec199833d064e128c36690c92592215c016809d04ba08b41b142d58002042400288270e562dd40e742c5851e0afa084c28f217a042426682be82130a3c85e81090567117c15f84dd21b50426162828f217a00141598001085203444fb8709000a037c4138805021207da162c28f058a27dc168c73d01bd0b1614789f7058a0404168873301bd0b46000802b13ee1c2434c80052636209c061880519050b1685e828f000a0ace0d48102855f00043e88826851f0a3c26d84cf000a0abc11986a105660b143fc87850002209c03f42c58e4e0abc85e86cd099e136c3a442b38002032c1c582b3082a1c9c4bd42af851e136c002831b019606a49e4428f89b60a3c2a282a58a9e00e4864428f898e13642fc827980020e3202dc17100b6007a13bc0ad003d09861c882378922007a114cf311e56118479242238162007a103c1e307b20c1c192420184f204f20f6c00100f5073eb03807c8273147c3a083908227003410084a080fb2a0c000807d02722eba03ec07d02261ad49d085330635044e000807d027a044c18f840f04fa0c2c09cc3792d4501f67418139035601f4006963f04c21a6c3c241aba906339435a86950ced01f60008139027a044c18f96a30a660de403e4139975e0c642724113803e1b1c0d54109800224a4103405b884e2b4200fc001003e2a6c0f681cf00b62b8408990a7130e5a8a00fc001021204e400f81eb03da089c6bb8ae0821304e400f81eb039e204c084413982722af40f6801f15be0ef402d822315c259cc523422380b607b400f8adf15c217543d4836d235e04f43b581970156245c56e405ba3b2073a00fc1cf027207b440c801f1c16274a00fc139157a00ec0e790a715b600140f6801f15c257dc56c401f839e429c0f5801f00b5073e0e78ae28273073c0f68ae3175a04e210ac0290c65048e1eb8122839f07b400881cf03db000456541cf839e04e45708adf157a1ebc1df81ed2bf6291a0f6cabd19b225c48a5856b20ca2b720e7c13915be) (q (ReplayFast.packedGroup 6 0xbc2318ced0a3901ce166826700af0d8414a80bf02820a5a029c02f04c2050c0a7873b090d00be0438057001a08a405e802f003e014c14389fb02921d0c0ea840c80a700bc00f80bd00ae0034114818503e2118c167840c805f02f402b800d04520afc24c8087023e116c11d815504c20b7c34a874b0dae091c16b802f00a605bc13883a900e6106a029c057057e02f411d82610d2a021c0aa86d7048e014c0ad810b0d86045205ec087017a151c05e8057057e42f404381550dae030a05ec057057e0074865405782be10a402b823d161608f400f815f017a03cc0df813108d2089a11ec0570477151c043422d8d96007a113c2e5058208f2098c40d05820faa02bc057017b057c39e84b480af021c0aa815f08521a6c209853b0056098402b8131219656d411685bd212a02f4112822721ba20443e780d3038d089e0af84290d3604c413090bd04ce1c34370874d04a60102112c5e30dc61fe44a241db8056436c03b80571001066e13c966282bf037c16880870e8209840aa801d05ae01b2097c613082a080a043c00f09a6089424c815f03360b5c113800d02be04bc3a1808704f6076a117c16102c90896007812f02be1d040cd415f825e09bc172822905ee03740068171099a1cfc3a0815e843b003408c82c3242a08f20c8c11f04c203ac7368539001a007c16682c303220872103c539003d061e08f80ea82bf14e428f801e80830104043815f0a8e150402182a92196053c103415f80ee01040af80050c7a150c00f90cb030d081e00f8187852e0d1c23483d482bf021c020815f099e14e400f8187037f09bc103831e830f0104043815f099e14e400f81870323064460c823c832330640df846907d5061e0208741058600320afc087009e01043a0800d0e7648540af845b025a08940c3831f077219ec76f41878586003c093934b0499057e00f90cb0a96057c0c384eb0dba10ac096c26f058608f2043c0410e820afc00681db045e007c1148469010e15040a490cb0819021e0078741001a076c2348087025a0594206863d0321021e13883df010e0642117c00d03b619ec22d8547001e089c35386c9124e20c448d822984de0b3c1724227858e0c0c096841a83230afc85e82ad070a01f610c81648083098403e8229045e056c0aa801d00da10a486595b5217a16f41568385092a054c0c8859f008217940bb406d82aa030c34c87330dce1c343eb822702aa030c06895a70dce00ac116806d0f7e19da11cc45f0bf108be8ef8042845309840078467025e52bc098c01d04c104be098822905de04bc1384229826604b42194227a19601da098c26f0fca04c4172407d800a098409e8077055a01f4ada863702a5089618182c30491054e1998382817f0b1c1d987e50d1e08ea044c157094e003a042c1531d82003a031c56303d1010e02182250296053c03190bd04c1018e5e18043827a08940a5822f0282053c02184d701821ad4114800d003e549c08c827f010a0b4c13480890735010e09e8225029608bc21d814104520c6c06084d7044e0b6435a8355001a053c08f845b00c60ca411d83610fca0ecc34384ed06ae439c1fc84af008602fa031c6b506aa04f413f82d304d20e9c1d180632aa60e6a117c225028204f40a582290636030426b822705b21ad41aa800d029e0ce421682ef04de085c1dc80632aa60f7a114ca550e7a135a113c227045209bc14182fa84530a2413e8360844f08bc1a8827f0461089609e8299044a295439e81f6844b0a6409e8225052e05341138749068e09d416482d9062d089e5e182ba844b0a6409e827f051a0dd45e18346844307b4550421d823213ec234839a84134ad418d420788d20f7a0fbc37505020d1a0f7c5a707aa11841a341bd88060a14230830a83330bbc18f846107bd04e61048138830f0ecc1e284690761057e16383d308d210420aec547003d02e60cc890280fb34fc0af403b813a007a018c44f003d003e01d800f037a288c03e8a21143e00c40d182190c0202e450983bf127e0cd41f18a0e8173003c0de8a2300fa00c40d1821904960f5c1358a0e80fb01f43db81bd0172081c1bc8161030d02e600781bd143e01f45118a070432595c88d8a0e80fb284c00781bd143e01f450e85fd12aa288a03ec1bd0ad60572007c1bd00fa058450791d9001d01f60de8a1f00fa478450981ef143a048451080b90b624bac3b184791c2d07be92d91e11426287c7658a2082bb281c1b781a303de0c040ae8813017107be8e38a2280bf170400f405987d6093c2318461047a06fc65b873d0635005602c805f002a0c6a061c74905be1262000c0010185074e00081f6838f00041bd41c1800213e20dec001142906be000897e835b000447741ab800225ea0d4c0010359069e0008682832b00042e4419180021aa20c5c0011f6505de0008a7e82c7000422641618002089a09fc001135504560008224821b0004110410980022b3a077c0011575039e0008ad281b3000452240cf80022b5205dc00115ad02d6000882680f7000454c405f80be14c400a95de80bf005429880050e5a016424c805f2406113c2e081c12a6d017e02c872d0466017c17682950355017e002801500b2126439685310466013c08a8023021e039a00ac01500be1cf403d87310a6214ac00f800520e658640c5407b80be1cc429885e109fa) (ReplayFast.packedGroup 6 0x56d4019806900b6036c306828700121f64039815101b60592039c0db1b2614140d7816480d300cc06d87dd0fc600241f7869b00cf32dc107803c80b7016c01980db030900de67683168067184c01980eb00ce184c019803701d5019e004814d06e5016e3ee8372806701a43098611057e56d4206861100ce01a40c285470066184c02d406980ce184430987dd0fc638e41f7873f2b6a1a6c71d8e330a8e007c2ae8469041e340a033c6110c26003c0338e0d1c720a1c1f782f50fc61cfcada813d1c8a38ec71987350cfa390c2ae829d0522340c6f38469036d019e00787dd030a1f743ec81290e860afc13882f5027a002414e81128067184c019800f01d60bdc138403986320cc46fd87f31b3100ce01980df0c2600de3ee8037188e002201bc037029e0c5a019c02b0066204c03487e3050d00ce30685fb0c2200e4019862b121a449c0398db703da184430985470a6a007c041808700ce2bec66c96751585021e5768cd92cea2afa033d2dd1b6a05ac3b1806681072a8454e8d29153d00ce3068033154601cc0f64069902601a471c8735097500ce306803324b62bfa039c4b10fba014e0c2815100a5019e308861300ce1f7415f95b50a09019e1f795b5083d019628985a680bb01745ae805d00e62a9403380cf0782019457e80292c6501960398aa5019e019c2bf87f50c4e02d407f405d80e62a940678ac700ca581c02e407380ce446c56380cf2c3e2c041df806f87c60cd2033c073003e019c0cb806f1602033c041800f010e2a941088afd016a4bd428d89192786217456391eb07b203c460b813d06fe21ccace8373011a53c4579408d801e007c57e851b019e4bd448c885d182e04f4486806f16022704275823f0a961c3c43d825b0da61d1a043c083001e01bc58080cf03d60f040b08029010e2bcc07a950f02462b1a043c08303d600540b0408380de2c040678067032e270410d820d15fa02d455281d901060f04921813d01560232039c067032e01bc58080cf138201cc55283c1010e003c10d80ad15fa02d40ec8083248604f4046c91715f22cb41328ac6810f033c03780731602047c008816080e701cc033406f80ce01bc55281cf00e727042ee406f819e4784b03806480cf033c0378073010e043408f8066810f01cc03791eb03c610745808011019d01ce037811522ba0862037c0cf13822b1c03781150432067c0398b01077e0f8c0048323066e01d6179813c80e701bcb52811480df033cb0380111601019e0358bad1601019656383bd00ca003c0f6819500ce002405581c307ca2c7c1154067816a2c04041898e80cb2bf41de81eb023e15c483a816115e629440328c3116020f941bc847080cb22d4486962b25ea04f46f1801e80bb00545798b0126aa01aa02cc189034606540078e6f0b9e0dbc08440578b8a007a02ac29d14a90146153820080870afc18d80510232032c02181b280a301e4004404382960aea01fc01d1b7500e62d885ab15ed00be2cf858f217a0eda005c0a500c9002601780090072014426d83af0d32111c2a785bd01d62e2465980ed25e60324066800b007e27442cf859708a211dc112808d18a618242b0870d0dc21d34021897d022a02d41f48766807f00bc004803909b603ac1d784470b7a324c02180de8017002c00440398072002409c801f0a8e00fa01cc009007200fe168826080730024736802e80171d0406f400980ae0024017803f00aa05cc0df8039003d0026004800b00ce00ba02bc02f007e01540b980090016003c0c8966f099e087c1a7812704390156017803f009e002c0758c19273200340178009099e04b4005800f069e049c2558059005e064414d403f8012002c007802f0636087c01f81910e86015201fc31b005e015c16c83b90012002c10f83df05f6032c0069327069601740df84fb09ae00fc21e405d801201663a1813480af0304af1813c807300bc004800b0a7203aa004c00b001e00340178467018e00e4a05939908ba0464028800902660f7c1dc8db905ae230c0608c43060500e601c845b005e002c0078467018e003417787e50a3a0bd41619327049e0cb416f83c305ae0b9c02e8b731126225442289071d5e10f41428c7b02e900e6017800b001e119c063801f0072502c28e4039801600e4007802f08ce031c099940b023100e60078467005e4ca40f84037801a0bbc28e82c319da093a005c0df006e007401780432892002a01bc053005e00dc01c874b0e921b5c0214039805e00e418d803705b2030402b94490279015e0658370807300dc029802f009e00e402b95b5217a1a842de82671a9e1b5c13c8c9300821d2484a859f05220b6448b80590b7a324c2cf946f25e603b408a80c905c6082a02cc47f14e6207c30480ed20c2101c374877f2b3d015e13094491785014e2a08547006f00bc01b800b01bd00de02890cb0411002e00f802f001a002c002854903e20b341618059006e021c676839a806f33b41b0400b803e00bc0218267001a014c2a0826103e21cdc1668057001a0b3400f8267023e002c23180370786147463d8295050a0b9c60d836f00e9002e00f826707a20f141cd86dd052a0f4c02e842b1e5a143c0054053803e00bc0218267023e003402987430e6e07c416682c300b201cc04383d1078a0e6c36e8c7b052a100c1e9806f1cb6100416d840a810f)))) (q (q (ReplayFast.packedGroup 6 0x7a048c52d003d022e297801e80fb028c00f40738dae007a038c0af003d01b6054801e80d31b4400f405b812e007a02ac09b003d014e053801e8083114400f403984ce18cc07e829d05220a7c02040338156003a013c7a30033000c02e40138ec61dac593805c800700240098053057e32dc04380030d42083c25080192b6a1de43c9812880330074001c01300a6126415f800903a211fc0018027006624dc27393a3040642ec34f8019048e002c08681648067004c02982bf001200e410784a103a209e41238cb7010e060c24c803308fe000c013881f00fa02643c981290fa20cf41938493001628c4964822e8073004c0298499057e002400180270d3e080c20a803919b615ac67f40398026014c24c8027057e1a7c1018415017a002465b80870066000c0078243027a55ac17a81a30252207c0398e070f2600e4250405380a6032c00480030365014e019800900260744001802706360c4465b827901d603940c084a319524184ac187d1053a101a019c013004e0f2c3db80330a4201fa019c2870027000c007803300aa016c37382bd01a2022c02d80550dce0af406a90bb05a200cc0158009004e1f4c029869b0025014e26e8238802703540098247052609e4029405b806612d4019805b070210a434d80090092091c0018709103e003c034822300d9016e019874109690156019802b0012009c3db80710092016c02a801b056a0eb41938d0e80ab002403880490f6e00cc015869b048e002c048801900b6000c007810d0e8201543c840918066000c036881f0969016e038869b0012012412380330056000c38480910702016c04e800b00d902760488033000612d43eb843100120b44079841300e21a6c13c820f0f6e003c01381e70bf2034c0924091856a0154038869b0012012412387b7006600ac001800b26760064001800f0352129a02ac6ff0e120024038869b0092091c3db80330056009c04e805500420ad492884a880e300cc04880810852009c15a845f09ba1edc001870900b601c40e683dd1a0211ba02dd21f00b6007a048c03301071d041f740718066000c0e940338e1200ca036c21902cd00ce075800380060b440194055856a015401640218dce034401082db072e0af2001c0030106000c060803300e210a422f802709ba0fbc3e996630122007c21b808108c202c4056815505ae041c0ed806c816310341cd82cb07bd02b60388033015a0fbc3eb849d086e02c43c9853c816300cc214845f004e13741f787d32cc6000c0e1824b039502b6038881f07dd02462a3809100e210a40aa82d700ed02460388429004e00cc22f84dd07de1f4cb3182b50056000c0a280a3012e20042fc870924a20bf2038c0330d3601c4058800880e301c400f80330d3600ac00184b504261b9c363813d0012054410794a910b200f2038c0030182007c04880330fae1a6c03884310012083c0568793037902960fc80a4815b00cc00e8dae80e300cc3e9802b0006009c40f80708123207c01980f30fa600ac001802700e30024373869b009202446d38279022a01c400c82bc80e30784029c69b0dce035c39980f6806700cc15f80710d3e014c0568547018610d40aa80af048d02b60198067811a0afa029c033057e019c001801f219602f4029808d010d01c6033803309320afc23f8003004e080c20a801300e202f4056801f00a6021c34a87f90d9a091a029c46100a502b60198499004e080c20a80130f661ed415f847f015a1a5436a8246815b000c019849909920f3401382030f6a1ecc20a8013004602fc23f82bf00ce01c440f85990b3e02b4060c151001102b624c80d10046004c23f8155015a04543a482dd10e102fe23f858f0b82171408a88710a8e20f438e40718f661ed401386a12b6a110c85e87f902a61b54057957e80cf00cc00e89fa8067020c001c003062e000c033803319da0aea019c0090006010c03380e301c211fc0a68cb704aa217c0578293062e15540218255048609e423f8027082a04bc1fd83270ee20cf4019879b161a0e5c455816905ba157a001c7090005015613c855503ca03ec1cb400380ce00240a6804501da4ad405f869b14aa02bc65b805529fa09e404880c9019a32cc62a8c0d0006009c03887d30fae41840e385951dfa02e420b8220817f009c229852520c21f4c0d0400380062e22033c06702c902c60578bb880cf09e407c806702cd02460558bb880cf019c1ac80270f6e002415a869b005601245dc948d10be2004186839708f6055c4bb80911a99019e1ac869b0056009cb3195a70fa61f54009802300ce208a052c1fb03fa1d9a02dc00f0a22145c00a8ae480671de4864402f82e21464073402780b6184430980272b6a00cc05280b1005e007c0438461017b10340e483de810f0c7c0e48418805f00cc013805b014a0024043860d016205940a284990a0e179405780ad005e045438e820a8163016c30980270012021c676814b062d0296013808d996e0022043c05b0c22184c01395b50066141c306800f01d601a400f828700fa1f642e28087196e1a54247844f12f21b5c1a28504810f003c034801f01d6141cada807d0b8a124424680b1089e04f40bd8979031e0db425040698a36145c574402780b606343ec802700d20afc041c14b001101a615d805b8fba037a019c03301b601a415f86110c26) (q (ReplayFast.packedGroup 6 0x66c249800b013603d2030c00d0046020a00dc1130251003600481d100460a1c2838067000a01fc0558207003a1cec3ef84e70bf6183c00680f702c9003615f8cb7010e02f423281d100fe0034001805d09320ac401595430a9a026400d82b9013a099c14982eb0776018495180fa80c3000c02e82f70d46085c18183b915ee46c40304099857a00b432e8099177101fe24c802b056a059407c80f701fa0fd40bf402380462e7c004402389aa01fc004806709aa074423f80cb01ca0324011863d10f20692065c06701ca032c26a831680cf035c03340fb80221ea407381c11072529a050c0490059027e04f80a1011204f2018c089022a00c409e4067800a03ec0048067003a040403181ef00e1040608a803300ce002409e8115034a038404f81ff0d8e10da07ec3dd03c6386445d40fb8182000c31a8097816a037a046c05701c2025a033c2d100ce023400480b7057503d683b810081df26dc00840ed81ce01ec02c80d8818f062c03d40c581f2189405285f881230db417c8230811705c42868108811304540094075807604f2037cd732926126202dc0f90b4d00e62888038804b01c40314017804a005ca8f802a8043207c06980208097064c02b804b1e760f8c0298122807f00cc031403b81ee004a01cc51b15e100de2c7859f003d00c6038800e80431834322400780c600e4003802103d20d6415d80cb006e0b7c0188009007601c4036805a806300c46924037804207a41ac803900c601bc038806d009d0086003803900c600dc0108167001201c460685a7025608d2010c073003a08dc01d804900e2013c044803f0041013e06580e4806f00e40318165062e013c065803705be01bc0728070806f01cc3a440078072018c03a8007006e0592003c063007201d4001832102ce01cc0c3807100de0464063800680eb07a41ac80cb00120114a8f80708073018c03a808b03d20aec37380a30da600e2045c07500c602440b2808b009e090c240409180ea000c190869b02ce013c240808a80eb01d400e808b811a07ba03ac3590576136c16881ee80c7004c09e40398d3207ba009c039052e004c1648273053100e601c806280b7214407d4039996e00e2009c03900c632dc14c807505ae004c1a6805a80eb018c01c826717860212037c45501d5018e01c82d1057500e614c81f70072099c037807514aa1a6c03182d7041e021203ac06f0532099c17a806305b205940658749009e035c076406f85320b2413a8346807300e414c406587ae004202dc297051203f2009c2e1002500e607e828b068d004e1c4825100230044077805b06ee004c56285b3134e068c1b7800300ba1804b2083051222246454b890922ce22fc0328763001201e43318cf902d60d241a1952d061200e404a80a510f101961b793310f3233f43608079092d016e02d8011158a004c09e886d0c02006202dc011158a004c02d85072522243447180911582081c55f849b0bfe243c0d180e301ee01941dd80750c66374c907873b03ae03c499e81f309ea2b243fb84ee80cb0044562801300b6024456081a301c603dc2b8806f152d016e0778011158a004c02d80f100ca2a5c0c4807503ea42d4486906524562b0c02e8121169501d654b801101de2b1400981a307760474450807480cb004456280130346030408d80f700ca2b0203ac30500b9016e0878011158a004c0d1805b01ee144c907939d152d016e00889a70026068c03a8115033e0f8c004807d00b61d9a03ac01101de004c56285b3241e03ac54b807900e2062409e836b0c4606c4300886900ba0eec450811c8023581c564801101dd009e061808a8027004c56280272c0e2b22013c0ef1486004c5628027152e084410a40279486004c56287f50f0601d43cf80c5027a03d41118005002a009c55f8ac12c1e1fea07aca4300262b1403a87f50f3e031409e87830b86042cb0b8a4300262b1403a8005002a009c55f8ac10ff603d44b788e904a6394403981ba818b1e0cb1588b5004e259a009ca430012269c08f8013158604941f38197115a58fc0e18c1f018904960098ac3023e269c56488ad038615ac02e89911e761d8c8fd86630bca21e2009c0131592279400c412380aa3cba009c075023e03bc832891910ba244446a8909032e01e44d383e702462afc00989a5256e2b0409e851305f245ec09d805500a6149a091c78d023e269c4d292b7158204f40b68053065d047e3138a9700ea03e4001805d1aee03ba045c0310116140a08ec18b152d04660718236821f2b04018956e821b03049074075801201d4077410b8b8635dc8e1805c80eb00cc03a8379027a0db4118410781c203aa020c041003d040608f96a8813b047c04e40ff823e2032072c11f01c903ee08f811c81f3047c0b040f7823e0862007c15b001d03ce0ab800e81d70564007408b8116003a03ec07d001d038e0ae800e80e301c4007405b80b6003a070c277001d035e2a0800e81ab14d400740d38a92003a068c147001d033e0a8800e819b053400740a18142003a061c10f001d0306085800e812b025400740bf820e003a05bc14b001d024e049800e813f027c00740b18202003a057c145001d02b600d82e880c7018c0b340ab89861302014c029016902a60018420814f08cc13140a380061c3204ec45b016d026e22d85c6803f123400f4097891e) (ReplayFast.packedGroup 6 0x4b6383ef050e0c8425a400b80020034005800f0012008c0088819102601740d38d77153a009c066801c8023002c319400f80020034007801101e2004c57f8ae9003e2a8c1e080210032293c05980c315e10066000802b004a0084006800f00262bfc00f8aa3078226f4574801101e2002c06180b1017e2bc4a61802d0936112c7288179003223944738af70e1e237446a86030b52109c25c846d0de61b0400180290e8d00ae000801101a20084007801315d2002c2d380c32985009600f8013013e0022010c02100fa0022010c00101c6003c009801f137a004405880bf005a008497980308043002c07080571521007e060801080270044006800b004201ac02e8d7701822a9a008c001001e002c0088aed15fe034c01080151a7e03cc02e8af515f6036c769802b00c50046005920f001e00340358aa3001a01ac0058013027a004457880d501d601e40198047149d0046000800d00d62ba41e0800b002604f401585090896006438785a704a600442be87af03ba22bcaf982ec803313cc3ff4011801601fc032873b1e3d003e000800d0016003c576801f15ca00640088a9d002604f4015850f118239fc012401180320042015c00b01c601c4075401981e20304000800f15da003454e83c1270224341558018803f030c00080d5001e2bb44d9800d001603cc075804500f2004c09e8033012a292400f80471539007e0ce80b8801f002c00780d5003e03ac013c0130b4e04f428a8070803f030c007c023001e17fc0068a9f15ea007c0789381121a52d200fc00b001a004c09e85ff127e007c28a88c1004b1c3c03f40238016043200fc0e30016009407540118016483a007c00f00160072007c00f0a16126c27585ff0016036c00880e31a72243c46e84bd003e008c02f80188047000431380590151007e00596030a16002c00f8022801f142c2ff800b004e03c400f80e301c2003c06d862f003e142c2ff890d121e238c46e92cd21121124212808c804f142c24d85ff0016009c69c890f11ba00ac25e8039006e064c8fc4039801600346bb8018806f0004054402b8016036c01f8084804f002c07181068047038c2d3401f84b2394200ec001000605940b3832106b1004628585a6801b002c086800d0016004c03a400d8016004400e80e7002604f400680d501c64adc076400d800205c400585a7001a14543948026803b002c40c863280230004072807b0c3a05c400580bb00221ebcaae896b2a12039c06980211a7e01742568ad0801b0004006401b85a2010a005c00b001100360b8850b0211002e005800d0036000400180b7299210a437380a30d2e1a6424e80970006312c02e81ad0ed6037c0148afa8037003400580b7019e126400d82dd05b200743a782bf0006001c04390bd016a02f4230801f006e16747438364803b32dc15f401b819e02dc15f8cb70e91003605b80cf001a006c011874880370004001800d015e094c176832106ee0b44028400d816e003415f87312a2900360008721016e003424c869b0145003614e82a104a602dc16e835d0002000c19383210035002e05794f30e5602bc067800b036a070c04981c501c2579c1f2878d0be617a460f92e908b1002e09e80af0e5654c4b038088800f0004001838101020c840c2400580a2070c03b400180ce0014005800d003a000411b802b007203e400380550386029c05292a30002001c006801d001608dc01c81c3014e06e4033800501f2015c020822300563034074811102fe138c0ff809d00c221ea01cc00b001a00740008237000e088c0314007800e001403380f70531001e006801d0002002c11b800500ce0bd409e822301ee001a005c01d000200340cc8019000a0004006806705ea0bdc09e813f01ce146c99c805b121e443401c803d0b4e03dc04c83850222002c06b40398032001403382f701ce180400e800d0f5200243e680390de60b0c271804f049d00e60248045010100060008039027a019c002803a8003000400481c3018d00e6002803880bf03646bb8a3e8073019c01c80f7018d00e61bf800180ce000409e82f500ce000409e809100be0014073809b00ce144cb5b81088003026c002806700e60004b5b80388003001403380c701ee026c001800d0002039c1778373087e0f9c05a400180e616d436686d30006017400280690d820034a53890f1222443448488d5019216b407793c319d60dcc57d87370002579a077c05d1f564baa064c5bf1739031e04d8005000618cc39b933d0169026e001805d000a003404d806680d3000c0068067000a01a402e809b80b603e4009813d00e6146c0d34069ad6e037c0638069000a0034033873d013600e428e409b803a34b439e8005000600345e182410356026c77480ee818f1cdc06f406980d208b402980c880bf0034177401f80be007a008c387018d002e005801081cb0e1c0e040d7820a0042065c2b7002102b61c380ac819304dc00840ab870e0baa04ec3870205026e1f08010813359f400840838906004203fd625002101d60b1801080db0fd40084061862a0042029c1e3002100f61ec80108057014c036807480470a8415f400d80ce003426684d1004630fc00280f70e8218ca011c00900c20034a6482930d36083c65b804904f2134400180230056019c00282070e021cd43a08393096a00f4abd87570eb2))) (q (ReplayFast.packedGroup 3 0x44005802f002a022a003c00b0002061c003401180020044005818705ee09c409a80dd009a2ba2008c627000b00140018096800b002c8798819000a03e4007c001030e0072002c00f033e0012007c3e90016014c0f081df0002005c0c38009013a02b4050400587d243cc40c872b040a082c0bb8117001e020c03680cb05ae1d14122801b0009003e000800b002e0fa4879881902ee00641058111022e08144d291d90e5600440098009030e0274007842f00de01245dc87bb10e2088c062895f09022a2200cc17d011d004e0e28008802304441f4800b0e561974007c0010012061c055809d006a126414994c8801b) (q (ReplayFast.packedGroup 1 0x3e2000c0010022004c002800d001e002c07b800701fe04fc02581b9001100360078013000e000e31e80030019003e007800a800b005400240138002) (ReplayFast.packedGroup 0 0x13000e002c00780010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39839 : (runProg 6 (evenMask 217) (s39839,get4 s39839 0) p39839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6353 := (m.poolC false [18, 23] [40] 0 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h60 h64 h78 h87 h88 h90 h91 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s39839 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3237,(R (R Z7684 u64 64) u88 88),(R u1 Z3 1)⟩,⟨Z758,Z4676,Z758,Z758⟩,⟨Z1658,(R Z6244 u16 16),Z1658,Z1658⟩,⟨(R u45 Z2332 45),(R Z6974 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z159,Z3488,Z159,Z159⟩,⟨Z1002,Z5024,Z1002,Z1002⟩,⟨Z1876,(R Z6448 u64 64),Z1876,Z1876⟩,⟨(R u49 Z2526 49),Z7154,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3719,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R Z1276 u26 26) u27 27),(R (R Z5192 u14 14) u78 78),(R (R Z1276 u26 26) u27 27),(R (R Z1276 u26 26) u27 27)⟩,⟨Z2046,Z6728,Z2046,Z2046⟩,⟨(R u120 Z2763 120),(R Z7354 u16 16),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u90 Z501 90),Z4048,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1450 90),Z5782,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u43 Z2223 43),Z6888,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7492 u30 30),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u120 Z3305 120),(R Z7765 u64 64),(R u65 Z27 65)⟩,⟨(R Z824 u78 78),(R (R Z4766 u14 14) u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6298,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7003 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z179,Z3553,Z179,Z179⟩,⟨Z1031,(R (R Z5067 u14 14) u78 78),Z1031,Z1031⟩,⟨(R u109 Z1924 109),(R Z6534 u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2558 113),(R Z7234 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z354,Z3771,Z354,Z354⟩,⟨(R u90 Z1339 90),Z5372,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2074 u56 56),(R Z6776 u16 16),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u120 (R u87 Z2817 87) 120),(R Z7377 u16 16),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z4126 u14 14) u78 78),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1509,Z5990,Z1509,Z1509⟩,⟨(R u107 Z2240 107),Z6914,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3105,Z7561,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3352,(R (R Z7790 u30 30) u64 64),(R u1 Z44 1)⟩,⟨(R u90 Z923 90),(R (R Z4905 u14 14) u78 78),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1779,Z6334,Z1779,Z1779⟩,⟨Z2483,(R Z7033 u64 64),Z2483,Z2483⟩⟩,⟨⟨(R u1 Z195 1),Z3620,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u22 Z1098 22),(R (R Z5141 u14 14) u78 78),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1972,(R Z6580 u30 30),Z1972,Z1972⟩,⟨Z2628,(R Z7307 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z381,Z3845,Z381,Z381⟩,⟨(R u90 Z1355 90),Z5411,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u120 Z2091 120),Z6814,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u120 Z2880 120),Z7407,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z606,(R (R Z4182 u14 14) u78 78),Z606,Z606⟩,⟨Z1582,(R Z6056 u88 88),Z1582,Z1582⟩,⟨(R u107 Z2273 107),(R (R Z6931 u16 16) u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3151 109),(R Z7601 u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3413,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 (R u87 Z980 87) 91),Z4947,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1849,(R Z6400 u64 64),Z1849,Z1849⟩,⟨(R u113 Z2509 113),(R Z7098 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z277,Z3677,Z277,Z277⟩,⟨(R u87 Z1191 87),(R (R Z5163 u14 14) u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1991,(R Z6650 u64 64),Z1991,Z1991⟩,⟨(R u113 Z2708 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3877,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u91 Z1409 91),Z5754,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2199,(R Z6853 u30 30),Z2199,Z2199⟩,⟨Z2942,Z7448,Z2942,Z2942⟩⟩,⟨⟨(R u109 Z659 109),Z4532,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1614,Z6156,Z1614,Z1614⟩,⟨(R u109 Z2315 109),Z6953,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3200,(R (R Z7652 u30 30) u88 88),Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3258,Z7727,(R u1 Z8 1)⟩,⟨Z775,Z4735,Z775,Z775⟩,⟨Z1667,(R (R Z6260 u16 16) u30 30),Z1667,Z1667⟩,⟨(R u109 Z2356 109),(R Z6979 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z163,Z3495,Z163,Z163⟩,⟨Z1006,Z5040,Z1006,Z1006⟩,⟨Z1881,(R Z6464 u88 88),Z1881,Z1881⟩,⟨(R u49 Z2530 49),(R (R Z7176 u16 16) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z333,Z3735,Z333,Z333⟩,⟨(R u91 (R u90 Z1283 90) 91),Z5207,(R u91 (R u90 Z1283 90) 91),(R u91 (R u90 Z1283 90) 91)⟩,⟨Z2050,(R Z6739 u30 30),Z2050,Z2050⟩,⟨(R u120 Z2774 120),(R Z7360 u16 16),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u43 Z519 43),Z4092,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1477,Z5827,Z1477,Z1477⟩,⟨(R u107 Z2227 107),Z6894,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R Z7506 u88 88),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3317,(R (R Z7775 u30 30) u64 64),(R u65 Z31 65)⟩,⟨(R Z829 u78 78),Z4791,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1746,Z6306,Z1746,Z1746⟩,⟨(R Z2456 u64 64),(R Z7007 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z183,Z3561,Z183,Z183⟩,⟨(R Z1038 u88 88),(R (R Z5077 u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1939,Z6548,Z1939,Z1939⟩,⟨(R u49 Z2586 49),Z7279,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z360,Z3794,Z360,Z360⟩,⟨(R u90 Z1343 90),Z5377,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2079,(R Z6781 u88 88),Z2079,Z2079⟩,⟨(R u120 Z2821 120),(R Z7386 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z579,(R (R Z4148 u14 14) u78 78),Z579,Z579⟩,⟨Z1515,Z6000,Z1515,Z1515⟩,⟨(R u43 Z2244 43),(R Z6919 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3115 45),(R Z7570 u88 88),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3373,(R (R Z7795 u30 30) u64 64),(R u65 Z64 65)⟩,⟨Z936,(R (R Z4913 u14 14) u78 78),Z936,Z936⟩,⟨Z1784,(R Z6346 u64 64),Z1784,Z1784⟩,⟨(R u49 Z2490 49),(R (R Z7056 u16 16) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3637,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1105 22),(R (R Z5147 u14 14) u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1979,(R Z6587 u30 30),Z1979,Z1979⟩,⟨(R Z2651 u56 56),(R Z7316 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z388,Z3858,Z388,Z388⟩,⟨(R u90 Z1359 90),Z5719,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u120 Z2095 120),(R Z6824 u88 88),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7415,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z611,(R (R Z4187 u14 14) u78 78),Z611,Z611⟩,⟨Z1601,Z6072,Z1601,Z1601⟩,⟨(R u45 Z2299 45),Z6936,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7614,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3432,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z990,Z5006,Z990,Z990⟩,⟨Z1853,Z6406,Z1853,Z1853⟩,⟨(R u113 Z2513 113),(R Z7111 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3684,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5167 u14 14) u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z1995,Z6694,Z1995,Z1995⟩,⟨(R u113 Z2718 113),(R (R Z7336 u16 16) u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z455,Z3881,Z455,Z455⟩,⟨Z1413,Z5760,Z1413,Z1413⟩,⟨Z2203,Z6863,Z2203,Z2203⟩,⟨(R u60 Z2957 60),(R Z7454 u30 30),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z665 u78 78),Z4568,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u87 Z1618 87),Z6174,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2320 109),(R Z6959 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3205,(R (R Z7656 u30 30) u88 88),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3263,(R Z7736 u30 30),(R u65 Z19 65)⟩,⟨Z810,(R (R Z4752 u14 14) u78 78),Z810,Z810⟩,⟨Z1674,(R Z6269 u16 16),Z1674,Z1674⟩,⟨(R u109 Z2361 109),(R Z6991 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z167,Z3503,Z167,Z167⟩,⟨Z1017,Z5050,Z1017,Z1017⟩,⟨Z1886,(R Z6476 u88 88),Z1886,Z1886⟩,⟨(R u113 Z2550 113),(R (R Z7187 u16 16) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3760,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u91 Z1292 91),Z5271,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2056,(R Z6766 u16 16),Z2056,Z2056⟩,⟨Z2801,(R (R Z7364 u16 16) u30 30),Z2801,Z2801⟩⟩,⟨⟨(R u107 Z542 107),Z4116,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1491 u30 30),Z5962,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2232 107),(R Z6900 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u60 Z3061 60),Z7527,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3322,(R Z7779 u30 30),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4858,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1768,(R Z6316 u30 30),Z1768,Z1768⟩,⟨(R (R Z2460 u16 16) u64 64),Z7019,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z187,Z3595,Z187,Z187⟩,⟨Z1042,(R (R Z5081 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1956,Z6556,Z1956,Z1956⟩,⟨(R u113 Z2603 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z369,Z3811,Z369,Z369⟩,⟨(R u90 Z1347 90),Z5384,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u120 Z2083 120),(R Z6792 u64 64),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2867 120),(R (R Z7391 u16 16) u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4156 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1546 90),Z6014,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z6923 u16 16) u30 30),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u109 Z3134 109),(R Z7575 u88 88),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3385,Z7819,(R u65 Z68 65)⟩,⟨(R (R Z962 u23 23) u27 27),(R (R Z4919 u14 14) u78 78),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨(R u107 Z1818 107),(R Z6356 u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2496 49),(R Z7064 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3652,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1114 22),(R (R Z5151 u14 14) u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1983,(R (R Z6597 u30 30) u64 64),Z1983,Z1983⟩,⟨(R u120 Z2666 120),(R Z7322 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z397,Z3862,Z397,Z397⟩,⟨(R u91 Z1391 91),Z5730,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6833,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2902 49),(R (R Z7425 u30 30) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z615,Z4274,Z615,Z615⟩,⟨(R u87 Z1606 87),Z6112,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2307 45),Z6942,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3185,(R (R Z7643 u30 30) u88 88),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3437,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z994,Z5012,Z994,Z994⟩,⟨Z1861,Z6422,Z1861,Z1861⟩,⟨(R u113 Z2518 113),(R Z7128 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z300,Z3694,Z300,Z300⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5173 u14 14) u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2012,(R Z6715 u16 16),Z2012,Z2012⟩,⟨Z2731,(R (R Z7340 u16 16) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z3885,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨(R u60 Z1433 60),Z5766,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u43 Z2212 43),Z6872,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u90 Z2979 90),(R Z7458 u30 30),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z747 u16 16),Z4584,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6194,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2324 109),Z6964,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3209,(R Z7663 u88 88),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z3298 120),Z7742,(R u65 Z23 65)⟩,⟨Z820,(R (R Z4760 u14 14) u78 78),Z820,Z820⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6290 u16 16) u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6998,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z175,Z3527,Z175,Z175⟩,⟨Z1024,(R (R Z5063 u14 14) u78 78),Z1024,Z1024⟩,⟨Z1890,Z6494,Z1890,Z1890⟩,⟨(R u113 Z2554 113),(R Z7218 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3764,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u90 Z1335 90),Z5364,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2064,(R Z6772 u16 16),Z2064,Z2064⟩,⟨(R (R Z2811 u23 23) u56 56),(R (R Z7368 u16 16) u30 30),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4122 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1501,Z5976,Z1501,Z1501⟩,⟨(R u107 Z2236 107),(R Z6905 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7535 u30 30),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3326,(R Z7784 u30 30),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4870,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1772,Z6326,Z1772,Z1772⟩,⟨Z2479,(R Z7026 u64 64),Z2479,Z2479⟩⟩,⟨⟨Z191,Z3616,Z191,Z191⟩,⟨(R u87 Z1084 87),(R (R Z5087 u14 14) u78 78),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1964,(R Z6572 u30 30),Z1964,Z1964⟩,⟨(R u113 Z2614 113),(R Z7300 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3821,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u90 Z1351 90),Z5392,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u120 Z2087 120),Z6802,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 Z2872 120),(R Z7399 u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z602,(R (R Z4166 u14 14) u78 78),Z602,Z602⟩,⟨(R (R Z1569 u78 78) u86 86),(R Z6040 u16 16),(R (R Z1569 u78 78) u86 86),(R (R Z1569 u78 78) u86 86)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6927 u16 16),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u109 Z3143 109),(R Z7596 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z87,Z3395,(R Z7832 u64 64),Z87⟩,⟨(R u91 Z970 91),Z4941,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1833,(R Z6366 u30 30),Z1833,Z1833⟩,⟨(R u49 Z2505 49),Z7078,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z244,Z3663,Z244,Z244⟩,⟨(R u87 Z1187 87),(R (R Z5157 u14 14) u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1987,Z6616,Z1987,Z1987⟩,⟨(R Z2678 u124 124),(R Z7327 u16 16),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z404 u88 88),Z3873,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u91 Z1397 91),Z5745,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨Z2175,(R Z6849 u30 30),Z2175,Z2175⟩,⟨(R u113 Z2924 113),(R Z7430 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 Z631 45),Z4284,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u91 Z1610 91),Z6130,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u45 Z2311 45),(R Z6947 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3196,(R Z7648 u88 88),Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z141,Z3463,Z141,Z141⟩,⟨Z998,Z5020,Z998,Z998⟩,⟨Z1867,Z6434,Z1867,Z1867⟩,⟨Z2522,(R Z7139 u30 30),Z2522,Z2522⟩⟩,⟨⟨(R Z323 u23 23),Z3712,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1218,(R (R Z5181 u14 14) u78 78),Z1218,Z1218⟩,⟨Z2021,Z6721,Z2021,Z2021⟩,⟨(R u22 Z2752 22),(R Z7345 u16 16),(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨Z489,Z3986,Z489,Z489⟩,⟨(R u91 (R u90 Z1442 90) 91),Z5772,(R u91 (R u90 Z1442 90) 91),(R u91 (R u90 Z1442 90) 91)⟩,⟨(R u43 Z2218 43),Z6884,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u90 Z2991 90),Z7475,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z751,Z4616,Z751,Z751⟩,⟨Z1652,(R Z6232 u64 64),Z1652,Z1652⟩,⟨(R u109 Z2328 109),(R Z6970 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3232 u64 64),(R Z7674 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3238,(R Z7701 u30 30),(R u1 Z4 1)⟩,⟨Z772,Z4688,Z772,Z772⟩,⟨Z1661,(R (R Z6248 u16 16) u88 88),Z1661,Z1661⟩,⟨(R u45 Z2334 45),(R Z6975 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z160,Z3489,Z160,Z160⟩,⟨Z1003,Z5027,Z1003,Z1003⟩,⟨Z1877,(R Z6456 u88 88),Z1877,Z1877⟩,⟨(R u49 Z2527 49),Z7159,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z330,Z3722,Z330,Z330⟩,⟨(R (R Z1278 u26 26) u27 27),Z5197,(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨Z2047,(R Z6730 u64 64),Z2047,Z2047⟩,⟨Z2768,(R Z7355 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4050 u14 14) u78 78),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1451 90),Z5788,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2224 43),(R Z6889 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7497,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3306,(R Z7769 u30 30),(R u65 Z28 65)⟩,⟨(R Z825 u78 78),(R (R Z4767 u14 14) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6300,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7004 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z180,Z3555,Z180,Z180⟩,⟨Z1035,(R (R Z5068 u14 14) u78 78),Z1035,Z1035⟩,⟨(R u109 Z1925 109),(R Z6536 u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2574,(R Z7259 u30 30),Z2574,Z2574⟩⟩,⟨⟨Z356,Z3773,Z356,Z356⟩,⟨(R u90 Z1340 90),Z5374,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2076,(R Z6777 u16 16),Z2076,Z2076⟩,⟨(R u120 Z2818 120),(R Z7381 u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z565,(R (R Z4127 u14 14) u78 78),Z565,Z565⟩,⟨Z1510,Z5992,Z1510,Z1510⟩,⟨(R u107 Z2241 107),(R Z6916 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3108 45),(R Z7567 u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3353,(R Z7791 u30 30),(R u1 Z45 1)⟩,⟨(R u90 Z924 90),(R (R Z4910 u14 14) u78 78),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1780,Z6338,Z1780,Z1780⟩,⟨Z2484,(R Z7035 u64 64),Z2484,Z2484⟩⟩,⟨⟨(R u1 Z206 1),Z3632,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u22 Z1099 22),(R (R Z5142 u14 14) u78 78),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1973,(R Z6582 u30 30),Z1973,Z1973⟩,⟨(R u60 Z2636 60),(R (R Z7308 u16 16) u88 88),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z383,Z3847,Z383,Z383⟩,⟨(R u90 Z1356 90),Z5708,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u120 Z2092 120),(R Z6819 u88 88),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u120 Z2883 120),(R Z7411 u88 88),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z608,(R (R Z4184 u14 14) u78 78),Z608,Z608⟩,⟨Z1588,Z6064,Z1588,Z1588⟩,⟨(R u107 Z2275 107),Z6932,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3153,(R Z7603 u30 30),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3417,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z981 87),Z4950,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1850,(R Z6401 u88 88),Z1850,Z1850⟩,⟨(R u113 Z2510 113),Z7103,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z286,Z3680,Z286,Z286⟩,⟨(R u87 Z1192 87),(R (R Z5164 u14 14) u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1992,(R Z6669 u64 64),Z1992,Z1992⟩,⟨(R u113 Z2712 113),(R (R Z7332 u16 16) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3878,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1410 91),Z5755,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2200,(R Z6854 u30 30),Z2200,Z2200⟩,⟨Z2946,Z7449,Z2946,Z2946⟩⟩,⟨⟨(R u109 Z660 109),Z4533,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z6168 u64 64),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 Z2316 109),Z6955,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3201,(R (R Z7653 u30 30) u88 88),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3260,(R Z7733 u30 30),(R u1 Z9 1)⟩,⟨Z776,Z4744,Z776,Z776⟩,⟨Z1670,(R Z6262 u16 16),Z1670,Z1670⟩,⟨(R u109 Z2357 109),(R Z6980 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z164,Z3498,Z164,Z164⟩,⟨Z1007,Z5042,Z1007,Z1007⟩,⟨Z1882,(R Z6466 u88 88),Z1882,Z1882⟩,⟨(R u49 Z2531 49),(R (R Z7179 u16 16) u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3756,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u91 (R u90 Z1284 90) 91),Z5260,(R u91 (R u90 Z1284 90) 91),(R u91 (R u90 Z1284 90) 91)⟩,⟨Z2051,Z6744,Z2051,Z2051⟩,⟨Z2777,(R (R Z7361 u16 16) u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u43 Z525 43),Z4100,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1480,Z5838,Z1480,Z1480⟩,⟨(R u107 Z2228 107),Z6895,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3042 107),(R Z7507 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3318,(R Z7776 u30 30),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4792,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1754,Z6310,Z1754,Z1754⟩,⟨(R Z2457 u16 16),(R (R Z7008 u30 30) u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z184,Z3585,Z184,Z184⟩,⟨Z1039,(R (R Z5078 u14 14) u78 78),Z1039,Z1039⟩,⟨Z1943,Z6550,Z1943,Z1943⟩,⟨(R u49 Z2587 49),Z7287,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z363,Z3799,Z363,Z363⟩,⟨(R u90 Z1344 90),Z5380,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2080,(R Z6784 u30 30),Z2080,Z2080⟩,⟨(R u120 (R u87 Z2822 87) 120),(R (R Z7387 u16 16) u64 64),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4150 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1516,Z6006,Z1516,Z1516⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z6920 u16 16) u88 88),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u45 Z3117 45),(R Z7571 u88 88),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3375,(R (R Z7796 u30 30) u64 64),(R u65 Z65 65)⟩,⟨(R (R Z957 u23 23) u27 27),(R (R Z4914 u14 14) u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u43 Z1789 43),(R Z6348 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2491 49),(R (R Z7059 u16 16) u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3639,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1107 22),(R (R Z5148 u14 14) u78 78),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1980,(R Z6588 u30 30),Z1980,Z1980⟩,⟨(R u120 Z2660 120),(R (R Z7319 u16 16) u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z390,Z3859,Z390,Z390⟩,⟨(R u91 Z1387 91),Z5720,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2097,(R Z6825 u88 88),Z2097,Z2097⟩,⟨(R u120 (R Z2890 u88 88) 120),Z7419,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z612,(R (R Z4188 u14 14) u78 78),Z612,Z612⟩,⟨(R u91 (R u87 Z1603 87) 91),(R Z6100 u64 64),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u45 Z2300 45),(R Z6937 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7619,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3433,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z991,Z5007,Z991,Z991⟩,⟨Z1856,Z6410,Z1856,Z1856⟩,⟨(R u113 Z2514 113),(R Z7112 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3688,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5170 u14 14) u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z1996,Z6696,Z1996,Z1996⟩,⟨(R u113 Z2720 113),(R (R Z7337 u16 16) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z459,Z3882,Z459,Z459⟩,⟨Z1430,Z5761,Z1430,Z1430⟩,⟨Z2204,Z6865,Z2204,Z2204⟩,⟨(R u60 Z2958 60),(R Z7455 u30 30),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z724,Z4570,Z724,Z724⟩,⟨Z1625,Z6178,Z1625,Z1625⟩,⟨(R u109 Z2321 109),Z6961,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3206,(R (R Z7657 u30 30) u88 88),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u120 Z3292 120),(R Z7737 u30 30),(R u65 Z20 65)⟩,⟨Z811,(R (R Z4757 u14 14) u78 78),Z811,Z811⟩,⟨(R Z1675 u88 88),(R Z6280 u16 16),(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨(R u109 Z2363 109),(R Z6992 u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z172,Z3505,Z172,Z172⟩,⟨Z1018,Z5056,Z1018,Z1018⟩,⟨Z1887,(R Z6480 u88 88),Z1887,Z1887⟩,⟨(R u113 Z2551 113),(R Z7193 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z341,Z3761,Z341,Z341⟩,⟨(R u91 Z1293 91),Z5275,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2058,(R (R Z6767 u16 16) u88 88),Z2058,Z2058⟩,⟨Z2804,(R (R Z7365 u16 16) u30 30),Z2804,Z2804⟩⟩,⟨⟨(R u107 Z545 107),Z4117,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1494,(R Z5968 u16 16),Z1494,Z1494⟩,⟨(R u107 Z2233 107),(R Z6901 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u60 Z3067 60),(R Z7532 u30 30),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3323,(R (R Z7781 u30 30) u64 64),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4866,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1769,Z6320,Z1769,Z1769⟩,⟨Z2475,(R Z7021 u64 64),Z2475,Z2475⟩⟩,⟨⟨Z188,Z3613,Z188,Z188⟩,⟨(R Z1068 u23 23),(R (R Z5082 u14 14) u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1959,Z6562,Z1959,Z1959⟩,⟨(R u113 Z2604 113),(R Z7297 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z372,Z3813,Z372,Z372⟩,⟨(R u90 Z1348 90),Z5385,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2084,(R Z6794 u88 88),Z2084,Z2084⟩,⟨(R u120 Z2868 120),(R Z7392 u16 16),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4158 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1549,(R Z6028 u64 64),Z1549,Z1549⟩,⟨(R u43 Z2249 43),(R Z6924 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3137 109),(R (R Z7577 u64 64) u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3388,Z7821,(R u65 Z69 65)⟩,⟨(R u91 (R u87 Z967 87) 91),(R (R Z4920 u14 14) u78 78),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨(R u107 Z1819 107),Z6358,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2497 49),(R (R Z7067 u16 16) u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3653,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u22 Z1120 22) u30 30),(R (R Z5152 u14 14) u78 78),(R (R u22 Z1120 22) u30 30),(R (R u22 Z1120 22) u30 30)⟩,⟨Z1984,(R (R Z6598 u30 30) u64 64),Z1984,Z1984⟩,⟨(R u120 Z2667 120),(R (R Z7323 u16 16) u30 30),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z400 u88 88),Z3863,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u91 Z1393 91),Z5738,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6839 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u49 Z2908 49),(R Z7426 u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z616,Z4276,Z616,Z616⟩,⟨(R u87 Z1607 87),Z6118,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2308 45),Z6943,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3186,(R Z7644 u88 88),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3439,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z995,Z5013,Z995,Z995⟩,⟨Z1862,Z6426,Z1862,Z1862⟩,⟨(R u113 Z2519 113),Z7131,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z304,Z3696,Z304,Z304⟩,⟨(R u22 Z1212 22),(R (R Z5176 u14 14) u78 78),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2017,Z6717,Z2017,Z2017⟩,⟨Z2734,(R (R Z7341 u16 16) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R Z483 u26 26),Z3886,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1434 u26 26) u27 27),Z5767,(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R u43 Z2213 43),(R Z6873 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u90 Z2982 90),(R Z7459 u30 30),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z748 u16 16),Z4592,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6196,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2325 109),Z6965,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3210,(R Z7667 u88 88),Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u120 Z3299 120),Z7755,(R u65 Z24 65)⟩,⟨Z821,(R (R Z4761 u14 14) u78 78),Z821,Z821⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z6292 u16 16) u64 64),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7000 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z176,Z3545,Z176,Z176⟩,⟨Z1025,(R (R Z5064 u14 14) u78 78),Z1025,Z1025⟩,⟨(R u45 Z1892 45),(R Z6498 u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2555 113),Z7223,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3765,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1336 90),Z5367,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2067,(R Z6773 u16 16),Z2067,Z2067⟩,⟨(R (R Z2812 u23 23) u56 56),(R (R (R Z7369 u16 16) u30 30) u64 64),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z4123 u14 14) u78 78),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1503,Z5978,Z1503,Z1503⟩,⟨(R u107 Z2237 107),(R Z6908 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7538 u30 30) u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3328,(R (R Z7786 u30 30) u64 64),(R u1 Z41 1)⟩,⟨Z883,Z4876,Z883,Z883⟩,⟨Z1774,Z6328,Z1774,Z1774⟩,⟨Z2480,(R Z7030 u64 64),Z2480,Z2480⟩⟩,⟨⟨Z192,Z3617,Z192,Z192⟩,⟨Z1088,(R (R Z5138 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1965,(R Z6574 u30 30),Z1965,Z1965⟩,⟨(R u113 Z2616 113),(R Z7302 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3823,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u90 Z1352 90),Z5397,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨Z2088,(R Z6806 u88 88),Z2088,Z2088⟩,⟨(R u120 Z2874 120),Z7401,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z603,(R (R Z4168 u14 14) u78 78),Z603,Z603⟩,⟨Z1572,Z6044,Z1572,Z1572⟩,⟨(R u107 Z2269 107),(R Z6928 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3145 109),(R Z7598 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3397,Z7837,(R u1 Z89 1)⟩,⟨(R u91 Z971 91),Z4942,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1837,Z6374,Z1837,Z1837⟩,⟨(R u113 Z2506 113),(R Z7083 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z247,Z3671,Z247,Z247⟩,⟨(R u87 Z1188 87),(R (R Z5158 u14 14) u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1988,(R Z6628 u64 64),Z1988,Z1988⟩,⟨Z2681,(R Z7328 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R Z405 u88 88),Z3874,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u91 Z1401 91),Z5746,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2176,(R Z6850 u30 30),Z2176,Z2176⟩,⟨(R u113 Z2928 113),(R Z7431 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z633 45),Z4292,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u91 Z1611 91),(R Z6134 u30 30),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u45 Z2312 45),Z6949,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3197,(R Z7649 u88 88),Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z149,Z3464,Z149,Z149⟩,⟨Z999,Z5021,Z999,Z999⟩,⟨Z1869,Z6438,Z1869,Z1869⟩,⟨(R u49 Z2523 49),(R Z7141 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z324 u23 23),Z3713,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R Z5182 u14 14) u78 78),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2041,(R Z6722 u30 30),Z2041,Z2041⟩,⟨(R u22 Z2754 22),(R Z7347 u16 16),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u90 Z495 90),Z4016,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u91 Z1444 91),Z5773,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u43 Z2219 43),(R Z6885 u16 16),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u90 Z2992 90),Z7483,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z752,Z4624,Z752,Z752⟩,⟨Z1654,(R Z6236 u16 16),Z1654,Z1654⟩,⟨Z2329,(R Z6971 u88 88),Z2329,Z2329⟩,⟨(R Z3234 u64 64),(R Z7675 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3241,(R (R Z7704 u30 30) u64 64),(R u1 Z5 1)⟩,⟨Z773,Z4732,Z773,Z773⟩,⟨Z1663,(R Z6256 u16 16),Z1663,Z1663⟩,⟨(R u45 Z2335 45),(R Z6976 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z161,Z3491,Z161,Z161⟩,⟨Z1004,Z5028,Z1004,Z1004⟩,⟨Z1879,(R (R Z6458 u30 30) u88 88),Z1879,Z1879⟩,⟨(R u49 Z2528 49),Z7167,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z331,Z3724,Z331,Z331⟩,⟨(R Z1279 u26 26),Z5198,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2048,(R Z6732 u16 16),Z2048,Z2048⟩,⟨(R u120 Z2771 120),(R Z7356 u16 16),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4052 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u90 Z1453 90),Z5802,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u43 Z2225 43),Z6891,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7502 u88 88),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u120 Z3310 120),(R Z7770 u30 30),(R u65 Z29 65)⟩,⟨(R Z826 u78 78),Z4783,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1731,(R Z6301 u88 88),Z1731,Z1731⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7005 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z181,Z3559,Z181,Z181⟩,⟨(R Z1036 u88 88),(R (R Z5071 u14 14) u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1930 109),Z6540,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2576 49),(R Z7261 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z357,Z3774,Z357,Z357⟩,⟨(R u90 Z1341 90),Z5375,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2077,(R (R Z6778 u16 16) u64 64),Z2077,Z2077⟩,⟨(R u120 Z2819 120),(R (R Z7382 u16 16) u64 64),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z568,(R (R Z4128 u14 14) u78 78),Z568,Z568⟩,⟨Z1513,(R Z5994 u30 30),Z1513,Z1513⟩,⟨Z2242,(R Z6917 u16 16),Z2242,Z2242⟩,⟨(R u45 Z3111 45),(R Z7568 u88 88),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3357,(R Z7792 u30 30),(R u65 Z62 65)⟩,⟨(R u90 Z929 90),(R (R Z4911 u14 14) u78 78),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1781,Z6340,Z1781,Z1781⟩,⟨Z2485,(R Z7036 u64 64),Z2485,Z2485⟩⟩,⟨⟨(R u1 Z207 1),Z3633,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u22 Z1101 22),(R (R Z5143 u14 14) u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1975,(R Z6585 u30 30),Z1975,Z1975⟩,⟨(R u60 Z2642 60),(R Z7310 u16 16),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z384,Z3848,Z384,Z384⟩,⟨(R u90 Z1357 90),Z5712,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2093,(R (R Z6820 u30 30) u88 88),Z2093,Z2093⟩,⟨(R u120 Z2887 120),Z7413,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z609,(R (R Z4185 u14 14) u78 78),Z609,Z609⟩,⟨(R u91 Z1599 91),(R Z6066 u30 30),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u107 Z2277 107),Z6933,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3158,(R (R Z7604 u30 30) u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3418,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z982 91),Z4951,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1851,(R Z6402 u88 88),Z1851,Z1851⟩,⟨(R u113 Z2511 113),(R Z7108 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3682,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u87 Z1193 87),(R (R Z5165 u14 14) u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1993,Z6674,Z1993,Z1993⟩,⟨(R u113 Z2713 113),(R (R Z7333 u16 16) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3879,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1411 91),Z5756,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2201,(R (R Z6855 u30 30) u64 64),Z2201,Z2201⟩,⟨(R u60 Z2947 60),(R Z7452 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u109 Z663 109),Z4556,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z6170 u16 16),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u109 Z2317 109),Z6956,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3202,(R (R Z7654 u30 30) u88 88),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3261,(R Z7734 u30 30),(R u1 Z12 1)⟩,⟨Z808,Z4745,Z808,Z808⟩,⟨(R Z1672 u88 88),(R Z6264 u16 16),(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u109 Z2358 109),(R (R Z6981 u64 64) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z165,Z3500,Z165,Z165⟩,⟨Z1008,Z5046,Z1008,Z1008⟩,⟨Z1884,(R Z6468 u88 88),Z1884,Z1884⟩,⟨(R u49 Z2532 49),(R Z7180 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z335,Z3758,Z335,Z335⟩,⟨(R u90 Z1286 90),Z5262,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2053,Z6758,Z2053,Z2053⟩,⟨(R Z2785 u86 86),(R (R Z7362 u16 16) u30 30),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u43 Z530 43),Z4113,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1489 u30 30),Z5868,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2229 107),Z6897,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R Z7508 u88 88),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3319,(R Z7777 u30 30),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4793,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,Z6312,Z1755,Z1755⟩,⟨(R (R Z2458 u16 16) u64 64),Z7017,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z185,Z3589,Z185,Z185⟩,⟨(R Z1040 u88 88),(R (R Z5079 u14 14) u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1949,Z6552,Z1949,Z1949⟩,⟨(R u49 Z2588 49),(R Z7293 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z365,Z3800,Z365,Z365⟩,⟨(R u90 Z1345 90),Z5381,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u120 Z2081 120),Z6787,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z7388 u16 16),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4152 u14 14) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1517,Z6008,Z1517,Z1517⟩,⟨(R u43 Z2246 43),(R Z6921 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3119 45),(R Z7572 u88 88),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3382,(R Z7802 u64 64),(R u65 Z66 65)⟩,⟨(R (R Z958 u23 23) u27 27),(R (R Z4915 u14 14) u78 78),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1807,Z6350,Z1807,Z1807⟩,⟨(R u49 Z2492 49),(R Z7061 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3641,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1108 22),(R (R Z5149 u14 14) u78 78),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1981,(R Z6592 u30 30),Z1981,Z1981⟩,⟨(R u120 Z2661 120),(R (R Z7320 u16 16) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z392,Z3860,Z392,Z392⟩,⟨(R u91 Z1388 91),Z5723,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6826 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z7422 u64 64),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z613,Z4224,Z613,Z613⟩,⟨(R u91 Z1604 91),(R Z6108 u16 16),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u45 Z2301 45),Z6938,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7627,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3434,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z992,Z5010,Z992,Z992⟩,⟨Z1858,(R Z6414 u30 30),Z1858,Z1858⟩,⟨(R u113 Z2515 113),(R Z7114 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3690,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5171 u14 14) u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2006,(R Z6712 u64 64),Z2006,Z2006⟩,⟨(R u113 Z2725 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z474,Z3883,Z474,Z474⟩,⟨(R u60 Z1431 60),Z5762,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2205,Z6869,Z2205,Z2205⟩,⟨(R Z2971 u26 26),(R Z7456 u30 30),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z736,Z4572,Z736,Z736⟩,⟨Z1630,Z6182,Z1630,Z1630⟩,⟨(R u109 Z2322 109),(R Z6962 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3207,(R (R Z7658 u30 30) u88 88),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3293,(R Z7738 u30 30),(R u65 Z21 65)⟩,⟨Z812,(R (R Z4758 u14 14) u78 78),Z812,Z812⟩,⟨(R Z1676 u88 88),(R Z6286 u16 16),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R Z2381 u78 78),Z6995,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z173,Z3506,Z173,Z173⟩,⟨Z1019,(R (R Z5057 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1888,(R Z6488 u88 88),Z1888,Z1888⟩,⟨(R u113 Z2552 113),Z7211,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3762,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1299,Z5305,Z1299,Z1299⟩,⟨Z2060,(R Z6769 u16 16),Z2060,Z2060⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R Z7366 u16 16) u30 30),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u107 Z547 107),Z4119,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1497,Z5970,Z1497,Z1497⟩,⟨(R u107 Z2234 107),Z6903,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u60 Z3072 60),(R Z7533 u30 30),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3324,(R Z7782 u30 30),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4868,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1770,Z6322,Z1770,Z1770⟩,⟨Z2476,Z7023,Z2476,Z2476⟩⟩,⟨⟨Z189,Z3614,Z189,Z189⟩,⟨(R u87 Z1082 87),(R (R Z5083 u14 14) u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1961,Z6564,Z1961,Z1961⟩,⟨(R u113 Z2605 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3818,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u90 Z1349 90),Z5389,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u120 Z2085 120),(R Z6797 u30 30),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 Z2869 120),(R (R Z7394 u16 16) u64 64),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z596,(R (R Z4160 u14 14) u78 78),Z596,Z596⟩,⟨(R u90 Z1552 90),Z6032,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6925 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u109 Z3139 109),(R Z7588 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3390,(R Z7822 u64 64),(R u65 Z70 65)⟩,⟨(R u87 Z968 87),Z4926,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u107 Z1827 107),Z6362,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2498 49),(R Z7070 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3654,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1185 87),(R (R Z5155 u14 14) u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1985,(R (R Z6599 u30 30) u64 64),Z1985,Z1985⟩,⟨Z2670,(R Z7325 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R Z402 u88 88),Z3866,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u91 Z1394 91),Z5741,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6842,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u49 Z2911 49),(R Z7428 u88 88),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z617,Z4278,Z617,Z617⟩,⟨Z1608,Z6120,Z1608,Z1608⟩,⟨(R u45 Z2309 45),(R Z6945 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3189,(R Z7646 u88 88),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z996,Z5015,Z996,Z996⟩,⟨Z1863,Z6428,Z1863,Z1863⟩,⟨(R u113 Z2520 113),Z7133,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z309,Z3707,Z309,Z309⟩,⟨(R u22 Z1213 22),(R (R Z5177 u14 14) u78 78),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2018,Z6718,Z2018,Z2018⟩,⟨Z2742,(R (R (R Z7342 u16 16) u64 64) u88 88),Z2742,Z2742⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z3978 u14 14) u78 78),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u91 (R u90 Z1440 90) 91),Z5768,(R u91 (R u90 Z1440 90) 91),(R u91 (R u90 Z1440 90) 91)⟩,⟨(R u43 Z2214 43),Z6878,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2989,(R (R Z7460 u30 30) u64 64),Z2989,Z2989⟩⟩,⟨⟨(R Z749 u16 16),Z4596,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6198 u30 30),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2326 109),Z6967,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3211,(R Z7669 u88 88),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3300,Z7757,(R u65 Z25 65)⟩,⟨Z822,(R (R Z4762 u14 14) u78 78),Z822,Z822⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6294,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7001 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z177,Z3547,Z177,Z177⟩,⟨Z1029,(R (R Z5065 u14 14) u78 78),Z1029,Z1029⟩,⟨Z1913,Z6518,Z1913,Z1913⟩,⟨(R u113 Z2556 113),(R (R Z7229 u30 30) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z348,Z3767,Z348,Z348⟩,⟨(R u90 Z1337 90),Z5368,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2072 u56 56),(R Z6774 u16 16),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u120 Z2815 120),(R Z7370 u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4124 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1506,(R Z5981 u88 88),Z1506,Z1506⟩,⟨(R u107 Z2238 107),Z6911,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7548,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3339,(R Z7787 u30 30),(R u1 Z42 1)⟩,⟨(R u22 Z895 22),Z4884,(R u22 Z895 22),(R u22 Z895 22)⟩,⟨Z1775,Z6330,Z1775,Z1775⟩,⟨Z2481,Z7031,Z2481,Z2481⟩⟩,⟨⟨Z193,Z3618,Z193,Z193⟩,⟨(R Z1093 u86 86),(R (R Z5139 u14 14) u78 78),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1967,(R Z6577 u30 30),Z1967,Z1967⟩,⟨(R u113 Z2617 113),(R Z7303 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3825,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u90 Z1353 90),Z5403,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u120 Z2089 120),(R Z6809 u30 30),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u120 Z2877 120),(R Z7402 u30 30),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z604,(R (R Z4170 u14 14) u78 78),Z604,Z604⟩,⟨Z1575,Z6050,Z1575,Z1575⟩,⟨(R u107 Z2270 107),(R Z6929 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3147 109),(R Z7599 u30 30),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3399,(R Z7839 u64 64),(R u1 Z91 1)⟩,⟨Z972,Z4943,Z972,Z972⟩,⟨Z1840,Z6386,Z1840,Z1840⟩,⟨(R u113 Z2507 113),Z7091,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3672,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u87 Z1189 87),(R (R Z5159 u14 14) u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1989,Z6638,Z1989,Z1989⟩,⟨(R u49 Z2682 49),(R Z7329 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3875,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1407 91),Z5752,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2177,(R Z6851 u30 30),Z2177,Z2177⟩,⟨(R u113 Z2934 113),(R (R Z7433 u64 64) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 Z634 45),Z4294,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1612 87),(R Z6136 u30 30),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2313 109),(R Z6950 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3198,(R Z7650 u88 88),Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z156,Z3465,Z156,Z156⟩,⟨Z1000,Z5022,Z1000,Z1000⟩,⟨Z1870,Z6440,Z1870,Z1870⟩,⟨(R u49 Z2524 49),(R (R Z7144 u30 30) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z325 u23 23),Z3716,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1254,(R (R Z5185 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2043,Z6725,Z2043,Z2043⟩,⟨(R Z2755 u56 56),(R (R Z7352 u16 16) u64 64),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u90 Z499 90),Z4020,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u91 Z1445 91),Z5774,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u43 Z2221 43),Z6886,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2993 u124 124),(R Z7485 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z753,Z4628,Z753,Z753⟩,⟨Z1655,(R Z6240 u16 16),Z1655,Z1655⟩,⟨(R u45 Z2330 45),(R Z6972 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3235 u64 64),(R (R Z7677 u64 64) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3242,Z7719,(R u1 Z6 1)⟩,⟨Z774,(R (R Z4733 u14 14) u78 78),Z774,Z774⟩,⟨Z1664,(R (R Z6258 u16 16) u30 30),Z1664,Z1664⟩,⟨(R u45 Z2337 45),(R Z6978 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z162,Z3493,Z162,Z162⟩,⟨Z1005,Z5030,Z1005,Z1005⟩,⟨Z1880,(R (R Z6460 u30 30) u88 88),Z1880,Z1880⟩,⟨(R u49 Z2529 49),(R Z7175 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3733,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u91 (R u90 Z1281 90) 91),Z5203,(R u91 (R u90 Z1281 90) 91),(R u91 (R u90 Z1281 90) 91)⟩,⟨Z2049,(R Z6736 u88 88),Z2049,Z2049⟩,⟨(R u120 Z2772 120),(R Z7358 u16 16),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z512,Z4088,Z512,Z512⟩,⟨Z1466,Z5810,Z1466,Z1466⟩,⟨(R u107 Z2226 107),(R Z6892 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3037 107),(R (R Z7503 u30 30) u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3313 u124 124),(R Z7772 u30 30),(R u65 Z30 65)⟩,⟨(R Z827 u78 78),Z4790,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1742,(R Z6304 u88 88),Z1742,Z1742⟩,⟨Z2435,(R Z7006 u30 30),Z2435,Z2435⟩⟩,⟨⟨Z182,Z3560,Z182,Z182⟩,⟨(R Z1037 u88 88),(R (R Z5072 u14 14) u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z1931 109),Z6544,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2579 49),(R (R Z7264 u30 30) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z359,Z3793,Z359,Z359⟩,⟨(R u90 Z1342 90),Z5376,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u120 Z2078 120),Z6779,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z7384 u16 16),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z573,(R (R Z4146 u14 14) u78 78),Z573,Z573⟩,⟨Z1514,(R Z5996 u30 30),Z1514,Z1514⟩,⟨(R u43 Z2243 43),(R Z6918 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3113 45),(R (R Z7569 u30 30) u88 88),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3359,(R (R Z7793 u30 30) u64 64),(R u65 Z63 65)⟩,⟨(R Z932 u86 86),(R (R Z4912 u14 14) u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1782,Z6342,Z1782,Z1782⟩,⟨Z2486,Z7049,Z2486,Z2486⟩⟩,⟨⟨(R u65 Z221 65),Z3635,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1102 22),(R (R Z5146 u14 14) u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1976,(R Z6586 u30 30),Z1976,Z1976⟩,⟨(R u60 Z2648 60),(R (R Z7311 u16 16) u30 30),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z386,Z3854,Z386,Z386⟩,⟨(R u90 Z1358 90),Z5715,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u120 Z2094 120),(R Z6823 u88 88),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7414 u30 30),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z610,(R (R Z4186 u14 14) u78 78),Z610,Z610⟩,⟨(R u87 Z1600 87),(R Z6068 u30 30),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R Z2294 u124 124),(R Z6934 u88 88),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z3179 u64 64),Z7608,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3427,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,Z5003,Z989,Z989⟩,⟨Z1852,(R Z6404 u88 88),Z1852,Z1852⟩,⟨(R u113 Z2512 113),(R (R Z7109 u30 30) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3683,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1194 87),(R (R Z5166 u14 14) u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1994,(R Z6688 u64 64),Z1994,Z1994⟩,⟨(R u113 Z2714 113),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3880,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u91 Z1412 91),Z5759,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2202,Z6857,Z2202,Z2202⟩,⟨Z2952,(R Z7453 u30 30),Z2952,Z2952⟩⟩,⟨⟨(R u109 Z664 109),Z4566,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u91 Z1617 91),(R Z6172 u16 16),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 Z2319 109),(R Z6958 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3204,(R (R Z7655 u30 30) u88 88),Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3262,(R Z7735 u30 30),(R u1 Z18 1)⟩,⟨Z809,(R (R Z4751 u14 14) u78 78),Z809,Z809⟩,⟨(R Z1673 u88 88),(R Z6266 u16 16),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u109 Z2360 109),Z6988,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z166,Z3501,Z166,Z166⟩,⟨Z1009,Z5049,Z1009,Z1009⟩,⟨Z1885,(R Z6472 u88 88),Z1885,Z1885⟩,⟨(R u113 Z2549 113),(R Z7184 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3759,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u90 Z1287 90),Z5269,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2054,(R Z6764 u16 16),Z2054,Z2054⟩,⟨Z2787,(R (R Z7363 u16 16) u30 30),Z2787,Z2787⟩⟩,⟨⟨(R Z533 u27 27),Z4115,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R Z1490 u30 30),Z5957,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2230 107),Z6898,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 (R u91 Z3045 91) 107),Z7526,(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩⟩,⟨⟨⟨Z35,Z3321,(R Z7778 u30 30),Z35⟩,⟨(R u49 (R u1 Z849 1) 49),Z4794,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1756,(R Z6314 u30 30),Z1756,Z1756⟩,⟨(R (R Z2459 u16 16) u64 64),Z7018,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z186,Z3591,Z186,Z186⟩,⟨(R Z1041 u88 88),(R (R Z5080 u14 14) u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1955,Z6554,Z1955,Z1955⟩,⟨(R u113 Z2602 113),(R Z7294 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z366,Z3810,Z366,Z366⟩,⟨(R u90 Z1346 90),Z5382,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2082,Z6788,Z2082,Z2082⟩,⟨(R u87 Z2833 87),(R Z7389 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4154 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1518,Z6010,Z1518,Z1518⟩,⟨(R u43 Z2247 43),(R Z6922 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3121 45),(R Z7574 u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3384,(R Z7807 u64 64),(R u65 Z67 65)⟩,⟨(R Z960 u27 27),(R (R Z4916 u14 14) u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u107 Z1815 107),(R Z6353 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2495 49),(R Z7062 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3644,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u22 Z1111 22),(R (R Z5150 u14 14) u78 78),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1982,(R Z6594 u30 30),Z1982,Z1982⟩,⟨Z2664,(R Z7321 u16 16),Z2664,Z2664⟩⟩,⟨⟨Z394,Z3861,Z394,Z394⟩,⟨(R u91 Z1390 91),Z5724,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6828 u64 64) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z7424 u88 88),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z614,Z4232,Z614,Z614⟩,⟨(R u91 Z1605 91),Z6110,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u45 Z2306 45),Z6940,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7639 u88 88),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3436,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z993,Z5011,Z993,Z993⟩,⟨Z1859,(R Z6416 u30 30),Z1859,Z1859⟩,⟨(R u113 Z2516 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3691,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5172 u14 14) u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2008,Z6713,Z2008,Z2008⟩,⟨(R u113 Z2726 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3884,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u60 Z1432 60),Z5763,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2206,Z6870,Z2206,Z2206⟩,⟨Z2978,(R Z7457 u30 30),Z2978,Z2978⟩⟩,⟨⟨(R Z746 u16 16),Z4582,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z6188 u88 88),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2323 109),Z6963,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3208,(R (R (R Z7659 u30 30) u64 64) u88 88),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3294,(R (R Z7740 u30 30) u64 64),(R u65 Z22 65)⟩,⟨Z813,(R (R Z4759 u14 14) u78 78),Z813,Z813⟩,⟨(R Z1677 u88 88),(R (R Z6289 u16 16) u64 64),(R Z1677 u88 88),(R Z1677 u88 88)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6997,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z174,Z3524,Z174,Z174⟩,⟨Z1023,(R (R Z5062 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1889,(R (R Z6492 u64 64) u88 88),Z1889,Z1889⟩,⟨(R u113 Z2553 113),(R Z7215 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3763,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u90 Z1334 90),Z5363,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2062,(R (R Z6770 u16 16) u30 30),Z2062,Z2062⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z7367 u16 16) u30 30),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R Z4121 u14 14) u78 78),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1500,Z5972,Z1500,Z1500⟩,⟨(R u107 Z2235 107),Z6904,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7534 u30 30),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3325,(R Z7783 u30 30),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4869,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1771,Z6324,Z1771,Z1771⟩,⟨Z2477,Z7024,Z2477,Z2477⟩⟩,⟨⟨Z190,Z3615,Z190,Z190⟩,⟨(R u87 Z1083 87),(R (R Z5086 u14 14) u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1962,(R Z6568 u64 64),Z1962,Z1962⟩,⟨(R u113 Z2613 113),(R Z7299 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3820,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u90 Z1350 90),Z5390,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2086,Z6801,Z2086,Z2086⟩,⟨(R u120 Z2871 120),(R (R Z7397 u16 16) u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z599,(R (R Z4164 u14 14) u78 78),Z599,Z599⟩,⟨(R u90 Z1558 90),(R Z6037 u16 16),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u43 Z2251 43),(R Z6926 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3141 109),Z7593,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3394,Z7827,(R u65 Z71 65)⟩,⟨(R u87 Z969 87),Z4936,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u107 Z1828 107),Z6364,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2499 49),(R Z7073 u30 30),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3656,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1186 87),(R (R Z5156 u14 14) u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1986,(R (R Z6600 u30 30) u64 64),Z1986,Z1986⟩,⟨(R u120 Z2673 120),(R Z7326 u16 16),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z403 u88 88),Z3868,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u91 Z1395 91),Z5742,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2155,(R Z6847 u64 64),Z2155,Z2155⟩,⟨(R u113 Z2921 113),(R Z7429 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z618,Z4280,Z618,Z618⟩,⟨(R u91 (R u87 Z1609 87) 91),(R Z6124 u88 88),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u45 Z2310 45),Z6946,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3195,(R Z7647 u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z139,Z3462,Z139,Z139⟩,⟨Z997,Z5019,Z997,Z997⟩,⟨Z1866,Z6430,Z1866,Z1866⟩,⟨(R u113 Z2521 113),(R Z7138 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3708,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u22 Z1215 22),(R (R Z5178 u14 14) u78 78),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2020,(R Z6719 u88 88),Z2020,Z2020⟩,⟨Z2751,(R (R Z7344 u16 16) u30 30),Z2751,Z2751⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z3980 u14 14) u78 78),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u91 (R u90 Z1441 90) 91),Z5769,(R u91 (R u90 Z1441 90) 91),(R u91 (R u90 Z1441 90) 91)⟩,⟨(R u43 Z2216 43),(R Z6883 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u90 Z2990 90),Z7464,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z750,Z4600,Z750,Z750⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6218,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2327 109),Z6968,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3226,(R Z7670 u88 88),Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z3304 120),Z7763,(R u65 Z26 65)⟩,⟨Z823,(R (R Z4763 u14 14) u78 78),Z823,Z823⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6296,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7002 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z178,Z3550,Z178,Z178⟩,⟨Z1030,(R (R Z5066 u14 14) u78 78),Z1030,Z1030⟩,⟨(R u109 Z1918 109),(R Z6532 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2557 113),(R Z7232 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z353,Z3769,Z353,Z353⟩,⟨(R u90 Z1338 90),Z5371,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2073 u56 56),(R Z6775 u16 16),(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨(R u120 Z2816 120),(R (R Z7376 u16 16) u64 64),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R Z4125 u14 14) u78 78),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1507,(R Z5984 u88 88),Z1507,Z1507⟩,⟨(R u107 Z2239 107),Z6913,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7553,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3351,(R Z7788 u30 30),(R u1 Z43 1)⟩,⟨(R Z907 u26 26),(R (R Z4904 u14 14) u78 78),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1778,Z6332,Z1778,Z1778⟩,⟨Z2482,Z7032,Z2482,Z2482⟩⟩,⟨⟨Z194,Z3619,Z194,Z194⟩,⟨(R u22 Z1096 22),(R (R Z5140 u14 14) u78 78),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1970,(R Z6578 u30 30),Z1970,Z1970⟩,⟨Z2626,(R (R Z7306 u16 16) u64 64),Z2626,Z2626⟩⟩,⟨⟨Z380,Z3830,Z380,Z380⟩,⟨(R u90 Z1354 90),Z5410,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2090,Z6812,Z2090,Z2090⟩,⟨(R u120 Z2878 120),Z7406,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z605,(R (R Z4172 u14 14) u78 78),Z605,Z605⟩,⟨Z1576,Z6052,Z1576,Z1576⟩,⟨(R u107 Z2272 107),(R Z6930 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3150 109),(R Z7600 u30 30),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3412,(R Z7842 u64 64),(R u1 Z99 1)⟩,⟨(R u91 (R u87 Z979 87) 91),Z4946,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1847,Z6394,Z1847,Z1847⟩,⟨(R u113 Z2508 113),(R Z7095 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3675,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u87 Z1190 87),(R (R Z5160 u14 14) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1990,Z6648,Z1990,Z1990⟩,⟨(R u49 Z2694 49),(R Z7330 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z417 1),Z3876,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1408 91),Z5753,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2178,(R Z6852 u30 30),Z2178,Z2178⟩,⟨(R u113 Z2937 113),(R Z7444 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z657 109),Z4520,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1613 87),Z6140,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2314 109),Z6952,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3199,(R (R Z7651 u64 64) u88 88),Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z158,Z3467,Z158,Z158⟩,⟨Z1001,Z5023,Z1001,Z1001⟩,⟨Z1875,Z6442,Z1875,Z1875⟩,⟨(R u49 Z2525 49),Z7152,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z328,Z3718,Z328,Z328⟩,⟨(R (R Z1275 u26 26) u27 27),(R (R Z5186 u14 14) u78 78),(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,⟨Z2044,Z6727,Z2044,Z2044⟩,⟨(R u120 Z2762 120),(R (R Z7353 u16 16) u30 30),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z500,Z4032,Z500,Z500⟩,⟨(R u91 Z1447 91),Z5778,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u43 Z2222 43),Z6887,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2999,(R Z7489 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z755,Z4674,Z755,Z755⟩,⟨Z1657,(R Z6242 u16 16),Z1657,Z1657⟩,⟨(R u45 Z2331 45),(R (R Z6973 u30 30) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3236 u64 64),(R Z7682 u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39839 ok39839)
