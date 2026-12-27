import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s41193 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 828755800662409258) (lf 57349)) (node (lf 3959676955) (lf 684626310076760080) (lf 3959676955) (lf 3959676955)) (node (lf 1564735) (lf 100066161770526) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 9298167929425630068808) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 40134926016521) (lf 3178869) (lf 101166210285606) (lf 40134926016521)) (node (lf 1368103) (lf 918813493921579024) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 900812289283194920) (lf 44535120453701) (lf 44535120453701)) (node (lf 110016824868412175078228012) (lf 122606687469606) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 43431850270731) (lf 13086752796) (lf 16375513196) (lf 43431850270731)) (node (lf 63225878470707) (lf 7822239225953552613400) (lf 63225878470707) (lf 63225878470707)) (node (lf 44535523156041) (lf 116560715481146) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389615731) (lf 6789203534629336137736) (lf 8389615731) (lf 8389615731))) (node (node (lf 117110136316053) (lf 16912769148) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669491) (lf 15033171996) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288921) (lf 900819985864589366) (lf 6510288921) (lf 6510288921)) (node (lf 3457297) (lf 9395896332) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597579) (lf 3457357) (lf 1310800) (lf 1597579)) (node (lf 10551960982613777399822) (lf 79169132396560) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 139650796044470) (lf 6863008537417445982238) (lf 139650796044470) (lf 139650796044470)) (node (lf 1892547) (lf 855758701561626632) (lf 1892547) (lf 1892547))) (node (node (lf 110512261177481) (lf 3416479) (lf 104465013653546) (lf 110512261177481)) (node (lf 31338833174537) (lf 756688302966538264) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514207752328) (lf 9298113868637915480104) (lf 110514207752328) (lf 110514207752328)) (node (lf 16577880243) (lf 1728616) (lf 16577880243) (lf 16577880243))) (node (node (lf 927828394321764486) (lf 11275624488) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8929043885775664726162) (lf 1143997876692058136) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1990867) (lf 116561923440716) (lf 1990867) (lf 1990867)) (node (lf 2072701) (lf 134149546344456) (lf 2072701) (lf 2072701))) (node (node (lf 3691175943) (lf 954870335600754742) (lf 3691175943) (lf 3691175943)) (node (lf 9076653869361651826838) (lf 954863182198259740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007691) (lf 9371954895824997842998) (lf 1007691) (lf 1007691)) (node (lf 3391773) (lf 828750301896310798) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 134151156957292) (lf 10000343173)) (node (lf 123705863954577) (lf 8264898028930557345808) (lf 123705863954577) (lf 123705863954577)) (node (lf 1613893) (lf 9371846796239801221150) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 116009215311886) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403045515) (lf 878300893047848976) (lf 107764488110136) (lf 10403045515)) (node (lf 12416524425) (lf 9371657641756916432920) (lf 12416524425) (lf 12416524425)) (node (lf 8634004080183119200394) (lf 7527172396562072010796) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104664576181) (lf 630578721601978376) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731956873) (lf 1008898681950724136) (lf 9731956873) (lf 9731956873)) (node (lf 11363716797751741415444) (lf 86865713807388) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9003002017000365523092) (lf 7527091336166825705524) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114816703) (lf 639588118269378572) (lf 17114816703) (lf 17114816703))) (node (node (lf 10330573011789929414664) (lf 109964249595968) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3825639449) (lf 138546787123228) (lf 3825639449) (lf 3825639449)) (node (lf 1663131) (lf 8265096210403906191418) (lf 1663131) (lf 1663131)) (node (lf 3162407) (lf 78072708202510) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3228009) (lf 104464611000356) (lf 9597689991)) (node (lf 29140078370853) (lf 7379508356586416799760) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377182341) (lf 139649252048936) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047028777) (lf 14966587472) (lf 7047028777) (lf 7047028777))) (node (node (lf 81000834017446539126980612) (lf 918841536568459288) (lf 1098979471933669432) (lf 81000834017446539126980612)) (node (lf 59926403964941) (lf 113259898847256) (lf 59926403964941) (lf 59926403964941)) (node (lf 120960038027460) (lf 116560312827956) (lf 120960038027460) (lf 120960038027460)) (node (lf 8523800631) (lf 6125057697579801018376) (lf 8523800631) (lf 8523800631))) (node (node (lf 46731190509587) (lf 524323) (lf 46731190509587) (lf 46731190509587)) (node (lf 1098979476296204436) (lf 1008898681950502940) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 2023635) (lf 1144013269854847028) (lf 2023635) (lf 2023635)) (node (lf 3326211) (lf 91268860657676) (lf 3326211) (lf 3326211))) (node (node (lf 119307817394313) (lf 927853686511222860) (lf 119307817394313) (lf 119307817394313)) (node (lf 11585104751532957909018) (lf 1008922871206674460) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16980386013) (lf 1144026463994478656) (lf 16980386013) (lf 16980386013)) (node (lf 3391797) (lf 9932767252) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 11946688562) (lf 77978150488493595035746308)) (node (lf 12550627475) (lf 6715299469142098378768) (lf 12550627475) (lf 12550627475)) (node (lf 35738356211743) (lf 112160789856286) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272225) (lf 9371954907919625748556) (lf 15101272225) (lf 15101272225))) (node (node (lf 79791760605869320014209030) (lf 3252619) (lf 11140726822) (lf 79791760605869320014209030)) (node (lf 100616656707719) (lf 1134986279256588304) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120437257) (lf 1008898681950699560) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503584176538450182222) (lf 14161428530) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 9961593089371192508422) (lf 116561319460892) (lf 1098986069003452484) (lf 9961593089371192508422)) (node (lf 92487031319405306755432466) (lf 837753097870065688) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535523123217) (lf 13422362688) (lf 44535523123217) (lf 44535523123217)) (node (lf 8523833451) (lf 7010591485112017682440) (lf 8523833451) (lf 8523833451))) (node (node (lf 954862087250813074) (lf 17047249022) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101717107859607) (lf 837768490630152220) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 1008906378532094006) (lf 15101272277) (lf 15101272277)) (node (lf 3227925) (lf 134149814779916) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3211601) (lf 16375873652) (lf 1089541)) (node (lf 88521357582479) (lf 1134986279256293392) (lf 88521357582479) (lf 88521357582479)) (node (lf 175926223028280) (lf 9371765731446508404766) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925283) (lf 1004393985764278284) (lf 1925283) (lf 1925283))) (node (node (lf 7379454313395251101828) (lf 3359103) (lf 11409408042) (lf 7379454313395251101828)) (node (lf 57728185999397) (lf 837753097467166744) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663051) (lf 98967589650476) (lf 1663051) (lf 1663051)) (node (lf 8389566579) (lf 16376291444) (lf 8389566579) (lf 8389566579))) (node (node (lf 44531361898509) (lf 810740296400142376) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638579237) (lf 9371846792941266337816) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632900) (lf 116562057658446) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1711436586065756252) (lf 882780299124572168) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10268893319) (lf 1135014320695902262) (lf 10268893319) (lf 10268893319)) (node (lf 31339772813353) (lf 102258876825628) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827037) (lf 927843783054721082) (lf 1827037) (lf 1827037)) (node (lf 3522845) (lf 87970460565518) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 747687703466000420) (lf 11074117765)) (node (lf 123156108132496) (lf 98965710602256) (lf 123156108132496) (lf 123156108132496)) (node (lf 46734412128261) (lf 9371954882630858309662) (lf 46734412128261) (lf 46734412128261)) (node (lf 134155788124324) (lf 122605076611086) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 13624500363) (lf 79169334018064) (lf 12348932152) (lf 13624500363)) (node (lf 10994736881380117200906) (lf 756688304577249304) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 42336231399437) (lf 7822338316140471222316) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104664330421) (lf 6124958618387998687240) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10805715085) (lf 13087637548) (lf 10805715085) (lf 10805715085)) (node (lf 99517816152213) (lf 1008893184392282140) (lf 99517816152213) (lf 99517816152213)) (node (lf 974931) (lf 9371765743541136310324) (lf 974931) (lf 974931)) (node (lf 17114833121) (lf 801728703997820940) (lf 17114833121) (lf 17114833121))) (node (node (lf 10330573028832560971784) (lf 116559171977280) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3825541145) (lf 1008916274136809500) (lf 3825541145) (lf 3825541145)) (node (lf 6510321749) (lf 9371954898024021098554) (lf 6510321749) (lf 6510321749)) (node (lf 3326247) (lf 87970863218708) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134610055) (lf 3195245) (lf 11006738468) (lf 10134610055)) (node (lf 88255274414891845003001860) (lf 9371756716550672252944) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172895966150788) (lf 7822230227550390878248) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315742795) (lf 1004393987374891044) (lf 7315742795) (lf 7315742795))) (node (node (lf 112711552835723) (lf 1144021517937393688) (lf 12751585342) (lf 112711552835723)) (node (lf 95119232770189) (lf 139648178307096) (lf 95119232770189) (lf 95119232770189)) (node (lf 990904631520952460) (lf 102266795671606) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114783927) (lf 738665112659066888) (lf 17114783927) (lf 17114783927))) (node (node (lf 46732801155093) (lf 13423370312) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638441930775) (lf 900814488306286620) (lf 34638441930775) (lf 34638441930775)) (node (lf 1826967) (lf 9298059832039456702516) (lf 1826967) (lf 1826967)) (node (lf 3211529) (lf 93467883945996) (lf 3211529) (lf 3211529))) (node (node (lf 7969714099905612644488) (lf 1144026468625399884) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015911276699) (lf 1144037459110920220) (lf 105015911276699) (lf 105015911276699)) (node (lf 1135030266232471756) (lf 1144027563506122816) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3359031) (lf 828752502127525924) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 855785095008075832) (lf 1335429)) (node (lf 10478164980977407000588) (lf 9297843639466133225488) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823216705591) (lf 139648580960286) (lf 69823216705591) (lf 69823216705591)) (node (lf 106994141370981130044981282) (lf 9371954912317672259668) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92919001325703) (lf 3449251) (lf 855775195645329446) (lf 92919001325703)) (node (lf 819747502366670982) (lf 9371846788543219826704) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 99135164195684672269221896) (lf 8265042157312772997160) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1648386740300070990) (lf 1004407182856798264) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 113809185431687) (lf 139651063988252) (lf 134148204118096) (lf 113809185431687)) (node (lf 133602945179827) (lf 9297996766251510611992) (lf 133602945179827) (lf 133602945179827)) (node (lf 53331750395921) (lf 15033172032) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980599019) (lf 828737105609293832) (lf 16980599019) (lf 16980599019))) (node (node (lf 1677910035) (lf 954862082686615587) (lf 1677910035) (lf 1677910035)) (node (lf 135802505322675) (lf 954862082686615580) (lf 135802505322675) (lf 135802505322675)) (node (lf 15101272217) (lf 8265042165009354391606) (lf 15101272217) (lf 15101272217)) (node (lf 3211543) (lf 1098955282677628940) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 104464342958142) (lf 4630585349)) (node (lf 105014032031887) (lf 711647910256951312) (lf 105014032031887) (lf 105014032031887)) (node (lf 175926223028280) (lf 9297996769550045495326) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876069) (lf 950363984375562252) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 3473791) (lf 1098971775352291370) (lf 1138699)) (node (lf 11342766245) (lf 954846689523630104) (lf 11342766245) (lf 11342766245)) (node (lf 7181295691) (lf 109962706092076) (lf 7181295691) (lf 7181295691)) (node (lf 8389566549) (lf 116011630723140) (lf 8389566549) (lf 8389566549))) (node (node (lf 10035389073414974177288) (lf 92369916002344) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64324987412517) (lf 9298167903037351002136) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307415701) (lf 123159530176596) (lf 119311307415701) (lf 119311307415701)) (node (lf 16980549853) (lf 1098953083654373384) (lf 16980549853) (lf 16980549853))) (node (node (lf 10671546503) (lf 107214866481210) (lf 10671546503) (lf 10671546503)) (node (lf 35737953558553) (lf 1008908577555300380) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810587) (lf 1144016568389730362) (lf 1810587) (lf 1810587)) (node (lf 3490079) (lf 93468018163726) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 93469494558756) (lf 13221798021)) (node (lf 319523) (lf 109960827043856) (lf 319523) (lf 319523)) (node (lf 117111747322053) (lf 100066832859176) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 122606687879206) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740957888523) (lf 107212584484888) (lf 882806689014251576) (lf 24740957888523)) (node (lf 837764100167843978) (lf 8264916047727113371672) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 59928820162573) (lf 8265096202707324796972) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135041812513849524) (lf 738678308946083848) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 3422724115) (lf 1144021519279570988) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025317) (lf 810740295393411100) (lf 134702591025317) (lf 134702591025317)) (node (lf 974871) (lf 9297996781644673400884) (lf 974871) (lf 974871)) (node (lf 3162371) (lf 87970326347788) (lf 3162371) (lf 3162371))) (node (node (lf 101715631349911) (lf 138549404860480) (lf 101715631349911) (lf 101715631349911)) (node (lf 101717107875993) (lf 954875276826345500) (lf 101717107875993) (lf 101717107875993)) (node (lf 6241820749) (lf 954873077803057216) (lf 6241820749) (lf 6241820749)) (node (lf 3244331) (lf 93468420816916) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13356032135) (lf 3162479) (lf 90166933454884) (lf 13356032135)) (node (lf 125906229469349) (lf 8264961079325340647440) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893181639) (lf 819747495453573160) (lf 13893181639) (lf 13893181639)) (node (lf 15772246187) (lf 14966620196) (lf 15772246187) (lf 15772246187))) (node (node (lf 774698310208405636) (lf 1597468) (lf 13154222148) (lf 774698310208405636)) (node (lf 1417385) (lf 7379508360984463310872) (lf 1417385) (lf 1417385)) (node (lf 100949364644900102929465414) (lf 113261912113206) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1693418338862825560) (lf 6789149491433807593480) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 83417800140907063963435012) (lf 14228414548) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638307581975) (lf 12080021532) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002143725928598) (lf 9371900851529957670964) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3244301) (lf 101164465455116) (lf 3244301) (lf 3244301))) (node (node (lf 7969822190145161560200) (lf 1135023662652096547) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 102816351084699) (lf 756691603112132638) (lf 102816351084699) (lf 102816351084699)) (node (lf 778271) (lf 1135030259721961536) (lf 778271) (lf 778271)) (node (lf 3277113) (lf 90170691747876) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 101165808074808) (lf 1335431)) (node (lf 1279072873654419468) (lf 9663905808) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 140200551866551) (lf 7822230222052832739358) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876163) (lf 1004392885984198664) (lf 1876163) (lf 1876163))) (node (node (lf 92919001325701) (lf 3187075) (lf 91266847932454) (lf 92919001325701)) (node (lf 1384489) (lf 9298167898639304491024) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 8265060171711282511912) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577896691) (lf 14161576004) (lf 16577896691) (lf 16577896691))) (node (node (lf 711647915559436422) (lf 1144001175226703902) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 102816619585683) (lf 927825091357048856) (lf 102816619585683) (lf 102816619585683)) (node (lf 696403) (lf 116561655005256) (lf 696403) (lf 696403)) (node (lf 17114816699) (lf 9127460872) (lf 17114816699) (lf 17114816699))) (node (node (lf 2080563219) (lf 1144021519816441908) (lf 2080563219) (lf 2080563219)) (node (lf 7010591510958326464662) (lf 837769590141796380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007709) (lf 8265096208204882935862) (lf 1007709) (lf 1007709)) (node (lf 3473689) (lf 1098955282677858316) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 10738303056) (lf 2483200005)) (node (lf 8191210140627843072142) (lf 756683906530738192) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 581699) (lf 954849988058808350) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 122604942589964) (lf 7047258149) (lf 7047258149))) (node (node (lf 9597722763) (lf 107212047613968) (lf 11946033202) (lf 9597722763)) (node (lf 11342766217) (lf 86871619387416) (lf 11342766217) (lf 11342766217)) (node (lf 13758980235) (lf 138550008840236) (lf 13758980235) (lf 13758980235)) (node (lf 7852433461) (lf 14966177896) (lf 7852433461) (lf 7852433461))) (node (node (lf 79724190736521) (lf 918826688061136936) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864341) (lf 10603446300) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406084) (lf 139653010145376) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 14093884496544902398014) (lf 1098953083654602760) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 31337759301653) (lf 1135014320964337722) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953542185) (lf 112155286831132) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728715) (lf 9371846811632964010042) (lf 1728715) (lf 1728715)) (node (lf 3227941) (lf 9530114062) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 7010591500505180471332) (lf 2617319431)) (node (lf 1368227) (lf 138548129792016) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 112161460944936) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274569) (lf 1826976) (lf 7047274569) (lf 7047274569))) (node (node (lf 42333143965709) (lf 878304192119652376) (lf 1098979471933440056) (lf 42333143965709)) (node (lf 1053944578863022218) (lf 102264782405656) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344827939109294114947084) (lf 102266661453876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2023543) (lf 855771899257929736) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 12482723875) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319140) (lf 900812289282998300) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777863) (lf 927840484519837748) (lf 1777863) (lf 1777863)) (node (lf 3260675) (lf 738667310071709708) (lf 3260675) (lf 3260675))) (node (node (lf 119307817394325) (lf 918844288233209928) (lf 119307817394325) (lf 119307817394325)) (node (lf 101717040758936) (lf 954876376337989660) (lf 101717040758936) (lf 101717040758936)) (node (lf 6241755165) (lf 927853678659469376) (lf 6241755165) (lf 6241755165)) (node (lf 3195187) (lf 7010591491709087449108) (lf 3195187) (lf 3195187)))) (node (node (node (lf 22541129293831) (lf 3342703) (lf 1098968476817391652) (lf 22541129293831)) (node (lf 8412526040113757855906) (lf 8264979093723850162192) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13893165191) (lf 9371765736944066543656) (lf 13893165191) (lf 13893165191)) (node (lf 68726792233005) (lf 122606553251876) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891447050372) (lf 107214866432028) (lf 16375513168) (lf 918828891447050372)) (node (lf 1466419) (lf 9297969744653746339864) (lf 1466419) (lf 1466419)) (node (lf 999912930287337614) (lf 139650191573046) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1693418338057388088) (lf 747672312316477448) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 117108257235091) (lf 15033720928) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407757334) (lf 13422362652) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729173) (lf 837769590544482358) (lf 729173) (lf 729173)) (node (lf 3326223) (lf 828739304498331660) (lf 3326223) (lf 3326223))) (node (node (lf 1946378251) (lf 1135030259721961539) (lf 1946378251) (lf 1946378251)) (node (lf 1126004372998078618) (lf 94568603549726) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826975) (lf 9298077857433082495048) (lf 1826975) (lf 1826975)) (node (lf 3506491) (lf 855775199403425830) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90117) (lf 3473729) (lf 11409817642) (lf 90117)) (node (lf 10671579283) (lf 5829855753602429288464) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244535) (lf 102265185058846) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457348688) (lf 9371954905720602493000) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 40134926082057) (lf 3228021) (lf 7010591501604692099110) (lf 40134926082057)) (node (lf 10847144912192706764834) (lf 927820693310537744) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 57729259987013) (lf 918826688061112360) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788191944442740780) (lf 14161362986) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 43432789811215) (lf 109964249595932) (lf 882809985938522174) (lf 43432789811215)) (node (lf 92484965266054652776169490) (lf 8264961083723387158552) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53331750412365) (lf 123157785346106) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389615723) (lf 97865662087176) (lf 8389615723) (lf 8389615723))) (node (node (lf 117110136283269) (lf 16912449603) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091751) (lf 16912449564) (lf 105015777091751) (lf 105015777091751)) (node (lf 729161) (lf 918834384642506806) (lf 729161) (lf 729161)) (node (lf 3490065) (lf 9396092940) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335443) (lf 3490125) (lf 1310824) (lf 1335443)) (node (lf 10551960982613777367054) (lf 900799095143366672) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1144019321196298398) (lf 819741997895434270) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1892515) (lf 122604674154504) (lf 1892515) (lf 1892515))) (node (node (lf 110512261243017) (lf 3441021) (lf 11409162282) (lf 110512261243017)) (node (lf 57728185999399) (lf 774702701744455704) (lf 57728185999399) (lf 57728185999399)) (node (lf 972888033719779464) (lf 9371900844932887904296) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16846315699) (lf 1826920) (lf 16846315699) (lf 16846315699))) (node (node (lf 927828394254614662) (lf 13087604776) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8929061900174174208146) (lf 7822320290746845429784) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728659) (lf 123158993305676) (lf 1728659) (lf 1728659)) (node (lf 68727732084845) (lf 7231979435594699227144) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 84022336846697872777953286) (lf 1008906378532012067) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 1008906378532012060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 614427) (lf 9372080996614564446262) (lf 614427) (lf 614427)) (node (lf 3440925) (lf 10738581518) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074084997) (lf 3490139) (lf 6789149506826970382372) (lf 11074084997)) (node (lf 123705863905425) (lf 9371702673355143708688) (lf 123705863905425) (lf 123705863905425)) (node (lf 46734412161093) (lf 9298077834343338311710) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 122606285078542) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476787339) (lf 878301992559493136) (lf 12348686392) (lf 11476787339)) (node (lf 828755251310133384) (lf 92369177608216) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1679437) (lf 7600959372857044434988) (lf 1679437) (lf 1679437)) (node (lf 134706483601589) (lf 9002641686692668473352) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10805715087) (lf 1008913530189774888) (lf 10805715087) (lf 10805715087)) (node (lf 101716973740197) (lf 900806791724777500) (lf 101716973740197) (lf 101716973740197)) (node (lf 729159) (lf 7822239241346715402292) (lf 729159) (lf 729159)) (node (lf 17114783935) (lf 639588120282644492) (lf 17114783935) (lf 17114783935))) (node (node (lf 10330573028832560988180) (lf 112161125400640) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953443865) (lf 139646432968732) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056347) (lf 9298113878533520130106) (lf 2056347) (lf 2056347)) (node (lf 3211559) (lf 1098956382189256718) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 107763145932836) (lf 10134560903)) (node (lf 88253503491431971867082756) (lf 7527082309176361648144) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7822338331541218279556) (lf 810740296198815784) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282128667113555558440) (lf 14966587500) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 81000834017453136398098442) (lf 954870333587488792) (lf 107764890763326) (lf 81000834017453136398098442)) (node (lf 59926403915789) (lf 116558433779736) (lf 59926403915789) (lf 59926403915789)) (node (lf 990904631520952460) (lf 123157382692916) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114783987) (lf 6789140484234552836104) (lf 17114783987) (lf 17114783987))) (node (node (lf 15944596496389) (lf 1335360) (lf 15944596496389) (lf 15944596496389)) (node (lf 1499191) (lf 1134999473395925020) (lf 1499191) (lf 1499191)) (node (lf 1728663) (lf 7527172400960118521908) (lf 1728663) (lf 1728663)) (node (lf 3350935) (lf 747674510937079820) (lf 3350935) (lf 3350935))) (node (node (lf 119309428072601) (lf 954875282128011340) (lf 119309428072601) (lf 119309428072601)) (node (lf 11585104751532957843482) (lf 1135023662652096540) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832804045) (lf 954876376337989696) (lf 14832804045) (lf 14832804045)) (node (lf 3424565) (lf 9932996628) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 855781796473192498) (lf 1106053)) (node (lf 12550627467) (lf 6862873421732043227152) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956087) (lf 116558836432926) (lf 69823350956087) (lf 69823350956087)) (node (lf 1013431976714764448) (lf 9298113889528636407886) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 79791760605869320014209028) (lf 3375481) (lf 11140923430) (lf 79791760605869320014209028)) (node (lf 127005875314855) (lf 1143993478645547024) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259970569) (lf 1134999473396121640) (lf 57729259970569) (lf 57729259970569)) (node (lf 1648386740300103782) (lf 122607492726834) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 87420906365067) (lf 123156241842204) (lf 7248609360) (lf 87420906365067)) (node (lf 92487031319406406267060242) (lf 7379535382582227583000) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 53331750412305) (lf 13690830912) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523833403) (lf 828737103596027912) (lf 8523833403) (lf 8523833403))) (node (node (lf 954862087049461892) (lf 878301994975412276) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669479) (lf 98960341893148) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368585) (lf 1135007169977516086) (lf 14564368585) (lf 14564368585)) (node (lf 3277077) (lf 882782498147827724) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3293521) (lf 104464342712382) (lf 872488965)) (node (lf 105014166282391) (lf 1143993478645252112) (lf 105014166282391) (lf 105014166282391)) (node (lf 175926223028280) (lf 837756396404949022) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990851) (lf 1004403881369075724) (lf 1990851) (lf 1990851))) (node (node (lf 7379454317793297612932) (lf 3383707) (lf 9002893906963499352106) (lf 7379454317793297612932)) (node (lf 57727112224777) (lf 83567178907672) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302231115) (lf 100067101294636) (lf 5302231115) (lf 5302231115)) (node (lf 7852679253) (lf 122608298033214) (lf 7852679253) (lf 7852679253))) (node (node (lf 44531361898505) (lf 878300894658461736) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638579221) (lf 8265096191712208519192) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762089264516544363790356) (lf 123159127523406) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1711436586065690716) (lf 882780300735184904) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 12282175639) (lf 1144014371850010678) (lf 12282175639) (lf 12282175639)) (node (lf 31339772813337) (lf 900822184887795740) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810643) (lf 954865381221597242) (lf 1810643) (lf 1810643)) (node (lf 3359007) (lf 87970460581902) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 747687705076613156) (lf 13221601413)) (node (lf 1008894837821472912) (lf 100065222246416) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 97926681079912863791333380) (lf 9372080983420424912926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 122605076856846) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 107212047908880) (lf 134152767569976) (lf 7453250302387237781643)) (node (lf 102815948431499) (lf 7379454317788934766616) (lf 102815948431499) (lf 102815948431499)) (node (lf 59928551710733) (lf 8265060173910305767468) (lf 59928551710733) (lf 59928551710733)) (node (lf 134705544077493) (lf 78074452492296) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10805715081) (lf 878301994438541356) (lf 10805715081) (lf 10805715081)) (node (lf 134702322573477) (lf 1134993975837704220) (lf 134702322573477) (lf 134702322573477)) (node (lf 679959) (lf 837768491032854580) (lf 679959) (lf 679959)) (node (lf 2089185) (lf 828750301762093068) (lf 2089185) (lf 2089185))) (node (node (lf 88520954929301) (lf 116561319460928) (lf 88520954929301) (lf 88520954929301)) (node (lf 94298575369917379513745432) (lf 1135017065582231580) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 6510321741) (lf 9372080998813587701818) (lf 6510321741) (lf 6510321741)) (node (lf 3457321) (lf 1098966279941685268) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 11006754852) (lf 11208351879)) (node (lf 88255274414894044026257412) (lf 6863008529720864587792) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 8264952085320225423400) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 1004400584444756004) (lf 7315742763) (lf 7315742763))) (node (node (lf 112709673787525) (lf 89620801110044) (lf 134153170223166) (lf 112709673787525)) (node (lf 11611185293) (lf 6715425574329711493144) (lf 11611185293) (lf 11611185293)) (node (lf 120960037978252) (lf 12214337590) (lf 120960037978252) (lf 120960037978252)) (node (lf 16577781943) (lf 738665113061720072) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004465157) (lf 13691805772) (lf 29139004465157) (lf 29139004465157)) (node (lf 34638307680295) (lf 918828887084204060) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023623) (lf 9371846808334429126708) (lf 2023623) (lf 2023623)) (node (lf 3293449) (lf 97865930522636) (lf 3293449) (lf 3293449))) (node (node (lf 7969822190145161576596) (lf 1008922871206674467) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 138001528610995) (lf 1144052852273938460) (lf 138001528610995) (lf 138001528610995)) (node (lf 794719) (lf 1008922871206674496) (lf 794719) (lf 794719)) (node (lf 3408183) (lf 11007164452) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 101165807829048) (lf 1597573)) (node (lf 1279072873654468628) (lf 9371630615761105649680) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 69823216705567) (lf 6715425577628246376478) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892581) (lf 9372081013107238862932) (lf 1892581) (lf 1892581))) (node (node (lf 110511187370119) (lf 3473785) (lf 9002893904764476096550) (lf 110511187370119)) (node (lf 1035927981128999074) (lf 9298077826646756917264) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 99135754527523827993837576) (lf 9298059825442386935848) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1990771) (lf 122607895412792) (lf 1990771) (lf 1990771))) (node (node (lf 113810124972175) (lf 10940039198) (lf 134148204101736) (lf 113810124972175)) (node (lf 102816485367955) (lf 9371783742546483036184) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750363153) (lf 16912449600) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980598971) (lf 9002839845076273135624) (lf 16980598971) (lf 16980598971))) (node (node (lf 2080579607) (lf 1008905279020367907) (lf 2080579607) (lf 2080579607)) (node (lf 100617327796375) (lf 1008905279020367900) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564270233) (lf 9371846809433940754486) (lf 14564270233) (lf 14564270233)) (node (lf 3375385) (lf 76973062553612) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409392645) (lf 3473749) (lf 107762877595716) (lf 1409392645)) (node (lf 8191075032088930599054) (lf 9371657637358869921808) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 21475369016) (lf 9371783745845017919518) (lf 21475369016) (lf 21475369016)) (node (lf 7315726437) (lf 1004407179904008204) (lf 7315726437) (lf 7315726437))) (node (node (lf 1006739467) (lf 3506559) (lf 101167015591986) (lf 1006739467)) (node (lf 101716168335525) (lf 1008889885857382424) (lf 101716168335525) (lf 101716168335525)) (node (lf 5302214667) (lf 112161729380396) (lf 5302214667) (lf 5302214667)) (node (lf 8389566517) (lf 116011630952516) (lf 8389566517) (lf 8389566517))) (node (node (lf 1225023080250851340) (lf 92363473551400) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 64324987412501) (lf 9371954879332323426328) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206597) (lf 138552693194836) (lf 134705007206597) (lf 134705007206597)) (node (lf 139105000128732) (lf 74774039298056) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 12282224791) (lf 954870335869190202) (lf 12282224791) (lf 12282224791)) (node (lf 4362543159) (lf 1135009369000722460) (lf 4362543159) (lf 4362543159)) (node (lf 1827019) (lf 7822320309438543102010) (lf 1827019) (lf 1827019)) (node (lf 3522847) (lf 97866064740366) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7231862348606289805445) (lf 3539297) (lf 97867541135396) (lf 7231862348606289805445)) (node (lf 352291) (lf 112159850332176) (lf 352291) (lf 352291)) (node (lf 125907840344261) (lf 102265856147496) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781927) (lf 1310803) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143932939) (lf 10939990040) (lf 101162049732664) (lf 42333143932939)) (node (lf 1053944578930204834) (lf 9371720692151699734552) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 59928551661581) (lf 9371900847131911159852) (lf 59928551661581) (lf 59928551661581)) (node (lf 1103514964915290292) (lf 801728703729385480) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10134659219) (lf 13087703092) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 819747494782369820) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038938879508502) (lf 9371783757939645825076) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3195139) (lf 1098966279404814348) (lf 3195139) (lf 3195139))) (node (node (lf 101715094462601) (lf 138551552344128) (lf 101715094462601) (lf 101715094462601)) (node (lf 101716973658265) (lf 1008918473160097820) (lf 101716973658265) (lf 101716973658265)) (node (lf 8389369941) (lf 1008916274136809536) (lf 8389369941) (lf 8389369941)) (node (lf 3309867) (lf 97866467393556) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7305658333200028598407) (lf 3211631) (lf 1098968476817162276) (lf 7305658333200028598407)) (node (lf 99517413499013) (lf 9297978747454954586128) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503794375) (lf 7379517376979811090472) (lf 15503794375) (lf 15503794375)) (node (lf 137454725709994) (lf 1004407181514620964) (lf 137454725709994) (lf 137454725709994))) (node (node (lf 918813498284261508) (lf 107214463729692) (lf 852048) (lf 918813498284261508)) (node (lf 1417361) (lf 7527082313574408159256) (lf 1417361) (lf 1417361)) (node (lf 100948774286038799349235726) (lf 116560447045686) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1693418338862825528) (lf 91268592222216) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 83418980840614172431630340) (lf 14227767363) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65425170161703) (lf 12214255644) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777753) (lf 9298167918430513791028) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 7231952416195958210572) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 1135023662652096579) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 7379454321087469649950) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 1144037459110920256) (lf 1843423) (lf 1843423)) (node (lf 3359035) (lf 90170691780644) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3539273) (lf 1098979474886524984) (lf 1597575)) (node (lf 1302559) (lf 810727101253779472) (lf 1302559) (lf 1302559)) (node (lf 140200551866527) (lf 8264952079822667284510) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876131) (lf 1004393985495842824) (lf 1876131) (lf 1876131))) (node (node (lf 110511187370117) (lf 3219847) (lf 1098969576329019430) (lf 110511187370117)) (node (lf 31338833174565) (lf 9371954874934276915216) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502109321) (lf 9298077839840896450600) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846332147) (lf 680016) (lf 16846332147) (lf 16846332147))) (node (node (lf 7600770206283894702214) (lf 1144003926154002462) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133603213631667) (lf 954846689523925016) (lf 133603213631667) (lf 133603213631667)) (node (lf 942163) (lf 123158724870216) (lf 942163) (lf 942163)) (node (lf 16846315707) (lf 9127657480) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691175955) (lf 100066497396790) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651925158) (lf 100059853537308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761883) (lf 9298113876334496874550) (lf 761883) (lf 761883)) (node (lf 3490073) (lf 1098955282677874700) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3408215) (lf 134151156957264) (lf 4630683653)) (node (lf 8191210140077751713934) (lf 7379454313390888255504) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 1008893184392560670) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 116007872856076) (lf 7852630117) (lf 7852630117))) (node (node (lf 10403029131) (lf 878294295977984016) (lf 11946262578) (lf 10403029131)) (node (lf 12416524453) (lf 6641539518842936737816) (lf 12416524453) (lf 12416524453)) (node (lf 15772278987) (lf 139649520484396) (lf 15772278987) (lf 15772278987)) (node (lf 68727329169461) (lf 6789032397843495747592) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88520417992845) (lf 918841537642201128) (lf 88520417992845) (lf 88520417992845)) (node (lf 64324987297813) (lf 810734797835190300) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117540287063797563540) (lf 139654889193596) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 14093884496544365527102) (lf 1098953083654619144) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 31337759301641) (lf 1144016570873266234) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953542169) (lf 113254932676636) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056403) (lf 8265060181606887161914) (lf 2056403) (lf 2056403)) (node (lf 3260709) (lf 9530310670) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1543626759) (lf 3342691) (lf 828752496758816804) (lf 1543626759)) (node (lf 1400995) (lf 139647641436176) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 116559507521576) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274537) (lf 116011228725310) (lf 7047274537) (lf 7047274537))) (node (node (lf 42334217707533) (lf 83567178965016) (lf 101162318364728) (lf 42334217707533)) (node (lf 1417261) (lf 10201071640) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 12080119860) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974963) (lf 87970057879560) (lf 974963) (lf 974963))) (node (node (lf 1220629) (lf 12483584058) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319124) (lf 918826688060915740) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 2023641) (lf 954862082686713908) (lf 2023641) (lf 2023641)) (node (lf 3285391) (lf 738667311682322444) (lf 3285391) (lf 3285391))) (node (node (lf 101715094446217) (lf 927851487487967304) (lf 101715094446217) (lf 101715094446217)) (node (lf 101716906541208) (lf 1008919572671741980) (lf 101716906541208) (lf 101716906541208)) (node (lf 8389369885) (lf 954875276826345536) (lf 8389369885) (lf 8389369885)) (node (lf 3227955) (lf 828743700665794580) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13745036271621) (lf 3482023) (lf 93469628776486) (lf 13745036271621)) (node (lf 8412490009117514285188) (lf 9297996761853464100880) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503777927) (lf 837761893963087912) (lf 15503777927) (lf 15503777927)) (node (lf 13429788191944845590604) (lf 14161330214) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 918828891648401540) (lf 4295254044) (lf 884840) (lf 918828891648401540)) (node (lf 32439284441139) (lf 9371756720948718764056) (lf 32439284441139) (lf 32439284441139)) (node (lf 122059683872910) (lf 12482773050) (lf 122059683872910) (lf 122059683872910)) (node (lf 1693417238545760312) (lf 6789167505832317108232) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 117110136283283) (lf 15033172035) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091763) (lf 13690830876) (lf 105015777091763) (lf 105015777091763)) (node (lf 5973385241) (lf 7379535399074901999670) (lf 5973385241) (lf 5973385241)) (node (lf 3375377) (lf 828739304632549388) (lf 3375377) (lf 3375377))) (node (node (lf 3959660571) (lf 1135030264486920288) (lf 3959660571) (lf 3959660571)) (node (lf 1126004372998013082) (lf 7379472335485979164702) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843297) (lf 8265096218100487585864) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 882796797167697958) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3506497) (lf 855777398426681386) (lf 90119)) (node (lf 10671579275) (lf 83572547584016) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244511) (lf 10603724830) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457315920) (lf 9372081006510169096264) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 79791760605864921497911300) (lf 3277173) (lf 828753596270444582) (lf 79791760605864921497911300)) (node (lf 10847144904496058220550) (lf 954842291477413904) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259986953) (lf 927833887450071080) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438324303) (lf 14966669354) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 43432789794827) (lf 112163272884252) (lf 882809987549134910) (lf 43432789794827)) (node (lf 92487031319406406334308386) (lf 9297978751853001097240) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 44535523155985) (lf 138550948364346) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389615675) (lf 801715507442368520) (lf 8389615675) (lf 8389615675))) (node (node (lf 810731505810817156) (lf 16913031292) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091735) (lf 17046683676) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973286937) (lf 927841584031465526) (lf 5973286937) (lf 5973286937)) (node (lf 3522833) (lf 9396125708) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597587) (lf 3359055) (lf 1310828) (lf 1597587)) (node (lf 88521357615247) (lf 918813493921284112) (lf 88521357615247) (lf 88521357615247)) (node (lf 139650796044446) (lf 7822239229252087496734) (lf 139650796044446) (lf 139650796044446)) (node (lf 1990891) (lf 1004380791624548364) (lf 1990891) (lf 1990891))) (node (node (lf 6198790635083801870468) (lf 3506557) (lf 11409358890) (lf 6198790635083801870468)) (node (lf 57727112241161) (lf 10200776728) (lf 57727112241161) (lf 57727112241161)) (node (lf 118760746303624) (lf 9298167911833444024360) (lf 118760746303624) (lf 118760746303624)) (node (lf 9224480056519836713138) (lf 1728620) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 810740295393411107) (lf 1187857) (lf 1187857)) (node (lf 8929061901273685835922) (lf 8265042148516679974936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1744981) (lf 138552156323916) (lf 1744981) (lf 1744981)) (node (lf 14020088513050675347548) (lf 855758701360300040) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10268893331) (lf 1008906378532118582) (lf 10268893331) (lf 10268893331)) (node (lf 1515577) (lf 1135007169977434140) (lf 1515577) (lf 1515577)) (node (lf 1007643) (lf 900822184887844922) (lf 1007643) (lf 1007643)) (node (lf 3473693) (lf 855771899660582926) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 91270471270436) (lf 13221568645)) (node (lf 88521290481808) (lf 94567664025616) (lf 88521290481808) (lf 88521290481808)) (node (lf 55531042054213) (lf 9298113863140357341214) (lf 55531042054213) (lf 55531042054213)) (node (lf 16443547813) (lf 14161133582) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624270987) (lf 79169132453904) (lf 12348883000) (lf 13624270987)) (node (lf 10994736873683535806474) (lf 6641584554839210524696) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 59928820162635) (lf 8265042159511796252716) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104664461525) (lf 720654014831771656) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88520417976457) (lf 1144021519011135528) (lf 88520417976457) (lf 88520417976457)) (node (lf 101716973740181) (lf 918821190502694940) (lf 101716973740181) (lf 101716973740181)) (node (lf 974937) (lf 8264961099116549947444) (lf 974937) (lf 974937)) (node (lf 1148555360443547838) (lf 81373255860236) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 84628054252196339615170568) (lf 112163272884288) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362543145) (lf 918844280247222300) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956932425629850) (lf 9371900854828492554298) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227943) (lf 828750302298963988) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208302727) (lf 3342697) (lf 11006509092) (lf 11208302727)) (node (lf 88255274414894044227608610) (lf 8264952072126085890064) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8412634141899923931268) (lf 7379508369780556333096) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 14966587502) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017453136398098436) (lf 1008913529116033048) (lf 12751339582) (lf 81000834017453136398098436)) (node (lf 11611234469) (lf 123155503644696) (lf 11611234469) (lf 11611234469)) (node (lf 112713499443340) (lf 138550545711156) (lf 112713499443340) (lf 112713499443340)) (node (lf 16577880247) (lf 90169080578056) (lf 16577880247) (lf 16577880247))) (node (node (lf 29139004497941) (lf 548928) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772796967) (lf 1144006672784883740) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827015) (lf 7822320306140008218676) (lf 1827015) (lf 1827015)) (node (lf 3547567) (lf 9002758782482003574796) (lf 3547567) (lf 3547567))) (node (node (lf 119309428007049) (lf 954875284275494988) (lf 119309428007049) (lf 119309428007049)) (node (lf 11585104749883086422042) (lf 1144030862041055260) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16980353237) (lf 1008919572671742016) (lf 16980353237) (lf 16980353237)) (node (lf 3506485) (lf 134150351650836) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 97867273175090) (lf 1138821)) (node (lf 837756402512576650) (lf 684626312492679184) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823350956063) (lf 123155906297886) (lf 69823350956063) (lf 69823350956063)) (node (lf 876645) (lf 9372081009808703979598) (lf 876645) (lf 876645))) (node (node (lf 84122371432583) (lf 3408249) (lf 11140956198) (lf 84122371432583)) (node (lf 127004935774343) (lf 7527172381168909221904) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729796874249) (lf 1144006672785080360) (lf 57729796874249) (lf 57729796874249)) (node (lf 1648378493627318350) (lf 14161477688) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 113809185431691) (lf 123158389325852) (lf 7382827088) (lf 113809185431691)) (node (lf 102816619602099) (lf 7822257240352062128152) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750395977) (lf 13825065024) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114833147) (lf 828737105206640648) (lf 17114833147) (lf 17114833147))) (node (node (lf 954862087250813060) (lf 98966985769012) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015642841255) (lf 900818886352863260) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368537) (lf 1144014369366474806) (lf 14564368537) (lf 14564368537)) (node (lf 3293461) (lf 76972793921548) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409359877) (lf 3375445) (lf 104464342908990) (lf 1409359877)) (node (lf 105014166282383) (lf 86871082516496) (lf 105014166282383) (lf 105014166282383)) (node (lf 175926223028280) (lf 7822257243650597011486) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990819) (lf 14161117196) (lf 1990819) (lf 1990819))) (node (node (lf 7379454317793767399558) (lf 3408255) (lf 93465468338218) (lf 7379454317793767399558)) (node (lf 57728185999369) (lf 900803493189877784) (lf 57728185999369) (lf 57728185999369)) (node (lf 7181279307) (lf 102266124582956) (lf 7181279307) (lf 7181279307)) (node (lf 7852679221) (lf 122608298065982) (lf 7852679221) (lf 7852679221))) (node (node (lf 44531361882121) (lf 878301994170105896) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864371) (lf 9298113859841822457880) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632852) (lf 138552290541646) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1711436585663037532) (lf 9002893888271801679880) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10671546515) (lf 1144021519950659638) (lf 10671546515) (lf 10671546515)) (node (lf 3825655861) (lf 918836583665713180) (lf 3825655861) (lf 3825655861)) (node (lf 1810635) (lf 1008908577555349562) (lf 1810635) (lf 1810635)) (node (lf 3408159) (lf 90169483231246) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074183301) (lf 3473761) (lf 747687705479266340) (lf 11074183301)) (node (lf 123156108083344) (lf 102264245534736) (lf 123156108083344) (lf 123156108083344)) (node (lf 97926681115941660810297348) (lf 94569274638376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 14161182740) (lf 7449944167) (lf 7449944167))) (node (node (lf 1155085) (lf 1135014318145765392) (lf 855785091249979448) (lf 1155085)) (node (lf 129205167038635) (lf 94568200896536) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928820162629) (lf 8265069181109560524844) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135041812513980628) (lf 639585920856735752) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 720655664502898824) (lf 900827139401121836) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702322573461) (lf 1144001175226662940) (lf 134702322573461) (lf 134702322573461)) (node (lf 974919) (lf 7379535397975390371892) (lf 974919) (lf 974919)) (node (lf 2072801) (lf 10738565132) (lf 2072801) (lf 2072801))) (node (node (lf 84122774184073) (lf 123156241842240) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974313) (lf 1144024264971190300) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389402717) (lf 918844280247222336) (lf 8389402717) (lf 8389402717)) (node (lf 3162411) (lf 90169885884436) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 134151425392676) (lf 13355835527)) (node (lf 99517413531813) (lf 819734301314039824) (lf 99517413531813) (lf 99517413531813)) (node (lf 5302198343) (lf 9371756729744811786280) (lf 5302198343) (lf 5302198343)) (node (lf 7449960491) (lf 1004403882979688484) (lf 7449960491) (lf 7449960491))) (node (node (lf 112711552868493) (lf 92369915805724) (lf 13153992772) (lf 112711552868493)) (node (lf 95119165653132) (lf 6862999526919656341528) (lf 95119165653132) (lf 95119165653132)) (node (lf 1695823) (lf 109963377180726) (lf 1695823) (lf 1695823)) (node (lf 1144050111280365750) (lf 9002749773083725561864) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 46731190509573) (lf 13826023502) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638307680279) (lf 1008900880973791260) (lf 34638307680279) (lf 34638307680279)) (node (lf 1630359) (lf 8265096207105371308084) (lf 1630359) (lf 1630359)) (node (lf 3326217) (lf 801717704855011340) (lf 3326217) (lf 3326217))) (node (node (lf 7969822186296669536392) (lf 1008922871206674499) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015911211163) (lf 92369580261406) (lf 105015911211163) (lf 105015911211163)) (node (lf 778319) (lf 1135023662652096576) (lf 778319) (lf 778319)) (node (lf 3424567) (lf 855774099891798052) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3375433) (lf 101165808025656) (lf 1138823)) (node (lf 1279072873654468620) (lf 711647907975233552) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 69823216672799) (lf 6862999530218191224862) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925349) (lf 9372081019704308629600) (lf 1925349) (lf 1925349))) (node (node (lf 110512261111943) (lf 3506553) (lf 91266445082662) (lf 110512261111943)) (node (lf 1035920284480454790) (lf 9371864802941729341456) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135754527527676485877768) (lf 9371846801737359360040) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852679219) (lf 122607895429176) (lf 7852679219) (lf 7852679219))) (node (node (lf 113810124955787) (lf 13087522846) (lf 134148204118124) (lf 113810124955787)) (node (lf 133603213615283) (lf 900803493190172696) (lf 133603213615283) (lf 133603213615283)) (node (lf 12396576851988690042896) (lf 17046683712) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114816755) (lf 104462731952136) (lf 17114816755) (lf 17114816755))) (node (node (lf 1677910023) (lf 1008905279020490804) (lf 1677910023) (lf 1677910023)) (node (lf 105015642742935) (lf 1135006070465789980) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008925627771322520) (lf 8265060179407863906358) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3408153) (lf 76973196771340) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483134469) (lf 3490133) (lf 1098986071956291652) (lf 2483134469)) (node (lf 8191210140627843104918) (lf 92368640737296) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1597507) (lf 900806791725056030) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 1004410478438940684) (lf 7852597349) (lf 7852597349))) (node (node (lf 2885787659) (lf 3539327) (lf 828760193340211250) (lf 2885787659)) (node (lf 92919941079177) (lf 1134990677302804504) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893214411) (lf 116559775957036) (lf 13893214411) (lf 13893214411)) (node (lf 7852564565) (lf 14160855120) (lf 7852564565) (lf 7852564565))) (node (node (lf 1225023080250851336) (lf 107213658521640) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 31339638464533) (lf 9372080980121890029592) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206549) (lf 139652204838996) (lf 134705007206549) (lf 134705007206549)) (node (lf 2089087) (lf 74774173515784) (lf 2089087) (lf 2089087))) (node (node (lf 12282159239) (lf 1008908582051905594) (lf 12282159239) (lf 12282159239)) (node (lf 3825655849) (lf 1144016568389681180) (lf 3825655849) (lf 3825655849)) (node (lf 2056415) (lf 8265042167208377647162) (lf 2056415) (lf 2056415)) (node (lf 3178789) (lf 101164599672846) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3162467) (lf 801730898994544676) (lf 1105927)) (node (lf 417827) (lf 116557896908816) (lf 417827) (lf 417827)) (node (lf 112713432342661) (lf 11274813480) (lf 112713432342661) (lf 112713432342661)) (node (lf 15503777959) (lf 1728672) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944059559941) (lf 13087473688) (lf 101162318168120) (lf 15944059559941)) (node (lf 1053936882281627786) (lf 98966247473176) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344827939109294114947140) (lf 9371954890327439704108) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298262528114529304756) (lf 828750301493657608) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10403094675) (lf 12215148598) (lf 10403094675) (lf 10403094675)) (node (lf 134702322458773) (lf 837761893560287260) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777875) (lf 900818886352961588) (lf 1777875) (lf 1777875)) (node (lf 3227907) (lf 6789140486433576091660) (lf 3227907) (lf 3227907))) (node (node (lf 88520954912905) (lf 139648916504640) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717040857256) (lf 1135019264605519900) (lf 101717040857256) (lf 101717040857256)) (node (lf 6241820701) (lf 1135017065582231616) (lf 6241820701) (lf 6241820701)) (node (lf 3326251) (lf 801722102901522452) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 3244399) (lf 90167202086948) (lf 1122313)) (node (lf 125906229502117) (lf 9371765723749927010320) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512007) (lf 8264961092519480180776) (lf 13490512007) (lf 13490512007)) (node (lf 68726792478765) (lf 122606553202724) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7527046280383705464964) (lf 100066497314844) (lf 884816) (lf 7527046280383705464964)) (node (lf 1384593) (lf 7822230218754297856024) (lf 1384593) (lf 1384593)) (node (lf 113813078204559) (lf 123157516910646) (lf 113813078204559) (lf 113813078204559)) (node (lf 1693418338862694456) (lf 7010510420318724866056) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 83418980840616371454885892) (lf 14228676692) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93696104730989123407855638) (lf 12482723868) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288981) (lf 9371954894725486215220) (lf 6510288981) (lf 6510288981)) (node (lf 3244303) (lf 828739302619283468) (lf 3244303) (lf 3244303))) (node (node (lf 2080612379) (lf 1144030866671910996) (lf 2080612379) (lf 2080612379)) (node (lf 855786745484361882) (lf 9297915704756752678942) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827023) (lf 1144052852273938496) (lf 1827023) (lf 1827023)) (node (lf 3391803) (lf 828753601639153702) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 12751994942) (lf 1204363)) (node (lf 10551960965571011592206) (lf 819734300642738192) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200551833759) (lf 9297969747952281223198) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925351) (lf 14161084424) (lf 1925351) (lf 1925351))) (node (node (lf 92919001391241) (lf 3375485) (lf 101166478721066) (lf 92919001391241)) (node (lf 22542605918217) (lf 9372080975723843518480) (lf 22542605918217) (lf 22542605918217)) (node (lf 118760746303684) (lf 9371864816135868874792) (lf 118760746303684) (lf 118760746303684)) (node (lf 16443662515) (lf 1728592) (lf 16443662515) (lf 16443662515))) (node (node (lf 927820697673220230) (lf 1144001175226966046) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 6863008549520194945170) (lf 1008889885857677336) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1745107) (lf 138551887888456) (lf 1745107) (lf 1745107)) (node (lf 16846250171) (lf 9127690248) (lf 16846250171) (lf 16846250171))) (node (node (lf 2080563207) (lf 107214598045750) (lf 2080563207) (lf 2080563207)) (node (lf 9076653869361651925142) (lf 900819985864507420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007699) (lf 9371900852629469298742) (lf 1007699) (lf 1007699)) (node (lf 3522841) (lf 738678309348737038) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 10738303080) (lf 4630814725)) (node (lf 88521357598865) (lf 7527028265980833103888) (lf 88521357598865) (lf 88521357598865)) (node (lf 1630403) (lf 1134993975837982750) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 122604942622732) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476770955) (lf 9663963152) (lf 134152364916786) (lf 11476770955)) (node (lf 11342749833) (lf 6862900447727854010392) (lf 11342749833) (lf 11342749833)) (node (lf 13893197963) (lf 8264961094718503436332) (lf 13893197963) (lf 13893197963)) (node (lf 112434676543674628493180980) (lf 76974940848136) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9731956877) (lf 954855485616750627) (lf 9731956877) (lf 9731956877)) (node (lf 11363716797751741530148) (lf 819741997224149020) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9003002018649834406036) (lf 819754092523339828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093884494345342271550) (lf 720654015100207116) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 31337759285257) (lf 1144021520219095098) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543157) (lf 116553870213148) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 9298077849736501100602) (lf 1728667) (lf 1728667)) (node (lf 3309861) (lf 9530343438) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617368583) (lf 3178857) (lf 828752498369429540) (lf 2617368583)) (node (lf 1466531) (lf 6715425569931664982032) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 123156577386536) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258185) (lf 122608298491966) (lf 7047258185) (lf 7047258185))) (node (node (lf 42334217805837) (lf 83567380529176) (lf 1098979471933636664) (lf 42334217805837)) (node (lf 24741897609229) (lf 109961363914776) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 109963242962996) (lf 112713566560397) (lf 112713566560397)) (node (lf 1040503) (lf 87970057912328) (lf 1040503) (lf 1040503))) (node (node (lf 15944596496403) (lf 12482797626) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002839869819446395028) (lf 927833887449874460) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777815) (lf 1008905279020466228) (lf 1777815) (lf 1777815)) (node (lf 3293443) (lf 9002749775282748817420) (lf 3293443) (lf 3293443))) (node (node (lf 119307280490633) (lf 1135017070347386952) (lf 119307280490633) (lf 119307280490633)) (node (lf 1531963) (lf 1135020364117164060) (lf 1531963) (lf 1531963)) (node (lf 15101305045) (lf 1008918473160097856) (lf 15101305045) (lf 15101305045)) (node (lf 3277107) (lf 9002839851673342902292) (lf 3277107) (lf 3277107)))) (node (node (node (lf 22541666230281) (lf 3391859) (lf 97867675353126) (lf 22541666230281)) (node (lf 8412526037914533249156) (lf 9371783738148436525072) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486430125394151096454) (lf 8264979106917989695528) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788191944845590572) (lf 14966636582) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1171471) (lf 10939269148) (lf 901224) (lf 1171471)) (node (lf 30240126951443) (lf 819738699360550936) (lf 30240126951443) (lf 30240126951443)) (node (lf 122059683840142) (lf 109963645616186) (lf 122059683840142) (lf 122059683840142)) (node (lf 2056315) (lf 93467615510536) (lf 2056315) (lf 2056315))) (node (node (lf 99516071190661) (lf 15033983072) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957927) (lf 13825064988) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288969) (lf 8264979114614571089974) (lf 6510288969) (lf 6510288969)) (node (lf 3408145) (lf 9002839847275296391180) (lf 3408145) (lf 3408145))) (node (node (lf 2080595987) (lf 1144037463741677664) (lf 2080595987) (lf 2080595987)) (node (lf 1126002723126591642) (lf 9371720695450234617886) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12986944728738600517712) (lf 9298113886230101524552) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375425) (lf 91270203179046) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155659) (lf 3522881) (lf 93469226663978) (lf 155659)) (node (lf 12550660251) (lf 6641512492847125954576) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956091) (lf 109961766567966) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101304993) (lf 9298167931624653324364) (lf 15101304993) (lf 15101304993))) (node (node (lf 79791760605869319544422404) (lf 3309941) (lf 828753597881057318) (lf 79791760605869319544422404)) (node (lf 88859811120682653817520134) (lf 1008885487811166224) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874309) (lf 954855485616947240) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438291535) (lf 1004407181917274154) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9961376916589078724614) (lf 116559171977244) (lf 104460584615998) (lf 9961376916589078724614)) (node (lf 92487031301390908245950482) (lf 9371765728147973521432) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750412361) (lf 139650460008506) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523833459) (lf 101164197019656) (lf 8523833459) (lf 8523833459))) (node (node (lf 954846693886673028) (lf 17046986878) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802505339063) (lf 819754091852234780) (lf 135802505339063) (lf 135802505339063)) (node (lf 729113) (lf 954863182198341686) (lf 729113) (lf 729113)) (node (lf 3178773) (lf 9396142092) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 1310830) (lf 7158066364012550996100)) (node (lf 105014166282395) (lf 927820693310242832) (lf 105014166282395) (lf 105014166282395)) (node (lf 139650796011678) (lf 8264961087021922041886) (lf 139650796011678) (lf 139650796011678)) (node (lf 1925315) (lf 116009215295500) (lf 1925315) (lf 1925315))) (node (node (lf 7379382255801213173892) (lf 3539325) (lf 11409391658) (lf 7379382255801213173892)) (node (lf 31338833158153) (lf 810731499300290584) (lf 31338833158153) (lf 31338833158153)) (node (lf 118760746287240) (lf 9371954888128416448552) (lf 118760746287240) (lf 118760746287240)) (node (lf 2007157) (lf 1826924) (lf 2007157) (lf 2007157))) (node (node (lf 9346855575561) (lf 810740302842593320) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482805) (lf 9298059816646293913624) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 139651667968076) (lf 64327135043605) (lf 64327135043605)) (node (lf 1711436586065756268) (lf 855758702970912776) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10671562903) (lf 1008913531129298998) (lf 10671562903) (lf 10671562903)) (node (lf 35737953558581) (lf 1144014369366392860) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608356753915930) (lf 918836583665762362) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3490077) (lf 87970460532750) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 7010510435711887654948) (lf 10000375941)) (node (lf 123156108132504) (lf 9371720687753653223440) (lf 123156108132504) (lf 123156108132504)) (node (lf 55531042086981) (lf 9371900839435329765406) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 1004407180038225934) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476885643) (lf 89619861864464) (lf 12348915768) (lf 11476885643)) (node (lf 90068884532266470469812234) (lf 6715371531134182948888) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59928551710789) (lf 7600977387255553949740) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104664461493) (lf 6051171642093026263048) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731940489) (lf 11544059948) (lf 9731940489) (lf 9731940489)) (node (lf 134702591025331) (lf 954849988058529820) (lf 134702591025331) (lf 134702591025331)) (node (lf 729111) (lf 9297978767246163886132) (lf 729111) (lf 729111)) (node (lf 2089213) (lf 738678309214519308) (lf 2089213) (lf 2089213))) (node (node (lf 10330573028832560988168) (lf 113260637044800) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362543129) (lf 954873077803057180) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 9298167921729048674362) (lf 1810525) (lf 1810525)) (node (lf 3309863) (lf 10738630676) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355786375) (lf 3178861) (lf 11006705700) (lf 13355786375)) (node (lf 88255274378863047984037892) (lf 9297969740255699828752) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 7527082322370501181480) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449976939) (lf 134154579869812) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787531) (lf 1135014318682636312) (lf 12751568958) (lf 112709673787531)) (node (lf 11611234445) (lf 138548666662936) (lf 11611234445) (lf 11611234445)) (node (lf 120960038027404) (lf 139650057355316) (lf 120960038027404) (lf 120960038027404)) (node (lf 17114783975) (lf 7010501413119470108680) (lf 17114783975) (lf 17114783975))) (node (node (lf 46731190542357) (lf 1597504) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638441930791) (lf 11543085084) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023647) (lf 8265042163909842763828) (lf 2023647) (lf 2023647)) (node (lf 3178761) (lf 6789167508031340363788) (lf 3178761) (lf 3178761))) (node (node (lf 6789122479188201341064) (lf 1135019269370642508) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015911276715) (lf 1135030259721961500) (lf 105015911276715) (lf 105015911276715)) (node (lf 16980353229) (lf 1135020364117164096) (lf 16980353229) (lf 16980353229)) (node (lf 3522869) (lf 747687708834709540) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 12349341752) (lf 1204357)) (node (lf 1279038238836817932) (lf 8264825971336519286800) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 34638576148511) (lf 138549069316126) (lf 34638576148511) (lf 34638576148511)) (node (lf 876647) (lf 9298167936022699835476) (lf 876647) (lf 876647))) (node (node (lf 110510650499207) (lf 3424633) (lf 11140972582) (lf 110510650499207)) (node (lf 127005875298439) (lf 9298059812248247402512) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485877828) (lf 7527172394363048755240) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1648386740300103758) (lf 14966784056) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 87420906365063) (lf 138551552344092) (lf 134148204101712) (lf 87420906365063)) (node (lf 100617462112403) (lf 8264979098121896673304) (lf 100617462112403) (lf 100617462112403)) (node (lf 44535388905489) (lf 14227767360) (lf 44535388905489) (lf 44535388905489)) (node (lf 16980599027) (lf 828737105475076104) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237015) (lf 107214463828020) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 918833285130780700) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272265) (lf 7527172402059630149686) (lf 15101272265) (lf 15101272265)) (node (lf 3326229) (lf 76973196574732) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483101701) (lf 3391829) (lf 104464342941758) (lf 2483101701)) (node (lf 105014032031895) (lf 6641539514444890226704) (lf 105014032031895) (lf 105014032031895)) (node (lf 21475369022) (lf 8264979101420431556638) (lf 21475369022) (lf 21475369022)) (node (lf 8929278100447367282850) (lf 14966423564) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379454317793767399556) (lf 3441023) (lf 1098971775352045610) (lf 7379454317793767399556)) (node (lf 10920940896786378424328) (lf 918817891967795224) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 5167996939) (lf 11543248940) (lf 5167996939) (lf 5167996939)) (node (lf 8389566565) (lf 122608298082366) (lf 8389566565) (lf 8389566565))) (node (node (lf 1224988445433233416) (lf 92363272028195) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 29140480991253) (lf 9371900836136794882072) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771141) (lf 139651802185806) (lf 134704738771141) (lf 134704738771141)) (node (lf 16980599029) (lf 74773770665992) (lf 16980599029) (lf 16980599029))) (node (node (lf 12282159251) (lf 102265520652346) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558569) (lf 954865381221548060) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056413) (lf 1135009369000771642) (lf 2056413) (lf 2056413)) (node (lf 3440927) (lf 91268994875406) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 6789167521225479897124) (lf 13221666949)) (node (lf 303139) (lf 9664200720) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 98967321215016) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 122606553661476) (lf 7047274535) (lf 7047274535))) (node (node (lf 15944059559947) (lf 1144021517400522768) (lf 882806687403638840) (lf 15944059559947)) (node (lf 129205167022219) (lf 6641602569237720039448) (lf 129205167022219) (lf 129205167022219)) (node (lf 44535388872717) (lf 9371873825534146887724) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135041812513980596) (lf 81372987424776) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1204243) (lf 954870334929666092) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 11274616860) (lf 101716973625493) (lf 101716973625493)) (node (lf 581655) (lf 8264979113515059462196) (lf 581655) (lf 581655)) (node (lf 17047716064) (lf 87970326118412) (lf 17047716064) (lf 17047716064))) (node (node (lf 88520954929289) (lf 123158389325888) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107974297) (lf 927853678659469340) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321693) (lf 927851479636181056) (lf 6510321693) (lf 6510321693)) (node (lf 3195179) (lf 738671708118220820) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208417415) (lf 3342701) (lf 855774096133701668) (lf 11208417415)) (node (lf 99517145063557) (lf 7527091316375616405520) (lf 99517145063557) (lf 99517145063557)) (node (lf 5302181895) (lf 6863008542915004121128) (lf 5302181895) (lf 5302181895)) (node (lf 16846250155) (lf 14161313828) (lf 16846250155) (lf 16846250155))) (node (node (lf 112711552835717) (lf 1335324) (lf 13154189380) (lf 112711552835717)) (node (lf 11611218065) (lf 810731500105793560) (lf 11611218065) (lf 11611218065)) (node (lf 61028331806735) (lf 112162400469046) (lf 61028331806735) (lf 61028331806735)) (node (lf 7852597305) (lf 6567788562548890320904) (lf 7852597305) (lf 7852597305))) (node (node (lf 46732801187861) (lf 14227767331) (lf 46732801187861) (lf 46732801187861)) (node (lf 65425170161715) (lf 1144008871808172060) (lf 65425170161715) (lf 65425170161715)) (node (lf 2023575) (lf 9298113875234985246772) (lf 2023575) (lf 2023575)) (node (lf 3195149) (lf 801717706465624076) (lf 3195149) (lf 3195149))) (node (node (lf 7969822190145161576584) (lf 1008922877850550356) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001528610987) (lf 6641584558137745408030) (lf 138001528610987) (lf 138001528610987)) (node (lf 1040479) (lf 1144030862041055296) (lf 1040479) (lf 1040479)) (node (lf 3506487) (lf 90170691551268) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 101165808058424) (lf 1204359)) (node (lf 10478164980977407000588) (lf 756683904920027152) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015911309471) (lf 810734798640676894) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990885) (lf 122606285029384) (lf 1990885) (lf 1990885))) (node (node (lf 84122371432581) (lf 3539321) (lf 1098969576328790054) (lf 84122371432581)) (node (lf 1035927981061849222) (lf 9298113855443775946768) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527527676485861384) (lf 7822338313941447966760) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 111830139851395719213236274) (lf 14966833214) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 113810124955783) (lf 1008913529518686238) (lf 113810124955783) (lf 113810124955783)) (node (lf 133602810945683) (lf 918817891968090136) (lf 133602810945683) (lf 133602810945683)) (node (lf 12396644407632368042000) (lf 113263120072776) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114816747) (lf 107761266884616) (lf 17114816747) (lf 17114816747))) (node (node (lf 3691192343) (lf 1008913530995081268) (lf 3691192343) (lf 3691192343)) (node (lf 135802505322663) (lf 1144013269854748700) (lf 135802505322663) (lf 135802505322663)) (node (lf 761931) (lf 9371864823832450269238) (lf 761931) (lf 761931)) (node (lf 3424537) (lf 1098955282677825548) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 10738270288) (lf 4630618117)) (node (lf 8191210140627843104910) (lf 6715371526736136437776) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 565315) (lf 918821190502973470) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 122604942393356) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885804043) (lf 139651063988259) (lf 104465550524466) (lf 2885804043)) (node (lf 12416524455) (lf 1143997876691763224) (lf 12416524455) (lf 12416524455)) (node (lf 15772262603) (lf 123156845821996) (lf 15772262603) (lf 15772262603)) (node (lf 7852564533) (lf 14966161512) (lf 7852564533) (lf 7852564533))) (node (node (lf 1225023080250834952) (lf 918826688060915747) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 64325255864357) (lf 756691601501437980) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 138553498501216) (lf 134704470204565) (lf 134704470204565)) (node (lf 14093884496544902529118) (lf 1098953083654569992) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1253401) (lf 1008913531397734458) (lf 1253401) (lf 1253401)) (node (lf 3825655833) (lf 109955995140124) (lf 3825655833) (lf 3825655833)) (node (lf 1826971) (lf 9298059835337991585850) (lf 1826971) (lf 1826971)) (node (lf 3195173) (lf 828740402130911246) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3260771) (lf 101166076067876) (lf 1006706695)) (node (lf 1351843) (lf 123154966773776) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 109962437656616) (lf 125908377215173) (lf 125908377215173)) (node (lf 135255433986214) (lf 1310815) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 24740957921293) (lf 878301993096364056) (lf 101162452385848) (lf 24740957921293)) (node (lf 8633913990596238000266) (lf 100065759117336) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344237589254090412032012) (lf 100067638165556) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135041811574325428) (lf 10738532360) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12013707411) (lf 13087719478) (lf 12013707411) (lf 12013707411)) (node (lf 828761849185206420) (lf 92363272028188) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1827033) (lf 918833285130879028) (lf 1827033) (lf 1827033)) (node (lf 3252619) (lf 90169349013516) (lf 3252619) (lf 3252619))) (node (node (lf 101715631349909) (lf 139651063988288) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717040857240) (lf 1144026463994478620) (lf 101717040857240) (lf 101717040857240)) (node (lf 8389369933) (lf 1144024264971190336) (lf 8389369933) (lf 8389369933)) (node (lf 3162419) (lf 101165002326036) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13745036271623) (lf 3285391) (lf 90167336304676) (lf 13745036271623)) (node (lf 6641602578041397330052) (lf 837748699823554576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503843527) (lf 9297978760649094119464) (lf 15503843527) (lf 15503843527)) (node (lf 68726792429613) (lf 122606553235492) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 918828891648401546) (lf 107214597963804) (lf 901200) (lf 918828891648401546)) (node (lf 11544101008) (lf 8264952076524132401176) (lf 11544101008) (lf 11544101008)) (node (lf 122059683872966) (lf 138550679928886) (lf 122059683872966) (lf 122059683872966)) (node (lf 13872483031964266987576) (lf 747672311913824264) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 99516071190675) (lf 15033172003) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104703966975552176150) (lf 524316) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973385289) (lf 9372080995515052818484) (lf 5973385289) (lf 5973385289)) (node (lf 3293455) (lf 828739304229896204) (lf 3293455) (lf 3293455))) (node (node (lf 1946378259) (lf 1135030259721961507) (lf 1946378259) (lf 1946378259)) (node (lf 1126004372998078634) (lf 9371702681051725103134) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2089183) (lf 7822338331533634011208) (lf 2089183) (lf 2089183)) (node (lf 3440955) (lf 11141382182) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335435) (lf 3440973) (lf 13154648132) (lf 1335435)) (node (lf 10551960982613777399830) (lf 837748699420655632) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015844192414) (lf 9371756724247253647390) (lf 105015844192414) (lf 105015844192414)) (node (lf 1990887) (lf 14966390792) (lf 1990887) (lf 1990887))) (node (node (lf 110511187435657) (lf 3391869) (lf 828755797172748330) (lf 110511187435657)) (node (lf 57727112241189) (lf 711652306021744664) (lf 57727112241189) (lf 57727112241189)) (node (lf 972888033719779464) (lf 8265069178910537269288) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16846348531) (lf 1826896) (lf 16846348531) (lf 16846348531))) (node (node (lf 927828394321764490) (lf 1144021518340046878) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8929061901273753084066) (lf 1134990677303099416) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1728707) (lf 139651399532616) (lf 1728707) (lf 1728707)) (node (lf 9372081034555501134010) (lf 9127706632) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 3691241495) (lf 918841538581725238) (lf 3691241495) (lf 3691241495)) (node (lf 9076626847213796245654) (lf 918834384642424860) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 679963) (lf 9298167919530025418806) (lf 679963) (lf 679963)) (node (lf 3375389) (lf 747685508603494414) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 134151156957288) (lf 9463472261)) (node (lf 123705863954585) (lf 7600815242275805528080) (lf 123705863954585) (lf 123705863954585)) (node (lf 1663171) (lf 1144001175226941470) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 122604942639116) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624254603) (lf 13087408144) (lf 104465953177656) (lf 13624254603)) (node (lf 101716168319113) (lf 8264852997332330070040) (lf 101716168319113) (lf 101716168319113)) (node (lf 15772246155) (lf 8264979109117012951084) (lf 15772246155) (lf 15772246155)) (node (lf 139104664576213) (lf 630578719991365640) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88520417992841) (lf 954855485616971816) (lf 88520417992841) (lf 88520417992841)) (node (lf 11363716797751741530132) (lf 837756396002066460) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9002984002601856041108) (lf 7379517383576880857140) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114816759) (lf 78074720927756) (lf 17114816759) (lf 17114816759))) (node (node (lf 10330428896601853558792) (lf 109962102112320) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825639465) (lf 123151745286172) (lf 3825639465) (lf 3825639465)) (node (lf 2056395) (lf 8265069188806141919290) (lf 2056395) (lf 2056395)) (node (lf 3326245) (lf 9530359822) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764852231) (lf 3211625) (lf 828752498637864996) (lf 4764852231)) (node (lf 1351717) (lf 810727102059282448) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 138549740404776) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258153) (lf 10738098256) (lf 7047258153) (lf 7047258153))) (node (node (lf 81000833945388945089052676) (lf 107212584779800) (lf 101162452615224) (lf 81000833945388945089052676)) (node (lf 59926403964965) (lf 112160387203096) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793800333) (lf 112162266251316) (lf 121509793800333) (lf 121509793800333)) (node (lf 974903) (lf 1098966279136378888) (lf 974903) (lf 974903))) (node (node (lf 29139004465171) (lf 13087752250) (lf 29139004465171) (lf 29139004465171)) (node (lf 1098977826827436180) (lf 954855485616750620) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728711) (lf 1135006070465888308) (lf 1728711) (lf 1728711)) (node (lf 3318163) (lf 6789149493632830849036) (lf 3318163) (lf 3318163))) (node (node (lf 101715631349897) (lf 1144024269602144328) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638576115755) (lf 1144027563506122780) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305037) (lf 1135019264605519936) (lf 15101305037) (lf 15101305037)) (node (lf 3309875) (lf 107762072190996) (lf 3309875) (lf 3309875)))) (node (node (node (lf 40133852274697) (lf 3424627) (lf 801732000116785190) (lf 40133852274697)) (node (lf 8412526040113556504708) (lf 900799095143661584) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 9371783751342576058408) (lf 1646665) (lf 1646665)) (node (lf 13429720636300764741676) (lf 122606687420454) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 17043571204107) (lf 4496818204) (lf 901228) (lf 17043571204107)) (node (lf 63225878454323) (lf 7379517368183718068248) (lf 63225878454323) (lf 63225878454323)) (node (lf 999912930287337614) (lf 112162668904506) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8523849851) (lf 9002776794681489833992) (lf 8523849851) (lf 8523849851))) (node (node (lf 117108257235077) (lf 16912449571) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957911) (lf 14227767324) (lf 101717107957911) (lf 101717107957911)) (node (lf 794713) (lf 9371783759039157452854) (lf 794713) (lf 794713)) (node (lf 3440913) (lf 104463000387596) (lf 3440913) (lf 3440913))) (node (node (lf 2080595979) (lf 1144052856904466556) (lf 2080595979) (lf 2080595979)) (node (lf 9224227823600260169882) (lf 98966650126366) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738600517712) (lf 9371900862525073948744) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408193) (lf 91270203375654) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p41193 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcdc7f552b78bbe182a3f6c8910fd94ad62e7858124be070c959c84b256322443cb52af915648ca8a1d14324c5486e90d821ea55b154c3c988ab10714aae3fe8805115621443d5884f043e166c30052a98816496c9335217a42e22a2441c889110549fe93f87aaa54f1c5c38a862ea54b148438a86a4a4e317ac28685fe8f631ec4938842ea54717dc38c841b0e8913e608984f8a54314742f1853ca53f147429e529d88a214e294dc0cd04294a6628e8538a52f2144427529583f6084a949c21325231e843ca528fa296070a946c193249902be0d884750ae102b6056800b015d4a2e2a38600a513059c918c51924614a1e18683f4a50b1c1439450b785f642da941c30d07f14a061d58374a4f717bc93d527f9156211a919c5ef246549f60d98234a4f7180442388ab24671eac4549232a46b176c91a527990a21e9c1095277840a042c11952398af6146491c5275885a49ce427927190a2201291dd23b105d49be423926d915622a2935c30d073949a60938210a4cf17bc370840b0e7149960b79244a4c717bc37084150e71498620b81b3226548d62069234a4bf1604300525d8e72496e45492599156495e3fe842ca4ab1b8491f525388e21292928d1610e51493e450889ea49b17c42028201043d492e45188310a5949264249122a48f1ca48b091229063224441852458baa490e28c85750a5a49068b89122a47f17bc37f92130e7248f644f923b914222b291cc52d038648de41788a10f2948d62f786ff2426227c45087ad115a48ce10f85510e7148c6296883111221e8c109522f8e5218048b0d161113d48b60d581eaa457169439452298d4e1ca2913c8510f614896200821ea447458c10947a191421e82910c6f5243f213c4288894a43b102489a921b885a48663d5921791561ff290ac1ab0dd20e72909c6ff0e514846455879ea41f069c89944bf897e17128cfc5f3233d099e01e8266a41b178c228853aa2a70f1c2c381c68f8312f48a94767810a1f0444c8766a41719543298570a3e709641ea838b0ae219548f946298c5218740328294a4132254903c8510f3548163eb87b4a407190c29b86d6a40304f407840fb818e171207bc0f7001a03ea8fcc25d23f147fe32186cea3fb19b48fb43a9875233aa8fdc0c509ea04640348570a3f3055c1a691aaa3ef02dc16251f58bba14f28f9c071052947c606182d4a3df013c0c551ed8b8a447426e80f8a3d7002c08c51e984ba0d1c34e83209023211440851e7a37e1ed28f2c4730949478e0ab91e1808e06128efc4dd0b891a063358680a3bb0b9c16b51db88ea009a8ecc4370a4e11328ebc25d0c3a189414b80170649475612e8015003a0a5c30f8324a3a7199c33e51d18b1615c28e7c04f0a6e062a8bbc04f22ed21864448860a39b082c10480268edf226c3b7519d8fa21d5c8ce47518ea200228e5c20907f11d4e3a98008a39319bc2e251c78b1614f23ebc8990fad1d963b2879c910f16fc273475f8ebe221a3edc7db11121f428e2c6670c9a19f43088867113221528e1c6611aa911a621d8468a38301c42b8488590ee2212437c06b05291d8e3b1886ea37f22643e051a3816a134c8d182c68f8b095c028864704f91d5e3ab87c490b718443b1885aa37b18bc013828f0c5e009c37581b5074146ee23d8026a3731a7436747c38f861f3e44d87ce89d70ac412b91b704f6184c30a84eaa36f002c00682950c3a0b523eec15106051d6e3ad87dca36b10ec028864708c946ce21d80510c8e119a3c6c1730ebf1d7c3c647cd91321f323ecc7c311361f62275c295002a0b52272c4eb0b5a13928d8c4b909cd46be2c984a4a35b21b43b9c8450ee546ae34e8322a353095c028864704f5469e43587b991121ee28d2c67101920b5a8d1c67f23431f3444c8866a33f17742c4860aa33b094c02e8284a3371dec090c8ab0f55047e08f8015024146661a3837b07ad2b1e1e283b3078e2b1a8cbc3b507922bf26b1cdf90d66358a8cac0590c9e0a128c9c0c90b89464636e86f9231f10c48c6c88f112220028c5c893231321ec40c51878be6163c30551858036002c3218466a30717cc28e85890ae145662f99158a2ab17d48aa5181817a0b9c0784e319c6238cc2b8517f8cde0b5234fc5710b8a1a7c31787170dd945f61fe917b8e3a1c6c3175179a27208ec253c205004d12862538559094145de21d85370c8611a28bac59303d945ce2c981eea2e321248b7c8a1105d45b610280caa2d7175429591698422459e41888910f4545962e782110bfe458e3d09161914221228afc4ab09ad1cfe2fb85710e7e17128aec3d3030207b28adc5f508e2456625a84f8a2af17cc8aac47109f9454e23885f309f145463898732a29f12d4270514d8e321a8c191514b8f5622ac3c951498dd210928a3c5f104021c2c11091458e72450e3d8885111654506375862ea27f07ec1f041f18ce217120f3c1f10aba079a414c4890896145c1fbc80d113620a21fac3f70b860fd289ec66b0cf944ee326866d0d1944e60d68203047544de1de842ca26b17c40fa912aa267081c11a513185f60dd2897c0a3094544b62c383b70de944ae2049120a25307a40f59127813a0f52892c3d303d9448e2f585750b921802890c19f043d447e2e5851109ad17f62c085fca23b02ec05f85c4a237055c1905119849e099a88bc04701e5) (q (ReplayFast.packedGroup 6 0x17f29f7c4b509cd4fb693b8026a7d74bbc37a53e9807e02929a6c51d0d8a4d329c5c169271514e63308538a7cf17d42388570a7af0ce419d9056a57707ac0f7817925f149de2fc9276a56f105c0d9839c8f371aec3cd525f8be64ada925c5db2529213e35d93e6905f07d48a14823914a2144411479b8a32176c3cd4819906a22923cdc72902de492a3cbc5eb24be213c4258851112222543cb93b28f3317ac95d41c5810619840e245398a3a020c2c383c927ae15442a681c70f321e6c43d88511032225424986fb08821a9c29c41c58b0e059c98193e9105e1544450879503894fa62c386b126064bec37b410b8216043c01353038b0e176c98153b38b0e0f24041866127654f9e2ed937aa7cb069c96846018bd618029f1c09f03d24f862b684a4a7bf0ed436f86f4a7bb1c1491753db87361ca29ecd293037d4f5e28e8587079219849ea86f90a9e224c44a887b10a220643cd8493037e11040ad853aa7ab161c1e480830cc2071c90486f8a7a708fc0f553d1847e49829e7c5f3047e483a9e6c6dd0dfe176c359889f0e514f2e44686f0a7930f3c0c0930aa78f17c40c9821ea78b17540b39294a787056c0df53c182b64a7a9dfc15b03d54ef633086f8a7771c44387862ea77316c42e18732902f224440b452b8a32059c94a91670a554ede95981bea76b1e5c44888010859206e9c284288f3b1e74248880910351ea640487a8a7674e1c0e353b1834e08f404f81e8a75f0f149a1c5eb2685332e2808ccaa60317bc3859300a75b1be444588a9915617bc4548738a757487c37c53a9a56206fa9d3c70b0bde10443708738a74b173c38581fb082649ee93d85470a8a45129d1c70b08224b4a9d0c203094d4dfe040937ea73f15fc385841324f513e62fc847109f14e761da939b8dbe1be29ccc6610102110c24b52cf8b1a4b3a9cbc82510294e560758026a7271464295539181b208529c7d35d08654e360b285d527171ae491c53898baa059c91c53878aa21be29c2c7a10ffd4e0e3fe842ea7030f14218537fa6ae04d440b88910efd4df62368494a633176498c52318baa48c29bdc16f24614de60268186a6ef05bc10952598666084a3d5c40d0dba0f142f8819324b21eaa3aec009108a1d729a7c419269d4dd62e781f50f6717c43d952cf8d924b3a9b9c193038514f628e85e50a7948962f89224a6e3082c25c85c4a6df103499f52258db21544912839ca6db01f40e3536b82b6084a890c5f1082a44829b4c51902b614b29b3c40126c14d960f381e903560f529b1c47109ed4d162b681e89df31d349a2483590a220d23c2c8090f092b3e1e183b9159d3bae79a8eeb053e3be2412c8ab10494d863899282839300fc07841bf8392151c0df535f8b4a1664109535d8386213695888008ef7142c2e785eb09564d643bd8781115621ec412884d09e6150c2ff535b8a3215e40b786b90baa14b294ec51d25394d6606c85050265483628e920ca6af19842c1808108da142424a5355900e10ca9a9c40b08594d462f592db24e644da9a2c74726894d3e1869214a67f17ac99f534d88ae14e222fc45f00a5471e28e85e50d92471a9a5c6e925454b7e2bd92dea59f14742f292cea693069c2fc823d046607bc0f5810b02ee4be29a2ccbb195e31342f79344a68f050c1265345996e0f149a1d2db2683213c428880508654cfe93a92daa67b179c399533b82ce084a90dc5f1243548561e79214a67314749675337824e085244fc6f507370e6c44f5219880a064c216921924994cd689b930f2667493c3ff52c38bb605949619331a522070a997c413228b17bc8a2532d8782059435993158b0e4c52995c5870bb614640b386b10a5a4ca697d86f4a4bb17bc92e53038a32059c9815327a64a0d6c36186cb0c5d4c960c1817b004d4c8e2fc81b3040e08ea990c6b3245d4c7e0fd92c2a63b15b42b5839ca6371794399531981b2084298bc4b50b8948862bf91230d72488296bc5eb0b9a1bfc96b47ab8f5622a410f85a50e714c560e192090de94c4e0b785d50d7248c21cdc8a111190e661cc856f07354c463d3885111494c3e382930d8d661ca2963d2c70de145168a2821ea61706ac984c58d03d54c1e2d785b107f14c1628c93038d6214b2930c5f924c14a262ed85870d624a22980c6dd080e497290bd217085d4bfe2c692a0a4fb16c42d4927ca4d7106493552fd813e45ca97dd16f11194be604b808d004d4bde35c86f4a5eb1b7491f522f8bd615fc2e6922e8fd70dd41f087eb0feb22843fa52f38a32110c29447e991561fa2978c88d0de94bbe936888aa5db11b441cc8ab1072154a975c6e30dce18ba931c5a524c514f62c6853ca5d31a9c37a48079012201a413c87b104d4b9e0b386b124714b9603f81c6a5c7056c353835aa5c3036403f8ebaa5bf059c0e151438be210548a152dd8d661bd2898c6df075a44c296dc57f0b9e180296cc5eb0dbe1c2c20892d78e7249bc30052d5880610b2969c2fb227d4b462fc841b22654b3e0c0853ca59b0c341ad52cb8a421712964d11d004d4b1e2a68494a58b1bfc93152c382ca084a919c07f03814846109921124654b0690888a8a2871bfc8a19120a57f15f428985fea57b22ac4549266a577173c92f528b8ffa201445588510f56213c945821ea3eb14748fa47b3a4be064c429821f10121eca95cd00f2052) (ReplayFast.packedGroup 6 0x50bc29650178dde405aa5bc66127395236a4687328cd319a441d52c78102198496354b58de2121ca59c48b1e3152c604e81e6a95f0c6c35254ad8ab215b40f654ab8dc25082a54c18f043940de32384689ffb40dc7fe829f1fdd529e2a784f2a94b103c10093fca94711043539298a9431e5406c9476a93f065c1db92dea93b107411a549b87821bd2a4cc5bf0e65525e994852ca92b11ec8c15493817203d2a48d16f0a5948de91b852ca91f205c24854518b0a1a9c2a08441092e5144248548d8b7e13a2a45c045014d5226374841d0e89521e41087a4a8230804a08548580c2029aa41c0a72903005c0c2547fa77617129b4c6a726d151f61e081c328f7154437a5479808a00fc27254778bb21e8440e82110b46135aa3ac04701e151ce25b862ea8e34d6c35c9328a8df1b9418886a4a8db169439c5263a23a03d2890c12124da498c890546b8d4e4a7aa34c62f28cf12ec27b5465915a493c9cf54618b0e5182a31c207061a4c8c1fc83f50e3a47c2a30c3c12799215e33386330cc619fc42b885e8e6f1bfc36e8736a8bf120c378545d87e617123b0c519094a128423584410ec245bc294545b840e08eaa2cc01d0309515e220849ca8ab00fc27154538c3e1b32a0dc1af283551462a786ef038d513e385944d8dba1ce29e0c6a727814e6e1db939aa89711c427f5449888650e2a23c4b909c551160cb83b7038d510e36e92d6a88311b4279543f808a118aa1ec4b70b8947760da91dca8771bfc39254398b921ac48919437a2e214a2a1ac5cf0c0207d44238121043950ce9378600a8634e4ca17d16f10921802a16c7e9226150ae2e486b9281150a69c9916f284f21242ff5425835a009aa11c6dd28431bfc39c541f8466081c210541da6be1ca2a0dc30f02b150663218464a82f0334a0ac0fd0299504e97d85288daf12d427b46d18dae185c36852f18af61ac42e9852d247245bc2a892f0a8231c2c2079144a81f12ac279540d8b4613caa05c639223150262ff91710a59501e0d68158a80b100411d5403a36a0d8295fc5d902ce4b7c22192bea8031d7441e53e3890a20e29c3d2b110aa161c9c392dea73f176c9425237a46e07029ccc7510f0d4dfe358912ca6f70144323827ea6a70484423860489e312ac27852db861a0e6295fd23727254aee25c8026a56b11c424e52ab82b64a82945c041008a14ea923c1b52487019c2b851f78d4e056c29f51dd835e009a8e9c58d2575468e31e91a2905310dc41451b78a124dfa8cbc5d526f546562e69246a2f317ac95a516b8bd64aaa8b2c5eb251545762fc9178a28f14648b548ab8bd64592450c59327c5226e100939e913315dc9cc48918b92490a447c3b326a522262bf92d890ff104c8a3487d8bd64afa133c64104cd21ee2ed921290f317ac96d40af8bf202ba43bc63323a521c612d91dc90d309448fb4865878a465a3eec2550fb92166152919490a3096c8db48098b1a4572110c5f1044118162f5860486170954185430784aa0c1a182c25506090c2612a830886070954181428584a20a12141c25105050b1612982c4858f094c16342c984a60b22225c4370895113621b844c889f10dc2274265849e0992135c24f04d513ce2f684f28a5b146429645298a3214a2301c5eb0c051ce62f78738843b17c410e42238be2088a39dc5ef0e751cde2f7873689e317b42784269849e09a2131c24f04c51f9e40487e68b4f21442d3478390a21e0a3d3c8510f4d1d5644487548f1322243c4475391361d4a406c89b10191ede44d87b690af226c434482190f620823c0c87b0f011f2e43d87ca8d2f224434b45539122154a42ac891111d1f8e44887e290832284420479191421e4240ec8a110391f8645087e0907722ac41d47f391561fca3fdc7fb10f121163fd886490271fec409482b908a20aa3bbc8450eed1dae422876a8fe321dc3f8478b90ee1e2a41fc899107d1d4644c875090872264438469790fe1a5a420c87d0d2d184642b8610907f2154308483d90b218422d3c8430b4d20ee41f85a68f2321042d34553907a154a3b0c83b0aa5068e3c881a280131d8400447598eb200223aac75500114ffe36e932f8e160804997428784a20a1a9fec19f043f17c410f45ff8bd617fa9fdc3e705a61894168801d06454a762c585e325394fe60d382348e7b17bc39e512d8dbe44b2895c5f122554d362f2934ca763164c9d8520f8bf2483a8fec25323f947c612d91f090df096443751ab84ba46aa8bfc25b22fd453612e914c84ff095c13f427d84ae09f2233c43b08cd1a9629086a482b3148c0ac427984ae09e213dc25704f509de12b8276852f096414b42d184b60b42305c5f30c150a5612c829485270964149429184b20a422a0c51d0a8114ee28e853a8a7f147429f44c1887e1302231c43b08c5119621d846488fb10f423e42d984b60b62169c25b05a50b5e12d82d685ab096c16a44fb8bea13ea27bc5f509ed13f62fa84fc89ff17d427f47458bee1d12191c25d06450c9612e832486430974190431d84ba0c7218fc25d063d446e12e911a847317e411c42338bf208ca899c5f9226508d62fc8234846f17e411b53f78b1e497a991c41726454a9637192a4a34b096c8d244eb85ca13aa89cc5f922714fd60d281e8a733143c9cc53f3808a029211dc5f904754fc623985708bfb16042f581c72566))) (q (ReplayFast.packedGroup 6 0x587e0aa80c1004d58762be8604a38b18cc8e2561b80d656aa2a1c5430a9e17fc93f821e8def1b7c33086f6a10f163404b817f03d1412e2e792750c010a86843905d20960a847745087a10e0a6c1538ef6a10f3c3414e9086a36f040c8db56198bca179c23451eb8022007c078507fa3d603ca782cedb1ffe0a747f84eef9e0a0aac14f8eee9e0b41fc14e8f04ac2f01040555615a0ca0b747c0561386c2055c1925611ac2257f47b482df1ead57f617095fcac233e1483482dd214d583e17090f4ac1b003400e8186ac17002c00b8186ac131714b03c22501820462850d0e721420b847bf560583aa0292b01c01900364baaa04c575281158063c2885284f3191413c55ff84c21f9e35c87e6abfb0b8c82855fb809209daafcc7950f42083aafbd1630429509e3d094268fcf4d6c0b788370fce0d02afac091004d4eae9d58600abe7548c98f55f1832e4cc62c09330abdf4474add80f0a62715e498955ed808e062a10cc5d901ba085a107c20f0b360862af5c57f0c0157a60ad95bcabcf172c2ff52718b9649c2af2c117022a009aaf1c04b2bc302e407955df8d4e4a72aeec04d0a81576e02680510a7557669d585feaba7186c008862d030a1b3c94f55ab852e1b9c3a2554f8eda2114331551988a256aa9ccc19f0dbe15fc20a954f0b3f54643004439805a4f1c111859f03ea07fc0fe80570aa605d421c9398aa93215495895d2a41b162c94e920d0d4e056caa455d784a209541bb55d58b0e070aae9c587225a4f040e155d18b121774ae5869d22365732aa4c6df2a91573e2c485dd2b934a64ae4929eab9b1b3c321853aab974a7c94c81572b93013c0c255c78b5e16c41fd55c58d9e1502ae1d3bb29b5561e9058296a55b036428781309c4317b40cb86df0b0e11b403f95871c424ab2ae0c4bd004d56fe27e84fb0ada170411d55bd8b164832addc047009614ea085d5a70216129ead38239046e06c425355b9817204722fec5130bf956de2c08600ab6b198cad9c8450f7d56c63859538ab5f16fc27055ad840e08da251c55d0ada128aa86d50d27f9487e896921f0f31044623c811109fd56ae05084a0aacf1b74ab355a9a0123f1c1978feaab4f080c0d68234ab4b1aec44855a38b9250baa03c203280d002606a8008ab43198cacfc0852b3b1dac431533182ca173c998931eab37065c8bc5599807e03caac1c6a7262951c62bc94708fdf560c3f794a4aaff05a4abf5597890614a2acac6a3064150960d89424ab2701fc0df53a3a7461fd445693a6ab2315e42c18b22ab1f1b447f2558d8b1e1292976c5ed25d9562e3589328ab13215437c55878b0e01fca225329a65214a2ac1c19f2b0554860b495208fdf489c3f755858d664f72ac1c40f226156062e69546aaff174c91c47e58e2e1d1219fc52d0fca0cfa3b8c7b90ee155f633c872aaaf71b7c36e8da2aa8f1accaa355798d661ac46b655778c3e1b4aabac04d2ae7191413f4b2b8afe2caa947c193251e4f1aab8c04f08d117f603f85fcaadf1664300556d8e7a49bc2ff4b2b8af2161c595556b8ba214b2ab4c5c90a595546aa89028aa7354e42ff55678b92525aab2c1970385558e35c85d1292d55862219392aabf2064909555d8d664fae37f93eb0e71556e37a921f0bfd556636e86df160d555e2c3885525621be42a881c2aaab1a8488d555387f245fc1fa55218ba65482aa8d00906623faaaa7c59b0b324512aa6c2cd0c5d552e2bc86b10ba6525aaa4c19726291f9641a87e4aa8f227c987554583f6176c10a54c58b9e5312aa1c409033e45ac21655418b9e21e48b194c4aa7f028c1e881ab22e55456a8a849caa7b05948bc553b8cd618ec33f91a1058954760b2951ca47b1bfc209939f247a1ce2a9cc8a9108d45c68b8935aaa6f0f2403e81bea4931e84924418d8bce13820c4c18d001e0622a9ac51101b222aaa99c16722f154c635886f4aa43065c35d9520aa5f1ac43945269801a029a91bc19303ea15ec0b385d5246e14b4416883702421ea4934821caa5b493c394552b82ca0f048bc400981b2033c2258813001154a602480f090b7030c013407790b601dc004552782ce0edc978522382ce17540fa92230f3154969259523a2c61e62a90c3ab2471547e1e09220aa3b0eac0e1536d87924db2a8dc0bd05a954668908846aa2f01949f45515808a11a2a89c43f0b89526e359949aaa231914366537fa6fe487c891550f8b9217faa86d27f2245542e09094a4aa1315bc11d55078ce20b52a82c3fb2a0719c406482d4aa03081c9b05379861a4d841ad835902aa4de2a7fc04904fd53f636e86f4907b20f4408844aa9f70c34a7cc71907f153de40987bea9eb081408a8232a9e707d410f54f188fa15c2a08c19f282153be29494eda5f61bc2a75c855102e154c37c8495031e53361d294cca9d31e7c0908825294f529c10e54e788863e2aa72c61f0d9d52b60518591094a12848bb94aca9c75314a70d1630c01537e44a94dda52e1802a6dc69b0d9d536605c80f0a9af0eb437a54d590aa1bd2a69c7190e8953460ad81eca99f15ac25254cd80ea07baa65c1ab03dd532623884f6a98f02440d481e8a83b1e84927941c89b3168426c54c583ea084aa61c4ab107553060258462a97f15bc0f554bd8b82139aa5dc04b2973190c23344f188da13c2a14c5c90aea14342219428a85f) (q (ReplayFast.packedGroup 6 0x3a7e1e395d49d2f0e64144828b239a45ec1fc4e9584da0d62749c6dd2a3d043608684bd09fd3a462ee853a9d1f14dc233472d80160612393c7270b321cb23d9c5990b4a1eca745c3570d3a1b32743ca871bba143c6e94e8598e219846c04e819bde37ac61c93991b0d39fe64386b1191539d64c089850c5d39a61a483f89c5f0bd462a4e1f9c3e38ba2b3c5671cb1388e12e825b07f9159e2b381492cdd386e74282df1d4d2166339862e84a3094442c4e199c3639a473a82a51c31386e73f8e1b053e388a73fc29d055639fa73ed3610e9d39e60a395169cef01940524e738c3a0b52736c5b70b6a17dc2fc8e3307f139ae0a482489cc702f41684e61809209ea728c143023d38ce1c184269c2f1a5418445678bee17cc3a785671cb238cc2db85b50be617e42d48247079e385c1fc83470e65385e70b8e969c6717dc2f985f91c65393e00a82d49c9708049e345678ace3962723c04304f538fe18684269c3f38fc73845679c5e59bc723814b0acd1ef6042876b0f79159e2b28557094a159c70f8e9f1d4612346584e47829617cc2b485f90aae38fcb388e7106aa591271fc2e31d4d38e607480269c5730e42218c349c2f17dc2fc96751c2e596c712ce3f187d385eb3a85f70bf2308c6c68877882635e22b3d65505b60c9c70b8e4b2c82159c74a82e505ce39b47498e2b0c7e199c01a8e4704d5159e725964105ca38e472596411c9e15a42b38e171cc60e7c12d85f90bee109416583dd06c6595471282db064e0d5c7358e791cee3944310828f2d0639d40208877004e219c0a787d70605394614c829500ca5a0a71cce4f0ad2159c70b8e4b2c82398c1cf825b0bf217dc21282cb07ba0d8c712829905b60c9c12f82a906ae0b9cb41806500820a5431080271d6e38e4745814f0c7e00d4181920504d5392e7278e171c4a4a0c72596591d2239cc1548eaa9c9f385c71285f70bf2109c72582991d1e39c414d82a9054e59f473e4e4b8b6e16d417283fb2cb23982723c7bf0ec619f270bc5f50bf20bcc08f8e171c96391c757965925065a24b274e479c2e3ae471285f70bf2109cb20838305ca3a0414f8e789c2f17e42fa82f3023e5954712829905b616d42b285670bee17cc2d48e4704b60b94b378e87084e10941c183cf059a1d3c32b87330d8e1b04317801b002602947288e4f053a385a743c5a90b6e59bc2da8e5d2cb20fe494183470e665a3a723c5b70b6a59041fd96591d5a3a1c7558e470c6644f48d091fcad1f17dc2fc8d3b181e105467b568580d60a42b2cd6850bee17e468a965925065a22b46cc051a1a040c527568b8cce19fab44d687180a102c6005687881a105467556858bee17e4b428d07081a300ab42c5f70bf210142038c10a27713bc89d52838b6e16d49415683ad060ab41538e74ad07388c1548e18ad03010405456558e425952b3fc065052959f614880651c45597e0328290a8231b84a084e65a3ce59a2731c5f70bf20f9c2124e6185e659ea712ce2505e659ba712d65f1c4a0b6c7278e651cc6199c730567bacde3972b3cc2f118a959de2be8dd0aceb17e4b3a8c21881a102c2038c20aceb17dc2fc8c11081233e2b37c5f30bf20922730d63109a23982b2fc5b50b52597cb375673852a006c31756718b6a16a4b37c7332ca9597eb2f826d04ae16dc2da835106960d541fe82cb0b6e15a40ac85f30bf2155c72c8247049207b449192f8acdb1bfc93d566b851e0e7ab2fc26d2cbe38f474b56678b92226ab2dc415082230aab2cc5f70bf2595e67d964d980a104c68a564980b2594271fc40f1b610d9e30a82d885070d9c1414e3d8bee17e42124e3780b20a1a71ac48d0cc538ceb2b84269c63049408f4e298c9a198a712d64d2c920b6c19385650ace17dc2b485f90aae599cb2d87b50f7e46fc3b18e3305ce38f4718863f1c4a38a471f8667084e0e341c1835706b238f42d985a90cfe38dc27384cd22ee38d2712c2e72cb2389471f966980ba5942b2cc5f50bf20bcc08f4e33864e5934b2d87b50f9a599c16d85f50bf259047198e871d5e47f4b2c8e46ac8317dc2fc9641084d599e2db85b5080259841fc830d0bee17e4b3396691822102c6025669882a102468a56678bee17e467c96639802103467556618bee598468396632cc259962068cfaacc759842fc8c02acc317dc2fc96612cc6101c60256638bee59842fc8c10acc3104c2028d14acbf17dc2fc965d98a631842098becacb70b6c13286390c7e3adab2cc13d023d595e1e78246acab17dc2f9874eaca70f3c0f756518ca20a12b20d6410849593e2fa85f70bf23044697810314b55936b248e70ac971934345564985d638bab23c1f50b9e0842b22c1ed048d59062db85b52c8121fe36e887eac8715fc302550f8aea543ab20c30d07f958fe399874eac7b32246428503190558ee33188450f9158e619a906cac6f58dc15482a71e4d58de83782ad1dcd58d61ac853706ad58ce0179118ac6318fcb1691a70cfd58be32686392b6a58b601a91189027204c3b6562b8b22090c92f53538206142c9a98220a0ab11b428384f293c727944f180269fb71a741904fcf9f9e3f6c82d832f21693f5601f81392bc13f3e7e78fd5066a41527e7c32906563f3ab14c47709ed589e2f184b52c4b116c270516d822a45b2a3fc5e728fd588e2969167263158862be85070bfd) (ReplayFast.packedGroup 6 0x5e462048cf4a2970f1c0c985870be21b7420686ff0e72452c45788b311161e4c91386f522a6070c3588438af1f11ec32b578d8bae5bf28a5c12124da452abc5c6c50e655e2636f85870ffa20043f4885525620dd4896833303855e1e9ff8df2af0b5e146d6840d1b915e1620284131be55e0e30d862d0d9d5e06688977f880a340abbed1ab0745539630994e4aef70f1c90c4df1a0ae42cc1978fd696632cc46e392191be15de630c862b0d9d5dde2de8570aeeb188431586ed2dbd5dce3108294aee31ac46b850d1a1b63ddc26990d0a92f15e4a4b576f801603d2bb6c59301515dae15e973caed3018408c4f2b81023caa81bc051206d5d9e36e870b08264eb2bb2c34f2ec7013413e546d8dea222c090926d28da4f1abb0c26d06c1584eb098358aebf055c191575d8dd60e7abadd575236a41dabacc6990d9e184c376575785220a4c037920aaeab16248fa94191d215d4e8ee8570aea3032416c574f88ea4742ba6c25d063246f2ba5d26d28995d262bc9304a7ab1b740c993d4ae8f156c2ae839cae4315742ad839f2daa5c82ba2c19326295d0e30a86250d9d5d0603080a4acb31bfcb2c573f8c2a1894366573d8c8a0bac730573ba1b6417c1558f0e871f0e441c78570acb35964a1145578aae1712b9cc69d2e195ca6b9492c4ae6f5b5497c573588ea1292ab5c6a72ad55cce2c59252ae631accb88572f85965c823f1c5032bcd0d069c5826111461f8c1a0572d85960feab95c64504f95ca626388acaabb1b74aae572788f213faa09c6610ba2110ca0957258dfe508c33c9658ae471b749ea57218512009ab8fd2ef28455c761df86f4ae3715fc2e586b9286d5c668b09284ae2f1ac43598d42ae2b1c14abe57138826513aa1dc6b10cf250eab88c57f0c02212c42a92b128f9535e36f94d6ae1f019405444c7a49e45bc2eb85790d6214a426396c8a86f143422194370bfd5c3632286ceae1749b4a11538b8cf21c9a392c3c12715131e2638724ae13095c1ab57078dbe0eb491057058d7214b2adbc5cb2b6d56c620995b0ae074a2c0f4570187361bcab7fc3bd078e2bc2b52c409080a35fa610cc212d4a30cab7ec42d24361ffc2d296b1a49e4c329c5d6b10aa24e2ab7dd333085d5be6005800d02315bde2c79252adeb1034b77854723215bce9998432a4af103492b96eb824249b4b7544d98b32136292bc3c724ad4e2e2e8938aade31bac23b9182addf1b74b76c40d0862486c3fe85a511515bae206914ba89a16949e34e4b880a064c725914b22a55ba6090926d04421694a2656e78b0e0f1c37c56e58dbe1b746c656e3adc61acc3588d5aadc7357c35c8decadc3439c85383df21755b7e21e851f0ae15b762fb851d0bca1c3488e53f58b1a05e49fa54138af2504ab6dc3132db306940ac56d78aaa158c0f554bf8ab652fab6ac25d04b20e7ab38c1ab2ce207ba9a2c55926895b4e23a8072ada310342038c14ad4b1014b5256cf80c200fc05456cd8b2607a40f580a307a94bde2bc92f6ad9722b43fa83e0ad9314642e88790920f241c484802691eb23dc47a802681170604b6140898112000404556538356594a379c6f30a8a1beab63c6dd0bae1acc91f5413a8261beab62c1ab013a0f440f756c387a652c2b60c36106ae1a7419256bf8352024c0f453298b06174422186b926515af605196bb87a6079ab5ac4072d695ae636e840d247d5ade37486e306415ad636e85d10d6248fab59c6b32d2d5ac62c381692ac55abe11c82370aba16c430556ad880e100c5d356ab8ab2182ab54c5ef24da20e42ce944cad4f182c2ac855d09fe170411955618ba25582b52c403080e30a2b39c2592ce558c617196308def0ed437b565b8b9e167aab3c57f2acd55fe35d957ea72317649c8551d832e54729b6c58726d951262be9448a85715fca1551958d764652b1cc40b2cb558160209604a8131724a0454fb867258e2a1cc5752871511620c94faa737161c9cd46978b0e511228dc51b0d2d210628d8840a46b07d491a4e8f8c863a3ab51c6ff24cd39e615c8e78a2db12f48b655918b0e5642b50c0c305a152760d9949caa03105ca8053638bee4d8a133c24f04cd3a462c48e90aaeb0d54aba534d8b164d32b4fc70b080e5132973c5db25cd48761d9921cad3b15e4427569b8dfe103493d564f87c21fe43fa9227115a593aae0c7b104413a5e27e84fb08f25702138c30d04e209bc74b51d18a3a4742b4cc1210be21c1492682010a9620ea935c6e924d55a5e36e889f24255a560d580a310115a4e033849908f93a2e7458360909f213c2d2879aad23081c2fc87130bce1712b47c20704655a2611e81a703de49dc97c56838aea538ab3ec4ab20a959d62018956ace3156c1cf5659915a493c39250778b12177494c504d887610fc2ef84e09dd741dc77582a505564132b2ac43b0c5618642c6853b253206043675099857a09ea83bcf3521320a7483b5615ac2a428ab27c2012c8b104c39c96418aa2087a1f6c3ed0b8944be2c9843b087a44ba757c5f70a3e10f44f0c6e91d5d276e38985c493b32764281850d13b527664f0850713b1547e21d843f0319545e21d843d013e164c24f5205887610fc2f384e89d7310fc21e84f69d6f1724afb950e9d5f06ac2b84ead8f424e42755c1b307413a8e4f489df088627d2438c2df05c642747b880bd10e1)))) (q (q (ReplayFast.packedGroup 6 0x1d2c2a585d903ea1acc6b6977f0afe180442487a1249e085439384d12041152e6b8854b0bae40d457b92bf207e175c0fa8ce30afe1804b4d88491d5a29a295fd19f02092bde81a8d710a96175c082919f15ee40fc0fa921d30265a6c6a44af7a06a04148cf8d710a96175c57b903f972615fc300884724da5ed45cb4af7a06a04148cf8d710a96175c0fa8af72d36339a57bcd751326452cc0a8af7078a1634b628c6aa06b35c45b88d71243a5f8c66b4dfda62208526b8cd711bfa3f2e2fd874e9bfb152c6b68d71020a467cbcb4d718a960ef42eb8d710afe4d043004d718a9635b4bf1874b2f2135be08184ab29d208526b6c6b3077a5e34597842c9ad31ba4a694b2f900227ce2a397b08a9733942a585cb0afe18044f8c8530e4b201c35bc3bd0865152e082919f1a6d05ae9c28432820b04140b586d12f3e3382082c10502d6370c6b783bd080a08045f185d9243a5fecbe2901d201e366c262c7ff06f61e8492c900882d71b440b586b1205105ae0828ce50af21ae4be1980717650416082816b098a5ffc67097db19e51316699816b820a1b44bfa980b172a04141de92210dbe5ffc5d241058e4a04140b586b703ea27c46b68d651ae2160c4c885d70be21b748a5840d0dfe5ed4b5c981515ea451445688af0dde16442a5854f249e1e44a7584c50e5527c636881050e4a05ac35b921d077a1accc0a8d310e9636744f88189165e05947e549f19bfe406c1e88ca30cc240fa35bc5d717c22f1c5c88583077a5acc356c74b17c905ae39281051c1e37f44f989f11ade2f8c2c18e0b01a717640fa83bd0dba1034bea96ef226e497435686b7033206743fe87ff10021c2493687a110aa1cf410982150df219340b580d28e4b04143689035031215e46b486b11f961c94427923502ce2bdc3a58afa8e4b35a42e885790e4a2dc26b4c579265260246b48af9078e064c95f50358af20414368980d0d6260640fa884f246a4874918815b19c616443a584c31ad6352422181ab206a50fc0f458198da26034358810530322e345c98443282220b493697b50e962e5ac0cc6b10ba215e41de97db2d66406c5c0874b174e2f341e8941316c96036082980b2651034e0699400b0173394c03c5790d72601a994cbcb172a2f9c1de93290dba602a082c105301a33827e2c19302ca07d42ec8ab3a5263a7a082c10503123f1435886d11f962accc0bcb7102ce2b52559c5d10af2213c392c725077a5acc559874b156d3f162e89809172a2be40b381f5078e064c74f8fc50f261e541ed81210f42087498c821101fa299c06680a1029960262bc87250d72601c55a4105820a6024c068d6d172248746a1953f10ee60546b8c74b1ae1605636e840d301f1bfc92e580d820a1b44bcfc6b320510416c048e0f1ade2f8c2ec81051c171d2c709410583ea0ef44f889f30dba1034bea96ed085a497435686b7033206743fe87ff0e1249b4bcf96e90f421cf470582130d0e04140b59400b0136024c06980eb027351490e8b92b01f338c3a5980eb0231034673580f8d622dc491a8ce6b01b6034c0457db877a5f6ac06c579109e2e041de85d10af25acc427874b17096026c008ce50af2601c5f3980930171d2c5f55809877a5f52c03c1f5232d2bae1d983bd078e2baac02c6df08120c22c01c3b3078e2c12c00c6b919c95ffe2fd97fdafc61d3abfdcdc31ade5fe62029136afef0f5497e540f8a06503abfac6b1287240ec2669040afe715fc1d9954298d320ec2558dce90ef0f141de8c68882b105443b57f19ac20efc64657ef9aaa0efc64057ed88865042bf5cd81076a3202bf4ca5f075a29b2bb0c3d32ec150462bc85d10a5136466da94111b215f9e33096f4af97028c9295579af9655e46b953f18dd64fc263ac3c5076631d2a6ac3a529a95f9694581ecafc71ba420cc41929a55f863589412afbf06ac1e881ecafbb06ac6a257db8812067cbc657d9892601d40f357d7a68a13dabeac40d0dba5bb4216854729aa2002be9c1ab01460f448ba57d187a252c2be7c5d72af95f362eb9284af970c9cabc86b91c1d5f2636386c10c5d5f1e2c185d1088614a4377848eaf8b0ef410084052f86151c90d57c3880a08041de913724365ec440054ef8af253babe0c6dd0402104c3859767289a22b445787f510aa1bc419683e0af7f0ef4980579faf3e5ba2997c6dd2d3e4cbc457854729a95ef68c786f4af7710345745333880a4a14999842caf7319c4260515f8a0a457abdbd17b0b895ed62069422af670c3474a57b190aa51eabd7c441091d596635896589047208c26d41ff83fe136a1bfc37f0ae15eb635986b119c147d62c491f4af57163c238849eaf5312748edc43d23b55e9618697a4890b12142a957718d665dc2bd3c3c1076e34f2bd2c3cd06b55e8e2208e90af431624add9754aa2b11c42c795152ded1da63b78768a947215440b86fb2946123a904c6fb2412454aa36c3c70b0e1b74206946cad635ac4446579f81fa455a8cdd19b026507fe22081fd8d4e41da0b8cd4b27fe358202fc05f03fa07fc3ac878b02e15e7636f83b30de95e6e1d9819f24355c562eb971486130f1c42a92b10fda4e6c8968e9f22a60dd41bc869502a20c22bccc40d081236823ecc25100b21d9a184c3090fb20942bcbc40d1a7138fe1fe8e3f07f55e5620481932f1210b2bc9c6c5253d) (q (ReplayFast.packedGroup 6 0x10e602f87df087207d490e962516060f1c0c997912435589621c87df2c4a487456b56258afe51ecac4c853100e4dfe1e384328873017c5c08aa50fbe0414193857f28f6212c42381210fd22dcc2bf819325620f1c0e393730be21b7c204937f0871521ebf98ce89aff064cc0247df9afe56243ef9486ab23017c5c055899afe0f1c2c395912b12017c1e3819303ea5e0490d44cb8bb61e8492782150e56132c2688e5f0f2156460c983c703ea486c200805f1ad335a43a7557988b61502aa5c6c30d4935fe3ef8d7ea9d315fca3d933390a6201c6cb4dc5adf64e7a6cec807085d35fe6bf857f28f6214c4038d9715b135fe02f8ae48fbf017cbfe46ad8dd21d1221cd5d70871017e08283270be256440db85910d5a1b74bda88ad115e22cc3d0916f10aa489c3ef8d7f0a3215e42e986b12e9214a402f86f10dea056c1d283c5245a07ac0c7855316a6120cb5e8b9c9aff164436e97b5115a1e8445992270fbe467c5bf47df8dfe10342ed9625074a4972356d5910b221f7c6bf86ad1b8a1d2c5da46ad9afe56440828d9d27921ab26e2c6b10ba64a14999889d114a0e940908835249a55e4ba44d7f8fbe56442c8810503ea48746e285790d6248c40ad922d29d21d2c6bf54e98bb6101494293332a9622741d281212c4937163ef9591020a37146ced19f0e9636726e2c591279248b40ad94e92a961d2c6e2554b8f421ffc6cbc405085d1f7eac881b7020a0c9c3ef8d9700be2dcc9a78b8480bf1ac42e985790a3217c436f83b30812067cbce958b2a96222c21b803b02421fa441c912b0446575c02f4d97ab22164492f81052b2216443ef85790d6207d4918815b245a48742e9874b1b2e608453a80d9042a1e8c3d48831114e14a439384cd2041608691696c318f20f14a0988a11b2548b61e7922c8fbf467c5bf919f2b22041490e8d35269e33ca3c6c78d0fbd5646ac8981faf6a22d4403981d881a10bac0dc4d3155d36766ce921d17c948261e380830cc24822c0cc1212449605610a80cd09c9604e320826ab01b213421957b181ae0852b59c4052f6156463a5919f15d22e141e3819325ce34d2a43c3c724322dd26a0c06b02312cc6add80f280a7116494595bb2bb6014a3d8c7b1043d13c628084f0965b12aca4384d6820b2cb40828ce48f6715fc20686dd03265bac3d988472d664512082cb31020a1d3a4c8c57f28f50416ac88b2d020a26442c8925f0b225ed445687a1302a0e941d98d41035607ac0ad8b8f29d307d4a74580b82b6452e2e9974893232cb48cf89910d6248d4a368aa6932326448a58af4ab232cc46738b2d96622cb43a7557f8cc21bca597c451013e1282596cb2f0bbe371c598919f2afe2cb2597cb2f2aff2cc4c0585df1b8e4fdc8cf9591301a0ef457481932afe34d2aaec5832ab92cb659692571c26601c5f54b2d965a601c55a580d877a1034aae580b820a2cc41de98151a4d60262af85c4afff11442c591db011e127ab28c0590eae5942bfdc45109415f6e2e992849c030f1c9474b31966233943a58b312fb6380438297ad245e338abedce012ef61c140828b310e96337c2f18ce315aa48bc2c68b710d4e4a7cbe1c15b2a8138067008b3119b15ec638296fb0e515aae2ef96ab0dad5e362028cd8ac4b07d410f82132af3063c9df4e01afc62cc47005273885a49cca3d4a6198ca2984b7f858d2d89406e1e38ad49c03335c90e8b709b8f16443054d718da240a25f3c45b20ed2cc63a5901b2f1a5ec46b88b310afe4d44b129579077a2ecc10097f92432486c8078801156a15441e888550df219845b14b31877a04146e38b311c022f9c10097f90b06486c400855110aa403c37c83d10cc232926b8d01b2f1a35c2bd8d78d20365f14682548fa91e212abc6d01b0e965f8c5f3903526a255e6bf98ba497cf367c90e8be69c031a9c7038e01253a55e2b7ed79d11162254090929722565ace2cd8600ac4b406c3a581051a3a34dc69296251a66601c5c15625ab7a056caa08b82a9b71b442df85af2c4a536a80dd01b077a1d2c26297812d3315fcac4d34128f5556e2df85af26531144270501b877a1d2c35984c52036160c99492bf0db21bd444a929728f65e42a74c5db042551ee2e68600a57f1004a69501b820a0ef435997c5098a100420492bf28f635a467694d30b2615bc2b596cd29d21b4480d81db094953a6228849ca8f704141de874b0d665f14262840108124afc99483d720361b4467695bd02b65e4456b85cd2e214ca626284011ad14afe67f8d6919dd47fe2bf955aa07f1ae43795035881233da597c1051a491f6e9aa88968a9705a497844c58d660ef4216880110aa12bcb7e859b243512be2a3947a895b2cbc90d4105820a1314672874b098a175c81a8b930afe1804423884902421fcc927854b040210143829699249a5294942971507c20f8c25684af03321aa418387db0589152e26290350a962e2281ac5d70be207d4729903f0e0a47fc2bf8601108e21243d0924f206a08528ffc74b098a338a81fc54b098a336281ac5d71d5b20ec265872a95ef1544ac444c5898a0416082919f0e9d13162a5874b098a2bdc5f3857f0b96180442988072ff22eca57bc6b32f8a2dd2262c74b0a96176457b84c526a235c62028d049adb14ec8ff929e898b0ef4807921d03ea371c6cf84052f8a44dc262901c95ef) (ReplayFast.packedGroup 6 0x15fca3d884b10aa21248b785cd1a1e1ac4a1b93051b02056c9ef96c31901399e2e6857f0be22ef4c218b9b0d62027c2c9819f0dbe1d82265d86f0b9a15fc450805f0356132c5dc8ddb03ea1ac4427947b27ba355c42388491096369c1e7812122de215418692fd260a48946e6815b0de252c43308c82899706ac2e6857f00be132c36896e328f6399c424874f22de1ba4bfa809f0b2640ec0f493e70a06056c9828de2afeb5fd4c1d903aa82b056cbe844cb80be06ac1e792fd3086132c9ee96bd1b5651246d244cb80be1ac426596bd1b554afe9fa80269143228402f92bf282a613ca548d89075a3572a54d85300be15fca3d88471092212c09087a110aa612c17a94a8b09f505495f985300be613c58e8d5d0b1a0efcb628c88b09f50541d288a130a615fca3d88490f42613cc38d30b2f5f056ca625415a57e228402f97af1a22614c02f857f28f6211c424884b02421e8442a984b2952027466d85db03ea1acc10a84af019a505410e54a98bb607d41ea9871013e4bf4a54984cb0e361b435994d718e255fc6c0586d9aaa318ca5b8d3cb0972bf457798478d66535abd7c8a103ea017cbd78ddd2ffa36b4382985930795ebe95f88a130de10643a754bf991a4f3463146fb9bae4f346aa44198b1a5b140d5851d00be17dc374857108d610642c6857f28f6212c40b88551092493c3d085db298a056cc3581e9297e01d437d866118c64c3c63d46fb8df6612c24954bf9b4a4c3c6aa52bfb0a6017cbd79847297e4afc3a754bf963a362404583b519114afec2988a12f5e611c1d281f50afe51ec423812130da61bc2c6818103d652fc0c792bf043d61bec29984eb0db15fca3d88470242614c02f986d011661bca5283b518f561be6c184cb1af161b658b8b09099715fca3d884903ea17c426557af80be3444c2988a1308e07d402f857f28f6211c424884b02421e8442a97af033e1b7c10e86f901fa61b4684866115b6022c62a586d8bb6613404f8adaaf5f15fca3d884b102e2154c29805f15fa360c2c6808b030231c4c358d810a1a198437d86f90d4e1534bd7853eb0d721243d088470242176c0fa809f309a07a4a54c0fd2951611e02f93c915b52286c29805f30ae2aac2bf947b1092212c92788550b1a17342bf88a117161acc98794d717522e6cb628b572e3a611c36c84189143022c9e4818116ae2e6ca5b88a1176d61a60238186b0a7017cc298d12b0cf17640fa87950f420844c32c0dd3079618e9259861a5224dcac2ec55d0ab66172c2fc6b10ba61464ac586f50882222c27084a9107561662ed9858b0bb0e741868cdab0b7178c2e2585580be3442c29d84500be61548cf985303264b9c687585580be615468858598cf2608c988872ab0af017c5df585580be61140fa85cf0f3221243d0929b0326211c090821d01fa212c9588587029a01d40e39853879238bac28c05f1a25132e38284cab09f017c56d584da5360532c25c44130931a9c29f58478dba2f0ac22c05f16ed610e5de9449176d610663d87971611548ea919544b06f60dc44a583f915e2154378583d85e632baabfc3bf2afd5cde1e781ab03ce52fcb9b583b8a1a3742c1cd4232476452ac1bd297132160ce22e84e2b0631ac49ee582d88a2138ac13c6c328dd600e3cb8c54aa6315e4a9854b78b0652da8cdc579151d31de2bc8a978d624f7a547c6b12f39041621793850429017e547805f3062041454b919b0e6a31dc1e98a8f081a086c2139010952f2a3c8cd86dd00be600cb768193033e2c12547cc7700be04141e68a97279260aca9f98330b2248b4b62815b2df6118c547514781b2110c8a34a8f951e34946998d1d17060364221857903ea451a547ca8f203d5bee2c8925ea5834b0494a4a9780be609cb7d982c95272f8c5e5844317a92a3e54b8a8f08862a4ac16d19b0dba017cc1696ec99431a9c74a4c7780be328463b8ca12336017c67b86dd033e5bb2ab7d56f28995b6e10496da9943017c6509835878a317a650d6fb3066466c02f8ae70326161ca3687ab2dd61a9c3c9937302b62d8c96f91f5194160ceba4919a98ef0f141d98c76b0630ecc67b582f80be2b9ac16c19315cd60ae04c817d03cd466e8cd805f30531d2c69d58238bb2037410a519b80be466c69b57f380be34da8cdd7f3233621e44238121226a017c67b57f380be608c69d919b10f2214c4038d97020a4d3cbf9582380be466cc118d3ab04f0f1c573582380be608c5735825880a412ac11c6e910f2211c090819326ea493420094d32fe56086696810314b15fce02f8d04a337017c5c14439a336088202fc05f08725d2639a874eab23174ca43c6b1250912b6256842c8873017ca4384392b22589690e8cf49b8b215435384ae8873521c02f8d3908720414a43805f2b224d3cb1286b12f0237146815591a90e5642b12d3c91a61521e21c805f2c4a1d3c2bf947b10a6201ca4397492a82056cb4c83a5297e5fcac02d1ad0cfd5fce95f842e8fbb1f743c6c1510f1953a62bf947b10a6201c1d994e8ae935d241d98b72ae9315fca3d8853100e2dcca74c4090861521ea749486ac4b10e402f81052c4a5af69a7874eac4b10e402f96bd0e9e0414aa0815b079e52fc2e6857f28f62124a7493c910a6201c9278d010d621ca437e9625085d5bee3ef8104ad7b53a45ba562588021d123efc3cf201d))) (q (ReplayFast.packedGroup 6 0x45942164dff880a10346dc4815868220542f0918715ba20541a085e1230e4b143a492571bfd4b161a083c70b0e20542f091870e924df45bc81f5251e056c0b392c51a314df62068d1e9bff35ac5e69807233e37fa962c6c923e92bc635391f4902b20545728341102a161c1e38af116522e0467181f502ca4a3a594c7472f2d2bc61a0881516522c94bcb8d3915e21eac62e4af1878e161c1ee8b8103ea4b14578928f19ea056cbd252c583261a9c36493891a612ca640a8ae5102a5e041e3819324322ca490d503b8d7e52ba594c1f5176120565948815164a5eec56a9351154920565948815068240ec4298807164a4df41e292c4a6fb5eec216531b877a4c162bf9542a58b0bd4561512b85125b4a81dc57f10f2448c3008ab10b961b2494e8aae9bf751342d2821e96530f1c3d98b29164a2e140c9953d19cd35fe12e825b07e92ca640a87b3078e064c2bf8341164a2ca45c295331a6931a643c912317c92ca60c986c9238e4a740ad937322f24ac45eb884b2b6d2c963a3834095e344ac3d783c72f2a35fa565c6c92635205640a8d1b15ba448c42592b103260f1c96f8b78902b0d045658b2506822054b7f8c6915e24d443a3840d165131a60c987b32a7a1d1c6b54b25964a064c1e387472dde380a565cc6905ea2b2a634c57f0b0e2c92565c34115962c8c6fd87b30e8e37fa565cacb068231a45928c910f561d1c7014acb878a0f1c5654c69868217943649151102a609467e4815955a1ecc3a38bcc86830d04c2847918b9e07d404f936b03d110660ad81e68683017c1a08419308a20543c88935ac56344240ac1f50ba6205489148a18af2146437894ef1116225441c9297090217fa3c8c4190af21ac41a0985300be17c455581f51142177c92f874b16421bfc36e923d0f36617c58483a50f2222b4962942315fa1004c2e47918af21ac42e985190f4245bc3c885290952110494d84e2914307d42bc85d3163a51ec40ad439109211043d098148df70e9437c441980be0d04c37962b08322ef40fa8deb0b9a15fca3d88490f424a6c4258855108e048437d8dd1102a361c0cf94b7043a321c07e809d02992056c37841900be0d04b158deb177a15fca3d88490f421bec6e8884b10aa2054b718d5b2afe5314a0a8c86902b61bc20c805f068258ac6f58bbd0afe51ec37d96bd1ba258ac6f5857f28f621243d08bbd1b56492c0ad97d1190e198481146fb90921e842c997af30d510661a0962b00be17c420c8b2f308a176c68485830df620546ae8d890d66067c36f94d71116223492787290b3a20e4235846d0dae379240ac6fb083252a4c22476185ea0f5237dc05f068258ac5978d090bc616340458181253e14ec2208d110d4e160c02f947b10961bec3308c548df7205c42a85830de61bc41d2854d2fb110661a0962b00be344402f83412c5616349e496c50ec22cbc37d8583102a176ca3d88491096493c42a8419114219849098c8c91431bcc37886dd2fe110661a093c9165e1bec2c1876128f621243d08419074a61c240ac6a70d664a846ae815b28f621243d094c48df71d842c696c527920d04b15805f1ba65fbc2bf84190df51d860d590870b1a5b149e483410bc6595428e962b00be615c47e8b8b16ae17343598761176e55fc4468895249e4a5c942962117522eec2fa84b52c4e58a48bd85c5022247323b0c58d0bc61474ade8451013e556c0bc849f0aca476c88e84cb897260b21a0c05f1a16132cc3785d72076017c3a583412dca343c35885790ec22054221852929de20b4330926d114207d417a8c8d27ce31c2450cb9b258a2f0a3b0c5790d625b942c885d70be2027c3b081f5126a22348b784c7260a1bfc0ad88a12d864d6c6b04935813e1bd41d292fd0ada5632450c5790d621464b7285f1191a36349ef83b5033e222c450958a8ec315e435896e50be22e6c0cf8760902b2edc6eb8d8103ea4f9a1a0c4cb30de164430585ad0e96175c81d805f03565b1440a8935068231a42c197f526fa110c9c597f10dfe1b743cd94ef0cc2318a9c5c583282652fa9becdef190e356c1df93cc8683175c04f92fd03d20e940ad83410af24c1441888a3271660f21a0cc871ab60d04c1e4c69afde2edc6e885790df524d6b6281ab0bae086cb29922d079e01d404b808d013e056c0bb8c690b064df4982844310664624c1d97292962610c33089351262009ac21c58329de1534249583b88da140424857299bd25ca4642537d8b06272c4e48def190e009c36e866129621bc46f188930a0246249be57f5977a2d5c5e184432e53198472fc6dd29dd31a62eb85f104362edc6e889c1137e375c0fa85190af24c1401386ff105a52c46344815899661bc2c896c50356182c2d6874b0bae40ec02f85f104361ac4b718bbd139627246f78c872ca648b41e781f50dfe01d404b808d013e05dc6e880270b061984a588de3095614049be88151cbe20eaa58c10d2c5215ac14a839f07420c3421253e78be21bfcb94503ba33e132a733c5831a11132e26598549143110441c846b093d132e2bf88a100be17c4c3784cb1cce2ee46c18ddb033e1b7c28c86b1287251ec423884b27ce20e442a945f1b99399e2e6857f1cce51ec9f38d0f20761ac442794371aa94f9e424916f0f42211c09081f50b9a15fc04f8593309a61ac07e815b043a4c140cf8d86a077) (q (ReplayFast.packedGroup 6 0x71c1a0874d136a31720e3cba7136a0d0443c884710a6048440391350e8e071cc0e8c78838f0d0420c81c7136a2e9c62b8879109245bc6538747077a214c40385cf0b061244a8f981d0bce31b49678e0922a2328c35385290a5a11040ad84e109725cda248c1c703560d0420c89b5174e07d462b8879108e0484424916f1096205c6538747077a0e942e785830be2327436e840d24f6087c2ce87090e0e153c0ce81990cf6249c49289291256319c28697c710ee163498591d303de53ac0ad80b100ea197432c88ab280200dc248467b974e07d443c884702420d0420c8583038e26d462b85cf194e0e941de884922de212c40b91350e8e3274206821f0332153c93d87070e121b741ee8721259e0c343d5865d0cb224f449c8937107e1844433875b0cf60c2c806493d8a1a5f1c49e893f0c221d6c1859008993b31b464e92cf061a328ca1492e3286d329e1a089b5174e1d1c9b78c6098d314eca0c929e98af0d043a689b518ba2e9c43c8853100e365c59289b5174e21e44298807303a31fa5d3cb4f136b10642c18661136a07d41e28ac5081a0d043a68b251a724ebc4da4ac5958a10b24dac341164a10643a68b811bfe0f143308583136a2e1257bd4dd10092b1690d8af7100126d636e84850df21664a6f44858dba4eb20e3c3410e9a071c2428ac28f570e9443c884b10aa10642c186f10d4e5f0c1ad4485838e2b941e284190cc2071c3d58b250b0621e442588550df21b7457441c788321eac0fa8485164a26d40e38ca6890b0f1c0c985830be21b74b75840d228a222c3c993c70b3a1be48a984850f5d071e20c8b250f5626d41e3819303ea160c04181c70f260484bcb821e936b173c3d9879718c11eae5528b2508320d043d58b610f662d923d5c7ab0106392c5da8be90b06064c90486a70f2e171c8a84815877a0f141e38ac488331064265c74d0681106640a84cb136a10645928c571bf62e9a62bce11170231a40fa8d3f18ae5e641ea92fd031e486a62bc341269a17946d0827d013e4fd42c9936502b634fca8b871303564bf4bcb8c5718d636446534c57af2e147462b8383070e3864ba78979004e473488e85c5018a0532708c593013e086cb299799084e4072704c1772db537eea9f962498d334c4c038ce2974f2e0420cc9b5102a2c945d38879108e04846348dfb08324cfa6fdd135081a33e2634c593013e06acbe181e8974f37ec6348e09174e4e646ca9137170d2e9e5cb931b174d3826204840d174d31a66fd8593013e06ac97e81e9074a056c7048c690dba38426cac57f1b2938465b8922116fd31a62bf8c69172e2f9442485c90d725242704c1ab25fa0e946ff84310afe1ff4400880522d649b442a92970aa21bd430086a70b32172c94e944d17ad315e72e8c571db137fe2068b849bf7164c04f8341259e594c6ff83a507664bf45d38ba1031e10348918847024249b46fd4dff813e164cb298dfe9c074f8497e4dffa60a2dca20cc09f083136862c9817f00a5315e7f691f3053a3fe25ced12316fd26d64da8d1a94c34dac94f49b5973a29845ce8b791b4220544da809d079e403c1e28c569b434df49a88cdc9b2b1ff44028bada4da4a5cab74b9d89965f8c5d649b5964a26d4530ca61173a4e645e64d19881a4d424dacd95136a20540d5858d1a3207a26cac815079e079c68cc15b2a822de25d6cb7914c321e44238121226a33b24dacd1916f2601c66e44cb902a29845d684cb164a027c4da921d1bfe36846ca93ff074a063c97e4dff880a164c04f81ab2ca607a469f815b260210b46ba87ff2f8a601c3d086a71c224a5494e85d91c1126d62c9809f17d226d4b298d3f2601365690e84050402164c90d842d031e1ffc40081e90f4221540ad9295095e17542ec86a71b324a746ca49b5880a0804bcd8ba28997164c04f8bb1136a06acb2984cb03d234fc6a797851b92056c6c8d1370dba49746a6c7ff0f424d7a4dacbb1243a35f2265c5f703ea26d42c9809f068206ac374965303d234fc6a7815b300e37042f293f5210e47448ed96dd1a9a1ffc3d082130bb2132c6dd4d4daf0210b25d6c81514c2027c1a0857f164a2eb46a6982508330e9420c95409a9b35342bf91650b92172c6c892cf1bfe0ef47014d918afe36441d98ba0a2cb180444d88472a162e9a6a6c57f0b26027c0d5965325fa0e94c128d4d0b92172c701ce032f8a4c043538be5253a2f5a701cb9717222e3caef932e9a9b1014100889b22ca5fe45cb4bad975a353443c8847024244d46744d4d976a4e645cc4bad8b26027c0d5953f1a9a07a41de815b2a822ed45aa86dd24422ebc70185cb165e2eb2701c40d0afe18044298807270137fe2bf8dff0b92173c2e58b91170e2e3caef96fc9bff10141008db3a2ca10ba6c8d8252a8610141008ba10b924b126b3c40919d1359689a927f10f1353604f85932ca6336269fc3a507660ef4bee92fc98cb1034b524a61902a04946c88db307660ef41e28d671a9a319469f97d114c2056c6b285c9224621243d09295171936ce6c883410e8e37fa6c8cd911a3620541e28b792a82056cb618c569b2320541a092cf04361d1c212937d20220f3c6d993891b22380a6ffcdff271615fcc12930117994e2e9808e029bff37fc6da8d4d26a22eaa9c4c57f304a2f34b338bc69b6737fc9678db51b662eac2e481f5258b) (ReplayFast.packedGroup 6 0x4342fd8d3f038e125a0b8c10d0bf634fc2a1808f038e05c42cf8ddb17721bee8b891228b3f071c04785fb0a8634fc0868171092f5c6c687448f8cc20efc37c41718afe355c6ad850d0b9650a422185ff02b6212cbe88855102e318c330848f0df6125a086c57f038e0d0408681711b062ee43a3965b1bc105c6086808f068217942fd8d3f0a8615fc0e3850d0b9617fc4238849109604843d0885502e237ec592859f0682071c0fa96e5011e02742c6857f1c221a9ca6b86f51b1a0e940f7818f2d0e087a708c5e51c21167e2bf8bc30b3e2e6a6fdc1c70bf6150c66d41719096215442487a10b1a11fc2bf986d02e21a9c94f815b298a15367258b9a82e355fca6b8c70821b023c2c683410bf634fc2a1857f038e5b143a3810d1bc2355c6418bb90dba19841df85cf275504362e5857f038e023c2fd8d3f068217940d5858d2d8a150c3a3810d02e21b7428685ff10921e842a683a5077e07acbd78b568a9b15fc2ff884b10aa21243d085e50df247fc33086a71c222d5a0b8c57f0b9614342ff884b10aa21243d08bc3191a07d433081710a9a37ea086c57f0b9614342ff884b10aa0d042f2808f038e35844c6898f18c61b7433086f91bf60e94235846d23a604346ac4dfb8afe14342e585ff1096205c2c694a3299a125269fc1c71a222c942a18dfb1a7d3a3e5de8bc317161ae4ab34dfb9bf6150c17a808f013e164c1ea93e103dd37ee04785930afe071c0d58dfb17721e462e7860110921e843c84dfb8b96023c04f8593035607a40ad857f038e2e9c30088490f423a3a69fc57f038e375c6fd8d3f1b023fe6b2d8bb69bf71b740e38dcd1aaa15fc0478341013a5fbc6fd86dd1b9a172c2bf85e50b1a2edc300884910961e8442a86f50d4e3846bd7929e9a7f071c6e68e111ba2071c6aa86b90b9615fc0478d3f074a079c0ad942e9a7f1ae469f95669c23023c0d581c71b9a172c2bf858d03d22edc0ad94e29bf73744ab18d3f82de2eda2a1c1c71a222c9469f81c71a16023c1a092cf08fe37ec04b8463013a023403a8583038e14342e58e1103ea40cc2218def2cb6160c2ff884b102e272c6f789c91b0e321c36e95b10cc236ac24a91cd26ce150a708c5830b9614342ff884b102e027403a92cf177a110c70884969bf7071c6858583011e0d0496781c70a1a172c2ff884b10aa3fe4a5b912b2d86056c6fd94292cb637ba895cc8d2cb62d5a7fcc5830b9614342ff884b10aa21243d0808f06824b3c0e38ff92852056c0f383a5079e5b9437c86612d8631c27fccd87079e079c0ad8dfb1d1f6194b2346fb80ea153437d81e69c9752dc5ab4e118cc22d5a6fdc15b177250a45de4d3f838e34440e38ba7164a15fc69f965b1a2934fe0e3808f201a027c2c9965319d532762bf85cf0c02211c0908c9d2cb652946d84c9d9b1a4e946bc4c57838e3442265c1a502ee07a219cc44102b64e4a0b8c6f90de20ce4109408f9ff2132c5d38193038e315c8e381c71a22315c1a081710bce2e9c0e38799193a023c69f8d9d8d4e454269fc799109245bc2e78587243e361c653c1670a59023e1a08ba726ea100418683f504b64d8410585c103ea064c3cc88470242087407e884922de173c62b858702e2179c0e3951f09ce454427080eb0d4e1b1c22091cd23ba119c294808f2256392c1e48c86993b212c9588c57164a2e9c2c38193038e37ec0b381c100ea45aa62bcb25174e064c0b881c718ae327469f82f51d1d32760c98c9d1ba635746f9929d0782059436e8ca6993b54ac6aa95bd2a32056c64e917898af2c940c98171038e0d04364929d2412367470881c7174e2c942e782f518ad482636487c8a38f471c90492231ab948260c983c12719471e6f5952b1ab545ae0b385d5032607d4423884902421e8410e9417042145960b38d5a82e30d043a68170a01b071c6844ff9838e2b6a0b8c1c715b60bd40b84ed98bca1b248a84e19a23a03e269fc1932a56336a0b8c193174e071c592817108fe34fc2ec8e191d1f3224b918df29c33071cc014e11af0e36b262bd8410f2e4e9464641718682071c5d38b2502e2161c70c8e1118ae32246ee8deb0792059c76c4c578802161c5d381c706821e64424916f1c960e9462b8c9d0792320c643937902ce55aa70cc341038e2e9c59281710b0e3a3c70c8ddd1ba63b640ad8165238e357276cd86726e53a3e2f28713193a1b243994e198f32212c42a83410bca161c0c981c72a7a45e40ad8d090b16471c94f8d6118f31a9ca7e41718b0e064c63c8e191b3a05c4747815b02ce471c6fd4e8f832607d48bc9785251d392e0c995331a1d38662c3819307820594a9e93731bba36b43ca85d90f424c7a708c19303ea4f1c9ba87af191237ac95883c925bd37fe94f85410b1646d26fdcdef27fe36aa6cecdd727fe36926cbc5c902d21ae4b884d918fea0f8a69fcde11b9a320c9ea8b16994f1a9cba24ca3993a2b241df8aee993b0f041e48c6298f3064c1e48c8d27fe31ea636c5031bd1319e16f900298af21945648bad876e31c25d3c1c716ed26d61de8ce2927f497449ecd4d085924e6026818a926f18fc132492b90f224a66ce8852924f0ecc1e38b02924b0f1c56b48ab809e3a3a43bc805252e58720e3c2f5038d1f262f391508f570f1c552467b91162eb444a459d8ff61f22248c5230b8910660ad9294838f))))) (q (q (q (ReplayFast.packedGroup 6 0x544a982d51106ad31fe6dc97d318fd4bee53f92e98a16373a96ec5130a0e2a0a965c0912fbd4b2629086d2a58b0c64b6c529b8dba5c72904cc8b0cc202049ab84951bce11ac36b4841908250028e3c25d2e112a1654492cf1509462e0499174a30b141c68651798d72535a8b8c5c92e0945ae27284e70a6e52628a0c1931d3d44ae8b0872a9b375c5c6cd86b91a8d40363c5880e9ff317242944d67880a359a7f7c3bd25b93f3e05191749d1f01d40f64e4b85ea46a2708c4b509f50d0628e85f5096a58a41a04e038bea4c5a6cec50b0206209409085a50b42529a64ec45d0a75315eade929d174f056cac149358ad601ca47ec80d10bd17c604084948a8712d4a64449180fe04d2240c5f52c52071a1a0d6272f6d087625a96290bea11c4a3381c708a6453a0e3c62f22f64b2a086c47709f902361a081c7011e0434b1585e70a86023410e8075013a12044e789cd1aba322433083bf092217c40e681db177e23f48e984b9114117c6b158c89077e19845df85f111fb37ac35c935b25f61bca2f8d62b191219842f3858d254214ec35384410be211b46f284b51141124604e962b19120efc33089cd139e01d407680e702722efc65792f904c21f9c6f5858d02f24a8429d86a7088213742f8846b08da24d2240c4810922023c10e854308fe0d0408680970bce228427285bf08ce190c3994491811e087404e808d0a86160c1a0810d0bce071c24883d511fa315c0e68ba698af071c047810d0682179c2a18583011a0874248809d07aa23f42c6809703d64a8429d81a52e563f6c21d88a1096a12e462b48fd993a056c0e688fc993b025c04e80ed04ee04e4073858d03d64a8429d856d034a3f6c21d84dd09fe315e97c898d138e141c7e74491811e087404e808d0a86160c1a0810d038e06ac248815b03b623f45d3c8a12a3e12d425c91d3131a24c44e38661077e141c86948fd819a039c69f890111fa474a248c341038e023c0868543043a02742c680750bce4c2c950853b074a1a9c24884811143179c27344918882160c25a84910be219845ab8c850b9e1bde283948f2c4117c62c186f32316124a248c4b7096a16cc21d851d08d611b44e384908903023c10e809d0a86160c06685f109010876047810d2c56087462b45f183ea173cafb8600843b0bd41a0810d011a150c2c185e7038e17c40fa85cf0c02211c4258121104a215437b814d09ce03f425484b5043a41542a88d59091e321237bc5f10b9e150c2c18e028be30d04086808d0a86179c0e3821b0902053427284e70f8a12d425c812300d62d5c3308f048a9b3cbc838829d212912460d5858d08b615c4372914089030d04086951f011a150c2c185e7038e03b407380eb0e8e2e2c47e8b57195e09dc5e1866104c25f045d4871309022eec2fa84b50222009c8e684908903141c7f7408d811e0434b1581c71a22023c240808d068204342a181c7012e4b3c23f85e70be2139c27284b908ce1534363874722a232722f8d51f013a160c2f380e70a9a173c300884b10aa1d1c64e8e0922a24be435389310dee266a2a6d51f013a2e6c47e854d25f2222c704926d17524e9c3a38bc28903023c086962b18ae02341a0808f021a4b3c2a1858308fe179c0e385f104361d1cb728ba705ea053427284e7096a12e4091918522a232745cd8bbd114215340cf815b09012e9e0e3808d0682023c08687472dca150c2c185e7019a2e9c2e78c9d1a7e18048a8815b10961a9ca6a81e6974f071c0468341011e1d1cb7292cf0a86160c2f88b9b177a067c450815b09020bd42a644818b921464445888d112a20e48b7929727261204a8748a1838e023c1a092cf021a2ef42e4808d1736067c3a38bc32dca150c2c185e70be25b0c0f38b57074a1984bb388a11b3a2ea2046c08f021a58ac0e3808d1a2124d627f8de4811b023c49a83410a86160c23f810d174e025c96785e72a3e384427384e50b8212e4233861b011a4be40ee941a9c23173c701c60110921e840fa929a974f071c0478341259e04345de85c911fa240449a85430b06179c046855903ba1d1c5e186dd174e139c2e084b928365cda5d3c90101ce04e4b9b8e0928362ea42e095b109fe141c5dd4935811e04340e38935174e023c1e781e702b6150c2c18dfb8b9e538a6c8cd91115934fe2e794e12c8d2c96a76852c8a87023c806854306820434b1581c7174e1d1c68881c72dca023c2c9809f068204342f3857f0b9e3274300915110961a9c42a86f5074a380a3c8c3d33055150e2a1808f021a58ac0e383410356403404f85932a7e4bf4b2981e9074a056c59282f3195e1d1c69f8791191257fc6f54791811e164c2bf87909a7f3a3c5df4b25811e164c0d5809f03d2056cb29810d2c56071c6ae8d5b0b925a0c5c5408daca648b404b808d02ee009c2cfc4b901ce139a2a1c08f0b1a0d04967810d0a86167c04f8451093e15b4a8c97f68b3f0d040e3808f021a150c3a3962b1ba6375c6c0857f1ff1150e047858d06824b3c0e381ab2d8a150c1d292fd2fdd150e0e3808f021a0d042f381ab210e1d1c2a186dd0b1a58ac5978dd30afe2edc2e786011092212c3d0885525d238422a1c58d13aa375c04f845127ea127c27084b923b5043608681c706821d3468844978ac606a4964417188ee15c2086c1c7021a05c46fd84971b065c1c6ed44979bf6) (q (ReplayFast.packedGroup 6 0x25263a68cb8928f55845fc92ef195e0f1c5b39301195a081c36e8241148a182430381b71292251ca80841719724cac37f85db196a541c9e183cd25b60a2c144917b0d964a7c94c8be70306115c65980f71962029cab1c0d900fe143c75f53c3989a01f421987ff1002493c95893c32e2d55863a58cbb24ae32ba977d56325de2b3492f874b0aba16243a68caf197632d465c805f078e1b745fc95312ac25c7aab1c74b2ac632ea977c5910c16164492f8cb30e9a177465a874b195e4bbc65d58518b22090cb62584f9b2a10bac26c149027a08ca40cc6b1273e20648a5584b840a08cac22c0f70bce4472b89c6dd307e5c4ac21c00f06494f5e9eb8fd6b083432c1998fd6b05760ac196833720a560ae82b833121654f5e9eb90cab03b024c04d972d804e4734b9653778baa4ddac0ac23d27c939461168e50a3cf076cc0a4e37805e38dc8f39118b02b010416081412e8147ce8f99756b01318fc171962cb007069c11f968eae2b19e47c251618afa1434b8a91612bcd593e38582010826593aa92c1652a495fe633085072bb15b2e385841105f65b2c9d357f78e0a44fabfac3a70859510e2bf9442afe32bdc217435da73e056c17c86a706b95f7637f97c4a87b50f4317556b847e1644bee956aafdf01c414a57ddac3e08d2ba8c5cd0b022bdcba8555b8dbe556aa19c57f28665a7abecc1a9012645ca0e1c197076e070abe2c3b125515f0e36e83c724b95426a848744a24b158c2aa91248def15f423686f6af834a2c63454c38bba4a2cbaa519d81d203bc0134e5d8a06579ca618846907b10dc41e4869a33a21a242cc51f0a4216e42dd88589cb7397472d8570af6f40741ef9002a3e70e248f957af8fae0c1abd3c1ab0b264fc2bcdc66b058d5e668d3826a9ccb3994134541fa83e109abcacdd30a123792bc3c015001a02a2836d0bd1f9a41b41999052a17b42f47e983311fc942f619d832f2179418e00a800d01493f7e8318039007a3f7a831cfcd0076418a350c6990d420d7abc0c15102e50c1e34a83068fa702dc8fe81090eee1f4abb3c63904d1001614280050589127eaf18fd5093d5d8e0d986ad0b8608eaba8c3b125a955961d89564a5cb1614972574f8b26476c0138093093d5d3602784e2ae8b0184adc5737840608ca596c5d923ea41dc0ad8441165a083ab94c1a9047a043c1195447813e164c2f184512b7a368424f817923b6039ca23468185be1a023afc1510a4e1a540b9875f0d7940360b9900d089d5c9e1a6911aae47005c00e811c97a317242e585cf17a157662bf95d8ae3b15fca1a51878482461ab8dd5b72e3358040995717a45247d2409c63709160224409844aae13458c925561f83de07ac03080412c3d5c1e291851d03155c0e2c6817f2e05509e2eb80d9284e5512b82c3552ec55bfe02b802b024e021271ac6330c9e38d2b7ec2c12dd7077c05256dd81860b62b6dd32523e95b3e9ad816f106e1ea410756bf80c2029cb5ec00d023956ae040850f1e311256ad5961b036208ea0ddc5850a9e06ec24a53398b1a4ce2029c58b00a55a9e09c80b9014a009cbb482032db15a9685e906d0652432ab4dc2fb21715a0e86383652175590eb21926f2d3d22a637f840d03ea1ec421785511151599e358946cac8f161c1e386f4ac8b176c3d0924f2496588c94256258f3e2274925939f2c47056c57855cd8b1a178cae692a0ac3b13dc27d8479023157fe1a8972aabdf019415a80aaabbf482ca7855d38cde0b4aadbc5cb0a22180aa61c5ed0b96530aad8d2172d3d560e0aa8184ab0308fc0d3941f2ad512462898490aaff115427055138226544c12085ad0b6213fcabcc56d046555be423926d2d3e212c36e819708160c22ab5c1a7047e08e2159c38305660a42ab4c31d063e005c30f8296a32f07ec8cb556399661d34ab1919f1969558e65792ef99721ac42bc805f2d6a2fe4656926125de32aa9a4d34904065a22ab0c401080e44cc6565507a64617e428e85c5018a541c1fd555b8afe5602aa4c167251d550e0c9952aa4ff529493f8990aa67173c4445305a60a0d6aa96c6b1245d4bbebce92ef2d4531961dd921898433194610551384825a9aa88c5752ad14b1610492c49ff315d47fc54af8dca52baa85c5772ac153b609c96cea9d7164cb5f51d78ce25d428eac38d07ce47548eb82d8a9c70edcaa4427184ae09c2a70c5d52c45537e28e95eea9bb008cae952c78b064b1aa3ec58728f953562e6969aa41b0edc90651a384a6468a414c0311051533625b8672a98b1734b8c947aa97f0d2c34e86d4a963040c69754a9840249b4090870b2c894f1e25a87131c464f1c8a787330c861202a53c0c31a814abe20692aea947144cb0e53ad8a16180c9d68846a9231694a9687fe915322a43fe473b824249b439d873d0b4a5902a47c6ff074e4aa2a17d5732af209faa0bc43f087613a2a0ac31b2e99503637f872aa7ff1bf439453e78a46148419053d5896a5c9a9e3c71d27554eb641281210206088c110854f28194eae2fa84b530121b5a8b8c57f22e14e36bd38aef075a2bf233dc57f0cf52bce1de83c715e54e2e1de83c715f53f3e1e98fce89470f4c0518593094607b29c4c55d07454df61368356a6f31734987536f8972032a9b3c4e709ca12dcba882ed05e21f12997c7330d8218bc3638732a6375f4c67e53178a3e) (ReplayFast.packedGroup 6 0xf046335861b0c2083ac1dc5e525314f863fd87d48ef3199c3bc5173a2e6164c9f054bf8c8a52fabb7c2e521315af65bc8b7b08862dfaaf5c00b2d794e5e05c976f2b7113ce2368443095660ec9cb84f2abab208426b52b3832e0edcaea92b32bd55196a1186b128c94c260c09308a4df1c2ca26926f2bd5635ea3d8545284163562c193ccb1a7170427d5553aaa60b54312832089f308cc2e084f8ad53102c0cb92e52d521e4a8d0c80107664682c68c1653105633e25284a108aa476a923d24725160292c2bc1650baa615ac66c165319562463609890b1971b741de893eb1930f1c98058c782b64502c62c5c109c14f8e0cb86df27364f8c34b5281832e0bec94058c38dca0c6c1ce58b5b16a56da8b1c0d92b6e458c10758c1830214fa926c6010a8e4932c5fc1f5243562f60d38421046956c620395b0b1770f1cc4c52338b0a48cac5cc56b09ed62deaed9572abbf17ec4a35171878e45c28e0d1c12bbd62d68b1939083e307c41ff58b381725872c57c0c52ed1617e25e84faae4f179c8a7563b8d3a5c9a7ffc5af0ce53f9e7ff82a91fcd57c61d595f0a9070104a4155498172445a961c3b12523065c9e29263a5224b7a8f6c09d0491477e3d09390a3b3013c231517183ea15ecaa443418bc60d02106c021004a083498b50b782d245c281ec4d12c61332e2ec8d6e9983100c85b4c6783ea064c961476b83ea4a3a143c2870a0e332a143ccc50a063302060c231018205d6b0e811e805b319c0168fea810f012c8f6402da07a05d416d98a1203e403c32391a9213253fc14c82b11dae408c7fb864f00b240842468e3510ba218c8df876b050e0d9480483491f8e06f40168086a07b05d463382db1fd6407c15d91a88cb7193432d500da37e09423bcc65109de042434687fb0ef11d7e02591df24c51d4612980b700ae1d4231ec5270c7a05443af8679201922161ee8324901f163494c417598ce3fac0ba8299057a0ac476b90231fee193c245863d0cb758ec128417598ce3facc508049200618f421b866b04a60b6c13b973d064e408c81498af1f8e149c01d903d201e0d0c80481510d2a62cc23f91d91016203c3eb883f0f16221470b83070cb605d435e985f18a962ce34a81510076149c31e843731624764405880f0fae20fc3c588851c2e0c1c32d81750d7a617c64058b1890e4082c57d73d20520b6c024902304ee0d3c377900ea3b300ec8ec58ad80b2193c1528286b157018c0e980a4b15300540784e1782a2385a900c0b924016286c508f4cb14f319c81258a58582076c1ed509980864262c51c4cf208304b4546503d8dde40a280bd041202e40f2c50d02505c2400a50dca1b0d6628a2c4fc2db01ed468636f978906110b1e163863f23421a02c4ec24301195e260cb9788b13708f493b97290f22009ac4cc16725e148a6136830d079a0fe41ac86fd245106ee0dd84aeb12f09049305895830247d2a71c19729c553de206873a84cf190422694f704cd01ee2c580ac80ef01ec03b55dd80a257729c1d49d0b865222458c24d0492069ca2d4827881a52a49c145978afe141c2cb9055104a209c42388b10bfe1664a2656438a16590a2cbc57f0dba16842cb953890ef21dc218589387664b529f5c5790d621b749f556a780c200fcb5347b183ea1ec421785510ffa1ffc93687a126be1ce2c48c70f28dd55f62ed957cafff173c06b97feb11f059c9c9408f848e023a3bac40d26e9041e3aa8775020d623635895a283ff1e943d48821114e1cac39385a103fd622ec1185a52f9d5cc62ed81652e6151761f8945c994f17546535889878e12bc74f588582ca0eecc42816b82d6083ac43c7ff086562160969883886621340df5881912e201c1dd8432b0ff00fc053987d802a03caa28c5d502ce08428afc50928811e76284846d0f3a06fa0e0c5d901b2457a0ddd45102b606fc0e086ef037561ee2f285c4b0f307d4a6a5311a62221eac3bc207034e08f411a5875834e08f4b4758739bfa484ac38c09903d961be1fa83fb04123f6abffd7190c0504d62198135074a3a3a2d3c7050a321ac42d388a52fb535be0fa80d90a0a35ba9dec3c52779560e3c18804a88f61bc2e085b12b7a60b4a2381552b06039cbff9324b0df17042d8845501d6138aa46c5e7291955ae0d3956aae0b1914b82586d84ba09641cc5049840e1c6420d83fa800b194433680048a9b61b482482a50a9961b612f82ab0a9961ae36e873cb0cf0f1433086dd2bb14ca62f19328b0cb174c35892f4b0bf176c38281fb08064b543fe87ff0fe61e841f182e10429485e37f9217289961761e980a322e54ede9db8600b0af1ae41e09496a4eb49d43cc58558d6651f2c29c15b23e960061d992a8af5b006400f811c90d319ac4344c1daac23072aa3c25d04b60ffaa16c1a704654cae38286b3077a0bec36f932b0b364c34aa3889d0a8e50b2995c6df07c21fac4f987f6983b4cac60e571f818a0472ab0c6b30d723112a83c62506494f0e6b38c010806300a995c6b1183127862fb89e0a5ef06a492152efaf5a6004699440f99f630142078cea87bf0f7c1b58ce8996f06ac0d3841e892f069424b4cb18dba4bda4a3ccb725de251c566823f17f22d9c657874d19721d2c4548cba929310340fa86ff24ba154490d4947996e2d9c3a58cbb128e51844a44947995232bc4a38cab2fba))) (q (ReplayFast.packedGroup 6 0xd5429d48b78876004c01281852ef214fa278c1672b4510d648a89430bf6243c21a874f09ab1794c754435886a638437e98eb130a54b44ba4435921e3f2c4b3843f0a3e5a4448285c7121e25b421a896b0dba15fc4b68013004a008400d87e3108e209426a8957264603f4b3e84f111e6241a278d50109e223544ba985712a513c62c9896889ab25b42bf87e310a6201c4474435887e147cb4887210afe10d445b89f513d2244425585030fc6211c424884b104a20748b7885525624d6c4cc9501135a1b7c1d9979d293e1be435588e90b263a8c4ef84d709aa13c406e91c4920b243c2bf85fb0bf225b48fb890513ea27a43f18849109645bc95885e912224d6c4cc95012eea26b40d3949f11d124168fb890f12da1b742bf85fb0bf2004c0128021003617a44c79219120a241c3f1884b10aa23ccbba88f7034e45e4ab788d091e7540447983bd244148664ba8879109245bc9ad884b25624864a808952a43317e4bba818f034e486446a498f8afe17e44e2890113961f8c424884b22de4ac49ad898f2a025dd40c781a72432237a8fbc90f0bf610fc28f96910e9d2a3e547919b93ae27d44ff8911317623a2547c6270c56188430c8e7512ce2354bee8956916322c4ad6490f8e8e1c64c7085c70afe10ec300884b10aa4ac4547934b23365804480890f11ee47dcc23979d11a2636c479519b8e3263842e3857f0c024d2c547884b10aa1d1c00980250042006c480890f11ee466c4834a8f8e32522454787472c864ccc46a89752caa25aa999c7472c02590c999841b040e008400d94650e3263842fd84c30bd2171c2bf86011096215421d979d0d4e14fc0ad916311aa605445f53338836081c010801b2666235ab21ca8f0e3263842e3857f0c02212c9588855087625d4b00895723ef44b48fb81c2ac03156c9514a8f8e3263842e3857f0c02212c958884922de1d1c9a58a8f293e4c0c4d44a8f8836081c010801b151e519699988de951f1c64c7085c70afe180442588550e8e4cec4738a8f11ad4cee20d82070042006c999c1a7302a63ca90cc167293e3a7c4ce489f8dba227c43d439b8d621b741cd887a93b717cc21f851f0bc2276a902c1f5044144be1d8980d2ac9397646a951712d1278e04f917492bf01d437b494582b63a3a4a1c52b12bd24ee0b39564922f056c8b1490d8b9e4cea472c15b0d4e2382471c6b113dd1e9638584112a71169e47186b111cd14ae295896712da169c3d2890c91771ac49e547a58b26163c2c588bb0f4a269c49388e5252227ba45dc013004a008400d88bb11a2241c47a97510b9222244878747122122ee43c884910a61e84403989311ae4f144d045a78b4e22ec486858b11aa245c43c88490f424f144ba49178bf6004c01280210036234448385c931da50cc45289110e8e521c487490d887610f424e48bb8f4a22ec3a588bb0dd207ec472890d0b1627bc94498fe921b0f1cb009219122d22eec7a89fd319223923d2d8f51219169e28f843d0b2644bca8b89e1128a169c48689110e9a413448787a51209169e8979517128a07ec2d3969f115a1e840fd9301078a250c45d9391209a24ea2d3d12f2a2e25142f689fd0e9a4134c6e89ff1a4e169c4fa494593c6173ca1993af1289278e45c9643122124b611e81a725f90e6e1cd953091c3176c92587a9114e4a122a4c6c9030914ae4b3896d0a9224b429588f08b4f174425585a68f4b5a7c456924f0876004c012802100365ad42eb921303fa241a295c013004a008400d87a50e961d3429588e11cba58acc6e89e713d2278c825c40730c9397647385db1cb923860db904d11c1247e80f98b1204514ae3d2874b2096161429598c92ef6467c120891ea0971d2c3a685d9095663c40fd85ed1cba637482589f50b4e27fa825c4ab0bda5a7c45696c912e9397621d88e911ce101c36e9465247e07f4471452bb19227d42ec84430a551e963a587a49043110c0e047a5a09a1e94ad889e88f4b413445f85d903f610ec9c8879f0f4a49b4410969f03823a8c748815b131623a43a698dc93170f1c03f93d891c3349cc6488e0925b15244b3874b2b62277a2a4c96912ce25b44be857d240a23c40fd8549131215f43f18853100e141c42388252cfa03f442487a103f64e44c49884b102e45bc2368e5d2ec6230cb3a857d20964d44be383c5078e262c4d0892d11ae08f40454e5d922a15f499987e28a931f8c423926d0e16101c39c85491cb948164b5896d12fa141c47881fb0b9e15f430288490f4208540669205130a60c4a0b85e312e9641607684e4b207560c21856558bc65952c80c51f087a16344f058ff8e8e27eac7ec6b12a620e6c9cf58fb82ce2062c7cc241233d63de748957520ed5d8e20e9762a7971ca492793cab1eb10ec21e858f093963ce08e823aabef035cafb582b8aea50dab52d82b2d4963c6385870513fd63be3d28821038163b694b87a7278a448c486484d8b0e624c4269564a6e707d49499372b1d71c4cc7058e990f61b742c3889eb1cf091c02f58e5aa621ac4446924f2fb5638e2c6853ab1c317e41039316b11b15fc0ad988cb1bf15fcc4658dd8bba5952c6dc6a731831634c6058a7b14e3faab00c5f903665b7a4ecd51713b1469e2dd85b50ae11a46333863f0cfa469cb19468f9eaa3d9c16f8f7889235804248460f8d1e183c34858d98b0e) (q (ReplayFast.packedGroup 6 0x50c0608e510e82274c0a1822d09ee16e403448e796022e9c473910f2226426c5928f3891cf239c79690ab212602d417083ee974f3d947c88f971d862c96246865a91cf134c4738eff215e04b44144b01a21242c47cd88e722292a3e2688eb293ff050c0358d412c0e03144e984f693fb143c87649a5934a50024fdc01b004204624fac57725e527be1c28387234d22ce6899423115a22cc8b792270442088c0fa854717722ef44c286b1176e14a4238945693d330fc61e85a725e9279e28794e693cb532492984bd2ed1277e2c997ca93bb07d4ae049db8b5a13da4ecc4893145274e2fa855f09ea17124e7c5f5071e16e427b49cb818604624e2c85525624eca4dec50f1e5126a67ba89a91ef126e6193906d136e0dec1ea49b7a7ae53ec7e683371fc926ce6ea84431bd926c66f08c831bbe37341df955c935b56146ef49a9899a3dca4d3c017003a0462034c069097a0462034c06900da18242fa87430ae126863288e36933f199cb1847c3a292107a1f7c66d2c921f0c16243ed87de0fb24cec05d01661de24ccc38d2ad1265e0ab8186931f081ca7c49858d625fb2226c48b0899103e9e1840e902700c4409497d8a22509a481c5e7120523d62e988f489e315d427841c38b0e070a133c03d04cd25d62bd988e92db1624a61496b875a556a4b4c14b2df91a0631f868092af172cc1548e785c2239a227c641089d254e1998e16929f15ec653494d897653224a5c0432bdd238e38d88e280bf1c8402f40c981925ee24a4ceb90049250e437861d23e1248e2f3932e922b61b48de4009886e0022488c5e522d524262c38e009207547c9e349018af22c9247cc3ad2f1123de2eb943a84e30f3413848f58af2562a478c5e3285d123e2c1848e91d3161ca4d48e78cd6468a050c0a10949238e372903a902b205465148df8bc660b246cc5dd2f41235e2f2978a882b103420a444f807a113a46ac5112e35234606c85d70f42493c9c8820f0b4a056cb8b48cd83ea5ec2460c1a7210e042a45fc03f29b122e638d94ae8f6747cc0f183da8f1301341a782768ee303843b8980881c300d4268812901c11e1e82e82a520851c8e2f18c9c8c0b5a84302462ba072134c81946278c7e58ca30cc593013607a2302c237040a0b422d3cc3d0d6230e22cdd2d10ade4a8a295cba11602350c1eb818902ca3f5a21ac72310921e8442387f303f64a54aa293910066033c06b84350cd60f94bc081512f5e1e1a21ac67f10ce21ac3e68789058a5e041f24309a642350a0fed5a7063a402a08dc5d501aa05b410840258c3218843158627004a39d40fe88f10236250c4b3987906125f8c4c4430992ce48744ab411b804a189c31586210c3239d44b381fd004a23c408d8309086a1d2c8cd8949246a0f1c2d3443583fa23c42ed802502360c240fa843b1d2241dc0ad86a7042648d43d18855256262243a588e88613086cc7389ce823707f401288f1128610ec08d89cf13f648744d3843513fa103491a84c50d4e0c24c608996823725b40fe802511e2250c10d862b0042186400d98dd0d9a627408d852b13a6272c46586b102063f0c282904d138914aec4e98dd0a56295446698070d624874460923511864d3c467452bb13a63742c8852b243a176c6b7904d13ca267c3588eaf246a349a295d04d0206004c01080f313ce141406c8f408a3f0c3474a82d48613238c4fd402592ce1d344a1871303fa25b421f851f0e8e25f42bf80250ace262436e840d0f660c240f9859b0b4a07d42e293ad2a72234445c85e713b10c264b681fd0e8e25f44c4840d0afe4d4c45f894312da07f43a3897d004a26243d99399081a15fc9a9951f061214ac186821b011a091c1e792cf2a2e276430288490f4245bc4b588d511ae2424c11894e91af542c97197ec91ab240cc11894c8a5723dc46188d7133e252c4ec92cf01ba3adc4d0430983fa25b44c4840d0afe4d4ca8f87b3061215fc4a1830d11e222fc46a896b0b9e276472e83cf259e619c4ba8923194250da012c97d087600944cc89110df655044fa815b02ca179429d858d11d10096206867b0dba15fc3898013004a008400d852b0bca254c1de93512442241a295c6dd0e661a9c37a83bd12a510d69a79901132e601c4f7430992ae4e644c441fd8a5607f421a89b70e9a07f4295896911f223644dc8309136662ec4d843098a5607f44b48435136e1d2c4de88f911b2161c21d90770d4e227c29581fd12d223641e389b083fb263c48a8021003607f493089df264507f64b6852b122a25a44c281fd0e96081c4ed919f151d07f60c7820713b6090411588df03fa1c6430398e083fb07f447388d711d255641d9840b301d07f621d83c7120207f48cd89ad1d2241dc36f8ba683fb0f1c2c3843b00260094010801b061223d4c5d889f03fa2682184c6dd291e102cb518309115d2406009801b119a26a44ff840b31ea029c71089dc91bf081c4ed843b11be274c4ce89010dbe0edc97389cb1d222e9c83b4985922a008400d898508364b44a2d89df848204724c2c9150bf25dd42c48969122a081c4ed8a8e92d324542fc81a712d226144c7859127a25dd24c7c43512f9261648a933b12d3245421a852b136e1d2c29581a70bf21644b6f823f0c5618844de86ed0e9a26e4c6e89b30c1649f42009864921f0e949df49058dbe065c41c48f3a532) (ReplayFast.packedGroup 6 0x402417d89b10e8208d24d8c18f034e2c141dd933093531c6438a85c3293a0c7c38685af20120bec6cf8741046a157430549a78fe61ff24d0c70d1705267e1559044933b5904a1048e785f642ca2e8c5d1164a3ad2459c63f2f3219fa3f8c3cf03d91f361bd83248eef134c74c468d9d423a343778ea88ba3133c54742bf80860afcb75413f827e5d022abc55f0aaa12921e5c639053e193c331430388fe02b2135c51d0a4661a20dece4d037a3872111c5550aad088622583f70a290426094899c81831944b34859d0d1901a6277801facd21f1c3bb8108800f08b40a18e512df2091412485910c0e27940348425084e06ac1b1800705b60bdc900874d07a24fbc00f89a70da25cfc18691f1018207b4bb482b9018a62e41cf40c185b655d4b08401f85b648040a18249048a5d540ea82212eb635040619610800f08b4034842507ba050c12284270356394412489e50c0e16444fd96f90802088cb78874d003e17440588003000e4fbcbb48d4102325874baa801900da12ec5d381d70302273c36c86e50c5e18c4110833704d61a9ca0c80c084d75be4baa822102b610941ee8427080203f41e58a6304d60ef43e6426b84d61ed43eb83031dde2fbc63189dd16a10cde8da970525310886178975b0585007e1168069084e050c12281ab1ca2092421283dd04465bc428e89e50c0e1644b7c84010e9a0cdc35385d127de5064baa81d703025d0c00f85bf174e27fc36c86992e1a0754060c2c32df25d540ad80fd018208846ab8d5518c61fc452f422193621f3411047f18a1e239a3e6c3bf18a908864d488b3219e134c86a40c1885e1ff43ff8801024249b43d0885501821f341108b948f9b4d7c9028739189508865f58b4b077a12bcb7740c18ffe493c3d087fd24da0484a108d270bae1ca42d2935f04422d3200fc5d127de1a9c4fd85f5080258740608b0107da007c24086fd0c8a0bb465c8caf085e1ffc92787290bb6175c5b545d1adf202e4b0e84b501e50cde0a1822d04921d340348427048a06ac728842507ba088cb7889e50c0e06dc8fa90772672056c0ea81d7066e02e4af184b52c390cde9f7842507ba109cb7c8465236a18c419b83cb87963dec7ba8ebb1eaa3ddc21cc64d005e0aac24695b522310f2e21c83cb20b63b8c82e88b3091a358a21ccf1321ba436421c848d20810f2e1e58f111e1e3c2c78684d10cce358c3309630879710041e588b3025a27d21e5d0d521ae434c32682ab1c6e58b434890850f6a1aa4359838d0fae0c1618290b4866f10941ee8427080203f453185d10dde0cdc4cf803504d61ed43e683cb11ce44348858f2f13425e6c84a94a721590f2e19b803504d61efc3b187bb0fe21bbc50d82a7025a27a41e54a1b9e661344b458f3493d3286c4ee8a2e933f0cdc3778ec11f263e5415396330d2226843da86a91ec61f5c182838d1edd17464cf89e90ba23e6c7618f970c9a0a9cb19848d2b69174626891151e72444c15385d093d3239c8888f311f22443cb1689a10f6a425c3e68d412f36030c857499f9a4e27a451288e722223e444cf910e944b28947cd8ec31f2e3e6432682a7091a215a512c12d1e723cec79b8667055258c24f4c9e91449298e53186ef1dda3d748399079025a12342688a8c94c73d6c8388ee920ea04b426889f5944a2a544f4ca813196298a473c29910de15362a68f1891671344b9d90df1e1e436c82f85d1891a58ba21ccf7d21c2134486c4223845a01a4213842502863944122824913ca181c2c889fb2df2100407e88b30e9a269c1d28383070e0f3c1e881df174e5874b148b01003e02e406186fd22f6139c318846313ea17ec21c84310ffa2004090926d10aa51341119771183a384c5f598071aed088e47386f3095e19841118c4088735b8c2e88bc3087237ba2e8c9e90ba127d6693944d116a201c21889b11aad269e0d589f505ee269c5d39629160221bc1f5839e934f22e40d589fb134e5be42b586eb0722519c27b84bd2ed204640f68019031618bc549c27506b127d60d589e52df20bc490089f50ad60e44a3384f723e216fc2e083fc93eb27ecb7c8ba72daa58a42738b0122f6118c1f5864905620e7a459c22d028609243a6822d02865be4728824504922794a5c86a700d2109c2c8840101fa325c26186d1079e2a4c2ec89f517e622cc6f74bf38bb2277462392f5188927d62ec843913d2324c2bc86dd2f7a0f145f989f5105a49b4a118cb905e22fd25f9cbf305e22fea649c5d91152481465c87ad02420bc48b787fd13ea10c41e28c9293d3176426188b3916627a221ccc9b1bae30fc54581f501b2143c21c4c9b8bb232744fa882d19360484178920517f932764ee8c40993720b441b8121100e481421883c517ed2a4e2e88a2b17862f345f28b6f0a1e110c17890cf078a2d922e8cb7f15265c2c2e8882d19352a4e2618a9316965044b74882c993727d45bc4c97845a050cb7c8e51048a09244f294b90c0e164420080fd192e3272034c143045a092430382450b2239443a18ba700d1325e3a5914f1a4e328464b82f1197261946644c979936619464b4ca1994237dc6ed8583194532862ea8ca130ca37e42bc8ca38cc20f148c84ca1916630da64ece51045a050cb7c82490c0e09144f294b9229e2dea4f2c59313c92e9e2fa85b923f52c962698eb0960313dc06089d280d3)))) (q (q (ReplayFast.packedGroup 6 0x527420e86e90e3200a438687150b5e099c11f836d0612338c66c983119c1099e2e18107293a06cc20e83a6820f041c0148b70820f099c2ed810706c600a437e84290f421fd492797f7290e1ca429581b7252a5514183c15100661e34183452b8bb6493ca43852b157630641e392752c8a306a295c5db249e521c02f977b048e591457a44298052212443c874b19c5099e38c802919b1041e38c8029020d093e2c682fc820f5e345ff402984ce00a4083870d0e2a1bf42d783bd098a1acc21687ff249e4c342e985db0f66093c0eb81e31ada14aa127c70d020e00a41de87b30dfa10b43ff924f261a175c2ed85d30d661c9c4008855098a1c541eb83db0532093c20e8b38849f1acc1de86f30c6643ac87486cf2e1a199c326864320c2438c1278437089e202c408883f10c61b6c33185831fdd0ee64cf908a86e34be40f4426780521d0480e4029820e170c0148371293a099c38c805f167e5614214426786e2041c02f81070bb61c641dc815b0b8600a41b8949d04ce1bf42b986bb8d664c3445288a3240e2154a3e4573957a1acc47043b98b8600a41b8949d04ce3f1c1dc81650e322ae42028ad88773170c0148371293a041c02f8b3886e300a41b88267036610042e183a784761d2c9a3437184ce1d2c123436f8b1235b2133c0290dd21004083870d0e321c5437e85af04ce0db41b786b306121b447f28371074a0ee42958c0b0bb608fc99083a71b8114ae5a3823f245e2f821dcc7190dfa174c8ca816f077210a63a58b48877308fc5d883a7ade64c3a1b9cb37047e2d821b8c3bd21950dbe08386b3080a1c6438a840100521ba4133836d0e1a16bc18486d11fca26840b78b7486db06acbaf81d70739099e083805f0052099c2e1949d020e1c6459f85db0b86527438c86fd261a229494b88790e9630ba133c5c30052527438687190e2a16bc20282672ebe0c24368956120510c262c68d6c84cf10142e18029293a06ac37484010e1a16ec2d785f7073a0e8c1e8826720521b442c691f284cf1a9cab095510b1a1f1494c40298802041c38687190e2a170c37e85af063e0ee40148cc104ce0c249fc8b3d0d6648bcb4e88e1184e30940ad85911ad90c261eb8aeb201d099e38c81070e2a0c7c200802919821bf41b6830904ce0dba184c3710d660c240b788e086130c246cc42678e1a1c6408387150e2e16bc292858d1ada075c0ea83bd0d663c1c86592032e1a430482b90c5218e122c155887104cd0db638c836d0e1a1c640838715063e10040148cc10b5e0dcc2c48d6d02b61acc4708b7286e72bac1eb86d10a561aec8654371974646545d0436f96e62b5ca928cf486db08fc9e1436b834e08fc11a40298f3615cc21483b90e321c5418f84010e1a170c2d7890906d608ec89c81a72b9235b41eb83a7216609540ad8537005210dc860436b820e10a41d385730f3624244d487190e2a0c7c38685af06da0a041b8837306d635b40eb87f886db10a41d38573121226a411487190e2a0c7c2dd85f706da41f4035958686db041c21483a70ae61e6c48489a904521c3438c87150b8616fc2dd85af0bee0dbc1b6873f00da08a46b687f903ae561c84049a98802170c11a81a713510dae859836b210126a61eb900e92131c649e1479b8772041c38c8909167e30b437e85790f35242621483a70e321c5418f84010e1a170c4848235034e06241eb86d1308242ca484c1070e321bf448489a1232a340a4d0c7191a0124261d38719047e06244848baf161a05941eb8fd692130624083870d0e321aeca908aa902de563a2b9c55d0b8610044d082350e32041c38a831f08520e9c48486fd0c1215cc5d89195175d15ce2b9884f1a01268638c81070e2a0c7c1dc8429074e24242b986fd167e1e6c61649098b1a0f5c859836f06da1fe65ba932d15b110a638c8ce887731c646b342fd8bb61bf42d787a1249e084c9e08728820f041c3868c0f08520ee438c810705fa107c1e8840113421c3457381f50ff10bf6214810713421c6438687150b5e303c68281f5080a4074c038d3305fa2b9c3fcc165121110a6083870d181e1c6468284050e820ef485f43b9820e1c342148c0f0e1a317c1dc89b1080a1ece3a090be88531c643868d050f661fe41d2870d080a10a43fe8121251a2b9a3d9c7190e1a34141ea81ab0dd226843fc83a50dfa16ec2fb840508521ff43f9913f05f21d041d187b320391fe6083870d181d0bf60f181d71ad9041e2e189a9020e06cc20e823b05fa17ec9a38719020e10742e181b304760bf437489a10e1a1c542d787f907a20e841ce914d2ebe003cbe989cf0b1a573463449cf8da20ac44db47f98dd21c5438687190ff20e841ce806b052a4534baf8613001e09f4a7289b68ff30e949a147f787a247ca3f6c7ff085d0bf6386874b1a6d041e4d489a10e321c3437e810708020bf43fc8d051a6e4b4c11f87f715ce4ac43f6951d0a8a4a023fcc7190e1a26844d482fd0ff208f468295f115cd1fe64d085cf0bf61c6438689a9020e100417e83a7045a1c5418f86fd049a341452c81fb05f64b4c8598fb30ff2077c3d393371e05041e38c8715063e26c4386810685fb1c3467b4107998233da014c3a71f6a42cc7eb82fd030a00a402380411ee23c1c059812700ae041a4d4c9a913631c3438c8d0493531c6438a85c3293a0c7c4d0870d1352) (q (ReplayFast.packedGroup 6 0x34d26b2cd0f1aca33ca71bcd3530f234ca70bcd330dfe4c846704d6996fe340471b85fb1c2e394420b8d689ca317ec1238d0f1816017c6994e179c6e17ec70b9261268e4c8a70bcae31a42179c3a391510d4e1e6442588551ca2385c3ba8d349c2f385c6234e519ca237ba72ec16507763f62728cd0f0eea302a71bcae319e638dc5bf40e781ce4e5271bc79910a6201c68783b1086538860ad923295ef102c1d88af69c2f1b74b234af78b022bda6fec0d7041d2bde6fe84310b322bda03bd40100ee06548a94e018e0a0dda183c1fb2fee176c9cf924b2a8a49641834dfda4ce0ec492d4df98e6e0f1c9aa88b49bef10b4487924a866f23cc19b4cc5a1f6419c1718f82994f0aac7834bd1853e3bc2595c0c907d92bd61ca8397238123ce8da88f2866f576c19b972b1bfd2b3e2c8823f034e07a2551c5df1c0526c6036855f0b8a274cb8f478d864241b20b4c2f51bd637dc17981132a2605a470884fb0e8e56fcbb185ad2a06100420d81490f1a5844653478d902a0f6c13c82772bba2cac3c696e321951e362188805252e2f444d841698292044ca898e112b7e13ec8aa84010b5a16fca818aa3195e584413c82772bba013456781691716459457741698f1a05a45554aa39546584413c963e959f3d147f182e11fa12a8e6268acf195210c4402929715463be465c8af515a2331404198d095eb2bd493a8ad295472a8c5b68b6b16d216049384df7847a37aa5e8cbd10c012a3e2c093b68d1f2a3c84f868f05ba417a6f5c11309f613f42e095789bb700942fa93169b3716c41fe4d6f8b1a076cbe04d6d8d321bb2106c0251a9617d4089820c9acf002c00a80f89ac7016432795a09abb15642ad8656887b0ff42e0843d2399356e38983fc9a9710fc21e4ccd8626472a663c7132ba5330e05e82d68d431c4c18a86c10d421a92143c287199a331c2868cc2887b10f427f80249a8707d40c9926328a133262df96292775330628e987a994f32b46548b67159a10a44a34ca38022008c0c54ca182de17548b4935a993b61b44d54c9bb0da2552617c58d185d325ec0b8ce099270b44b5080c70465318e25a9628985f17949bd98b73075309e2f28540984b62dc94c4c19803a003c0784bfb8ac615841ce431d863e0c74312801d05ad2fd61e081650b0e61825f9c61328a52fbe5f78fe71fe92fbe5f7901505363fc25f7c29f05463fa25f0cf05053e0a947684bad80fa2ab25d3d20b2cfd0cb6807900906520cb419590291fd65c147e34b8787ea56541fd49a7a01e3fac19a8fc692a715fca6b47c78bca45423aec1a923151d6618a86a486ef100c96989a72fe9094636f921f076e4e6c0ae869700ae1d643ae875b0f8e254c128837696a7193ca004b3d8c6e50023c7c67f0ec61e3a592c4650a7d2c362e797b1085e5ffc0f98b0c963b1d1c21246698e0619a43954b1b8b4a54ba586c0fd28092c060f681e7034e0922559c5db15652be62e986ff078e1b7435893db2a612bd621787fd100a49b494b98d69037206cbd84ac785aa540c169820b0b891dc61718770952b0f145a94a8f8d1e0b84171904e94c71794bc94a2f87a661c2512c6d90e89286e2ed941c931f106c4c749ff86965caa4fdc0c3023927d64fa8ac7159127d65638bac93d3594443a49e59a3e103460349dd8c720aac88c47d9854a00ac3ec49cf827a56e218bc3170d4926c66888c5d1a0633d46988ae517020ebc94849a9805a3d4480382dd1fe526862f18e02933f0e142b8462b8c563d3a484c6cb253d239e0fd85db1bfa4e7a43ec5892b9121c6bdb90089023536400595b88ff3002ca4047b3ae024e7a1dcc3b91de51e6e14583a08f1b05bc0b28b1a8e2b0034a2c45fd835612468e083a283775ca49f640298bfa12443c681fb005206ec38a87b30b1a0bf4424874b0f351ece38686fd0e961fe238ac5db0e2a1c342d7930f2d3a22943d3924b02b60c2468741bb8bfa12443c681fb0bb600a437e81bb10e220443d9821290e306ec2fe84910f1a00a438a870d0b5e176c987969d114a1e9c98f924b1636056c1b741bb8e9606ea431d20b074506ee01485fd09221e340fd8aef2512356c2ed86fd0b5e35743cd922f1092212c17e8855102e4ac42c58d550f2e318c17a824d14be408c37781ba902305949908b1c8ff35b8c3fc93dd1ab91fe63fc8579232d1fe69908dea8d9f1b3cb5247f784ae191c8d993f10c5d1ece3d488a7261d1e6e4c88d5c8f1b12442fe85db00521c5438687190dfa16bc6a586b30e52229445187a7240e20d442a935b1b561e34615879b264236b23cdc7191a961c5438685af06de056c3cd823f28fa2c223cdc7190b8652743a08d7927f244b4584478d9a96176cc6c81f516124dac18446db8afe1accc1b94d68d9f075c83643ab8756239a2fec02916ed05a60b48bbc837716042fe807f0a2606ea2b9c017001e07acbb681e68a571fdc1d1449180521c3468944298b9e57ca1d3c491020d099e00780a8820f173c43e40298e1a00a40838ce4849f0f1c57c410780521c642e1810704ce093c3a093f9047e2dc46718cd919ae0db620183a6849f099c08380290e960db41278bfe874f0ecc99f424f8e1a1bf40fa921d1a8a48bc43c8d9b049e21221b6c10700522e1c5c994e91675099e083871900522bac1eb87b304ce100c66c42678052335c083c5c3020e) (ReplayFast.packedGroup 6 0x90c8cf50dda1ba295286fc6a725554376c5a8434a1b71404a2043bb989205941dd90330a89208e33c80dd30b255f42d18822a1b305fc3914e0194fa29d47008a68a1af147492343b18dc2102c1d8893ea1ab5c8c89c50d394361e52596c0d91659433e3d0924f24564e426a6c07524a50dde20183771a9a5fd285ad5b722c662d485a884902b61694220924f30921ca285ac0d92b6e62d442485a3103a447a858c6a7254142be8bd943c94c316c40f98a60927b05941dd900d0a8b24f42a250ad880e34022a2d25d085a15442a2935ca1570f0c219509f80a2128284dc4570a7d425e2108f6f20392396ade88e5253942566a9939f1aed334601285f904b250948e04c97886a33422bbcc970c1513ce2bb850109e525164a2812ea127056c10750858bbe139a7c8cf91270a10ba28fc3cd0a3d41f608790758486069c93b9513004a41d283cc3cd2f6541d697c802702fa2b3a839c5e72755416e2e091cd0ce6416c3174f979f2e0d6282fc30d250e0e64ba38bfb059a482cb39505d859a0b2c317802720b71bacb354a938d8e2a4a827d1ed2fbd410e0be827306ad410604e97dea0773e541d05033881a30327b7cf6f19f140362058cf4a017102c525500985c63d32803c5ab09cd3e4e20581051f2610ba7fac9871fe725240134089ab3a02227f3c0d92622083a7ecc11330e93f5e20596629fa33e541cf4fc782b637f27e1c15b245929ae205840714d51ec620687b09bef22b445a87a1100e37da505ca0b2fba29aa7d9c4e509ce114ca394f9b9d86577a7ccc26d1d2a3e5e9b483569f2b15c490597ee9f271ff42d292bc909b102c4264f919bfa577a7bbc3c300fa620a7bac4071a093dce2038d029edf100c6834f65aaaa15c27b1c421021524ee2058ad68a5b557c296457b8af624ea426c1670af62132757c5911d5e06ac37496d5083a55aa7aec23d27053d6e01e88b28feb15dc8a3435d8f421fd41ae44db8a4e136a7aac23f27c9102620481f51d8528be0be8a2e9ea306cc20e86e91d560d141d14f418dd210740d987450b8652749a3823a9e77166c9a38f389d571ba420e8eaa9e734a8c20d856f28b53cc620d820707fd03ce01f978701e522c6458984c97c32f847fb4f2d802e0694a78496f8a4a25ba794d25128f53c2e0d385f71e160e82789c40314990d76927835c9e175224bb185bb1dff482c4374df98b7a08ca64bc5b104652b8e0b795a49413282489a8a0292e7100c56c496f82de325a426c3b1276a5592354d4f5022e009a1aed7f706ba492a33acae3109a19d435482471a1e302c02f87471a652136687867510991aa668786750e96213233acae30d52343c33a8d310fd7562443c46758e961d342fd8587078e25bc4b98d351a661bfcbee9461113e5f0c6798ce10d4e10047859323061a295407e8077196a0fd49838d690fd6139c69080d90cea3dc23f5c0cd05d20d6433ac3cd0cea316a354c6a915c51aee08995be8d53343c1e386a90e964d0c69846a98fd62b8a33ac3c300fa10ccac1812e83ef176c0b286ba80ef0f1c2c3889f0d5e1aa436e85db0866035c3ff88011bf21e84927885525620854107940d2dce07dc0fc81630cea193403b4b53879e4d22458c2032bd9220611e96c50ab25f441e8809d035649dc3c8817702165c84013838d00e7043c03943e3883622c2180c3010c6a0f8a426cd3524ae302a3f5ceff1a690f8e35e900d1101057636f81970bb60f1c0fd870525aa100c42687eb0ffa1ffc400816302ba0c043f487f30f42493c42a92b106f20f8caa2939f0e564e6c34b8059016a1abc3358b529e17625c6984effb1923402776c9b10ae13ae610d824500bd3ad625d86729d67002cc3e4eb19ad213da46ac0d911a935a62df85c107f1346692787a1311519ee0fd98228c0b181401644359d720d8c6b48eb3036e19ec75a8eb1083a1ba468c8a550b9e3bb421a8d329d87035c0824eb98cf633cc1b68d0e8f1f0f8c1f0866b0f1e5e02759cd210cf635a47588eb303563ae43a38eff079e3c2c6058363036e173c2028ec310f2211c42487f3249e0c1c6994f0b83f6173c6f68caf27ba21e435388490f42385c10a821314aa03340ad89e306c246cc2724eff99c23bb6ac28d329d733acc1b181b70b9e3ad475c832705e629546878db3188a10d643c870527ba2124357924f086a1caa6d9c1fb0b9e10146d94ec38f3e1e84090884924993ae62fd86d105e6092475bd2ef20513ad63a38eb09d6733cc758874706da30e493f8dec9d63173c69a94331a1d3a8e03093d49c2f07ecbd84d6995c61e64429880726fe343a33dc67b16fd34a611e92608cf719ec6804d19847a4fe42e187448cf735a46908d190cf606ac2e78ea31a1e385c1e7830d181634cc10392612646105c95b8879047a4b6c98e86eb1092214c52a886f0f42493c4039229196a2c3428586d71a51385ebf18e171a693a8e3a38d0f181634d4a80857f10f21b74670884b077a215437a8e758d4e1f2233dcd0f0cf633cc69989911ca30ecc9a0467b8bce1d1c8a886a719e634d46b2867b0afe5e726ceccf3291e34ca6b2c40b19e534666b48d211aca343c68c97e31c6d34666878d19061a0f3c9a785e7035607d42e791510d4e15fc43c88471096048442a92250dea0f1469a8c5b081a49ecb7480fd1c2234a46ce82f514a934663a38ce11a32))) (q (ReplayFast.packedGroup 6 0x380c3fe86fd092249b4a2683a502d62a7238fc74b024608ac0ad83f70d4e1c7c478cf751a751c7e38f87228f5f100439187fd0ffe49b43d0820f26be0334a2693671f222a72391c42d226e093a38fc7fd0ffe200493687a110aa4ac49af9889289a2cd2227c8e1143622343ca988915da2c4c5598b0a87ef1d2c2c48123048208ac0ad83ab07ee06cc2ee94dd116e147422786a72b9621f45f3820321aa380cb78849107b6138c15b83a289c715ac372946889234c741ce94670dca1c7a227c8e1143622343ca988915b10fde20083f7087b0ef480d43ab84561fe438a815b0482048c2c485dd29ba22dc3a583d72ba22bac861843d11f20eac200844e887b162457583d721861fe438a815b0bba0fdc200843d089f05ac783928b290650948ae8451256a1cb20b5c12d02d50fde21687fd0ffe49b4b228a1b28461acc6a9422b824617742c494dd116e17cc28e8e9123ea0dbc39195bd29b61a7434c9407045606cc8c183f7044e17148eb84dd26ce577c478961087ef06cc1d180712382009c08a915c845747d42ee836f0d32536ca7286a72b7a3a44091874b15d608acabd87db0a2d08ae57583d704560fdc85f443d94d638021fbcf6f31d224ea115d0c304821474200822b045a089c21691831f6a2a8c3ff96932c8a3c1c0958a0a8247130c2fd852509220914092812308fe56f422883f72539048e24882450b1222dc2ee94dd2292113c8f68123087a17742c485f30a3a572c43e88b917ce08240d78862887b14dc53341238ff21c541228589116e1774a6e91490be6147457a8123087a21f445c8be7041242bc37591bd21c510f62ee85890be61474a7297430a6e536c23e9905071e0b541fe843d0b82138a227c491089e1d2c3d7815b11f240d47eb8c4a8f5f2bac1eb844f0e9655ec24891f50d4e145c42a84270f5e368c5828d471fae3972248c589116e1774a6e914904821244ade9205092256f40ad929d040e113c3a595d12396481a248c2410b1222dc2ee94dd2292334420b8491264533461038241089e162445b85dd29ba45243a595d119a2056c8e5920721aa21f2903d4db07f1472e20088f995d655ec216893f1aee2cd447c8da299a32bacae8844f0e9655ec10385890bba537445b85f31d2247d4391940708b61a9ca7297432eb2071ca128027230601b411d8401231e145a593c5872d51145eb2386f50b062c9a227c589116e1774a6e9149098617ec2928cd108fe56f4228929d2396091409283f7aa3220541ed970520ae430c860851707ee113a8e5c589116e1774a6e914919a256f412091cb240b105c3969322a397162445b85dd29ba452466892072b7945261a085c3040e45241224cd1a3964814668920782b609042c4874b0bba481c20090d510fa061429b95bb09c9481e57585db085a1ff43ff926d0f42493ca11935f261a339a668d205040e472c57595d107ae176c2c485dd29ba22dc3a585f30a3a3a448fa8723280e116c35394e52e865d640e38cd1284a009c8c1969300da08ec200842d0ffe200492788550e521bcc38190c3210243247838fb5054a030627780c0a40b472c575874b240e056c90292118bb610b48fd87fd0ffe1acc93687a12846084c0fa8c1e89c756ec2715207a3962bac3a591f50d4e47ec902cfd713ca160c5748c1118ce339a8fdc42d0ffa1ffc400812124da286c42a9423095e53cc87451cb8bba1624a6e88b723960904103841726460d04248c4910e5b1c5486a872d023912462ee85f31d2247d4248845b29ca5d0c0e351cb8bba1624a6e88b7048a472c8a485c30681472e12285890bba537445b85f30a3a47b48fd95cb10fa22e45f38209035e218c57a90af0dd6472a431c1f10dd6218a8fdc15b0e961a9c29b8a1b0ffe22b4533840123ef10b4a11938aa3db16242ee94dd116e17cc28e8e9123ea0dbc391845b29ca5d0c372869d038e12448ee8af523970e7c8dec2f507b5071e10584b9038d299e2ee858909ca1384add8d6906320612248c5dd0b1217cc28e91f506de1c8c372869d23ba12421d5ca1114e6299c1d58a7a8fe306ac3f84c79881a0ef4c659137317e056c400854723ea215463c4c1387660ef460951a7877a339a8d1c3b3077a335a8cac3b3149529761d983bd14b945068ca969e9417282c53e4d519aa236f47e28c30a1a72154aab96230de530560fb95bd253a23940ad86a7182a434c8a04ab3877a63523d7c7af226a303a0fbc3c70d6607dc0b285a514362acc44684aea337056cbd184d6a32f1b2c5f35195a4da58928c5c313280d45e60c18722a2d71474ade872308fa5d4a8b4d0930ffd45962ed81f5081a48d437f86a723ea056c908516382f24b120ffc5db01ba07fcc11514d8d4e614c10947ed880a59143f651498bba147425a8aa30222082407398332399424e2ed87a1249e424cb8b5147921218ba89fd11326510dc6a038370a25308f40d3927723a616340c0933906e20d1ca034eb5859a3ad20b8c5f50dd605c288ac31b0a55444e25c95bd08a205e4ba74b258e8e106c2c6898f20924a8cb5b950301860b54007817921aa1854ba194c91649436e25590da86e3069c11e927706e114ae0d5852b073944460d3823d2251443e1ec900ea21305941bb50eb88a21392632cc651b9507c68bd81f10c5d43a65608165183d438e2ee91f510fa572c0a9839ea1c3) (q (ReplayFast.packedGroup 6 0x5f7444f97c31802244c4a486a7080241dc45c8441036a30244118bf9250e0b34165851f03e22fb20dad1f5030622e42008949122617742c485f30a3a465c94e843d13ca14e45f641af8bba16241d58cf9131206bc69381b5080235fc0ff8cbb060a4a1c83b88b9059a0b2c28f8c6103e314e44f2845703e218ba0ffc67903fe07d460843058d861b2c2008d7f061a17742c49287059a0b2c31781f113ca14e463083cd05160e620f8c5890be61474239849d27e211648ee41b5878e10b40f887ff1a320bcc5fe41afa32e16248bc83ab19f20c342ee85f30a3a0c142008d7f0a2e1b0c248843d0b7e170c63088630a7206d40d789e501ce237a28bc4011afe465c2c491790bba17cc28e929d1172279421e853918c112462008d7f232e16248bc830d0bba17cc28e86c3087a318429c89e5288e0fe221ec30d079a0e641458289239a42ba182d197061a0f1c1ee85db0bba16242f9851d085a07c43ff880112361e8492792b1060a5c5c849872902b603343538e9f117229848d8818f215e5b6c3759494860b0f1c216880121a64ac442a87ff0f4207c448c891d064e17742c487010e064d7c0ad91f52b7a1a9c62084af0a72197432c915317ee184424683cd0eb60c121d5d21d1821093e3a5812302d60eac21e8587078e227c35391f502b641dc220843b0dfe09042ed85dd0b1212441fb8457049e294c52888230a72291483c8a34849f0f1c2fd824f128e0bc42198f770ffe234462c4491878e1bfcbe197dd19de08ac805443d8b0e0f1c44f86a723ea056c83b844108761bfcbe197dd0482465c94e83f712aa33b4805914900fe1e7467843ab84821d2c091816b0756349c1e385dd0b1210f49918491119e0fdc30a86cb20ee115caf18647152214e452183cd2f6647c43478a4689230f1c115443d99f217742c494e30f46296c06c88d1041e22340ad8af122590eae0919197209a0eac1fbc2070bba16242f9851d061a06cc20b8d7f10c60ec638d982687570904826874b02460eac2008a5b02d635fc8a48cf90b0e0f1c90681971a3e34bc972846d0a1217b43c98e9b12090eae3a5812302d60f1c2ee8589085a2004a718cf883e307d42ed842d24361ffc40085470aa21e8442a914d0de905ae0b58ae922ca2ae20b5c24102d62ba41d58a05078a0e9437f9801040e17742f9851d12922b7c4698ad715862344186841726464adc1cc877d01fa1bac372828903e21b2c9ac96db022a2b821d5ca0515be08ae468988682d72ba40b583a50dfe60048269197242e081c2ee85890be61474200893b193608ac18681b30d86218a0b5c6ff30021b7482691970bba16242f9851d24ba10040b586a70455093e21980d722d108ae10388d315ae0c340d9851682d75bcc43d41238e96048c0b5822b049e0eac1d88d51319210f21d8c74b02d6048c115824f075609041d898c914f636f4478849087631d2c091816b0456093c1d585891aee2a746e58d270e3e05940fd85d90d4e262c9ec872d1a9a38121d5cb3526022c42115c3b1075608ac0fb83f70dba1bfcb68925c87ef354cbbd8c1e84570eac11586b323f60fdc8b2930115790fde589840515810ec61d881f719ce632466c43b184820ec439186dd0bb60fdc91f96450d662bb2391c40715b10ec65898d2715f6284c06c86b311cd05ae091874b02d6093c1d88723087a303c3d7c58703ea51b420686a730a64a3a21ecd7718963f1469343b182d6093c09185dd0b12537445b874b0a3a090421e86a720ee47d4ae5887d02b61c5459883b10e451cb63a58d77153a349c706988516590ec669d81ad0d4e081c2f985450762100467b8a591a4a339445c988501b2218c7b6864706623d62391c16b15cd10f60b5874b08791c7e6bb8a9d1a4e0594c40947d01b257e2248c6dd049e1c8c92e87ff0b4a477a21ec24f15ce161c69d94fd310233920b5c74b02d60eac21e86a70d6647d40ad9211089f60445ff422b84562bea21ec74b02d60eac8fd843d0b0e07dc44f9811183d10f63a5816b075647ecbdd8ab882d710f42ee849110fa1d2c091824102d6056c22786b30e3e100489c90770f5e115c2c495cb040e09042ee858929ba22dc396894d1ad212023d7c44f0d6617740b585890246090438a8b310f5e520c66e8cdf2ac629223d7c44f0d662b5238fc42d07ee1ff43d0926d041e508c69380d914d1113e0b5815b089d145e45c8862892305ac0ad824102461d2c3538a1b111a1e54c448491077a4e2c5798fe7140d12460b5815b0d4e113e50d988687ef22b43ff91f682d7081c12081230bba1d2c8fa836f0d4e1c6c34e869907ee05ac20083f882d705ac21643f7874a4adc575416b8bb61ff43ff926d0f42493ca1187291a4e16949c88a1303ee29a2091c74b024605ac1fb824f089e056c24886dd260224fc2068c30892335dc59a8c651895113e1fb824f0e96048c0b591f52b7a23c4353844e849f0ef4127444f8e461ff4400812110aa12bc28b94f30dba312a1fbc16b02461d2c1d583f702b6484422786b32da22bec6a98c1f0b0e618a227c44f11c2305455e916516250fde3a5816b0756048c8fa95bd0d4e113c8fd89e50b06227c87497bb18ce60421d5c3bd078e4e2c115d165157505ae09185890bba1d2c28e82410456056c1d583f70e3e572c43e929d2906080c3d781b311e2435487287231e2a) (ReplayFast.packedGroup 6 0x57c41184210fce1b7c1d998e51a0d1f9e53a8c291a9226ac12195812b4e41f23d7c33f0d6206442bc815f0f5e1f9c42bc7e1067d1f9e3f3979d112e201c3f6c3b3085a296c608840130ed1ebe19f98bb0d6206440af83630fda16449e881ab1466307cb1582430f5e0f3c69383c528264bf462047ed83220cfc50998970fd91f9e53a8c291a9226acc3a8e0920f906463a58d3b0e960cfc0c888570fce341a42bc6b10baa5aca3f3c1251d72057c6738e0903ea487467c830d0b2215e4358923102b61fc41e781ab1292261c02f85d50fce0f146308fcf2596026468f8ff5239a215c03b86072362349ca1f80d913cd215e06680bd020a085420087a907fe229c9ff47e788660654c0c87fc837f059c1e381be83231d2c0c847db879e3aba2a8c6df076606520dfd2390aa2525a0c8cd3b0fce0cfc2ea86b1032230420cac7db0de906462c8823f24be349c06c88e71a0e4f3c2008105292210ba004c3c702ce17542bc938f086615440c881950ffe2004a4b87a122de4ac49c386b5041e19740df848b0011208ec5d9559160e2c4c1d998e48fdb2b04c5d8c4a8fcf0cfc69d87e1b1762ba23eece0920e90cfe3a580771a69057e3a6807702be601c19f87d7915234ca19fc74b00ee057cc038d3482bf057c19f47af97ee5b14614415f82be0ef403b86dd28e2295433a874d18161644121860b0b6258ac690836b08025b1c699433f8e9a01dc19f87d7064e1b443d7823f20511f5e35c86b31c151ebe03b87af0baa4d6c98988310b4a228c98687d68f5f1d2c623415f8e9a01dc1de87af0dba51c433a97bf064e1b440af823f0fba5e7c6e1415f877a1b74a38832702bd1f7603b83bd0dba51c433a93d11b391ebe3d787dd0e9a0ef419380770da21f840b786b91fca40a40eb90ca8fc30c9c3f080771a4203643f38c2d183a239c62247e780ee0c9c368823f1d6d1f863f085d526b64c4cb6788310b4a03644518d27261a3d5462147e180ee302c03b8f551a691f763d780770cea5b3c06c874b1a4d1ebe1de832700ee177c3d786dd28e219d42c8860b0e9a08fc0afcc1d188a057c43d47af80ee0cfc3d785d526b64c4c41885a511464c343a685910fae08fc92f47d78e96312a3d7c59124be1d2c11f8c46867f0ef403b86750af217540b786b90fce0cfc17c874d064e062436890bc86ef624c3fe88010fd221541de840306ee44c40ad946b095d0bee3a38c1083fb0bec0fe479db13a296a3c9d3bb15951df6960969e8ef318bc3758eec80ef1d3403b4771885a4634b23475ba90625b23acc23d11811cb652e97e88e53252474b47278c665a2a226c63708991c96059877081c30b8c070471f854a38d238dc7191e611c0e01789dc8e031c6c3ac468f827222fa33fc34b2e7119762ea8974856701ac159465b8b1a4362308c58727c517b66bf981c8a5701743bc4517854a196a24bc569092d038605980e089c73dcc69c44918c9a215a21ec5db11990eae201932a867b0ecc492430b9422017c501407780ee467a0ffc0bd1661071e1d98ad682470ecc6a4407780ee071c091816bab62341203bc0770616060474885dd26721b0c36581c731ba16240b583a507660f1467b81ab0fe24a2c4c08c5f2d2a4b2c0ff8464849f1bac271416b849e05ac091430b838e048c1278c7919c90c168ed84a4849f071c03b823f181d071e0918077047e45948a08c03024601dcc6e81c7047e1b742ed85dd26721a9c91f84011fae177499c86c30d9606042c485f30a3a06ac1e7830d1afe1fc496d8863251601948e641c78246459403b823f038e0ef45ff41c7824601dc11f874b0dba1bfc92e85db089e1acc909815f8e4a229a091c74b1a761d2c03b823f024630443f68d06824701dc87098dd0e96048c0af81c7078a06ac1e785dd26721b2c361858903021fc49458c612d2a4b2cbaa898703ff0c342ee85890be614748e6843d068242bc57a975c838f296c2ee93390d4e0c341e78363036e1494c43832707ba176c3d0924f14361ca42d2821501aa1f74859415f8e96469c03b90e10e96296c673815f0d6d06d688e8b3082bf200442a87ff249e1f843d08077024606ac1b183dd0bb608fcc6e874b0bba16242f9851d19ce2344359930d1a4e286c39386f30b4a1c04381815b02be18ccbd882150cfe3a448fa83092b7a0334433845b2f065394ba1869d0d324fbc3eb81c70a5645ac8e0830b08024bdc965833d098a3bbc5fb41af876633e2091c0770e9608fc1d58cf880ef048c03b81b515ce63246824123824606bc1e381b50f5e01dc6074123835e0f1c03b8123048207fc1158d25264617742c48a5912920fdc06c86cb121241dc0c195e308ae3474a42853900fe317c1e68eba8457465c82683f683ff01dc67b81b5035e17742c494e31002223a0dac077305106be03b8ae682d7103436e96ed127e10b40ad88011b8a47d203bc74b02d606bc03b81b522ca632460141b59a0e5dec6084077848206d41e38587113e1a9c83b98c90bf625744ac8a4d00ee251c0ff8451045633fa0ffc5dd0b1233f429c81f185e2314a0dac3c708660f1c3ff88012c8a21549588a7d11a2349c0da86a723ea4a740ad95931b7106d61e38a1b095e056c97295bd1b7106be0b5874b15d21bfc391944d115a591456c416b82461d2c0b5824f048a161c1e385db0bba16240d786ff22ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xecc1bb4823801233d21bbc7470dbe0ddc193800914ae34dc68192d503f6100c3fe87ff0fe61e849279391067f07ec2ed870531ca0cfa1bbc00906ee1f9e1de83b31a890dde0048cf50012057c3f38ce30dbe0024a388d031a6216342f283768fcf002467180090fba071e36f9471001234dc6818d31038e4b523eeca7907562a620b5c15f001205acc0a8d388faf002467147af801234e23c7c3b319e91cee3558d3882d700240b5873b08660ecc391473b98ea10ca0b5c00902d60ecc63a872385e232f20b5c16b0d6b0bc44a346ab8e8e34da0e3c80110aa1ffc00486b3308e071c2c18d1a8d534a848da416b928e00240b5830b8e8e34e20b5c00919ea057c0d3816b28b603f44018781100221543ff80090dbe34e438c8d371292295c62e9531296e34c468d858d038e1a9c359929d19c6348c70493590bda494c69541c78bb6286c867815b2b7a348a0b5c009083634e20afc00902d6091c3c7815e82d70c2c004816b0fae2b920b5c30b0bf2057c0b58009040e071c20b932301fa044c572857f10f2211c424884b15c220948b788550d522b541de93cd26b653f457386750d4e1c4c28e85e50b8a12a4a81905507fe2b742c595ca8d531cd426dd5010e9d071e185893b0d5636540e3430b861600247a08ae886171aa457480091e75057e185815f0d6a281443c88490f42173c26d415f8d6a00240b58ad1141e2afc06b81f5081a0414217859902bd1ad639d887910a6201c35a8723085d1ad639d887910a6201c35a473b801209340b58ad1141e035cad88b0f24c2249c58192a9081316647c9430b88120024126873b14261d1c185473b8d5621e442487a10b9e102426dc4db2f6207d455c44db82d62b32204c4090012093426d85cf10f221243d0873b2706284a39dc009049a49840b5938315a6385c58944db9e822cca204c4db0d5621e4423812114121aac2e7816b15ae2b342048ab889b71aac43c8853100e136c004824d0b362ba20b5c73b0f5e05ac3ebc5cf28662b623d7c73b02d60024ad88b0e8f1f023455c473b8d5621e4429880710962154424916f0b9e15fc39d87af02d61f5c3898ab90f1e103456a8acb27020c3433a8ac3079a3e623ebcab911522b9a3d7c16b0d5621e44238ab922422b5a3c7c16b0dba0ef49e68cb10dea2b9c3c1c6750efb1a9c3e3473b85e61aac43c8853100e05ac35ac009049a49840e3c93b038d05ae0b586b50012086c123982e82d705ac35ac74715d105ae0b58ae915721abe0048f4082d705ac354c6a90d57002457246a990f2214c40384db838e25cc56b41c7838e10b219fd24b2a8a4e7c39580330d5e1e3a0dfc0090e9d05ae179816a83230024bfe416b80121d3c004824d0b362ae20afd74b0ff9046ea1f91d9159d00263a6800880ef17540df400983220024454811b313a103403b833f0ce9046e08d8009032222a40b5411b832200244548a590322002420681f50d5217544548f9b02360f141d2857909b6057c1868c5f1f323a549be882d0d4e056cb7494e101fa60847088d2482bf064400488a902be339208dc191001222a452c819100121aa4454897f1306046a354c07703221f5c004411b881a07d4b7797d52dea10c40cc819d0d561ad43fe87ff24da1cecb7487a1289a193407f811b0e12500226dc191001222a467b921d00110e6e06c840b0baa15e436e97bd232210c435587fd0ffe49b43d0881d24ce61ac2d285a1238a136c98c4137847e5bea004c1910e6a057c09b80090b221aa41218c0f130233944a49349079e560408790750736569a354c0090b2204dc0c8815f00ee29646998c0f19ca175411f86a927a248b4682815b0ef91aa62c8823f24be349406c81a700ee34cc2bc894902be33944c081910e6a33dcac083b3081603f49808d051c121ebc1e98c5f23221e0c3308d2d1a3a1aa404d92528f5f07bc7ea8f4a8f07640c9ac439b9c121082004c00900ee19d409b8191181e2b9c12098c91a0a49841cd400980ee19d409b8a5912fe0024573439b909a33da09bc191026e1e0c121859102be01dc30585b10f5e61441cd951306d60094200986512e22d4c670439b98160e6c1e28bec8f5f1644121860b0b621cd43d7842106d63084c328c0a8f5f1ebcc328401279e3f5a3d7cc0b0b22090c30585b12e5225c43ee8ce08f0701dc33a98bb30ca1c8c3f3893a826f06443d7882306c606ac09b89490f060e6cc3283a50802101c64d956b18051e0e2c8807718163404856823f1bee5a7a09bc82327a228b49e885910dfe176c36e815f00ee302c5ff857907361ac41e7830d27960f1443d852d17da22940ad937d0f0620d4bef97d317f214a403a8c0701ae121c09b48238dfe01dc411980119e6412c67448238dfe01dcc008cf318021f86c328401279d1ebe37f85db0dba01dc33a857907361ac4c5d986527960e941e2887b0a5a1004391893b158622940ad896f140a2ae4991830d0f0620d407e937d263a14a456680d7025e01d4245958d15b91e768c794b6867f45c45734191b0521ebc19f81910e961e743f047af8e961eba3f3d89715711ebe0c8833f02be1ebc3f388570b2221f41218897183e208c6194897ac56349c1218591067e057ca898025112e229441a914b130a056c91693b11ad5225e35897db212a26ec5a9487d8b2228cc5348a7d047e208e7e188188fcf) (q (ReplayFast.packedGroup 6 0x4140918115034e17e41039323082e251c389954707a2049436e800907f60fe4166831b1292338ca388e8d067e34c2091d301020a00240918ef91a06002409286dd034e17e410393230e26105c1fd83f905960b344a48ce318ba1adca3888011a62215428e858d0bca123c4d88d1b0ae236849a683812829048e21987ff249e00246718d370d6621ea082c94705e2041208ac0092e9104160828009022a4b3c0048115201a31d467a84310ffa49b4a2686fd2846200442a800912f625dc69885790736215ca7e4115a01a31d408a8430820b1ad400487e7201a10c43fe926d289a16942cc83d500121f9c08281fd0252430a08ac7fd24da508c69b40c582be04540e381a7018a1de409180c510f2212409a8a5b0e8e293417e8a58826b21e44298785100e212492787a1275e173c0d380d7161a10bc70b97b1041e14442898433080207cc2d2815b074a08ec63f80fd0e8e1cfc2c68593086a54bc6db4123818a21e4429880702460ddc09a919508590dde43c8853100e21243d093af0b9e069c06b8b0d1c2e083c289843302b60ecc6378fcf1af504d67898a4a8247227c09a40c590f2214c403821b018a049469498150fda33e2062c68b040e21e44298807109245bc16d81a70bf200240918e0907a60314bf1841b0e320f8c3a3954701fa0ddc21983b3118629cc68c8a6f2092540c06182d52546185430e855b0ac215ac34f8a2f0bc6009c52a806129a2452a1bbc87910a61e1442487a1034e580439f40c58d16048c1e98e09040e21e44298785100e212492787a10b9e15fc16d81a72fe210cc20083b328b6327407e83772a020c3496d974705160a2451794d90e7e2a744678d19004e349c06280c307fe16bc37e917b09d254bc22d8a548e7f035c4a2820e86ef21e4429880708660ecc34588490f42069c10d837701ae2c34107851302b63f3c6c941238d1621e4429880710921e8416d81a700121cfc35b812314d2035c586820f0a26056cbe98d6a8d1721e44298807275e10cc1d983a510921e84004868b2fc60f8c07e8a371f8e21e44298785100e21243d093af034e28dc06b8b0d025e144c03a917518e51a2e9d78c608b3b1944142859d0d1518f601d863c8f1f421c95f41c7822a057c3d7878f038d1de611e87788f1f069c11e98150ef30b6c6498495805a40920e3c7af022a057c0e38495035e1de41e98eab0dd2107416d81a70e8a0ac42e195d30476584407b881129b21b5c2ac8a2e8ef3002452b877900121e3a3bcc779114e4b3c0048cf51a0634c420181fb0baa206a453c00908661ffc3d08d032a8a34da24ac7af038e04540af81af0012295c103841b0e324d2c16d83d30e8a156c3bc800907c6069c51794d901fa12543c782991ebe10cc7bd8f791006194433387810d1627a4097477980121de20e3c7af022a071c0af477981ae295a0e3c02900120b6c39f94890e8e00243bc80d70fce10cc3ff87a1038e353caa28d72838f00243bc87e7038e33d23eec0f70bc6537a3bcca650fba29c239fc029034e081c3a3841b07c60fec951898f2a06156c2b0856b2d6e1cfc86a86d7164a17a20d7c2db05ed05ae9d8817923b504560af816b10f2212408a8779035e229c45b8f5d117e0bf67ae81fb249e564452a858d05fa522245fc74714b122de43c88490f42173c0af88a7252a056c1b681af22de292c11e88b72d8622e69d78c50916f335c888935b0b1a33ca453c1af114e3d7452648a7835e21e44298807109621545268ce90dbe0ecc3a3895b12923414216953108021d6468041af8e8e227c45b8879275e07ecc5a88a7079e212492788b905e221e442487a10b9e4a540ad924f001232e4659959127ba06bc64b48b98dd210747858c5f0b1a564462d48a786da33bc453887910921e842e7929502b60db4927959127ba06bc67948b7995a4ebc0f8489f8052227ca44887906da21249278cd726f2229e3a38cf6913f00a4a44874719d2336436d8d048ef305ac3bc8cba912f07545f74779a75e0bc463041af8d4e4bfa09acf6f10f2214c40381af085904560b5815f0ef25f8c08a8d2914b5045699180fd082e0d8c103887910a61e144038849249e173c2bf81a70bf2225ca80830d1c120f3cba38bfb25b63274905806b10de28bc44f89511972009c08a80c3199e0ffc28586fd026a54bc0c08cd2913f0f3c186916f20f24df47cc86a702b6060450d8e12912f21e442988070d6e339a3bcc77902d521f63e48cee8ef31de465593af05e231423bcce5110f10dde3f68a7482471adc091843282d70c2c0b541fda17e403c1168fb482d705ac0fe83770f5e057c4a382f10ef11c5e38b85af320216340c091468ef30f3c20e8eab0dd23d740048f0b0ab221f4a4497630b5e16fc03580fd09ee0474adc91b10ef121f621983c518b91de600487ff10061e843c0877903f6295c9c88d228ef329e46df93591b750dde0b581fd06ee0eae014948886ef00246e484e31aea38542ed933486170024185433f8b1a179446b877883fb4d2c3d7416b801233d40af8377047a05ac0fe90970e8e0eacc4987ff249e1e843fe8403064e0ecc36f815f047a0bcc3f981fb1972395c72985db0e0a5514756833e8757002468141fd847a00241d587470842372427181fd1ae90eae0048ce31a6e0eac681437782d60ddc3d748578d4e4cf469143779046) (ReplayFast.packedGroup 6 0x4ebc62993a50e8e31821aec36d01a60c340fe815f259e0f3c18381f5006621e4424916f0f42173c2bf835d1df24ebcc11821518b631640668f97235213921aec1fd0e260db4069830d02be0f3c0d5926b1c1262444a480c51526410c1ae83c51242417482d8e3e86bb034c2b3815f06da0f3c0d581fd31220c34549905f08020d720fec03310f2211c0908307226a212492787a10fe60ffc25683c518be07f462944ada68600ca204ccbb115232e21ffc36d02be034c1e781ab24d606fa1b6c03310f2211c0908307226a22e21b1c87910962154424916f0afe49143788ff902da2cf2185c30d1f310c1e019887910921e842e7830b252a056c423926d2d3e03140af800906da30441b18191181660c4183436d80660c2c1b684ac86170314601830b0e6a034c0af836307a600241ff81ab061a1024200986d25b65d1c4a48289145e473473e440981a600cc43c88490f42211c93685cf0afe03140af9443289a169420492cf05e22fe44a48c0b1d86608c51681991811151e17a82b1057a0924b384409818a303a1ffc30b018a3f5c204430b86c6031460180d302be031418580c518221d1c06283ff01a600cc43c884b10aa212492787a10afe03140af8c01181e1b7cbce95310d4e302c2c6818125423024c45976117f112b60628c00881300cc43c8853100e031421683ff876630021b1c033018a4ebc5f6435da67e00ca185d34f18210c1e3a38c0e83fb101418340d3861600cc43c8853100e1adc069978d085d034e019830b10f207f40698747302224a20c8c3d10b1a413c98540d38322034a185c0c503fa2ffa17dc40d309d034e01980d310f2211c090913519ae07f617e803281a700cc43c8853100e0314609842d1fae034a0f8c6d91fdd034e06282fb018a00cc5ff8c0f0db63002019c03305ea034a0ccc30d1c120f4c2f3859f22a21a9c918815b20820d5c137972081a700cc0af80d303fa07c40628009049206641d9830b06ba4f24178836307fe56c453c43ff881a07d40048ec30baa209c6e04363801256c465f435d801256c46be430b818a0024124803302be034c0fe81f106160c341e987b102b6079c15e8356861706641d980090066057c06981fd03e2103445481f51b3e29c49678d990baa3b0c391419982be034c004803307a60314124900e81a7034c1de87d681a7057c0fe80d303e100ce01983c500123172019c15f03fa07c4185921d081a07d436e80c500124c0492e842d2dda24fc25685990e121c1c3fe87ff1002063c2a38199033a056c35394f72dd21e8442a8ac5042a18d4326803301660d741e787df0492278c96683fe861707c40fe815f00120c2c069c0d3081a07d436e800924ba10b4b76893f095a166438487070ffa1ffc2a38199033a056c35394f72dd21e84562864d042a18d401980b30a7a0d8cc038995132650021b1c9eb13da50021aec9a31349034e20688a903ea00244fb89f91ae6601cc5f98cb095a383c2a3815b0d4e163406992a11c0d0c2e1de83c518d507f6185835d0f5e07f40af934f06c600240f88d3700125dfc21787fd0ffe1fcc3d0924f1a060c1eac8830687ff36d49de8c7c83fb07f40f8435d86ba1eba1cdc09f09490d761ae81f1001234dc014800919c6131420086ac86ef0024606435d83e20024bc8921d1a8a13146cf41fda43a208a0f8c009018a303208ad7f31819041600497f2818b057c06281050b9e50cc0fe9343078a0ecc08a81f1129229344ad8c53110233a20f8c11526860ecc1e2887910a6201c42487a10b9e50cc0d38c5319d207c465680d7161a083c289815b263507c608a93430b9e50cc1e281f08247179cb93854327de52ec3994115a6860ecc0fe873500120454091840106b9048e08a81fd1c12081c9a183b3078a069ca218949024654044aa8c513136292a091ca591a5233da08ac20726860ecc1e283a503fa21e4429878510921e840d3892b0802516c07e88d5022a5404389812319de0fec2f382f11956540c111873e86bb61dc26d8a4a867f21f467b41fd8b9e50cc9a183bd19b24d0c1de81fd1a5229240fe9343074a4c8c07e83c5077a21e4429878510921e840d38c4f05e232a4bff873f0a26164c66e42fd93e221e20fec1fd10f2214c40385cf2866223c67441fda34621e442588550afe53f435386dd267e102c66b9471279a35943e38cf68247102c6284105818a057c0048105024607f469481351ee625e4681969f116a201c89b8ce311024e0462e41fd82461cd40d380092b62340c99180fd09b6002452b82db0dba338c1de94710d6e34c43ff88030b1a1e843c0873f07a20bda091c123001207f2091c009201a069c10381231c120bf411e9277026a5ca44bc8cf5004e0ecc0be87910c3231743ce8d1a85fb002480686dd19ea295c1d980d708124972091c20700121b740d387e705fa08f493b81352e5225e4671947102450bf600487e7201a10ac3fe926d289a16942cc881b14ad0416062810502bd04d601281131a9504160828009128e0bcc52b41239a62474c893878e820b00240828123026a54040fed5b11a05071e0bb830f280d04d609a83c5020a048c1e78009128e25244bc8c5d1a6e09b40e38f731a06508c1ae88ac838f0f3c0d38e09061a105cba3839907ea28bcb974135820a048c0049301022a54046814123801226d400493011a06))) (q (ReplayFast.packedGroup 6 0x467c28e85910be617740fb82fb0802075c18491f50d3244521bcc2fb0b060e949e64377801207d41bb96e310f622943d393771a1d0dde826865b06ee4a74bc1913e86ef177c0fa800905f60e9473393cc85f7176c0fb86b3080221ec17d88a502b649e21bac6610f650db6a54962485fb06640048d1303ea00248a18cea81a70bf4069436b86d628e40418a7e86d701fc03e8c8086c71bac1d1435d801233ea19fc0091a1d0c2e0048d1281a7034c12a830106150c6e372831b256d0c2e0048d611bea1acc0b28a1b111a1e54a3e4307a9c622ba180c00928c2344a069c0d305fb1d340f942fb8b1a06ac184929f0dca1a741ce41fd8dba51c2069c0d303e600cc0fe82558012336a0fec009180a00246898199047e16440fb840124fa182a069c0d303e7002468840d381a607ca0fbc6b3037d07ce00481f703e6308c6158c3f2746305a0f9c42100120dac0f98d1519d633ecb658cda83ef00245848aef15fa4e8c59041bf8bb64bd20cec3ad28e106660048d1481a7034c019800921c2336c689969d1a1d034e01980d3020b002460240d3801204dc9e7840101a634f45368d831b1636342ec86b30dfe0664a2640d3a79e100409b81050012342c66d8d131a2a176435980d28333433c456410580122a2452f8a8b0bb61acc92a40d3a19e22b4a55407781b2355a019cadb001300cc3f580090e8e0412004c105001200cc0db80770436091c0c981f501a60f1c046921b081a5e1466a8a9b01ae350c5fa86751db235d2082c077001200cc0db821b048e017c0fa80d3197204142e78879109202343d097b114b104160048077006606dc10d8247020901de0ce8377033a01da0afc611091a3a6a0aec6eb0f3501de03b80090332057c0ae8cf5006606dc7a0415d8012340c4bb897b00660574355415f83321cd4004873b001206649a58cf502be00cc0db98bb0cea161c1e38009086644bc2a887ff02b61a9c68c8d232c024a820ccc199006600240fe41998012136c1ee8033001233d469c900d0331057e069894680ef067403b874702bd01de019800900ee0eec60d4077806606dc0048077037e0bec0af8713082e081c06985f92a0a330208ad34d0b164fc43c940d3822a1d1c01981b70616034c9118675078e161cc12877505fa045476c8d0681a70c1c019825501a6300cc648c1081a70bf408a830b03ee4ee40698033078e0c049b0430b861604540048b29061600cc0c981f5078e486a185c25506ed0bf617e83078e8e045217ec30705fa0c1c12a8033078e113c99f43078012095418380330b0e0f1c67181650ed615146244307af2e40cc62440778cea01dc35c8ce28603100499f4255833a045406982552a021d1c00484e300660c04c648d028603045401983c7036e00246e481fb085a1ff43ff87f30f424f1433a8acb0dfa0f841798115006606dc33a86c9064e1c8416d8009049a2a6c8129029272218ec341869510d6220c35e4255833a002401981b701a6045412a874705f700242718d3900660024c6498cd1a9d095693082f3049904560ce8114843f22cc7f541fd9a06632469c411583fa0454019977b0012303401981b70d5e034a0fec033022a63243d7411580121d3c0048033036e07f4123811483fb0024069934b1a05034e0ce800903fa33d439080d30066161c1e386df2212065c961989308061dc43fe88010fd22154958837506f20344180869683fb034c0048cf50066161c1e386df032e624c20187fd10021fa442a92b106f2575c0688697054a0bc401980091282057465241f7806606dc35386c909e219d20ccc197078e468421640d383321d1c0cc80d303ee07f4674872100660f1c43c884b10aa161c67c94fd0d4e0cfc389884922de173c0db8acb0cea059c32e9429151e11046768075094107f643c884b256200cc0db8af7243e15ec3c18d0683ef066401981b7001234e46818cf5109a3b6433a40d383321d1c01981b70332161c1e381bf10f2212c42a80d319f2335c67494fd1b2e1e0a0dfc033001234e449e8ce2833306640cec7eb006506660048cf5037e00cc004921d036e303479d8d0282bf00cc0048ce303ee34da069c87910964ac4019858715ee547467340d18dbe0ecc37c40c58b5e4ce2019c30701a20314019840d080a1d1c6834033925600ca062c1fd05ea03441838033018a0024124805f1b663412068c0d10e8e0c2a068c2fb060e07d401980d302be07f41e981ab10f2211c090830d244a0c2c96782991292212c42a884922de1e842e7857f06ba608cbd89541042a10d40ad816101a23e5cbd282710d4e10047fc86f1043e10dc409819d03324abca7b87090e0e19341b18255117a027478141999292349c0cc8a5a86bb0c2c17d803301a6057c0fe83d310f20c3417892cf109245bc2e7857f018a002465a85471f2d0bee0198879108e0484183913519f200cc17d83068617034c0af81fd006621e44238121060e44d4062800906164d3c67b805f05ea0922185c0d302be07f41e9803310f2211c0908307226a07d4425885510921e842e780c500120d740d5830d244a0c2c20495412f62056c7e781911c6e0bec2bf8d3b14b6347c3589439013a52d2185c0d300660c1c0fa8879108e048489a835d061a057c0fe83d3109245bc2e7857f06164df40c08e3686bb33dca6a8cf883fb0d740fe83070066) (q (ReplayFast.packedGroup 6 0x369a279cded1baa379c2798dde94af019c8ac49ed8ba627b2529cde1274e360a4f8c9f10ffd281e0048a0694a3056c8fa8b7e898b00245c884c5146d27de00489f6949705dcb6c4a4980122dd2523c00916e129160ad83a50811290e1d98a9492db17cc748896d0932474251dc00916fd28de61c8009168d28c653b8009143d285651880091429288e61a80091685151e53f8009144506e628c85d313021ac429689b50a8e06e444e88a5107220d4acb4a3387823562073c0e709c9117e077845e945b07d4615457b8af626d250dc70b1b21105620a8e251b19284652a86b914bd105620a8a109427064c0fa85d502ce4a4c96f4a11ac72308a3d5c0090f551ad600486b4941f00245bd499f870e267a506c4b901d24212505d68703ea4512504c6ff0dba5ac47f74a0795f22dfa501c05f13f3002459c49f7b0ca2dfa4f8d24f2f9d27b62eb8d208a5b15e435885d30a5927ae1e3800926022dd24f4c74d13b9279e0048b8493c72b6c03f8d0890cb21944fa49dd80122e0a4e7c40d167127360048ab51d722a7a4ddc675177926d62e9952e93572adcc328ab0934b002455249a38a1e2f324c5c98b09f926567668ec9053e3b1a4c9c02d1db9262e27d85590b5a182a4c4c009169d261e0048b78930737446eb8dd51303174c35885792d2d25fe2bc854692f71984684497992f23d0c0968fc08eeb18e43ba87028f7b12343de870281c7134407149798256049c7c7497783261604a1a49758a2228ea3c6c00f008e1e324aac8bd12a91de61c4877892e714046ee42dd85ba3af2280c5010a1a140c6e7444d806211324a8c5050a223792485c951121525c619a90c2845f08bc2e2495982725d124aad0f31e32122c87642dd9dfa0b747724951801227324a3c1ad2e6d251600a92688a03374c2808de49283158c0f6493f8c2618547278294927b091c81248038086019440197a7015124ee9f0913a926b002cc5442d585b60b52495c2f1195d24a6333859c924f15bc49a42e9817a0ba4a94492580fe3b5a490c2eb29fd1c7e851960f1f01189e31395b30e3d247617595289237293c0048a189233018c9214145828a4092489c1091f6903c616d80f0920b2a240408dd491fb16c4c6248f99dae3d34096902091e31f143649036910f16bc44348e98b6252f2473c1a704752386124849491bf34440048b8091a70924c5341bd837a3a32468c147007e5c3a467d09d218e0b7c82b48cd88ea56e218fd613063d230e0a498a684ff191c028827d05e209fa43dc87b10fa431414d9066918341ac16f90a8917f01ac4e748bd917a43bc2468f16917b121c2448f1a9177143c2888c909107220c87d48b9828e02b245bc6130da50cae7728f1d05be3bf2194c32920a60cac7e6432986520cd47e9487d90fa21ea42bc85721e922a645490671dca0ab482b48a991520a9c1548f1a9153329c862487d85460a7c82b43b990fa0ee2453c2e31efd227e1488293002a39ca426c84d2119220e83382df214921f643e829f054a3b92440cfad05be3ec243ed0671e360a74845487ba1164114154908090d743d483282e31f01215e85182df20c9213682282df20f50cde2c483368eab05443aa482783c2073c2b846a586861a92411c015001a02aa31dc0c9165618ea2ccc59917810b4e16d82d2865f42e4832832f1fc1092e0eb824a9037509411d4803808639da3f6c10316711fae2698b168fcf0d2435247df9f0243d426990ec8faf199c06047b39d523a642938e4c8897190401e844b11fa0f2a3d8c1df20491ebe23f84648f53049408c479d807e051cc55479b891a145a3cac04b24011dce03089cf0a8653b23b4c2e72a3503960a3803f2301038e319872701ca21b4001877301c5037e01580b32dfe1da406f479183be09323c1c06b13f50a1650b851116b5000631c864f0796217442f91bf0f6e0a1400091188f0356747144779871615c23bac7bf108a38a23b8d54f2dfd039607291ad2d151dae36e81948e7f285c550807f16b11cee2eb86ff0dba5ac4474472396f62df42808b788d2b1a5455840f785e203da07ac2db01e91c2601f97408dfb1bf4b568bb508162e6237ecba9178610445cd46bd96ee2dd42018b728d6f2ddc35acb75080e2e12357c66f2db91aae5068b1501022b2234fd3eb16c51a5655b93eb1569040e50c810316f91a2e5eb844317991a0e55283b716e518ee07d82d88c3328ac06d8bd68b331ac45de457b8d625c022a8d1d72391151e36e86ff1175151600485d90bb6377a26dc08d187912b67158c36889f17548a5883710621ea44518b1b042d10262c88408887b36ac3588dae885b176cc394409834e4f4a202d02520123faa1ffcf7120ae0b8c86343e1958e58421bcd069065242ea1bbc1572bd90c06988843c85fb002406b80dd15010bee32d913e83e7587c11c40d381a606640f9800919b61d3418040d383e61d3406941b58a3a06d20fbc0091a19034e069825500120bf40cc80331a2600241bb81f72dc621ec44e88a50f4e07d40049377295236aa0fbc00921c20bec53b841303ed0bee2ee81f500120db4359887b114a1e9c8cf93911b4e07d400486dd0d660bec1bc923d03ae0eeeade8da486ef00241bb83bb2dc621ec452883526b6627452a43bb80124384527437783ea00241bb83bb2dc621ec45287a727224ddc69043bb83ea) (ReplayFast.packedGroup 6 0x1a9c99e40738eb205ac03980a10706087a278c09f125a4ec42c981a7047a49dcc2e817d02ee0f3c2784581937e50a44e14553994608f41d384210b621704101810b2bda5d3220cc7a1083256f22a7c0091ab206746c245418012342227cc5ff109245bc9ad8cda89e3087c03944c99032344a237c1a7047a49dc1e781c7026a079c8e392f8887b358496c8d3c877707ec00483bb21ba05bc66d44298b7a02ba1ddc5cf0426492486e4073804e476c03943a7847a62f21aec11309f108be0b7942a843f17e4b428df92ead057e12e861b04ae18b43668358819f58a44374033801208bc0198799019e160410f40cf8bf6033c126926102bd08de28e89a082cb1a14a0081a108de154a067c22f019e08dc004835d15d600cc0b284292a7a566c0c78d7925a2106c0a1945a86bb033c1d58237846e002411780330b021e6410fc84b2562087a11bc1b3019e17e42e7800900661e644238849104a45bc0af82072646105c09a80fd022609540b282370e260d746f4952b216e5c442a78def0d4e503c6608de109524a7482a8dd686bb1c4c3cc884b10aa211c412858106ba3a4c33a8cc1095241542f288e30a3a1c4caa381650b9e00246849711269a162c35395cb10c50d760048a3329fa32c435387c71bc508de00497311a25057e019800902be08be0678254843f5474675415f885233ea06ad553170d033e06780d52a022bec0194115849a166a06ac5fb1f963cec067c00919f608bc3a38033022a057c2fd8541049a033c1db82f1221d033e2fd824d0f32212492788470b0207ec16d83270b9e17ac0048d8b14da1c14a91897d019e03543958e5307b219a4136821e845f3f2c08a85fb084208bc2a0824d087a569c33a86c915964ee43878711046e0c94b6e8870845f04542e7800915fa2224590411586ba0eec11781b30bf217ec00480330a82093421e86750d924ee411a8233080203f426489d513ae2a2c08a83a71bad13262e7926e887b1e64424916f0f42211c0fd85cf0bd6002428c84f102ce514432e86a7019a1104a4684c9087a349a2a0c2f302bd1326385883b0992342a21ed319151508be0af85fb045e3f2a1ddc15f0bf608be179879682bf19ec2fd8f3b0cf61d1c0048caf006610f428e879910921e842fc85fb077615042f1830b02be093434b8a671522181456195d3234a08ba34bc5a50e0a2b8451845418f4200245478aa282bf0024657843d0bc60c2c0af91a51cc6139a0afc009195e10f42f1879910964ac442a88490f42211c2c085eb0a8235e49cd8697241a057c6d243bb806619ec2fd83bb0f2f09349c143bb921a10743748009195e10f43cc88490f4216041dd879715472bdc6d747978f4200246578d191b4e15042d78744877724340048caf087a1e6442487a10b9e0eec17a8daf191607ec3cb82132bd23752486d5d329110eee0048caf087a178c37481b30f3221243d085810bf2173c2a082f5154631ec7a887970775150656093dd2a8a1c140ad86a714ce150472595fc887b1e6442487a10012243421e8ab2960f04d4465467b8cf62c140198fcb15f71c4c57d8acb0ce92c1620b94628cf73f2c01980090f3233ec42487a1001232bc2e781fb0cf6243410a86c90bca03346858b03910e1cca57dc79910964ac4004949f19d52bde33d8dde95d3252499243e584de0d82067c5810b9e07ec382897d298a1e6456095230d4e211c424815b01ae033c1ad87f3249e0be4395953b07c929e60ad836094cf173453c463d8b1a299a2a5c5df27dd0f061e0854a81bf049c06f4001853e000221fc43f15d10beea8f82fa86670ccc31e4aeb95d64e3219bc5dd066d23463198e288e3b1c7475a439b8b260e6a230c6c508c11c2615c88d0827304e4384479d85821e7257ad2cf185d094612881c295e7096c82e47f788761fda578c3b3164d2bb6a0b8fb295d3196c8894ae78a463cb2572c2a51ac526c62b289b086df17741b74ae18bb65ec2521c0091485045628e811494e3164c538446188c2309a56fc805252e2e72486c67b12192b766758cfb0842345411c841101fa044c2cb8d0c95b3059c29641f3834e07cc9fc4ad79b1200245d14ad5969a002461f4ad380122d9a043c4df010d2a760c0858d298a1a9c9508a9c95372a6c20892d695a3142c6ec460585b61812561c2db15852b3661d800916912b166fa800917d52b0e649802c95835c24a3d4ab98afe1c1455c98310d4e2a6a55fc1a726112af6ba88aa4935f15d4b3b471b84ba096c38d89ae9577096c42d915c957317347944ab38f3213c44248ded1a3210d2486c43503f62432558c949254d2ab62c58f948e2f0a2c20e921506221c5ca444aa38a3a173463d8f950f2e162c6d24a9d9a1625f448d4a9b973629b46c3897d030216349508d829533144c2888dcc952b2efc02f8b48952317340168a7889b32644424881d0b9a19e406d851109b229e2547cd1914d129f633c80dd0bb617fc424881d249e1364abe408f8436023a53dc5db2bee264253cd12b132129d62c5909a833b1b7c0ce4a738c2655da538c3cf035605f404d81ec906720cc2d195d494df29bc39f8081155929be0db807d0e7d29ae37f870b176510ce400843294d300246854a6783aa5f024f8c9f1086529961008ba894c32f740048de694bb30f40048b4a882b308420a4a5ba916515252ccde1289e)))) (q (q (ReplayFast.packedGroup 6 0x56c52980cd0bca14f429d93ef0d4e1104a6b86f51b0a0e9474786f683fb053405080730012297c53693a312d62a2c3a38a88829b002408985cf10f221243d0884b102e2154019810b0b1a07ec2a08513029a561494a98b5042a056c066830b0bca14f429d86a708824b1c0fe93ef2f825f7c64141fd82b63154686895f2fbd05ae0fd80091abe62d49ee90b11aad057e43c884922de07ec9ad90dc829b028412a410b8142041e03983ba814301cc01985cf0012028412e8257118e26fc2be81071092212c8b788550216471c7cb81811391042e1e783d3133652dc49840a183f600cc004810b259e05340b580a1316a377a050c00902d6173c039810b0066060443c88490f42385c657884b10aa0534050815f0afe25f49ee8ab91b9a1a9ca5b9761190505ae0a68033021602840af8073030215fc29285cf0012151c5368a81150a05ac28691610d4e17fc657884b2ec22154a5b8a38829b00cc08580a102be01cc2c692cf030214942e7800925421a9c0b5887927ba21244258dd51b161e8442a814c82d700cc00493dd1509057e2c6851d034e17e41e786e91d561c5c7ca40a180e600cc2c692cf030215fc29285cf001205acb7281fd0d4e630495091b502be0d8407581350a262a6c05041fda7ba04d20b5c033030216341e7816b0d4e6304950940282d700cc96793dd061505a6004854714aa2a04a248a8882bf173c0048547151629b4540850d0f49042e19f81130012173c4d7860110921e8470b8caf1096205c01981fb021654d40ad8d0912ae2264353976118a9042e004810b1a15044e0048073149d042e00489af098610d4089810a829b385ca5b8caf05e2322a089c7470b9e1804425881710921e8403980093062375454485131c2e32bc17892088217042c08941358012362ca998df482270024087cd152a6633aa085c009135e173c300884922de130c21a8033079e60c408584b506165c9c4508441236652ec53c9392821701cc00485cf0c0221243d08a4f1c2e32bc42588171a1234349ab967881d700246eb95331b0102861d283d32bb219846464097880249bc68a408ba5ba4bea039c1fb0066069c004823d0afe025c04593b106ba056c03989c7165e270c3f188490f420864c1e4073a76205e404f892d2a2e069c11e90870b1a49dc039408b806608f40458169012e163428e81a70bf2173c00480a100320974311898d137e271c23e96210a0e15c442586d910aa123c49896c52d36266a050c033047a022c0b48025012e069c93b91d30eb2028420e8760814300cc04b823d011605a401287590802069c93b91d30b1a15fc0fd83dd0b9e0024210837b06e2056c0ed878f021e053406682170f3e1e849368849289e17fc6eb85071bd1022e01981a7047a025c843858d030207a40458c690b6204d2045c23d157e0e940c092cf0116163400485e32caa4a8489486a7137e24c41ba89d0812f00cc11e81a7012e4ec4496835d02b60e9407580a105ea0f541d580091a1e00240858cdb0d7250acab38c6c821700246ab81fd1bc1028604b8033276203ac0ad85fb0012130c21a881901421d1c68940a187ba08f49d881a705e6324c0048caf2a2e1d3c2a9953f11620282075c033012e069c11e809f2762164c93b84cb02fa03ac25291db0c3611a425040eb8066025c9d8892d06a6164c04f823d2ca6056c1ee8009098610d440c80eb13a21d1c9dc83a681d7545c278409781d6025c19f81690012342c2bf85cf0bf6002428084f881d7025c0b4800901d61d1cb7186d121f2461468440eb87ba00cc11e81a705e6324c0048caf098610d404b81fb0bf61d3c12a8ca1019a0bd4050c5e7160609e4b08409780660024050809704ba186c0088257133627244df84670dbe042c07585811386056c4ab86a706bd03ae3a380ea821700244e4815f13a20e94c7e40eb87ba23f41d34097801203ac089809702b61d1c6878009103205aa04bc033047a044c6f580eb014215fc2e785fb00125b0c10685012bce211c42587f310aa025c10f8d871ba252dc6434097847a37ac4a481a724ee002403a809725f2042c1019407080208cc17c80fd2fee1d1c279420d9b06320c1da820c843f00cc11e96c3022637ac05081e7074a1d1c237420d9b9a360c641857b1bb1044e07580a10066069c11e927707ba0e9c2d885c30406083497c811302fa3d8a089c03307ba02841d385c100125b942bf823d0b9e17ecb6181e7268a0e94089821f0a02579c423926d0992361c9d38dee899317ec00485012dca173c8ff86a7277211ba10fcdcd1b0637646f085070f49044e08984fe81d70284019823d07ba0024261843501d625246f58747043e056c264421f806608f4b61846f074a087c0f3446f8b9e00242378d8b1baa322c6f3857b8dbe5fe2237c0090e0a63f42bd86df1d09087e0d3823d24ee4be41018135828208ca075c23d034e49dc1d38421026a1704101810b25f205f407581e711420e9456e8982814300244b180331eba11bc0ad833f103205f409a81c7079e069c11e927707ba17ec00496890216009c2ac8401021e5ca42d885c10b8613fc050816b0e661a9ca88882d22de49b44248a590a02543a0b5cddf28523752050c033026a071c237817d034e08f493b80272e52170c2e085b102b607ec2e784c309ce10d40668819042e1e8c418830b2a22) (q (ReplayFast.packedGroup 6 0x6eec6f953102b60e948ba97ea834336146f38a97190905a604b85fb00663f2cc0a83e301fa17ac00488c5119229540dd8a890afe21e428c934f0d6250e4c6f88471092212c4c78a6d088200ec0ad8161104a215417c86df27be1bc451c8637094629fc0b484830cb220e40d081c115061b5c0fec56b2545070682a85a1096212cc42041b5869a0d1c3ae419d8db629b20cdc51d20aa436c254985b150106660be83e482cb03ac0cc4135846e11e49d04101a8f2117a075c0330bf2173c04b82070336164c075810104261c4c2f28cc1095204d4adb851101b2212440e84d70882245c29d41358066025c103819b01d6084c53487131c460bea080c0eb0066025c39a80091f9613544b1813481d7066c080816501d6235407e915482cb067453441018012343c0759123109245bc40e884724da212c2ba85190426067404b8033034e17ac0048d0d1a1625844b281c10dba4d6c223844919b65404675816b01fa0404a2d8401289a1cf42d287072a6a05840b2419d8336025c109819d0bce63ac103800912c608720cec097033603ac2618435224621248b78213033a212c42a85750066069c004935b19b654043e48ceb0d4e50249ef815b1f9e31520cec0090a163432075c7350012258c075419b8e6a025c0fe819b036a085c0048a99043215f40ce421f882e35fa0cec5cf0c06212c42a88490066163428e8207034e17e400489631292342c7e580d9033a1c4c96786a70d8a1afc6608cdb0976535c317817119d508662e780091532180c4258855109200cc2c6851d040e069c2fc89c1137e37347e580d9033a1c4c96786a70d8a1afc6608d55097615fc31794d702e2360210bc51d0e6a12d4b488fca836b025c01981fd034e00244d781b51532085c991945b080215042e78601109220740048d0f1a1633ac22180d90dc2447c2d09538842f00240fe81b5012e066c2e789af0c02212c40b8541006600244b189491a1e342c10b889912ae50a47048c550d4e056caf283d307c9085e0048d0f1a16336c0b79428836b025c0cd8213040e240a0cdc097040e07f409280090116084c38985f9033633042548033259e173c301884b10aa211c4128217036a342466d857d20aa1f1c07e86a72646535c67541b58bf2066c0fe8125012e002404582130e261794019858d036a081c66084a90b9e180c4258855109220746e78dd90afa03643e384d71e9e1a9c36e863d29661bc210bc097040e07f409280090116084c38985f9033633042548033259e173c301884b10aa211c41281f71a12336c2be905501fa4c8c6758e7529ad066e00489af0b9e07f4092808b0c06212440e8d0f033607dc0048d091042342a0cdc51903fa0494004808b0426173c301884b10aa21248b78847012e1b749ad81f712c225946848cdb25da54043e48ceb0d4e06840cd940929fa14a4378816d06d2111432c85972ada54e408086850e0e5002109c7351f9507f604b82070e6a00cc2e7800903fa3f6458388c714fe3f2c07583410afa4b3c5408a5f0a1a1b742ff884b10aa084c9918a6d0efa535a109c5cf001200cc7ec8a7f040e231c1a08a810a1a1c4c2fc85e5259e163428e81a713a615c43e386a70d8a47fc127872c83fb00244b18097004a1cd40198009026a03aa0b2c68702c906762c6853d3076056c220947681d700cc075809703763f640ce41bb8012295452f8a1124c90676019819d125a34a43b0419d8012067452a8a5f011608ba0cec033001261d4c3b8d2901fa100419f854f0b2e35540ce8d8081d700cc004809701d600cc04b8fcb004a06ec278891a837700940198e09040e00240fe817d149e069c11e81ba83fb00242e79501006634246869621123633ac425823d10aa5b0ca5b8c5482d70024686877b1a15057e2c6800912923424013865b145e342c62a808125590536c678dde826304c45454135949e04c610381a7047a49dc694908723a65ca43c78027013a38241ea41139b623f6454541078b9e42d2075cfd9149d02860048d0f19b62b8c6894097801233ec039c1fb0b9e002403980a1012e03ac4638879316a212420c89c281d7041c04b80a10066043c0898879108e49b407581310e8e07ec00498b514a504c604b80a1020e00cc087811301d621e4425885510921e842bf81fb0b9e1d1cc5a80091aae349c94a815b2fa614f40988c8281d707ec00498b5135a03aa098c6a72535043e21f9328820f041c04b80a100660604ade92cf0afe0024685897d0615041e004809700664b3c0398a890afe2a7204bc57f00e600cc2e78009012e097412b89c9306221e40af89d1109226348b78f97079e266ca99874713a9025e04b81068217360c9ef8c82812f025c08580090e8e043a04bc10b0afe00cc050859300e607ec0d385cf00120f3c0e38a710e8e293c43c884910a61e848b787851c2e32bc09a8d0b01b2144498c815b0fe21d7403a813101fa259c04b915c826b173c261951f086a04d400a875d06725d3a09ad51f1c72547c95d88a0821701cc0fd90dd30620c2a075c0091abe23946ab40a1814200cc0a681fd02161634075874710f2212c42a88490f4215fc0fd85cf001262d4109815b02d656146c58ddf2162535a075c0330216163400481fd0b9e21e442487a110962154423926d029a15fc05081fb034e5b94075843d2b0a4a54c5a8215026a) (ReplayFast.packedGroup 6 0x1afc06e91f3001a196c1ae85e50a3a0bb439782d90b8a18ec1ad408b8a3a16340d5800d0022004c32d85e52b76576c0bf84610a7a1afc06e835d06e25c0c00593bb0b8a022c27d81432c0d022e2c685e502fe14f406e801108c21afc009862f2bb6199404581ab043a0f4432d82db25165c0c39082f30e9a08f4b1e800907c6086c1428372847b08f4797910b20e21a44886423d9e32419431c87030f7e1d8c33e90f481171474967858d0356179410e95db07a20dc48f9928b0a9a14742c681ab001a0044009865b0bca56ecaed817f08c214f435f80dd06ba368410e83d106e25c0c00792cf07ca08fc11e91f3049e022c0048722849f179428e8cc9049e171410382272ef9022e045897287cb17940d5970307760bcc06e435d86ba18bc33882ec87c717940d5970307771d3412443a78afe065206ec17f0bca36840d5858d043a0f4429e86a7074a576cadd928b0cb64b3c3a6874706ea33141d380dd00122d945b0857f0ed503765ab8c891906320406e850d1f010e9e1d38009238600241308ee520ca0ed42468dcc874f0e9c1308ee520ca0ed42468bc4876b3d5c83484d120c90dd66578ef9189a2db45b58b6f06ea2da21d3cb5117262e5c5c78b8b171a0dd62e5850d30cd0dc62f281ab043a0f441d297030be617e40bf853d0d4e17942c695db2b76368432d824905e6387c2fa85f70be63be41438b6b16de2db42e586dd23fd0d7630e817109810d6e1f883a2843b163410e43398ede038213cc0c32a0645fc2e240978696025a133c02d202d08de9bd8c24845f199c459421d82fe5f92105c20b0596356a10cc5e3101d085e2c687c52bb65cac4074213a5622154c2a420d8aa20b620e1cd6909c1070604a973482b305e40ac41bb936e2dc20d0c36102ae0d62029c0ad027e5814029419d8baa25fa0cdc7c12b3105ae36e86b1307e508a0b2c5830909057e1a78dfe829b17ec06941338d3e2d92098c2930522187c00b83208043008400a800d003a0282089c4711d61042ea5081c2820f0c84b5240eb9c1206042c6933931820d841ad85af087609cc04b875d014335fcb96409786921aa429f401b861a0e6404b801b2ee5025e94382cd05960c341d8809706ae0d640c1817b0d96245204bd28705964a0c6bf827304ea477482f40738afe531486f8ac08067005c1334029932e0d82012c00902ca1d1c6898165012e0094019810b0052081cbf180a1046e01cc00480eb0226163408341139fb2044c52f87472fc606745444025812e042c01980a100e6173c2fd8009004a04940b2871b0e8e0f8c07e81f70a16180c4238825029a04c40878133006602842c685cf004a07dc2858603108e209404b85fb024a05941f180fd029a01cc004871b02161d1c098810f2fc6041e0838d570db6360a0a6c1f7012e02840b28747021600a4103851d0bf200242d084a9095617142f18d572642377a098d7e320aa35546c086db1ba900960128097021600cc05080eb001204c43a398151512297c36d97e314d904c64ea8130821700cc050858d034e01cc2fd8009259e06047e5871b012e3824c0a83e3209203f4061810b022e4a8c0a6887910a61e140af894d26c6252497585ad121105360508097040e00cc9678fcb0e32042c11b85fb302a0f8c82480c3034e106c9a78e0900e6002438d858d1512232c5368a8110f205a4424884b1472346442a94b7195e29fc2f692528217028401992cf1f9617ec04b981507c6412406180fd034e1c649a78e09040e01cc004871b0bf2173c012810b10f2211c4128169029a066c0b5851d1902457c86d84a930b608320cdc0a100664b3c7e585fb012e60541f180fd034e21e4085814d00e6002438d8e092092030c01281691096205c9a781810b1a4d5c0cd816b806602849678fcb012e605403980090e36043c2fd83e301fa05ac085419b90f2212c42a857f0b9e00246c093df11aa1a9c950820c829b00cc0d380a100e600249678fcb0e36025c70485fb302a0f8c82480c3004a05a40a68c8482d316344048a2f2be9053600480a100664b3c7e58097269e361443c884b10aa042c2fd981507c603f4039871b296e23546e7810f1bb1042e0508033259e3f2c2fd8097302a0f8c07e81a720921c649a7820700e6002438d81810bf22a245368a830afe21e4423884b104a21540cd8a7f1f9e043c51c8a8127be140c53e86a7195e29d44fd82cd2c064a8a050c0a10e8e0592050c0a102d2025c2fd80331f9660541f180fd0216235421a410b8342025c01981a71f9617ecc0a83e301fa05a40a692a30ad61b5c2ad807300121c6c7048719040e17a46ed95e5145e4d3c43c88530f0a212c42a857f0012042c099c8d51bbd042e00486b10216036409941a1812e00cc0d38fcb0bf660541f18169029a4a8c2b586d70ab601cc004871b1c121c6410385e91bb6579451788791096215436c934f0a22144c54c84351bbe026c0dd414d8012343c04b85fb00663f2cc0a83e3209227ec03081a7001205341e992a30ab6344cc4681ec829b025c2fd80331f9660541f1806100aa069c43c884b10aa211c41288490afe4124061898f05f24d3c704816901fa1c6420d8009034228940a68c8b1cfe24cc497943931be06ec378803b088a058432c81c0829b21e4425881710aa01cc0048fcb0e3600cc0d393570376375446a85930299))) (q (ReplayFast.packedGroup 6 0x506c210467f8c3a12dc26440e785e60bd430180e70cfe23f4c26467f85ea06b630184e481cf0bd43018257036206b40734317a99a0c5c237435586aa19fca0347a58c6e122c57247a388821e7e9208ff88bdb172493742db85b617b21b8c2db19850a1e1b882868f2f0b6c663479585b657ea105c20b050d09e616d8278804f009c143423785b608da080c101050d165e2cb82868043008414340a181420a1a075c0eb050d006e00d82868f270b6c582408785b6021a3c7c2db2925035616d80d483930b6c0e44789941a0a1a3c2c2db127d1df616d91ea8ef70b6c49a476f85b6391a3b5c2db1cc11d8616d889e8ebf0b6c3ca475985b651d238ec71d050d1cf682182868a831504143472d95260a1a395c2db1c311c8e16d8d668e370b6cc7b471785b654a2383c2db158d1a3e16d868e8def0b6c60c431d85b60c72377c2db1cc51b8616d88108d730b6c4a146a985b61e2234fc2db272d1a5e16d92008d230b6c84c467d85b61d7a33dc2db26f5140628082868cd30b6cae9465b85b6540a324c2db2ae518ee9b382868c5f0b6ca6c462385b65a82310c2db2ae9186e16d93fa8c0b0b6c8f8460385b646a2300c2db10a117fe16d917e84e709cc14342eb85d60a1a077c0ef050d0b96172828685cf0b9c14342cd859a0a1a074c0e9050d09b6136828684f70b6c13d427785b609da168c2db05a10bce179828685e30bc414340f985b603e216bc2db05ad09d613a828685df0bbc14340ed81da0a1a2fed84b1fe517b60a381c88bd3431c37790fa8b4b15642b6856b1fa10dc613683cd06ad080610083708b431fe4b0b40279292009a09ac9490269165e4a4919c8b032524af24169929205a2050c949014115ee4a48aba83e725240f945539292206a2a8c949215d153e4a4879287ef25241fb454192922bca29fc9492ad514ee4a497c88a072524a124501929217b224bc949092d13e64a496a689e72524ba744f192925b6a26bc949124512064a48480868325241a044d592924772138c94904e113264a4947e898325248e644bb9292570a253c949094d12ce4a493ba8963252499344a992924baa251c9491229123e4a4917a890725248ae447d929245f2237c9490c5d11869f58bca88bf174cb2c432d865a4ae4b1d89a688930aac7f440e79292039a0e5c327136e5a940ab8185039626da223cc3700122d120e5c1cb257111164f28d08887f0bac8d4443d85d60ac4730443b805a40e2209c25b04ba104a21ac00911d510664b1800911dd104e1038d5a87d3096c12e840107ea101c4ad43e58b5e56ba1f1c94904b6216a12ac25516e10f868fc975f0d461cca1ddd23b13090d762438f2685db0bb41ae439d9806599468343738802630a1b8c4131436513a1add479319d0c1ebda946d115e1a9c95898c723e90bde18396a28597126424d8570850b37740048bd282f300245e741718d8a116c324415d870e0e041fa415992620024476402784b65532009c0130356163428e86210c461bac0ac93f10b6a16dc0b8916302ba0f440bc824f0596009c147835a849f0fec1bd8d5a82f311cc0bc415d82b211cc0ae8af502f20a2c05182c282bb05c400981590a3a16340d593f10b6a458c0ae85b70dd6188430f861306e20e341ad415d88e61bac31081ab02ba0e8414780a102f30e6c17b417182b211cc1cd851d0b1a06ac9f885f70bf21094b30967a82b3187c967824f02f205640b88285064600cc1dd93f4850b0dcc0ac92cf0bca05e410b86eb0c46188400981ab0b1a14743899163050a0e341f3835b05da15c488e91ba850b1c4c375862101420a3c23d835b0ae105c61b986eb0c42004c0d5858d0a3a17e42b8847b02e21c4c8b18417014105c600981ab0a3a163437585f90ae211ec12781790152056496781710c3e5d7c191828503d90dce0bc824f05ed0a161bd90d482b3093c0d586eb02b20e8c28e858d02e217f42b285f9073a39b4b3083bb1cb505660bc824f05ee0dcc1c186eb0c46188400981ab0b1a14743a3835b0ae211ec0ac91cd274210920acc013035614742c686eb06e60e0c1ad857108f61d1c311862102b2009c105828508490dd646f802516e10a163118621002606ac28e858d0dd615c423d802702f24b3c2f282170c260dd4176911d233a1cbc14243758c3a004c0d5858d0bca0b9cb6e91d7114208cc0eb8c6886e705e412786eb0c42187c30980130356163428e839f241616dc71e82f702b20dc65798d5a82f30bc43a6824f07a21bac0d5828b073e057496793fb02f20d6c29e8af50b1a1cbc3ee835dac220a1e5698cae82f3093c310862305162bd41e882c301221bac0d5839f02ba4b3c9fd858d0a3a05c430f8613002617940bc975f03aa009c38983e906b661142e284b908ca26a46578287001218ac5b5435b8aca195a127c2f5259e179410b858d0a3a1bac30e8013049e14f4634835b0e5e0d742b285e50a3a0bcc56396111df22d9a1aec1ab0ae216cc450435b8292051c9b2424f82f24b3c2f282170c3a184c009851d0e8e0bcc3a6824f08ca0dd4407872f06b6387c3b48e1b1ce10d6e70c83e0850b1194407424f8dd6188c310859f004e0a3cbc7423d8012023459c417f97e2002459b40dd93123152045c02511bd004e04581ab0a3a16341b886eb02e2187496780110026179410e95bb2bb605fc23083d10a7a) (q (ReplayFast.packedGroup 6 0x11440c486d1136e04d45ca8b9106822e5a09ac6d10312002433a96e302691186179814d08c211dc39f8a010106151a0a6c74b029911de1798a6f08c30bcc05683db102a3c1a22ec3d705e6117405683db102a130c2fd874b01a6430c82b90c11e0e1904414873f09122eb222ec5df09c216e417985f30b1e0dca1ebc7c507761e24179891d09c90eee3e2879509c90ec6273865b2c210dae1b586aa87473a0c75282df1cdd0dce250849d27d215ac48c436d8bbe196c270836d017a0dbe02580f086db196c842423d9bc2143c6eb40778e9a01da0ffcd210a1e37420e1cddf0a1e375203bc5fb0e96017c1b980532dc61b4403b81c2826b0f6c40a813480ef014c0c7823f0312181c02f85f303fe0b9417883db102a26dc5c582e727de01dc7be41ff8cb613dc27d855f08f2581c13c41c380be014cb718d70826b3f744db896f1715014e0c7805f0e9617cc2fd851d0bba16243a6919f047e04d40ff823d28ce070c1d181b30ae21b941b787150ff20b5416c932306da0bc4ae5805324065bdc40a838101a62ee45db8b570cc243421d1c74d031e070c11e9467233e08fcae884fd06da5b721b9c0d314410db627b84fd045a35a20e1c23d28ce16242ee818f026a07fc8cf823f0a3a017c2f9825b06da13f406181172c0e5b7413c8229045a2ba42788481038635a48c58e912b0e0d2c8f4858108b201141788a4f06e625ec150437396ae32046418ac913ea4b821b6c5890bba096c484817b0306160427e423d8b1217740c78135233e08fc02f874b04b615b42b5847908e211dc11e85bf0cb619c427a84bd23ae516c99183e7052e0db4574954b121211ba1b6c75b07ae0bc42fd8373066e0ec40698b56847b11dc23884790ad615b42ee818f233e08fc28e805f0e9617cc2fd825b047a0db410383ed0b8a08ec33785ff07e60b94178886f015a0e8c1ec84b106e631541d8c66105410dce0698bb686db0b64337960909f508f612d800d003a030c39441358bba096c25a84e12c4e58a422e86d7026a19bc24782d30f120b620c7c18f096a08f400a961c847b12d44e584fa831f017c0c78d0f00be2ddc02f8c050bba1d2c02f874d1a1608f42c885fb03ea344c68a882f06da1bfc6758cfb30b206acb7880d3060f06041d88909004d063e3a6805f1a2608f43a6805f0e96345436e86ff149e30141838b77031e06ac50543078dfe1b742f786b10af214946858b77109e48f441781f504aa33ec67584c729c20c341e787ad115a056c9828373133908f61dd805f048a1d34178898b048a467c4dd8a4f01865be483f97692dee118c11e86b1060e30dc5dc9237162d0c1e183862a877709141dd80c313150eee32d961c86831b7447a43078a1e342211ecdd51bbe26cc5448c8b120a26f2080d15500661ca202fc3410202030c3ef823d2df25da439d874b07825bdc18385dd08c611842ee96f70e9a1d2c303800900be2b545a58447168e288c1dd942280bf002402f8bcb17aa143c31544618e9a00245148a150c0e017a183c341018604043ef823d2ed25bdc08c806d28ce0b54a53874d2df21d2c1e0800905e20b94183846308c2285c5b18b5b166e2d645af850f0886017c003910288c300241e0854d090a11842878b7a88c300245e383c508c1121600483c509090c1eb7c83c10b12467c6348007048a06041838009077a58dc5a847df8e76152a11ec1010682050c11e411b80122a841e3811a8f5716b4a64473b86820404061873b096a587409d96aa8e770d0408080c320fe04ec11e44c5801213145f144cd8cce13347ad434186821a2e32d84fa8ba700240998b7b143258ac552457783020874baa43c18012273c5c243418682475c27d434189fa15b42ac856b0be6157c1788f9508e21d34080874b06820f0420083e70b4a0e94183c30713cd0f061a0800907420e944f389cf060f0c1c44f43418012290c5c28b831fae0c1e218970b0ff904ce0048b39170a2e0c183800917062e145bf96671671046e0998b5e82031d34a8980090e9627740808591047e069c09b85770c16467ca7a85ad0b624fe420094c91112046c1a0833d1456349c5e6868b13f90d060048a551a422f1c28787de867b4fac487983882031d2c0048101170a2a94c648b74820327743a58101067a0d040048b7f170a2dcc20593ea868300242ee8589170a2a9417bc2f716e50406103874b04b64c8c061811702020d040e1827380122e145528b7b0e7609520e1c4f10d960fda080c417001228ec2e985790f56040436e8a0911ea0954220830d260e35a40e194c92d7904063d586b12646045c20b82070012096c55b83c125e22e5c0ad8793061a462c41d82cd260e35a41f18b65090258a4139810110de0d7c69388510c86504c95a8bcc913f002452e8beb16c65f9c5e544858a8e285c5158a290b06198437f848488c311845e6489987b60c341ec46c38d866252444c59124be182c7ea91170b5a5f5a431c02516ad216e26083fc90a3156c9c448418aaa250241dc30d050d20b618683cf06ad20866c480251735207654380251441206e40d8a5b014d206e0308a56844334546758c05105e344a01bc487006e18dc110481183aa0932110c4cf04410e8e20b83a282630df4098480f82ce253c8b38dfc8fe736b40048bb08fc700945ba47dd9ab60fec20b8fda8f8f140c11947c1a316) (ReplayFast.packedGroup 6 0x4409280ad28f2029c15e82f10ef60db4176405b812e049402d829905e20db41958efd1e3e3b2c158866d01823bca02dc10f012e384400881f90c121d3409b85df04e9008e5ba8b79170a2a94991846d0dba2bc45b940118b1e008c00680108047043c04b8023024a06bc2c781c10bbe01f4057805b0efa1d3409b85f301e212e410284e12652114cb0680d3074619f406b86d104c2215c095832b058206ea06bc74b0e9a3a2c16083cd2b1a15b42398483091e1082069c10f0e96008c0928097035e163c0e085df00fa02bc07884b909c2114c102805b0efa17cc348958d0aae15b4239867d0906123c2008b77085e1ff49368b752d3e2e12057c74d11d2139444382ed26de114c22a82570d2209fc7f9958d06aa15ac239831680b7008c2c7812500b612e400880f080b70024011809722b6043c3a6874b026e086c2ef84c30bf6138499484410cea034c02d816701ad01f632d84e72afe4602011c74d021e04dc17881350f12163c04b81250be600440979323036601f409f802305d60e940ca407d8a3a43ac22883728047043c09781b3012e4c8c2c7878900221d343a5813705e204d409285f3027e0bac0ca819d015e0dcc03e8453004618b4366818706bd02be2af852104d612741af84530d9901f60d9812506e6114c05784831fe61004a03815b0372002408d84310d2a200403e93a8837326ec0dc8aab25e22f020dcc1b9137502beb0580af06be1b94366419d836609741bd83810aa610a4241419588320654745835708a60c3cbd4419584d6582c4cb96050b4a129209fc5f3210a139444385b9096e475c17687f728de0c4437283511fa104be2c7878900221d34087813705e204d404b812507b2219409781b108ea127422884532c163a2c48e88e90476100409f89bb03722dda09fc74b0e9a00244f38695032a2e0a008c011001e0d6a097c2f1021e1d343a5813710ca0f6409a8789012e163c09285df0be6029425084a52ff61104229856d0ad6157c239841909063fcc200822708421f04189855102b611f438082e705ca1a9c117812f0012046c03e8694825f26ecb7288f5292e17545e04097833a0bc40878137024a04fc04b860905ba04ba17cc29f1de90b762a188cd094904be304810f0e9a04dc09f8097019a03f42ef820f025e1dfc06e827516f2271455242758012037413a8adb1a1206e429c89ba84eb037411bc3c507922b6a0dcc00915b66264689413fa8f204fa04bc887021e089409285df012e163c4d884a4812f06740878137026a08b40dc84e5044a08a410791b30b12025c8428d690b12043c09b813504ea095c25b85b9110e04942ef85f305ca3bfc4d89183046e609c375846e846f0f644328f011df63bc41ef8f088373421425b85df27de043c09b81350f120494176825b2e460b646b4830d113206e4107822f826e04d419384c310ca3c4475d8ee31e1e00d411741b98b1e633a0cec10f026e04942ef82370c5e067409f81ad03720bb416e825b0c3a189457642dd8c5e181417641b9824a18bc27391b1096e06e4107c12506d6002453741b985aa0b720cec125021e08dc3178225045a06e40ce85df0c12139427384b90cb6047417681c12365035e06b820f22ce197202dcaab16322c8446d88dd00b62c7a11bc19d024a57aa0fccbbb0a122eda0dcc19d024a57ac2c4851d0e9604942ef85f30c5e06e42e284b703f20fec176871b046e180c228809721420ac415d86b70732035c7b08f6b07be3da20fcc51d0be61c1a0dcc1250c5e221a0cec4b5024a177c0ce854b0347012c270419d896a177c31784e6821f043c09285df27de12d4c598e1082db12d42ef881a82c31b7437f85ef0b0a06e202dc6b10af2149428c86dd0dfe176c06b819d136a113c0df8981085a227445288a302b605b40b083a50b4607e493688350e6e14a434386850c6e016c41e86930a360be4982405b904a4bb48af805b06d21d4c0d142df81465632115cbcb00123752087c22b0e9a043c689422b8e9a2774087c74b021e279c3a5810f0782485a087c1252d1a0b7c1158c0516ee1d2c0878d148603024ca3c8ff2821f164443f882f12c633ac67d810f1a1e15e4358884f04aa29c470483b106021e221d8cff30683476c04984a484573424092968d1a1a047c11542df824a09148cf82df05e20d044dd8adb0d62203c5bb43419d7227e216fc24527ee1d2c3a682df139a06544f342df815a047cb46836b1d890b6e7d88fbb1f7e3ef433b82df1f5a0af41588ecb0a2e3eba130cfb104c23ef416f8fac84c30af413f84a0845714247dc421397b214245e341958266262457c86dd0b0e0f0c10986ff001204d498090ab2f8a065440086a7256208ac52895368427084c130422b943e29541158a1c84c300242ef98f9230e098457c8b5e84c3002457c8bc70106198478d41338e9a04ca109c21305e651e405280632e821bfc00497c30802101ca2d8b748427177c10983b1028e418c16d42138bbe180c27284e109720b6a09ac3d7026a05341098aa716a20f241ed905711524314863887d05c639e47b84213829a04d41eb874d102a0f6c1a0905708ba09840ad8aa116c62d5c109843288bb26dc74886d0826b0f5c3a6881507b604d4272825506830d049018643237237c21a0c9b72d4a06240ab95ce826b1d341eb874b07b6205422e844108c2))))) (q (q (q (ReplayFast.packedGroup 6 0x2e7a17bc1511c5a054401d81bd0b5621042dc851d05b646cc2748e9909a62abc0048b1682a30bac01d815105bb1884346415185d6012401d851d05b646cc2b085631d1a1ecc74c8e891d421914b9e976b0c9210f48928e1d037a0e7c73d848b06ca2bfa01dc2dd05d6012434b8ea505ba0bac15d804904f618543ca834305ee0dc474186a92e7a147416d91b30f663aa47448e4d1d4239140a88e99066600ec0db88b91c3900ee21b803b089a1d4440542f78b7a16ec3b483fc85bb0c6c28e852305ba24e417b42dd8a42147416e431b869e0d4417bc5ab0a3a0b6c8d985b909d20bda16dc31b05b6147481b85b90b5610fc27343058abe1584182431b8abe155415e84a4862f004412643119bbe00245ea43078012360a182c65710b10bde28e87b305bf348416f85d11c750b7e3bb8e2c85bb191436942db8abe155424e428b948e2bba0d0c22b0342055cb52825484eb3d4c7a383311e9109ce8b980a30edd0986aa88254849f0d7c836825484570d84115422f934e0952115c9b704a9089e1ac8254843f6244251421d8e8a534c334420589ee27ea0fcc07509a204b445e8a8c838b431c1708f708377246405241b9a18e0a8c846419d8c7e3fdc8138e651f4506664408fbc832b43ec78e82ad218d060e384970f00860bb20bdc65b07da03ee32d866901f60b420b6ca47171505862899719294504fe092989e82770044c4f41378c2a19fa09ac5650b4904ce389824e825f04943f640a78092029a08dc0310f49043e20c84ba81af04ecaa4403d807a604a069c3d30331032612e869d08dd02be2ee8a36814f0c9c3c6407f8516200a03ec75f05cd016e011874d0022016c2c8807d00fe62540c086a7233e08fc05780a701a6035ca56810f03561fc44b686d9001229ac39a83c101921ce4456924f306a5f341e28b54821f034c008805b00fa01fcc4a919f03021a9c11f80af014e035ca568a430191035e0c086c30bba1644479863d2eaa0d5c3f8984281a7016c03f807d312a1a9c8cf823f030202bc05383a501930024bea9301167d02be00491c711d60e94bea40a7804627a437f805b00fa382403f919f047e177428e8591002217cc05380af1fae034caed95bb284622b492780d72f9e0744176873d00be0324a2e40d78bba08741d2925a81a7016c03e807f0be600442c885dd0d86382405380af13d2467c0c089090a3a31a42608ff301ae11cc16f84a51486073c06940d7891e12fc23740d380b601fc03e919f047e3f5c0c0801112da1b64c0740af8b2206042ee8909312a147400885f303560f3c186882d043a15dc26094ad27e209ec183847c814f06040058015068231a203fc74d001201fc5c140978b5e366a03fc05b00fa01fc4fb8735001210041f493cf0a7e0f3c37e407f8e6a0f0437f80230012508c45688b5249e201cbe7986527020bc45af407d80b6008c00489e90bae01f403f80970d6215e45048b890fc25ae459d40978bae00245c88baf0d665b1cb5c8401279e28da03fc05b0b221774305802313d2016c11f8097014e1034b63807e814f1cd40048b3b07825b1a04bc6ff001227c4c0f83bd167501fe02d823f13d2002459d840d2f6a22d4403938105e22d4203ec9e9080e485a02dc0090e9a2e0c02d8735002209ca02dc9a513d6016c04b98f900fe002410f841700f9025e39a813280ff016c4f485890bba002417b407d8b1217741fb9323250e185448486cb0186147c0c1817b2e820c145a7853916f1016e4f489f70012102c5b9800913d22dfc39a86b50a5a056c206874d00120c3457c8981153e0e9418d9304804700245bd80118022008c02d8a4e80471d3402d8d1300fa016c01181b700fe26ec56c805b16ed01fe02d8b7700fa01fc01181930dba177c37f81f5228a162410d805b0e9638bc1e4853918ae111203fc05b004606dc03f89bb31f2016c602407f80b61d3468985df00fa016c01185f300fe025c120820705e6497c2aa855d22665a3c2008279005a117a04bcad9168101fe03e85df00b6008c03f9187168263ec615407f95b205845db407d80fa1d2c3a68ac480fb016c01181b70e96177c03e807f178632342ed83c9012e30fc8c398f91bae07144dd409787922f0c2c381b70bbe4dcc509815b137656f42c485391bad01fe02d80110e962a2a03ec05b00221d2c17a8a8a80b71d2c4f3874d0e96004426185d30e9a00245c1805b31f2281c011405b8012004450c4023804600443a5874d0986016c09b85d280b7008c00480110e961d34261805b156a2adc2e9824131f2497c03e855d0802101c8998aa880b7008c00480111401008e0088adb2c56246a008c10f026e008c56d802300224fdc8cf874d0e96043c09b89bb00b608ac5db8ad91bad016e8cf89bb27ee049403f90211dae14240b68bbb14c22b646f44023821e04dc008805b004501f600489aa80b700249fb8125130e016c4928aa480b705b4b5f4023821e004492f855d046608142e096af08025a3c4a393f7233e1d343a58137024a177c01188e909c204d4056811b123a61a4025846729720d7c45486170f99008e2e082f111d20dbc270401180b6025c7088011021e1d2c09b800916fa2e1455298c90045016e008810f026e01f402d89e31e31016e03e874d021e04dc00880971a26049402d820f02560bc41b682db091a3eea03ec10f026e) (q (ReplayFast.packedGroup 6 0x8ec0cc84df0bf20e8c88e88570dee0e14408822706560fac351812b14620c9440e841d001256c451540d3814e215c125989f0022093446983e511fa4cf40698007033207e411588cf10220cac095881d076600243a79763143907e642b824d0f220ebc19584a103f2220a069c24b313e4cf405381af0022234c37b88e7017218bc3ac80d3049e09d43a740a7835e0a64125989f017a17fc99e82d50c4a1d6412786ef0dee08ac16b80f1009600443bd82b70e9e5f8ca698275014e15ac1e982051e76091c0ce42cf849e08ac35183e90645092e1768e1f001e1d3443581d78e96004432d804f00a6017ca6484fb149e070c11e81ff0d6206fc311840101a906fe0df83c2809f00441b7804e81ab196c0c784f709f6081c2b6855f04f2181c11a404f949e083c1b885051a15003e176865b1c3e003c06a8329009e0b443118669018e075c3a78cc12c1a239c18d41d7aa120f7a027c00f01aa092c027834505da0fc40ab865b035e0c4418d81a701a6239c293857b0f060184161404f85da035412583f107e6003c0ab865b1c3e095413a874f267a3304188831b031621ac907804f008212840eb83ff077a0b745274275ad6e1d12125d30722a21d3c4c7831a81ab06bc17680d505a20f9c1138cc508c20b5430a85ff001e387c188831b070a0f4c20d82550e9e0f5c99e84b12ae221ac250827503f312342a340d5801e06bc17680c7018603540fc822723aa0c4418d942d10220b0a0fcc3cd07a21c5206ac01d001a003c0d78e1f05da035411381f9049612c418883d30315092e17682d3044e003c3a7898f049610120fcc2ed003a035411380c3018e003c167841f06220e14a1640d587ce541c169400f845611840d7824f05da196c70f83110636069c1e983d104aa186c18e93e707e60fc4a2d85c50186181406a8615001e43544a6886b09ee15aca69874f20e6586429e81f8844f5a94113433b82ea12d408f41f983f20cec7c4452784b613dc394847907c50b5e1bd83e7064a189416b44a78b1a56ec24b438583ae0932150c4a704660e14210426b84d60a82290d05921060a7c86642a1854214845e88ee28a430aac3c34449a02a112476a4219855a3fa20c2c1850432062a048c03f0172024228fc147035d146e8fe84ef27c2183a286c93b23f913d630f861709664cf2278c02f0f7913a62ad94ce89c75a44122433b9eae0cec7a244d3803a196c07d85ff0412171220ac41508231bf40048025104237cc20887f2898f0d7479291030916441a1aec35d1e461234882435d89120d7225fc3131fe506768128feb1fbe067225dc6bf0d8a11ba258c51d0bca05ea247c189253a1682242d03727ee46ca241c7e505b11206319879a86630bc41ed42058cb6081213ac275025a3b4c76883311dbd09ae15082a904d511f668593ef1a1911de2718d1088db005cadc894688c30b040d7445f80b21d9cc56445d92563152227cd11088b00945bb443d887a07ec516443d94ca2d0221dc3c11a1d10de5cd8ba90fde2d020b2c7f317d22f2438581648867016c515442f9ada1a6445b442d9fe6031c8c944298d8a1afc009846e882f32240048b60881703642ec87f52a16110c419438f88f60e3a1f4c3cd06490f7e20086ad081d0f5e7728f0306623c821add15107c10a7614e835a86db15bc2ad81c90eb207b21b5c8bb0752143452042fd8086427a107c2fd06d9020e107836b140a151c00480830e7d0f266158c7b14ee36948db8da887872f042cc8bb9178627b4b9243af82560ebc19543b182a20d5c12a43af83be629a087c69b021e0eb600986d2875332444ba8c8e86e7254414243719bb25c546f3436f8e960044004805b17be28ac2828bd686db288406d8bb886d30f3c1ac436587aa041e0d0810704a90be68618f712192431c489908085470a8c40e429d85f2424414e8f2685f30aac17c435b86b641ba0fcc3651e2e07e4878436593b2133c7908ecf0a4e34821add047054a3b9a1a7c8c121fd0d067b08f870fae3e12199c5ad1ffd0ca687388a720c10c6e124840486230934202430796aa19845d542f7877a0ea41d68c70855b3b441568ff085c30b7c124402d887600b44c9812b1f510b7e4318c8885bb2a6474342a3af2a144c974421384262952135c2a3055a3b820e2d0c7038a0b8484e41c5838a3d9a0dec25502a30ca46f84103ad1a0024081409180c23fca026c0911fe500ee16d815100760af40a39787123900ee0a882eb0076013416e8840809b0544135804d0076147416d91b31d3238740de8ea109162c8a0a8c04d0a3a0b6c8d9851d0b7216ac27482de809b14742918151009a054428e82db23660bdc1a587b285ef147416d91b30f661914964404d809a0d240c541519d4a16e42d5851d05b646cc0a884e90b760bdc15883072e0a1ccc7168e9905625c1426983110d623aa2183c5b90b56147416d91b309d200ec18d83071c590c6e27582b100760b6c0c1894b02965b5a183c51d05b646cc42083071d3206f4c0d43078a3a0b6c8d9800910823a640de87ea85ef0bdc2b0856300760e7c2dc85ab0a3a0b6c8d9815109d239ec7448e8d06ca38b474c8e1d09a6363c2458ea085ef0bdc01d82bd2e0a1a3217bc5b90b56147416d91b302a213a401d82f7057a3a642b08563073e38b42698e8d1d1239ec18d8365060d0c6e5ad8bb9075e) (ReplayFast.packedGroup 6 0x3e3a582f10e8e003c176825b003e047cb91862313f6030c302859b03625cfcba181690499007e3a582f10e8e003c176865b0bee007c169866905a25cfcba1801d018e14742e28311063614d41e997632d81007e3a58f390635000e87f8031005e007c00182b1035d000e846807f00f23c7487a806b21f612340448fbd018201a4306800315c9022687a80791e3a43ec246807f01121f647c24089803e00bc03f80791e3a43ec08d90f100a21a5a03fc0791e3a007c87a802f025a04ac7c28fbd00921a5a03cc01f005e00c403f401fa1ea01ac01780311d4a3a9c0448f85003e01e40968f1d204a0b9404882bd0086018415f8007214e5d0405490c721ce19b405a8593039e0b1477f87d1211a1d5c1414079805e01e478e806b00620af451a4079813a423401782e500f2429a04ec06b005e00c41588a34803f02247c290f500d600bc0188fbd016613bc094801f211a027478e80570fa60b94853409d84ae010c15a809c81130bac017407f857a06ba03cc06b005e0bac1f780b51f0901ae017829900f2039c7c2806b1f7a022409490f480f300bc14c806b1f7a044c78e80df1f0901ae03f8f1d005e049c7c2802b053200c487d8195054a4234275886f056601ac853861321760fd4b7082530cda02d4bb28a4d059225747f180790eaa1f42093c299022700c40d782ea821b150cacc40e78a3e0baa03fc299005e00c47528ea700fe00bc14c803100865d043d881b921f501fe437807f2d09024632690fa80e3030c11883ed041900de025878e805f00dc834803121ea00bc78e806100e202448f382c108c23f8c87d80390c721934a0587bf108a198c23f8487015201148784091853241a40188ea51d4e479c87d829f211a096443796850c5219541c1837d0ef213e40f282ed015a1e0c08996dc80e341a48638071055243ea038c09120d201c47f18039006e00bc78e90c701ce018487a803121f618e4326976704aa1eec3df83610f162114331847f090e43c4022864308ce522c1f18525036e053c0b94091a0d201c47f18039083200dc0178f1d218e039c87a803105da00fc048814f21f618e4326976704aa1eec3df83610f162114331847f090e521487881b70c86119c292817280e343ec01b802f1e3a431c07390f520d218e4326810d0f7e211433185e900e24402086d06904ca09a401a868f1f09039e030906906f20cd420c8fe30082055c1f1809105d901c623f8487115643c2017d069005e43d487d8639087100be834802f21ea00dc01890fb0c721934155848d0cc6217c3db880d2ece0c9c0d780e705da1e6c05c908d056e01c486340e7a1f600c47528ea701861814311865b0c2a18940698175040e09e439886d50a4a14cc22690f080e30cd43ac8fe2806f43d40388fbd006e0b9c85391fd0faa1fec89d90fa80e3039c78e80371f7a147c14c82b921ea423406086650cda01c2073c0371f7a41a401880e7313e3ef401890f51c2204ac2778a830012289a073c2e7214e47f43e887b90e0643ea01bd069006e0bb206fc127011300c448d408588fe22aa01bc25b1f7a3e14059803121ea04a427780851e3a43ec01b90f1008a022486382a900d2423415c809d820228fa044c04500623a9475382c13156040451f829f211a2e9c24d970e810b3ef487a8f8521f618e432682ab091a1dc200fc05d003d01a602e806880d70d0c09840318112039c78e808521e243d424484a1006204f47c284cf1b9a00245e2403180620bd403590ff052a021407384a11e3a43c487a84891f7a043404e40718ed2429a035c0e71e3a021487890f5091200c40358fbd00e2128487f84fd013b13bc68b408581ce3c7401882f50112049404e90fb05e610fc09e90691f7a43d401782ab0c72015c24680850eda2114331864b0e460a5204ed0fb00620bd404e8fbd05e6180c35c82ec813b039c78e90f5091a3e1401582f5024a015c179860320d20aac31c80850f0243fa018d08d0062039c78e403180620a9487d403185ea00c404e90fb091a43d2018c031005e00ac8789069087e3e1204ec05905ea0494042876d108a43ec08d83cb15ca117c87890690c6a01443e2910106a227fcb41408981be039c78e809d20d243d4008812521fe43ec326848d055618e449e8663036e022206fc09d20d2039c78e802f05e643d400884c3024a05147c282ed05ea43ec24682ab0c722b9416f908d00121ae406f8fbc828b039c78e809d20d243d400882f5027a43fc7088fbd21f613bc1558c9f004a2d72073c14b2049027617980e721ea00442618125013a3c7417a83bb0c0643c4272803109121dac49e90fb0c2618c40db8ae5102642340ca83cf052502760738011028a027449e4145828a06b2043c6f706da47a4043424b91222d7a102c36b075228f42898c9883f312341738f57076a41a409687270a2a20ac43640e3825a038a05fc1a9123207b2043d89f0022034c17480490c5e1c5c05d81af057a0aec133824d034e02fc0439175160216348d981f8810f239c00885f903b2021c25081f992aa237c0128b78810f00ec008804904ae09fc32380870302119c3a091e509921d3a069c0a7314e092cc4f8011014e234c12681a70bf206bc1d186f701a6012c26f80f10c5e02ec88e823b03f2093c1f582ce83f3092c069804b01e202ecc4f8011014e234c12681a70c5e))) (q (ReplayFast.packedGroup 6 0xbcbab83d50842148205ac17108324cf427a8365002600d2045c2f10e5e1d1c35a8375077a1064a66842907aa108485f406d802201ec01982ed0116106499e83e527721f243a380ef01d203b42818597016a0e141508345046a01b4210836913de14c40c340b58b2e02d407480ef0a064cf41f2870f0e2216ec9dc87c905e21d1c2fc80ed044e584c05b845b0a62153c1c784a2816f61a405b841705be009435a8b5f16ca17b45aa40b7816e50b411d8811071a09aa045c6c90d4e0bc403d815b11be0094125807b05da03a4077815b00661a9c364808b00f60bb40198597016a03bc02a81a7069a0d4c07480ed0e5e533429d80b7018220441808233115623f2060c47b00f60bb4077803300aa069c3a3826b235e0a3c45588fd1ab6108411d40b7917e256413540b5896a11e408b84fe8117006448580251122241a03fc40107ea103a03dc2ed006610642cb80ed0022092407785e700f601fc045805506a65f64455408b8bce00cc17680ed0022092403d807f09ba0bc43a3841901d24cf43e484f50e2210940ba84fb0112022c438839d016740ac04ecfa5205a4014286903081170bb407684dd01d205d40778345063e01c42518453010e060c10c82a705523b6a044c42502fe59740818fa4810f2fbc06e407f84aa473c1ad955080f70bc420c82ed01da0044124803301de03a403d818b23c209540c2817100fe020e214810f299901fe1ea832c80f75c9c08f82f10e8e09242f383e509c223f499e84b71c7e2c7402a91f906a61b1c3608871094613cc0388a43079101e6b468103086900ce0088747006501c680c9015202640042868fa0806705540ab8d5b02a6148c00b82ed01d203b4261872100ae17e4178803300e2047486a894708420e1412681d91fa206840bb86d9072e1a9c12a826b082e0b7c1de83a680e3179c17680ed0e42130c074801702ae05546ad80570a460bc40198e030e5e089c2a1838500e205dc130407181063b5a034c417179219840b24033802e204401989470a8656e202ec7f3146200940b08baa80af092408c842510e20e748028fed205e3e9433580b7058d01562a48186809b1d2c5278009086500d62598ab10e9d00be04586bc80031cd4001800f000a00040d7802f20ca3eb4835851b09de01fc828402f835e00d40178f1f1d963c64333864d0a3613bc77e868905ce21cc19c8ebc805f06bc15587030f7e21140178fbf1f721234468402f855606bc02b804d005e43da026c1af0e061ed442186672c9500d631f8fbb21fa43cc333851b214a0b9c7c180e109a26012017c12b09e100063a3800f005e0004002800f0e6a000c8228faf035e422c84790890c9a199c28d84ef20f61a24173887306723d82017c5f72cbe59fc37486130c3e195401787450b5e16ec01a8ba70ef227841c9822721ae1b3201ac065006a01545f9804c80ab163403d403580820774052402f80ca0e541c1838d0762089cb4091d10d99000601a8281000a003c3a58735000606bc017864f00aa00047df90f70e4a0d041738869215100060188fb918ba28d4289800080ab3eb4018906a806b00140078735000606bc017829f20ca3eb4835851b021241441738f56805f3eec87e90f30212146c7c182e7214900163a58005006a0a0400785f700aa01840358747005e21ec17683a523ce030c02e89cb29120f640ef859b089e0b648eb80090c4a2534a338b830d7a00cc2b5855f08560c9424180710ffe200412785c7249e21543539285060e1bca02ac281077100d6002800f000606bc01782ed0186017402a9045211e42247b083b910f6199c01a84d12ed222cca44832707a900be03c80690771001600781af000a00bc03c8069208a423c844908b1de612343ba406981725a144378d41117e58a42df9488805f000c176805d005e0156b429489294d00be822908f211202247b04005805e1cd4001809d000a199c02a859c800b00bc39a8003010e56e417384ed013a01a443a88730eae1f3c00290a320a242943138efc813b41ac87b90fd0c4e3c7a043c02f0e6a000c17689fb09da01fc04387b51086024403490f70c4e43f2034c66700d1024678f8f191d7a0226333903c810f18fcc0496331d7901fe8328ee520d607e4833402f801e1d2c0018061005e4194835807f08fe01e483383b5092100be030800f0e6a000c01790f70cce194403c82ed1f0227ecc0484ed0f6a210c344402f80c2003c3a5807905da030c4fd89cb00fe25349b182d90b72166c017824c80ff02a4a3c8204805f069c02e94890186096c03085f70b262534238849d01360b2c16c802f07c61b8c3218e0906c901e605c8959021a53b2035c95900c227ec17640698ca21a2202ec7190d5d0136127837d045500c602e8928805f0b6425492a2803f3824026400f805e003c14c874b05e2034c01880bd0ed21bbc30e97e301e21d643bd86e1052e007c3a3804b1cd65d0c193819c80630bc4017800f05321cd4001834f10ae220c333864d00620cac24688d110ba210c34484ef0dc20662018c0030cce0a6415c895903320304426402f801e00bc70880f6805f0bc400784ed05321d2c39a8003005e188c1a7866710ae220c326868910ea2184468848d0d1e0caa017c0b92fc6007cb7c80f0803f263c951859b010e0932007c2ed05e2196c00784fb09ee188c06181fd02e9) (q (ReplayFast.packedGroup 6 0x584c083408786e61444568407f8d4e1e8a03dd59f11a101c63a5801100e2002402d86191f0101c61078f80809f013c026874d0e96004403d82ed04ae06bc15d82bd05625bdc8da871b00e2083c0e1823d00da021c0df8f8909ee1004a5f86d1097a0e6403f826f06aa3fcc08b84fc80e31d2c038408788f215ac2b68257041e070c11e806d037e10041d08f89297e1b4403f826f22da0d547f9407b8e9a17cc0eb40718012008c02d89a280db070c35881fe809f1d3402740698dd2087202bc1491cb100f60d2817703d900e646f80250d0500ce01c803311860bb201cc0330022234c20c803301a61cbca668039002201a442b4039896a58a425d812280671d1c1788057267a16d42dd93b9007a00e401982ed01de03a40768011049e08ac12e83a500da39ac12681d103c61e442a98eff00e20a7435b802508ed01c605a841705c24c040128b6480db01b4281823480db017419d80b280af0bc402b405d8d6a595a02bc72f007a00e401982ed01de03a40768011299a01c402b85f9034e021c02e91390476384403d85bd11fa0ec43c881e3011610648f998cf00d9022e2fc86c9079e52ec2089757319e0a740ac405d802203342f380fd044a26c49d589592f5a435445f91af00f601741d883a5011252ec03683cf0822131c14e8c9526020b7a036c255065e0a8c00486b5053a01b2044d2cf08520f52043c1a727f208e447e808729da52e42c681e8810f164c2a1895903d1015e038872f299a004401e803900660bb407780e901da179c261872104920cec708808900ae097424b807b0ae60d1c0988ffd010e027435a964c810f0e7480e407b8d3a01ea02bc24900ae21c4a75839d079240b4004830680e31cbca668011007a00e417680ef01d203b412680b7067601c47088e79014a0224043808b0032018c1ec80c106c614ea05bc01105da03b4126872f299a00f401c80ef01d2569c05b88710fc61fca05bc69d01820c948d586c7043d01c600882ed01da093439794cd007a00e401980ef01d2130c19d8e11011202dc34e80c100e2205443286c7061e128a060c34707b502de12687210762015c43883db07b200641ce86c70d8211bc147829c816b31ec0048b548143184c30f83ac81170f6c1228bee80f70c948d586c7068e087a03cc383071a0ec2034c8df123600942858b7c807b00e401982ed01da179c008874705e22c7401e825513721cbca66806902a246ac4cc8203275611b403c887b082d01e6012887b00db2d5417095b116c901a61788255137210643a384210366004420080ed074a0dec1c183db280e0cbc2148597024656a400387912da60a8c004843100d2201494b9123042500f63a38039084238f458e82f1002200cc17680ef01da01b41ab824f280e0f3c1c383830e5e1b1c126803d0b2e02945f08158807b533400c803c80db1d1c01c84211c7a00cc176825d061e0dec1c683910b2e08ac39786c7299a00f626b83051aba01ba01cc03305da03b43e4806d007200f420080110e8e0bc4124824d040e104c3e095011ab6165c0da88df123600945bc8b770a26290c43b403d8f921b2438980ef01da33341fa80a107f616f42e084e3036a022a01cc06d0f9200cc01c83471ab60fd4103803d105a1d1c213403d8e2601b43e48039068e0fd400894cd1ab6081c17680ed0b8216f436386c900661a842b3803d0ab615742ca847f0a861d1c178818d1c66047c6ae82cb08de056403c8eeb1e0a26547cf865f0a2d00f63e4806d0d9200e41a38d5b040e0bb407685c10b7a0fd42b3871301de03a4a6682f107b205741c18123007a06ec0ba807902b23c144ca82ab1f3900f66ad85bd0e26216c037853a80731f2403686c900660bb407784c30e4210641ab8313061a165c1ab900f1fd60c9c03d803d00720a6414d886503ce06d403294b91ff501ee3df876300061a04801403984c624dc01c8fc880df11ec2b8806f0cad01b6389803305da03bc20c806d002e216c18c807b045e0bc41ea407b80f601b4389841905da03bc00b885b06321f2434e85e70a46082470183fb006603b4b3785c509ba638c05a81e312d21b4c250861315ce1d0c21740b585da01b4104871307f61064077801710b60c6405a807b0bce00cc176806d04121c4c29180ed2cde171426e98e307f61064077801710b60c64204837508020bc417b88df004a113c56f843080f71c4c036820907f6106417680ef002e216c3e4803301da466418b822e80db1f24353803305da03b4036807b016e091419889a702da0a2c5238a5f0cea48dc60b40b780f61f2403682ed0832165c01980ef01d203b405b80c12972031c2c8824911fa04cc11740c7835223f409981eb002239aa060c1a90eba53ac2c991db02660574b379776816f01ec3e4806d05da10642cb871300663f6cc378d5b01821d742c980b707a903063e480ef011752e447e407b8f9201b417684190b2e1c4c01980ed00f63f6cc37808b0b1a02dc1ea81bc816f531c05ac4270e9239aa045c2452b52095203dc2ed08321f24019806d0e2601eca668428810725c4832407b81da091412a8331134d01b638982070fb900ce17680ef006601ec2fc806d0832062c8f0970701061f2410381371ab610a4b1d408380f601b4176803300220dd4077818b23c216340b884192e0e1d1c17880b501160b7c1df80830bf2) (ReplayFast.packedGroup 6 0x1ac402c816b037e1984034c2f101b901665e18b21005a349a02ac86b05e10126a77890108862c5c0b38bb88087010c30380430b5a532407b85e12a2600ac02f874b0022023426d844715aa02bc4c28831114623dc17940438056010c32d82f2808713dc27d85590286182a01dd19f0056014c17981430d1500ae01c801105da00ac8cf81492dee236406b985f222d00ae01c82ed002200acb7b94c0805700e4bd580f70e9a00ec3688bf302320c9cbd580f700720bb400882f305e201340218eb301ba0a54330802b0a9a3bac77484cd1e6500ee3a697ab01ee1d2c008803b05e60bc4026804301ba01243308f3700da3cba021c04d022203da01dc03905da034c09e8149131500e601d80f70072010c00885dd206e2552021c0390b5a13ec03082bd0072010c01d80f70bba17842e3874b0022037405580a90cc20124c4e95130b4e12b456a8e5f015d00ee3d58039802200ec02c803900b200ec03480552dee62bca64405580760164026805505e201a4b7c80dd04ae1d2c276801101ee0cdc00780492b5611f2034c05505e201a403dc23f1b8d01a602c803b00d25bdc17e974080d3016400880f7236a02b44aa405985e6015602c803b05ea050430196f700a901660d782bd2dee00440d782bd236a01564aa80f680931d34004805b00460f1456297e117c900ee02a825f0e9600448ab80f700b21d3401d82f305ca0bc4026833701ba1984040804900d2634c71f4069b0064c8c05683d910ca3c32024c0f7009a037404086610e9609541df82af0f96224c0249803015a0f6c78640498de640fcb71843b098900ee01d804909f6013c32d871e80771d2c02a80590022455c8da80f7007617cca8982f500d2010c4aa406984ae09ec13b86150e0e38fc2e080de8093016401d80110be6012439582ea80b316fc27d40558022455c07b91b500aa0bac09d814712a901560089157236a00ec02a85f301f61c7c8ab80f70e96262c02795130296109402e835c80ab455c07b803b04ae17cc17982f1009a0374330808109fa15642b6856b1f2a0154021810080ab3cd47978f331d9a3b040848ef680730124af0402d8a1e02d2015c6611e55003e05480610201001617880f280030004015804b017600140078602800b000401580bb009603c4000802b009600142e185b70b7a16c40088441028e052417a874f267a00cc35380fb02f6134c1f8808d040e2b5456686dd0afe00b41d286f5111a45bc7fc8a37159614bc29b936507b500b606e826b07621d8402a9747299500ae4748000800b001412b825b05da00ac016400580020014474402d918606ba015c0010176012c0074005800202ec0258005001f0bd40784005835e052430198a7009600042e185b70b7a16c48c080fb02f601a403e814705ea13043a28761124d000601682f500060004323802d05320014008800f049223848108f4d09d65dbc7fb8ed711f2408c81380590056123403d400f800a221c000867b0ace046c0288257005a0044007933d114204dc29d8acb06a218841a584b92366501c2818ff31f9e0254146803909d20e7a007c005110e0004323867b005a00443a7800f2912114415d82b10d2213a43a2803904e6069c7e7822d02b60be4227800907662e9456b98df174100e61268039201d0006016800500220bb417a865b114200043a7402d8c060014016801105da331432d88a101ba1d3c33080f7024e22a427483b90e8a0e0c3b04127835e015e0a58404805b221c002c4df00ae00142cf802d0c0605242ff98a682470964bab84d51f2904661958857091a220a016c2f5000b015c008800504ae191c01a80050c06004432382e9023219ec02582bb0d2247948d9862f005a0604580402d849a00b448d4119800a180c323825700ae00441588d5d00690016025918102321144019801111a600143a741198096015c8c0803301a61a6c32186cc80af137402584df0446015c2af85230a3a046c1d1811904b602f406981af1fe652ec04a84a48233046402b411b8a3a0b6c8d941198292395202bc4dd09be171402b85670cf6012c73891811c35045e04f80f6822b2554089c4a101ed034605180f6818312d4017d4c901ed003e3a58005800a03dc00780c101ba113c2c18661005e034456b402f8e8e113c00480f70b06030406e83c5001e00141ee8113174a00bc9394113889e030406e80f70cc2160c1e280050806463c9ce40c182261004007874701ee160c22788df00122dcc0608b82820f0f742278009020e2e0a089c00f000a03dc1ee82f5005e439446f85131235003e1d5800f075603dc374841d036617dc06e87450b76170ca4e823b028609341e7903b03c2163445491b312a9003e1e68eab05ea0ac400740d181a24634c4940058e8e044c00480051705044e3a5844e8223020406e4005800a043e3a588de821b292467d4005804a2dd4222810d01ee15f420d85fb022a26444258855000a534c0f88a46821b173401285eb01ee1f8cc0a810d0a0e588455288471096215495897e316e63a6c308410d804a106c35d8b7c800b069c5248719040e41244c794d31e72156c0028e6905ca0d0c0d782bd03d9041e0048b7516e62af446f40f7930e3422070c819148a63f206fc1110981031e17a80dc81830ecc93940b78a9a037205ac167081502ce2ee8dc6813b1c64389874e8117)))) (q (q (ReplayFast.packedGroup 6 0x1b9c2b8400f808a003c0148647206e46d4b0c92cf0146085a02ac0831fc100a60078045005245dc32194192c3211a424d84990e5e027c96784190146037448d851d01261d3402c809903d65b3404489e10142519c12a806b2cfe01547fe95a9010e0dec05a83c12cf5026628e8569094e069421682ec80b3027c05180dd0a3a073c0ef966f174e21ea014c0290b5616ec3994029801e00a402c81d3039a0d8202cc00f008a00a496784630146037423486170c26159c16587470dda59fc1e7889700b100a620c800f008a00a404c809f012656647f982ed0a4602ac39996190146185c1b383650342076c96240aba77216bc2da871304190266007943f0bca35bc04c853c8053015c026802905e25e1a014c045003a003c014818b03b6179404cc35b044d00a60268045003a003c29e84690c2e09544db906d06460c841bd87130a01003e02b801901ba003c04c93f300ca0f6c43d4019809a0bc2007c099008a01342b3801908ca5064a1f88d7277214742f28713001e0bbcc3f8945041a0bb2007c04508ca185441180ad05b2003a00cc5670132011424d8499003216ac2f296190d8e00a416083d9016a0d7cb0580570149006604c8045003211a405580bb05820f6205dc0450132126c24c801908d202ac36387330b76159c1e680b506be015cb0593f2816b0e041bf40ab8d8e00a601483588033126424d8567013214749a68acb0d921c4c3878019083258d4b0984b327e21bac1c9865680332b2c9a6851d0936159c1608057008a00640dd83d90dd612ca00cc01905824fca053d6a503963d9204cd1b5206e162c02286472c32046c12b82bd11e209f439993b922a237fc2b3800d0e1a12cc02b90632e8206ec375886501321d34408409984ae014c3e3841508464042026c09900ae029c055886b0cb6015c02691810346627a055c033313e5852053c0ab002202ac05380f700ae246c2848513009a00048a7804e8157029c07b8057123602ac05380f700ae246c284850f000a02c60bc8dd8814f015c05340af84ae096c01940a7814e00040c684e5094212e40e440a78e9a015c0d7989f005a246c02680db0a0a144402785f513be25341268e2731421e5c383404d80ae17942f380a7206e01342f0891b015603dc0d782bd094102ae289850f0509029e2f38057313e0bb439880a6809b0134066886b0133002c15e8057035d01362f38057313e21ac02b81af0bce627c2f29037057a3e2c75f8f8d0942013204ac181032102461858b8280fb090c48d405d87be017202fc59301ed015e179805f00fa015c08a814b3141015e17982f5024a015c275800b0006052c0a0876f0c2a0b54058902720423fdc2958fa280af0bcc02f805680fb0bcc02f82f50c06015e02b800a803f026400f407b8b9250c2038c0f722aa01a60fb8b7c801704540388069035e01ec00582ec80f701c403481af0532246c001865b001621ac03e82e300f6024203ecf57025a3b92005c2990562002a03dc91b00163e0c7c0848d00f603dca64878280f704ac0968f3e80e30004c4f806980be0bd4301800105da01c403483b9001501c617a80dd0a3a0bd43018e1f05da00041dc88a90ec218043c2838b07122ab423240698c021e14234404f9bca00245ed40378e1a1cca006c35102bd002e06380dd022a0bc4000800b01ee46d4006804b000621ac662848d00f500368da941901a5002e08a82f10002246c0278069006e23e4003800b2e66162c22c811f2e460704114857b05da0aec0e2400b80e2002c006811d000a277c1264071a06e11a432180d280d311fc0348003123601f4038809512f101a608a82f10002627a027c3a5009e031c48d8115000601a40d78001058619ec81b91b52e66162c23f84a50ada202403880ab0d3e01f404a812b1f7d02ae48d824d11f101c678c908921ee43cc3198516809f031c00880dd05e2627c0278070812b246c0958faf09023eea03ecef31e3e3c643eb8eca80f70244772405980b20d8203bc7430e9d01b6254874e80bf05240a382f3092a045405e804b000203e202ac1a700a901661c0835e80ab251c2fe4053a33e1212026c48b01ed012623880f68087561412a4041917e0adc01dc4b5019d00e65ef80091bd100b65078d0a805700440118d0a800b001402682f3000a013401c802b001e196c0a084fa801f051c1764005800a03dc2388125005600e4008802d05da063c00789db00f500b62c78471093e066a007c1250056014c007825b000a03dc2c78471093a0114ba08100801f001407b858f08e2049401c8011093a545432180d305e10016092847f000a017c0074005805600e400882ed02760012007c47f024a003c0db802b015a00ec178400f8b0611fc092802b00721d2c008802d0b2200ec17880f301ba0bb4330825b00ee063c11f807b0b5a003c27b804108d648b420496e5074a1be444991890be2143c685403b807204ec027886a805b11fc092987f015a2c5c2878054805700acb7b80f6805700ac03e874d0076017c021818f00f626ec026874b002217cc02c86dd005a27b403686b108020124adf866101ba0bc406a862280fb00ac021818f00ee013401d805f04b61d2c00885ad0b62178427b84fb299215642b68479018603dc3038235080201f44dd806d005b2f046ef802d163d01f656784cb02fa3fca036c5831376) (q (ReplayFast.packedGroup 6 0x8400f800915b6002c0018d0f02ce63ec981810d106e1e4c930876501aa54dc22e40038042002400585890bba004468580030d4e1b2c1fb810d03f64e7c45287a72722035430540038012002c0088d0b000a01a400f8adb004a002400580111a1617742c480030cf214e422e4025801641dc22091f502b617742c4809f0c160fdc06a810d31de492a010c06b0015007e0d9800b0012164411f87db079e4f2468784191a2a07cc2008082802716b4a4c400b804a0024688844f180a2b6c0338d0b0016343c009858d021a4e9468a8087002601cc086400b8012019c685844f180a07d468885eb004a2b6c28c85752246211c4258855001601fc12a801f0aba017c0f28027006e1e7c0388ceb24d60434c188086803f0024688844f180a019c685800b004a2b6c00f8721004233ac11091231096215442385750a3217ac01b8c772872037403880d08043007c0048d11089e30140fa80671a1601fc12a9123109245bc0128adb00ae03ccc05922c803f0024688844f180a07d40338d0b00fe0954005802515b6024403d815b003e33ac91680f301ad007e02681f500fe0954891884b10aa211c090857508320024b2d94a52a1a345408684010e1a00d401086a7003e4f7c06e407ba24621243d085cf00f6084203fd12310921e842e7816f15c60844048807b819a01ea005c009089e3444891884922de211c0338d0b004a2b6c602800b01e601fc0588d15224233acb29935b04a902c6891884b10aa15d400486fb020200dc12a815b2d76594c06e93df19d501fe004844f001603cc68891231096205c42a80671a16009456d805f004e144c08080370df6056c96382552d760372038c19f0dbe517c41c4027801234442278c05004a2b6c89188471a2a4484013400b801234440338d0b001601342f3810301be221c03f87328017002c06f84e50012344c220943880cf002468880670a22015a033c0570012113c027c0f32041009646f8009004a30144bb81f5036e091c3cc88490f42173c10a80570252408201fc0710a1e00fc02780a900ce13f2015c50b0a0a00ac46f404f8a26013c00880b08173002c0768299019e0ae442b834f0172000c42687d7033102e601f80b912b203d425a800109c10496289804e81b7022405e403181b604fc026803101cb00443a740318e6a039406d80ed0532002c06782b90d1e2134001834f00620662072c0e50015047e28988de823b023448c80bc804f009c67541198012034c5c2411782ee06940f5411186fa0e0c084c87107ea0432024c4b50091040e02680df09c9040601b889081ff24642b880a9014503ee2c680fa81fb190c063407b912201ec3538441291903ee0c0803d2d8102ee04480ba805302240144049809213fa054c1250151029609280a481eb049407a40f9824a047207bc125060503ce092824881e3049412640ed824a06ba073c1171235037e076891a81b7052448d40d78296246a06ac2411235015e02b891a80f715d403d40d380b61d3a050c0a129c9004e0128012819f0af407340a988fe02a2063c47f08cd02f625280f68177127407b40ad88a203da055c45501ed028e24c80f6813f115c07b409b88a603da04cc49b01ed024e04980f6812b026c07b408f8b1603da046c47501ed022623980f6803710642374013802600246758c05003609549cc86db1a2a021e3a3809080370024602896512c2004c67583dd010e0244967801a810f002460281f5002633ac0cf89630e42088438c80871c1202244c8971d108e212c090885527fa100401094d301fa15bc2b5816901ba52dc07b91550736040a043c009002630144b2896119d60f7400dcadb0bf61e6442592b110aa211c3f48977033e173c959808f02c6246c07f82508027021c048899110964ac408280890bf600240098cdb061a006c56d808f26ea25dc0c9891b080203f4b46936d1ad2512c06e80f71c4220ea00dc105010e022404881f50bf6173c004934f079e025468a801b080259b2009c5fb00120c9caa1801315b50226048800b03ea29ec48d814b0119021e08280090e8e34542fd8ed904aa550c0138ada810716443a6833d012101ae3a6809080b3582c74540378d4e1ac404880358bce00da013c0130e9e2ddc9d28cfb079e62440d5804d0afe086c3898e09061a082c396873d0a82025c71f91510b7a1704035867308320a1c2378ff3026a1bac14786568027095402c874f0026009c5cd93991785009e013821b10f21bec4258e8110aa17948a886a712a633aa013c21b087a105421b8879108e04849fe8d8d295235e2009c25500262ddc37d8d0e802701643a7804d04aa10642bf821b0bca004c01a871311c6454446b802708de1a9c38e8b7710f2212c035819101ba0efc02b810313e65c72035c04d02b634fc06682ed05e25c1201ac0590e9e004c2c685e504aa106403580350d4e60ec29e873307c212cc32386cf2aa101ae4458895252e21e45d494a9178500d602c874f009a1c8412a84190afe000c01a8ba911fe23ec5e197130402593c44d86330cd644f417f85cb10ce2ee441f82fb0cb203da01ac0130b1a10642bf821b10f237ec423815b0242064453180dd006a0efc257805d29e5016612a87470122561467d97e30e8e024412a86db19d5003e81b91b50b160144323961904ae003c00c88f10e66479425940298bee) (ReplayFast.packedGroup 6 0x30c03080f8800b09fc00282e5000e00d413690370c8e01443d7808f001e046c12b874f00ae0024aff8343001a012495285ad0b5e0ccc019874508de32dc0144009801e1d3c04890370c8e01443d7800b01ba06040478567078a002455f8a028013014408d80f3001241240f680a301fe27843a1806f217d00160039037006a0604007826d0bba003406e919f081201f400583c50e96034c002802315aa52c47188fb680930d0c04b800c807b106c0864039931e043201ac007001e015c01a80f100161d2c08c40238e96001401e802300b6141401c403d9a161414686403584da001c007864700a21ebc81b811b00a60b9406e8237011e159c12b874f201e57fc1a1800d07b24a940848333133e022423740338ce612a2017d4890e9d001e0088057005e0bac00380f111f1005604080591e31001e136802f01ee159c08d809900a2029448c8061009200540038257110e23a407887c700e601743e18fa4805f0bac01e802f01ce0044031864700a200cc13685670236095c44384e711d212dc25c8021149606941a580ff267a01b2017c0630c8e014406393390d4e09b40198083259e004401e85670236110406e80910cc200d406f807f00ea46c401740758cc2160c03a882708d6124c40b884b00f501fe2c186d90de2225494b807b9322237a01ac0dd0c8e014433085830066159c08d80a912321b6401a86f0807b00443238051006609b401e80c70302020c0f381ed034e03cc02b403d80f609b402880630c8e00cc17582e509ce533425c803c80f70bac443403d84ae02f406d856b011a11bc7f9807b0079018e323805104da16bc2ef85e30bce031c17280630c8e014401994cd04ae01b405e80db0ada11bc03d81ed2e0a1f9a03dd5ff0d49018e17285af09be177c2f185e700ae191c02880c70b6216b401985670236095c05194cd00c601b40658571034a0082031d4cd00da13dc2b881a71c6100be32380510066045c042400784da0144323811b04ae01ec02b806300660bac17280930b5a16c404b85e32b8e0d0c1a4830d018e38242b39757000e032c03f8021124e02fa003c00703d6069c0178e3081270b940318e090c8e0144019805700f609b42b3811b04ae4dc47f9808503520044079820707fa0d0c1a58349267207b40638020810b191c028803304ae3fcc0d480850042031c0419308810b07a4bb281ee80c7018c02b807b04da0bac172801100a2191c0788085018e178c9f78059006d0216a66825711d240841fe8315061a11bc06d8ed71aba04ac09696851e79018e02b807b04da159c028811b01ee029404c806300c2047417582e511d20fec1fe830d002203c43a1941e810757fcbb292a080ff216c9b784be80f71c6438980e480cb019405240038006038a039c003025d01c60018a9480df000c35e406b80062dca033c003154901560018b848097000c5bf404780062ce2012c09d07f1007612a861f0c26006c00e804b1242009402386d5136e093c02a811301760b040988d5c80ab019c2d585a904aa00440128613003a248430f801b0096011c36a824f136e18743b4805718c6016442b80ef05e204c406e8d5d00a9019e12a8011004a184c00e89210c3e006c02580470daa093c4db861d0ed2015c63184e1017216e42d980ef05e203740988d5d0176016402ac0550152153202ac61f002e11ec05a8320808f187c309801b0bc65712012c01d0096184c490805704aa006c0238055004a045202ad4e52d49011e023861f02ae446c8f180a10309009602a82c100490156c5281128097007412a861f0c26006c025827f00aa019c36a818906ee031c02f96a50112076c05e4067803a000402580552e0e0bc406e827f00ae00446318255015a14c429b805901023c6424780670152076c23d806f0dd6029a02ac00105e2037402584df00ae318c008861f00360154056805901023c6418480f680ab09fc12a861f0c261b5406389b7049e022409886570dce1d3a00ec4e504fe0bb400082f1110e004412a861f0c3a006ca72874f06ca5f8c373874505b218ec4dc801d0bc647ba00dc057003e004400d88a1002629cc48884e5015a318c12a804d00b200dc05082f104fe0f5402a401b80364cf400f88868037004412a85e70832006c00f84e511424fbc3218085096e032425d80fd00a20cbc02c805680cf000c2fc8e31025e392202cc509024900d644a92972946237a00dc011009a0bc400f805709ca228413f80ad0156026c2dc85b3096e12e4064801b0d32106406e803500be048c08e8ff3034a03fc1dc401f809a007a01bc0f1204100d6001816d031203c4ad4403380be1634063402583b603da005cb770007000c0a6800a8007002c00880028043025401240098ada073c05e40038016001402b80030012342c6658068803f0b9c17580328007041400f8003006a002c3a68091001233ac010952715b500d600580d5233e0cfa013c3d900b100960498ff2803f002c00f823f0166000c0048ceb1a1e008600580090e9a024436f874b01c234543f0810c803f002c00880050006002400f802123ea41dc0ad844115b6342c67580690a0a042a010c00b00221d342a280030d4e002c2ee8589002200140048adb1a1633ac03481970a0a036425583b70dbe538c98a881f2335007e001800b001219d456d8ceb032e0edc973806a8007))) (q (ReplayFast.packedGroup 5 0x3e9c7d58e411e7a000c154829f1d8a3e847cf80990146003200dc001002a001417680571c221b5c061801a8027004402b80131c22237c28580688027000400a82f101ba001417680570026023c03f86150c3a139c43785e3003a030400383b8803b000400a82f101ba0014272801d018d004e00880570026047c060401d808a0ee2009c001002a0014176803304b61394008800900ae016404d8012803711e43d4401580220004175805705e2037400a80f1003604e45f0803b117d006e0008057002a03c400d82f105ce0bac00f8e790222008c06e401b8002015c00a80f120420bc406e82eb0012006c7088059003e39e414882930226184c00e80ad004d007e0008057002a03c481082f101ba0bac0128be0803704e4b428be0802b0024048874f0036005400f83cf012639ac0218070802b000417880dd0042005400d80090e9e17dc1758029034e00ac1dc800105e2015c02082931c22016406d402b8a9a0a4c3298e9d1f29005602b855900be1b5c00a40298042000417880dd05d6002404880571cd6013c038851317c2017c06d82928043006c00080090e9e0bc404880ef00ae1dcc0ef81e50f3a008402780710a1600fa010c5f700ae08e411987430b7a03fc47e401b80020bc406e82eb0052006cb2f887a803700a4004874f00020bc406e82e705d603a413582592d0a0a4c70886130c3e0074015808d00360082015c08b013a1b32014c00900021d3c17582f101ba22a400082f100ae1dccbb1804f004b00ac01f400180ae03b40008025022a0af415c801100ae130c0788ff7203e3fac48f844b2045009602b800101da045406884e5000200c448f401f879e0eaa00dc02900ad004e3a7806d00c5002600d80af0bce007c27384b9002612dc29d804d000a0bb4029800900420bc400888e900ae0374078823700ca2f84224834706a60f6403c802480cb015c008801b015e179c00f84e70972004c25b853b009a001417680530012008407882f101ba139405585b90ace026403280a5023a2fbc37583d88043017c03e802101b5002602682f10022179c00f84e700264fbc27280570012011400a80dc804b0094086409d87ba03ea045c3dd0115025e666810c812b03ac086406f87ba01ba049d7e30219023e1ee96dc811b41240864089a8b60432042d2db0219020e711810c80ff0f748eb407d9c12043203dc271021901d6a22810c80c74a8c08640618e32043202ec2070219014e1ee82d880a30f9c0864049861a043201ad2870219001600284e480670b34086402981e6016481040239dae112415382ac801f166c086400d8ef25d5a004c64301fa1ebc364801a800f) (q (ReplayFast.packedGroup 4 0xd5c03381b3038e05f42bd400380ae001cadb8853100e000c447806a8013015c00393412b6d000e02a800180161d1c048800104aa0ef4b4c810e80031d2c46f8001005a003c3a380910012000c01e800d034e0224030805d00ea586c04b808d0186020c01c800b00ae144426c857f28f6212c42a806b0dbe0eccbce95310d4e012c04a816903be0d0c05b40038e8e0244006874b00160024382800304aa043c2bf947b245e214c35386b1100e624c035804b018a00ba007c00927061d1c004800f00de002c048810f0afe1734bf8400d8e96002402b80f1001e0034004874b1e81003604387210e96041c004c00b00ae1d2c3a3809101e6280a003c0010059001646f805b021e0152001c74701221d2cac288de8003000c00082f10022015c06e804f006e00340408f1928f202a475181a70002005400282ed05e223a444380110012015c0039479015208cc473801703aa077c1d8822b00a21a740178884801b015c0088003009e000401b81a70bf2005417880dd000a0bb447480c100be004c05e800704660034473401380020054178800509ca15ac2af80a31f2a1532006c05f0002005400282ed0022002405e81d503be0ec4028807700fe401c413400380020054178800509ca004402b801301ba03cc00d8e3100b201cc7d48e431f3a) (ReplayFast.packedGroup 1 0xb000a000402a800300120f1406e83bd04aa0f1c1d280072886006404840078802101c206803500f6021402480470512)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41193 : (runProg 6 (evenMask 217) (s41193,get4 s41193 0) p41193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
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
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h60 h64 h78 h87 h88 h94 h96 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u88 Z2875 88) 120) 128)
  have u118 := (R u128 (R u120 (R u88 Z2881 88) 120) 128)
  have u116 := (R u128 (R u120 (R u88 Z2884 88) 120) 128)
  have u104 := (R u128 (R u120 (R u88 Z2886 88) 120) 128)
  have good : Claims4 f s41193 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R Z7322 u16 16),(R u1 Z3 1)⟩,⟨(R u45 Z634 45),(R Z4733 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1572,(R (R Z5223 u23 23) u87 87),Z1572,Z1572⟩,⟨(R (R Z2458 u16 16) u64 64),Z5809,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z160,Z3842,(R (R Z7522 u30 30) u94 94),Z160⟩,⟨Z936,(R Z4860 u96 96),Z936,Z936⟩,⟨Z1838,(R Z5373 u96 96),Z1838,Z1838⟩,⟨Z2759,(R Z6392 u119 119),Z2759,Z2759⟩⟩,⟨⟨Z304,(R (R Z4152 u78 78) u96 96),(R (R (R Z7792 u30 30) u94 94) u118 118),Z304⟩,⟨Z1267,Z4996,Z1267,Z1267⟩,⟨Z2050,(R (R Z5536 u23 23) u87 87),Z2050,Z2050⟩,⟨(R u45 Z3111 45),Z6829,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z501,(R (R Z4414 u23 23) u87 87),Z501,Z501⟩,⟨Z1390,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1390,Z1390⟩,⟨(R u43 Z2249 43),(R Z5663 u96 96),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3395,(R (R (R Z7003 u30 30) u94 94) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,(R (R (R (R Z7364 u16 16) u30 30) u94 94) u104 104),(R u65 Z30 65)⟩,⟨(R Z748 u16 16),(R (R Z4758 u78 78) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1620 u87 87) u96 96),Z5247,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u113 Z2513 113),Z5997,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z186,Z3875,(R (R Z7597 u30 30) u94 94),Z186⟩,⟨Z997,(R Z4905 u78 78),Z997,Z997⟩,⟨(R (R Z1886 u104 104) u116 116),Z5406,(R (R Z1886 u104 104) u116 116),(R (R Z1886 u104 104) u116 116)⟩,⟨(R u113 Z2934 113),(R (R (R Z6582 u30 30) u94 94) u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4258 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1304,(R Z5020 u96 96),Z1304,Z1304⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5560 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3158,(R (R Z6854 u30 30) u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u43 Z532 43),Z4492,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1411,(R Z5132 u78 78),Z1411,Z1411⟩,⟨(R u45 Z2309 45),Z5701,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3452,(R Z7058 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R (R Z7393 u16 16) u118 118),(R u65 Z63 65)⟩,⟨Z812,Z4794,Z812,Z812⟩,⟨Z1731,Z5284,Z1731,Z1731⟩,⟨(R u49 Z2532 49),(R Z6106 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z231 65),Z4000,(R (R Z7734 u30 30) u94 94),(R u65 Z231 65)⟩,⟨(R u88 Z1032 88),Z4936,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1939,Z5473,Z1939,Z1939⟩,⟨Z2979,(R Z6726 u116 116),Z2979,Z2979⟩⟩,⟨⟨(R u88 Z385 88),Z4295,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1333 u30 30),(R (R Z5063 u78 78) u96 96),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2206,Z5590,Z2206,Z2206⟩,⟨(R u128 Z3241 128),(R Z6895 u104 104),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4556 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u60 Z1429 60),(R (R Z5155 u78 78) u96 96),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2326 109),Z5738,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3498,(R (R Z7160 u104 104) u119 119),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3795,(R (R Z7453 u30 30) u94 94),(R u65 Z115 65)⟩,⟨Z894,Z4829,Z894,Z894⟩,⟨Z1777,(R (R Z5339 u23 23) u87 87),Z1777,Z1777⟩,⟨(R u60 Z2648 60),(R (R Z6272 u16 16) u104 104),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z270,Z4092,(R Z7764 u118 118),Z270⟩,⟨Z1105,(R (R Z4972 u23 23) u87 87),Z1105,Z1105⟩,⟨(R (R Z1990 u104 104) u118 118),(R (R Z5515 u23 23) u87 87),(R (R Z1990 u104 104) u118 118),(R (R Z1990 u104 104) u118 118)⟩,⟨(R u43 Z3018 43),Z6779,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z466,(R (R (R Z4381 u23 23) u87 87) u96 96),Z466,Z466⟩,⟨(R Z1359 u94 94),(R Z5083 u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2233 107),(R Z5616 u96 96),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3327,(R (R Z6950 u30 30) u94 94),Z3327,Z3327⟩⟩,⟨⟨Z609,Z4624,Z609,Z609⟩,⟨(R Z1489 u30 30),(R Z5178 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2358 109),(R Z5767 u96 96),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3564,(R (R (R Z7259 u30 30) u94 94) u104 104),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R (R (R Z7344 u16 16) u30 30) u94 94),(R u1 Z18 1)⟩,⟨(R u109 Z663 109),Z4739,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1578,(R (R Z5227 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u128 Z2480 128),Z5831,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z166,Z3854,(R (R (R Z7533 u30 30) u94 94) u104 104),Z166⟩,⟨Z970,(R Z4866 u96 96),Z970,Z970⟩,⟨Z1850,(R Z5377 u96 96),Z1850,Z1850⟩,⟨(R Z2808 u56 56),(R (R Z6498 u30 30) u94 94),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4168 u78 78),(R Z7830 u119 119),(R Z323 u23 23)⟩,⟨Z1279,(R Z5002 u96 96),Z1279,Z1279⟩,⟨Z2056,(R (R (R Z5542 u23 23) u87 87) u96 96),Z2056,Z2056⟩,⟨(R u45 Z3119 45),Z6840,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4420 u23 23) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1394,(R Z5116 u78 78),Z1394,Z1394⟩,⟨(R u107 Z2269 107),(R Z5667 u96 96),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3415,(R (R Z7007 u30 30) u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3690,(R (R (R Z7368 u16 16) u30 30) u94 94),Z35⟩,⟨Z755,(R Z4766 u78 78),Z755,Z755⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),Z5257,(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u113 Z2517 113),Z6048,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z190,Z3880,(R (R (R Z7602 u30 30) u94 94) u119 119),Z190⟩,⟨Z1004,(R Z4910 u78 78),Z1004,Z1004⟩,⟨Z1890,(R (R Z5418 u23 23) u87 87),Z1890,Z1890⟩,⟨(R u60 Z2947 60),(R (R Z6594 u30 30) u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z357,Z4263,Z357,Z357⟩,⟨Z1309,Z5028,Z1309,Z1309⟩,⟨Z2176,(R (R Z5566 u23 23) u87 87),Z2176,Z2176⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z6863 u104 104),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4508,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1415,(R (R Z5138 u78 78) u96 96),Z1415,Z1415⟩,⟨(R u109 Z2313 109),(R Z5710 u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3458,(R (R Z7064 u16 16) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R Z7405 u104 104),(R u65 Z67 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R (R Z4813 u23 23) u87 87),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1749,Z5306,Z1749,Z1749⟩,⟨(R (R Z2574 u116 116) u118 118),(R Z6148 u104 104),(R (R Z2574 u116 116) u118 118),(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4011 u96 96),(R (R (R Z7738 u30 30) u94 94) u119 119),(R u65 Z239 65)⟩,⟨(R Z1068 u23 23),(R Z4942 u96 96),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1950,Z5482,Z1950,Z1950⟩,⟨Z2991,Z6734,Z2991,Z2991⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4316 u23 23) u87 87),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1341,(R Z5068 u78 78),Z1341,Z1341⟩,⟨(R u43 Z2217 43),Z5597,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u128 Z3293 128),(R Z6921 u16 16),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4566 u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1433 60),(R Z5160 u78 78),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2330 45),Z5746,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3506,(R (R Z7184 u16 16) u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3811,(R (R (R Z7457 u30 30) u94 94) u118 118),(R u65 Z125 65)⟩,⟨Z907,Z4837,Z907,Z907⟩,⟨Z1782,Z5346,Z1782,Z1782⟩,⟨(R u49 Z2687 49),Z6296,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z283,Z4120,(R (R (R Z7773 u30 30) u94 94) u119 119),Z283⟩,⟨Z1127,(R (R Z4978 u23 23) u87 87),Z1127,Z1127⟩,⟨(R Z1994 u118 118),(R (R Z5521 u23 23) u87 87),(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨(R u107 Z3044 107),(R Z6788 u116 116),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z475,(R (R Z4388 u23 23) u87 87),Z475,Z475⟩,⟨Z1366,(R Z5093 u78 78),Z1366,Z1366⟩,⟨(R u107 Z2237 107),Z5623,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3352,(R (R Z6962 u30 30) u94 94),Z3352,Z3352⟩⟩,⟨⟨Z613,Z4648,Z613,Z613⟩,⟨Z1504,(R Z5186 u78 78),Z1504,Z1504⟩,⟨(R Z2381 u78 78),(R Z5773 u96 96),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3572,(R Z7297 u16 16),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R Z7354 u16 16),(R u65 Z22 65)⟩,⟨(R Z693 u16 16),Z4749,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1585,(R (R Z5234 u23 23) u87 87),Z1585,Z1585⟩,⟨(R u49 Z2505 49),Z5856,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z175,Z3861,(R Z7541 u116 116),Z175⟩,⟨(R Z983 u87 87),Z4875,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1859,Z5385,Z1859,Z1859⟩,⟨(R (R Z2812 u23 23) u56 56),Z6540,(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z333,(R Z4188 u78 78),(R (R Z7840 u104 104) u119 119),Z333⟩,⟨Z1284,Z5010,Z1284,Z1284⟩,⟨Z2064,(R (R (R Z5546 u23 23) u87 87) u96 96),Z2064,Z2064⟩,⟨(R u109 Z3139 109),(R Z6845 u119 119),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u43 Z516 43),Z4445,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1399,(R Z5121 u78 78),Z1399,Z1399⟩,⟨(R u107 Z2275 107),Z5675,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3424,(R Z7025 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R (R Z7374 u16 16) u119 119),(R u1 Z39 1)⟩,⟨Z764,(R Z4774 u96 96),Z764,Z764⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5266,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨Z2522,Z6070,Z2522,Z2522⟩⟩,⟨⟨Z194,Z3884,(R Z7630 u119 119),Z194⟩,⟨(R u88 Z1016 88),(R Z4915 u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u45 Z1904 45),(R (R Z5422 u23 23) u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u60 Z2958 60),(R Z6630 u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4274 u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1316,Z5049,Z1316,Z1316⟩,⟨Z2196,(R (R Z5572 u23 23) u87 87),Z2196,Z2196⟩,⟨(R u128 Z3196 128),(R Z6872 u104 104),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4516 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1419,(R Z5143 u78 78),Z1419,Z1419⟩,⟨(R u109 Z2317 109),(R Z5716 u96 96),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3465,(R (R Z7098 u30 30) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R (R Z7414 u30 30) u94 94),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4817 u23 23) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1768,(R (R Z5328 u23 23) u87 87),Z1768,Z1768⟩,⟨(R u49 Z2588 49),(R Z6240 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z255,(R Z4052 u78 78),(R Z7749 u116 116),Z255⟩,⟨(R Z1089 u87 87),Z4961,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1959,Z5494,Z1959,Z1959⟩,⟨(R Z2995 u124 124),(R Z6764 u16 16),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4368,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1348,(R Z5075 u78 78),Z1348,Z1348⟩,⟨(R u43 Z2224 43),Z5606,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3317,(R (R Z6928 u16 16) u118 118),Z3317,Z3317⟩⟩,⟨⟨Z597,(R Z4582 u96 96),Z597,Z597⟩,⟨Z1447,(R Z5166 u78 78),Z1447,Z1447⟩,⟨(R u45 Z2334 45),(R Z5755 u96 96),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3521,(R (R Z7218 u30 30) u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,(R (R Z7474 u104 104) u116 116),(R u65 Z130 65)⟩,⟨Z924,Z4844,Z924,Z924⟩,⟨(R u107 Z1815 107),(R Z5353 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2726 113),(R (R Z6316 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4136 u23 23) u78 78) u87 87),(R (R (R Z7778 u30 30) u94 94) u118 118),(R Z294 u78 78)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4982,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z2017,(R (R Z5525 u23 23) u87 87),Z2017,Z2017⟩,⟨(R (R u60 Z3073 60) u64 64),Z6796,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z480,(R (R Z4398 u23 23) u87 87),Z480,Z480⟩,⟨Z1377,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1377,Z1377⟩,⟨(R u107 Z2241 107),Z5642,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3375,(R (R Z6992 u30 30) u94 94),Z3375,Z3375⟩⟩,⟨⟨Z617,Z4685,Z617,Z617⟩,⟨Z1509,(R Z5198 u96 96),Z1509,Z1509⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5781 u96 96),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3585,(R (R Z7302 u16 16) u116 116),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R (R Z7359 u16 16) u119 119),(R u65 Z26 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R (R Z4754 u23 23) u78 78) u87 87),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1611,Z5241,Z1611,Z1611⟩,⟨(R u113 Z2509 113),Z5972,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z181,Z3866,(R (R Z7558 u116 116) u119 119),Z181⟩,⟨Z989,Z4896,Z989,Z989⟩,⟨Z1867,Z5392,Z1867,Z1867⟩,⟨(R u113 Z2921 113),(R (R Z6574 u30 30) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z347 u87 87),Z4249,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1292,(R Z5014 u96 96),Z1292,Z1292⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5553 u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u109 Z3147 109),(R (R (R Z6850 u30 30) u94 94) u104 104),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u43 Z525 43),Z4468,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1407,(R Z5127 u78 78),Z1407,Z1407⟩,⟨(R u45 Z2300 45),Z5693,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3436,(R Z7032 u118 118),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R (R (R Z7384 u16 16) u104 104) u118 118),(R u1 Z43 1)⟩,⟨Z775,(R Z4789 u96 96),Z775,Z775⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5271 u96 96),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6084 u116 116),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3980 u78 78),(R (R (R Z7699 u30 30) u94 94) u104 104),(R u65 Z221 65)⟩,⟨(R u88 Z1021 88),(R (R Z4923 u23 23) u87 87),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u109 Z1925 109),(R (R Z5429 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u60 Z2962 60),(R (R Z6680 u116 116) u119 119),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z380,Z4283,Z380,Z380⟩,⟨Z1323,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1323,Z1323⟩,⟨Z2202,(R (R Z5580 u23 23) u87 87),Z2202,Z2202⟩,⟨(R Z3234 u64 64),(R Z6879 u118 118),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z568,Z4548,Z568,Z568⟩,⟨Z1424,(R (R Z5149 u78 78) u96 96),Z1424,Z1424⟩,⟨(R u109 Z2322 109),Z5724,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3491,(R (R (R Z7139 u30 30) u94 94) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,Z7445,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4824 u23 23) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1772,(R (R Z5332 u23 23) u87 87),Z1772,Z1772⟩,⟨(R u60 Z2636 60),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z262,Z4080,(R Z7757 u104 104),Z262⟩,⟨(R Z1094 u87 87),(R (R Z4968 u23 23) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1967,(R (R Z5510 u23 23) u87 87),Z1967,Z1967⟩,⟨Z2999,(R Z6771 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z455,(R (R Z4377 u23 23) u87 87),Z455,Z455⟩,⟨(R Z1355 u94 94),(R Z5079 u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2228 107),(R Z5610 u96 96),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3323,(R Z6940 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z604,Z4592,Z604,Z604⟩,⟨(R (R Z1464 u96 96) u124 124),(R Z5172 u78 78),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u45 Z2338 45),(R Z5761 u96 96),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3555,Z7249,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z147,Z3825,(R Z7484 u118 118),Z147⟩,⟨Z931,Z4854,Z931,Z931⟩,⟨(R u107 Z1828 107),Z5362,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2754,(R Z6340 u119 119),Z2754,Z2754⟩⟩,⟨⟨(R Z298 u78 78),(R Z4148 u78 78),(R (R (R Z7785 u30 30) u94 94) u104 104),(R Z298 u78 78)⟩,⟨Z1254,Z4989,Z1254,Z1254⟩,⟨(R Z2044 u104 104),(R (R Z5531 u23 23) u87 87),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6803 u119 119),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z489,(R (R Z4402 u23 23) u87 87),Z489,Z489⟩,⟨Z1385,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1385,Z1385⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z5653 u96 96),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3390,(R Z6997 u118 118),Z3390,Z3390⟩⟩,⟨⟨(R u45 Z627 45),Z4703,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1515 u94 94),(R (R Z5208 u23 23) u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5794,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3595,(R Z7312 u16 16),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,(R (R (R Z7323 u16 16) u30 30) u94 94),(R u1 Z4 1)⟩,⟨(R u109 Z657 109),Z4734,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1573,(R (R Z5224 u23 23) u87 87),Z1573,Z1573⟩,⟨(R (R Z2459 u16 16) u64 64),Z5810,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z161,Z3845,Z7523,Z161⟩,⟨(R Z958 u23 23),(R Z4861 u96 96),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1840,(R Z5374 u96 96),Z1840,Z1840⟩,⟨(R Z2760 u56 56),(R (R Z6414 u30 30) u94 94),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z309,(R Z4156 u78 78),(R Z7797 u104 104),Z309⟩,⟨Z1275,Z4997,Z1275,Z1275⟩,⟨Z2051,(R (R Z5537 u23 23) u87 87),Z2051,Z2051⟩,⟨(R u45 Z3113 45),(R (R Z6830 u30 30) u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z505,(R (R Z4415 u23 23) u87 87),Z505,Z505⟩,⟨Z1391,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1391,Z1391⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z5664 u96 96),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3397,(R (R (R Z7004 u30 30) u94 94) u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3677,(R (R (R (R Z7365 u16 16) u30 30) u94 94) u116 116),(R u65 Z31 65)⟩,⟨(R Z749 u16 16),(R Z4759 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1621 u96 96),(R Z5248 u96 96),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2514 113),(R Z6012 u116 116),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z187,Z3876,(R (R (R Z7599 u30 30) u94 94) u104 104),Z187⟩,⟨Z998,(R Z4906 u78 78),Z998,Z998⟩,⟨(R Z1887 u116 116),Z5407,(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨(R u113 Z2937 113),(R (R (R Z6584 u30 30) u94 94) u116 116),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4260 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1305,Z5023,Z1305,Z1305⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5561 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3163,Z6856,Z3163,Z3163⟩⟩,⟨⟨Z533,Z4493,Z533,Z533⟩,⟨Z1412,(R Z5133 u78 78),Z1412,Z1412⟩,⟨(R u45 Z2310 45),Z5707,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3454,(R (R (R Z7059 u16 16) u30 30) u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3739,Z7401,(R u65 Z64 65)⟩,⟨Z821,Z4798,Z821,Z821⟩,⟨Z1742,Z5290,Z1742,Z1742⟩,⟨(R u113 Z2556 113),(R Z6108 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4004,(R (R (R Z7735 u30 30) u94 94) u104 104),(R u65 Z232 65)⟩,⟨(R Z1039 u116 116),(R (R Z4938 u23 23) u87 87),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1943,Z5474,Z1943,Z1943⟩,⟨Z2982,Z6729,Z2982,Z2982⟩⟩,⟨⟨(R u88 Z387 88),Z4296,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1335,(R Z5064 u78 78),Z1335,Z1335⟩,⟨(R u43 Z2212 43),Z5592,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u128 Z3244 128),(R Z6898 u119 119),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4558 u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1430,(R (R Z5156 u78 78) u96 96),Z1430,Z1430⟩,⟨(R u109 Z2327 109),Z5741,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3500,(R Z7161 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R (R Z7454 u30 30) u94 94),(R u65 Z116 65)⟩,⟨Z904,Z4830,Z904,Z904⟩,⟨Z1779,(R Z5342 u96 96),Z1779,Z1779⟩,⟨(R Z2651 u56 56),(R (R Z6280 u16 16) u118 118),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z271,Z4100,(R (R Z7769 u30 30) u94 94),Z271⟩,⟨Z1114,(R (R Z4973 u23 23) u87 87),Z1114,Z1114⟩,⟨(R Z1991 u104 104),(R (R Z5516 u23 23) u87 87),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u107 Z3037 107),Z6783,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z470,(R (R (R Z4382 u23 23) u87 87) u96 96),Z470,Z470⟩,⟨Z1360,(R Z5086 u78 78),Z1360,Z1360⟩,⟨(R u107 Z2234 107),Z5617,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3328,(R Z6954 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z610,Z4626,Z610,Z610⟩,⟨(R Z1490 u30 30),(R Z5181 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2360 109),(R Z5768 u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3566,(R (R (R Z7261 u30 30) u94 94) u118 118),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R Z7345 u16 16),(R u65 Z19 65)⟩,⟨(R u109 Z664 109),Z4740,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1579,(R (R Z5229 u23 23) u87 87),Z1579,Z1579⟩,⟨(R Z2483 u104 104),Z5841,(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨Z167,Z3858,(R (R (R Z7534 u30 30) u94 94) u116 116),Z167⟩,⟨Z971,(R Z4867 u96 96),Z971,Z971⟩,⟨Z1853,(R Z5380 u96 96),Z1853,Z1853⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z6516 u116 116),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z328,(R Z4170 u78 78),(R (R (R Z7833 u104 104) u116 116) u118 118),Z328⟩,⟨Z1280,Z5003,Z1280,Z1280⟩,⟨Z2058,(R (R (R Z5543 u23 23) u87 87) u96 96),Z2058,Z2058⟩,⟨(R u45 Z3121 45),(R Z6842 u104 104),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z510 u78 78),Z4424,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1395,(R (R Z5117 u78 78) u96 96),Z1395,Z1395⟩,⟨(R u107 Z2270 107),(R Z5670 u96 96),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3417,(R Z7016 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3694,(R (R Z7371 u16 16) u104 104),(R u1 Z36 1)⟩,⟨Z756,(R Z4767 u78 78),Z756,Z756⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R Z5258 u96 96),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),Z6064,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z191,Z3881,Z7616,Z191⟩,⟨Z1005,(R (R Z4911 u78 78) u96 96),Z1005,Z1005⟩,⟨(R u45 Z1892 45),(R (R Z5419 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u60 Z2949 60),(R Z6612 u116 116),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z360,Z4264,Z360,Z360⟩,⟨Z1310,Z5042,Z1310,Z1310⟩,⟨Z2177,(R (R Z5567 u23 23) u87 87),Z2177,Z2177⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z6864 u116 116),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4510,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1416,(R Z5139 u78 78),Z1416,Z1416⟩,⟨(R u109 Z2314 109),(R Z5711 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3460,(R (R Z7065 u16 16) u119 119),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R Z7406 u116 116),(R u65 Z68 65)⟩,⟨(R Z828 u96 96),(R (R Z4814 u23 23) u87 87),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1754,Z5312,Z1754,Z1754⟩,⟨Z2575,(R Z6160 u119 119),Z2575,Z2575⟩⟩,⟨⟨Z244,(R Z4012 u96 96),(R (R Z7739 u30 30) u94 94),Z244⟩,⟨Z1076,Z4943,Z1076,Z1076⟩,⟨Z1953,Z5483,Z1953,Z1953⟩,⟨Z2992,(R (R Z6739 u30 30) u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u88 Z396 88),Z4324,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1342,(R Z5071 u78 78),Z1342,Z1342⟩,⟨(R u43 Z2218 43),(R Z5598 u96 96),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u128 (R u120 Z3298 120) 128),(R Z6922 u16 16),(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨Z592,(R Z4568 u96 96),Z592,Z592⟩,⟨Z1434,(R Z5163 u78 78),Z1434,Z1434⟩,⟨(R u45 Z2331 45),Z5752,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3512,(R Z7186 u16 16),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R (R (R Z7458 u30 30) u94 94) u119 119),(R u65 Z126 65)⟩,⟨Z908,Z4838,Z908,Z908⟩,⟨Z1784,Z5347,Z1784,Z1784⟩,⟨(R u49 Z2688 49),Z6308,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z286,(R Z4122 u78 78),(R (R Z7774 u30 30) u94 94),Z286⟩,⟨(R u88 Z1133 88),Z4979,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R (R Z1995 u104 104) u118 118),(R (R (R Z5522 u23 23) u87 87) u96 96),(R (R Z1995 u104 104) u118 118),(R (R Z1995 u104 104) u118 118)⟩,⟨(R u107 Z3045 107),(R Z6790 u119 119),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z476,(R (R Z4392 u23 23) u87 87),Z476,Z476⟩,⟨Z1371,(R Z5094 u78 78),Z1371,Z1371⟩,⟨(R u107 Z2238 107),Z5624,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3357,(R (R Z6983 u30 30) u94 94),Z3357,Z3357⟩⟩,⟨⟨Z614,Z4673,Z614,Z614⟩,⟨Z1505,(R Z5192 u78 78),Z1505,Z1505⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5774 u96 96),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3574,(R (R (R Z7298 u16 16) u30 30) u94 94),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R (R Z7356 u16 16) u104 104),(R u65 Z23 65)⟩,⟨(R (R Z694 u16 16) u30 30),Z4750,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1588,Z5235,Z1588,Z1588⟩,⟨(R u113 Z2506 113),Z5862,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z176,Z3862,Z7550,Z176⟩,⟨(R Z984 u87 87),Z4881,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1861,Z5388,Z1861,Z1861⟩,⟨Z2893,(R Z6556 u118 118),Z2893,Z2893⟩⟩,⟨⟨Z335,(R (R Z4198 u23 23) u87 87),(R (R Z7844 u116 116) u118 118),Z335⟩,⟨Z1286,Z5011,Z1286,Z1286⟩,⟨Z2067,(R (R (R Z5549 u23 23) u87 87) u96 96),Z2067,Z2067⟩,⟨(R u109 Z3141 109),Z6846,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u43 Z519 43),Z4449,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1400,(R Z5122 u78 78),Z1400,Z1400⟩,⟨(R u107 Z2277 107),Z5679,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3432,(R (R Z7027 u116 116) u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3712,(R (R Z7377 u16 16) u104 104),(R u1 Z40 1)⟩,⟨Z772,Z4783,Z772,Z772⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z5267,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2523 49),Z6072,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3885,(R (R Z7688 u30 30) u94 94),(R u1 Z195 1)⟩,⟨Z1017,(R Z4916 u78 78),Z1017,Z1017⟩,⟨(R u45 Z1905 45),(R (R Z5423 u23 23) u87 87),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u60 Z2959 60),(R Z6638 u118 118),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4275 u96 96),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1317,Z5050,Z1317,Z1317⟩,⟨Z2198,(R (R Z5575 u23 23) u87 87),Z2198,Z2198⟩,⟨(R (R Z3209 u94 94) u118 118),(R (R Z6874 u116 116) u118 118),(R (R Z3209 u94 94) u118 118),(R (R Z3209 u94 94) u118 118)⟩⟩,⟨⟨(R u107 Z557 107),Z4532,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u60 Z1420 60),(R Z5146 u78 78),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2319 109),Z5719,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3467,(R (R Z7119 u30 30) u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z87,Z3764,(R (R Z7435 u30 30) u94 94),Z87⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4818 u23 23) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1769,(R (R Z5329 u23 23) u87 87),Z1769,Z1769⟩,⟨(R u113 Z2616 113),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z256,(R (R Z4066 u23 23) u87 87),(R (R Z7754 u104 104) u116 116),Z256⟩,⟨(R Z1090 u87 87),Z4965,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1962,Z5498,Z1962,Z1962⟩,⟨(R Z2996 u124 124),(R Z6768 u16 16),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4372 u23 23) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,(R Z5076 u78 78),Z1349,Z1349⟩,⟨(R u43 Z2225 43),Z5607,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3319,(R Z6930 u16 16),Z3319,Z3319⟩⟩,⟨⟨Z599,(R Z4584 u96 96),Z599,Z599⟩,⟨Z1453,(R Z5167 u78 78),Z1453,Z1453⟩,⟨(R u45 Z2335 45),(R Z5756 u96 96),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3524,(R (R Z7239 u30 30) u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z139,Z3820,(R Z7477 u104 104),Z139⟩,⟨Z926,Z4847,Z926,Z926⟩,⟨(R u107 Z1818 107),Z5354,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R Z2731 u118 118) u119 119),Z6320,(R (R Z2731 u118 118) u119 119),(R (R Z2731 u118 118) u119 119)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4140 u78 78),(R (R (R (R Z7782 u30 30) u94 94) u104 104) u116 116),(R Z295 u78 78)⟩,⟨(R u120 (R u88 Z1243 88) 120),Z4983,(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z2018,(R (R Z5526 u23 23) u87 87),Z2018,Z2018⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z6797 u30 30) u94 94),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z483,(R (R Z4399 u23 23) u87 87),Z483,Z483⟩,⟨Z1378,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1378,Z1378⟩,⟨Z2242,Z5645,Z2242,Z2242⟩,⟨Z3378,Z6994,Z3378,Z3378⟩⟩,⟨⟨Z618,Z4687,Z618,Z618⟩,⟨Z1510,Z5199,Z1510,Z1510⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5782 u96 96),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3589,(R (R Z7303 u16 16) u118 118),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3660,(R Z7360 u16 16),(R u65 Z27 65)⟩,⟨Z724,(R Z4755 u78 78),Z724,Z724⟩,⟨Z1614,Z5242,Z1614,Z1614⟩,⟨(R u113 Z2510 113),Z5976,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z182,Z3868,(R Z7562 u118 118),Z182⟩,⟨Z991,Z4897,Z991,Z991⟩,⟨Z1878,Z5395,Z1878,Z1878⟩,⟨(R u113 Z2924 113),(R (R (R Z6577 u30 30) u94 94) u104 104),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z348,Z4250,Z348,Z348⟩,⟨Z1293,(R Z5015 u96 96),Z1293,Z1293⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5554 u23 23) u87 87),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u109 Z3150 109),(R (R (R Z6851 u30 30) u94 94) u116 116),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u43 Z528 43),(R Z4474 u96 96),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1408,(R (R Z5128 u78 78) u96 96),Z1408,Z1408⟩,⟨(R u45 Z2301 45),Z5696,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3437,(R Z7034 u119 119),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R (R Z7386 u16 16) u104 104),(R u1 Z44 1)⟩,⟨Z776,Z4790,Z776,Z776⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5272 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2527 49),(R Z6086 u118 118),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3988,(R (R (R Z7701 u30 30) u94 94) u118 118),(R u65 Z225 65)⟩,⟨(R u88 Z1026 88),Z4924,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u109 Z1930 109),(R (R Z5430 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2965,Z6721,Z2965,Z2965⟩⟩,⟨⟨Z381,Z4284,Z381,Z381⟩,⟨Z1327,(R Z5060 u78 78),Z1327,Z1327⟩,⟨Z2203,(R (R Z5586 u23 23) u87 87),Z2203,Z2203⟩,⟨(R Z3235 u64 64),(R Z6881 u119 119),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z573,Z4550,Z573,Z573⟩,⟨Z1425,(R (R Z5150 u78 78) u96 96),Z1425,Z1425⟩,⟨(R u109 Z2323 109),Z5727,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3493,(R (R (R Z7140 u30 30) u94 94) u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3774,(R Z7447 u104 104),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4825 u23 23) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1774,(R (R Z5334 u23 23) u87 87),Z1774,Z1774⟩,⟨(R u60 Z2637 60),(R Z6262 u16 16),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z263,(R Z4081 u96 96),(R (R Z7759 u116 116) u118 118),Z263⟩,⟨Z1095,(R (R (R Z4969 u23 23) u87 87) u96 96),Z1095,Z1095⟩,⟨Z1968,(R (R (R Z5511 u23 23) u87 87) u96 96),Z1968,Z1968⟩,⟨(R u60 (R u43 Z3002 43) 60),(R (R Z6774 u16 16) u116 116),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨Z459,(R (R Z4378 u23 23) u87 87),Z459,Z459⟩,⟨(R Z1356 u94 94),(R Z5080 u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2229 107),(R Z5611 u96 96),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3324,(R Z6941 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z605,Z4596,Z605,Z605⟩,⟨(R (R Z1465 u96 96) u124 124),(R Z5173 u78 78),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u45 Z2339 45),(R Z5762 u96 96),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3557,(R Z7251 u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z152,Z3830,(R (R Z7492 u30 30) u94 94),Z152⟩,⟨Z932,Z4857,Z932,Z932⟩,⟨(R u107 Z1830 107),(R Z5363 u96 96),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2755 u56 56),(R (R Z6366 u30 30) u94 94),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4149 u78 78) u96 96),(R (R (R (R Z7787 u30 30) u94 94) u116 116) u118 118),(R Z299 u78 78)⟩,⟨Z1255,Z4990,Z1255,Z1255⟩,⟨(R (R Z2046 u104 104) u119 119),(R (R (R Z5532 u23 23) u87 87) u96 96),(R (R Z2046 u104 104) u119 119),(R (R Z2046 u104 104) u119 119)⟩,⟨(R (R u60 Z3078 60) u64 64),Z6808,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z495,(R (R Z4403 u23 23) u87 87),Z495,Z495⟩,⟨Z1387,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1387,Z1387⟩,⟨(R u43 Z2246 43),Z5654,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3392,(R Z6998 u119 119),Z3392,Z3392⟩⟩,⟨⟨(R u45 Z628 45),Z4704,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1516 u94 94),Z5213,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2435,Z5802,Z2435,Z2435⟩,⟨Z3613,(R Z7313 u16 16),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3618,(R Z7324 u16 16),(R u1 Z8 1)⟩,⟨(R u109 Z659 109),(R (R Z4737 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1575,(R (R (R Z5225 u23 23) u87 87) u96 96),Z1575,Z1575⟩,⟨(R (R Z2460 u16 16) u64 64),Z5816,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z164,Z3847,(R Z7525 u104 104),Z164⟩,⟨(R Z959 u23 23),(R Z4862 u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1847,(R Z5375 u96 96),Z1847,Z1847⟩,⟨Z2801,(R (R Z6416 u30 30) u94 94),Z2801,Z2801⟩⟩,⟨⟨Z315,(R Z4160 u78 78),(R Z7798 u116 116),Z315⟩,⟨Z1276,Z5000,Z1276,Z1276⟩,⟨Z2053,(R (R Z5540 u23 23) u87 87),Z2053,Z2053⟩,⟨(R u45 Z3115 45),(R Z6834 u116 116),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4416 u23 23) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1392,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1392,Z1392⟩,⟨(R u43 Z2251 43),(R Z5665 u96 96),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3399,(R (R (R Z7005 u30 30) u94 94) u118 118),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,(R (R (R (R Z7366 u16 16) u30 30) u94 94) u118 118),(R u65 Z32 65)⟩,⟨Z752,(R Z4760 u78 78),Z752,Z752⟩,⟨(R (R Z1622 u87 87) u96 96),Z5252,(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u113 Z2515 113),Z6032,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z188,Z3878,(R (R (R Z7600 u30 30) u94 94) u116 116),Z188⟩,⟨Z999,(R (R (R Z4907 u23 23) u78 78) u87 87),Z999,Z999⟩,⟨(R (R Z1888 u104 104) u116 116),Z5410,(R (R Z1888 u104 104) u116 116),(R (R Z1888 u104 104) u116 116)⟩,⟨Z2942,(R (R (R Z6586 u30 30) u94 94) u118 118),Z2942,Z2942⟩⟩,⟨⟨Z353,Z4261,Z353,Z353⟩,⟨Z1306,Z5024,Z1306,Z1306⟩,⟨Z2155,(R (R Z5564 u23 23) u87 87),Z2155,Z2155⟩,⟨(R Z3179 u64 64),(R Z6857 u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4495,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1413,(R Z5136 u78 78),Z1413,Z1413⟩,⟨(R u45 Z2311 45),(R Z5708 u96 96),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3455,(R Z7060 u16 16),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R (R Z7402 u30 30) u94 94),(R u65 Z65 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R Z4799 u23 23) u87 87),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1745,Z5301,Z1745,Z1745⟩,⟨(R u113 Z2557 113),(R (R Z6134 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4009 u96 96),(R (R (R Z7736 u30 30) u94 94) u116 116),(R u65 Z233 65)⟩,⟨(R Z1065 u23 23),Z4939,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1946,Z5476,Z1946,Z1946⟩,⟨Z2989,(R Z6732 u16 16),Z2989,Z2989⟩⟩,⟨⟨Z390,Z4312,Z390,Z390⟩,⟨Z1336,(R Z5065 u78 78),Z1336,Z1336⟩,⟨(R u43 Z2213 43),Z5593,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3263 u119 119),(R (R Z6908 u30 30) u94 94),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨Z589,(R Z4560 u96 96),Z589,Z589⟩,⟨(R u60 Z1431 60),(R Z5157 u78 78),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2328 109),Z5742,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3501,(R Z7178 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R (R (R Z7455 u30 30) u94 94) u104 104),(R u65 Z117 65)⟩,⟨Z905,Z4833,Z905,Z905⟩,⟨Z1780,Z5343,Z1780,Z1780⟩,⟨Z2681,(R (R Z6284 u16 16) u119 119),Z2681,Z2681⟩⟩,⟨⟨Z273,Z4104,(R (R (R Z7770 u30 30) u94 94) u104 104),Z273⟩,⟨(R u88 Z1122 88),(R (R Z4974 u23 23) u87 87),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R (R Z1992 u104 104) u118 118),(R (R Z5519 u23 23) u87 87),(R (R Z1992 u104 104) u118 118),(R (R Z1992 u104 104) u118 118)⟩,⟨(R u107 Z3041 107),(R (R Z6784 u30 30) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z471,(R (R (R Z4383 u23 23) u87 87) u96 96),Z471,Z471⟩,⟨Z1362,(R Z5087 u78 78),Z1362,Z1362⟩,⟨(R u107 Z2235 107),Z5619,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3339,Z6957,Z3339,Z3339⟩⟩,⟨⟨Z611,Z4628,Z611,Z611⟩,⟨(R Z1491 u30 30),(R Z5182 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2361 109),(R Z5769 u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3569,(R (R Z7263 u30 30) u94 94),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R (R Z7349 u16 16) u118 118),(R u65 Z20 65)⟩,⟨(R Z665 u78 78),(R Z4741 u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1582,(R (R Z5230 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u49 Z2491 49),Z5852,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z172,Z3859,(R (R (R Z7535 u30 30) u94 94) u118 118),Z172⟩,⟨Z972,Z4868,Z972,Z972⟩,⟨Z1856,(R Z5381 u96 96),Z1856,Z1856⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z6534 u30 30) u94 94),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z330,(R Z4172 u78 78),(R (R (R Z7834 u104 104) u116 116) u119 119),Z330⟩,⟨Z1281,Z5006,Z1281,Z1281⟩,⟨Z2060,(R (R (R Z5544 u23 23) u87 87) u96 96),Z2060,Z2060⟩,⟨(R u109 Z3134 109),(R Z6843 u116 116),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4430 u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1397,(R Z5118 u78 78),Z1397,Z1397⟩,⟨(R u107 Z2272 107),(R Z5671 u96 96),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3418,(R (R Z7022 u104 104) u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,(R (R Z7372 u16 16) u116 116),(R u1 Z37 1)⟩,⟨Z758,(R (R Z4770 u23 23) u87 87),Z758,Z758⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5262,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z6066 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z192,Z3882,(R (R Z7618 u104 104) u116 116),Z192⟩,⟨Z1009,(R Z4912 u78 78),Z1009,Z1009⟩,⟨(R u45 Z1898 45),(R (R Z5420 u23 23) u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u60 Z2950 60),(R Z6616 u118 118),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z366,Z4268,Z366,Z366⟩,⟨Z1311,Z5045,Z1311,Z1311⟩,⟨Z2178,(R (R Z5570 u23 23) u87 87),Z2178,Z2178⟩,⟨(R (R Z3184 u30 30) u64 64),Z6867,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4512,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u60 Z1417 60),(R Z5140 u78 78),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2315 109),(R Z5712 u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3462,(R (R Z7073 u30 30) u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,(R Z7408 u119 119),(R u65 Z69 65)⟩,⟨(R (R Z829 u78 78) u96 96),(R (R Z4815 u23 23) u87 87),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1755,(R (R Z5313 u23 23) u87 87),Z1755,Z1755⟩,⟨(R u49 Z2576 49),(R (R Z6198 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z247,Z4044,(R Z7743 u116 116),Z247⟩,⟨Z1077,(R (R Z4952 u23 23) u87 87),Z1077,Z1077⟩,⟨Z1955,Z5489,Z1955,Z1955⟩,⟨(R Z2993 u124 124),(R Z6743 u116 116),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z401 u104 104),Z4336,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1343,(R Z5072 u78 78),Z1343,Z1343⟩,⟨(R u43 Z2222 43),Z5599,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u128 (R u120 Z3304 120) 128),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨Z593,(R Z4570 u96 96),Z593,Z593⟩,⟨Z1441,(R Z5164 u78 78),Z1441,Z1441⟩,⟨(R u45 Z2332 45),(R Z5753 u96 96),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3517,(R (R Z7193 u30 30) u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R (R Z7459 u30 30) u94 94),(R u65 Z127 65)⟩,⟨Z920,(R Z4839 u96 96),Z920,Z920⟩,⟨(R u43 Z1789 43),Z5351,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2694 49),Z6312,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z289,(R Z4126 u78 78),(R (R (R Z7776 u30 30) u94 94) u104 104),Z289⟩,⟨(R (R Z1146 u94 94) u118 118),Z4980,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z1996,(R (R Z5523 u23 23) u87 87),Z1996,Z1996⟩,⟨(R Z3047 u124 124),Z6791,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z477,(R (R Z4396 u23 23) u87 87),Z477,Z477⟩,⟨Z1372,(R Z5097 u78 78),Z1372,Z1372⟩,⟨(R u107 Z2239 107),Z5638,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3359,(R Z6986 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z615,Z4675,Z615,Z615⟩,⟨Z1506,(R (R Z5194 u23 23) u87 87),Z1506,Z1506⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5777 u96 96),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3575,(R Z7299 u16 16),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3652,(R (R Z7357 u16 16) u116 116),(R u65 Z24 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R Z4751 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1591,Z5236,Z1591,Z1591⟩,⟨(R u113 Z2507 113),Z5868,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z177,Z3863,(R (R Z7552 u104 104) u116 116),Z177⟩,⟨(R Z985 u87 87),Z4882,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1862,Z5389,Z1862,Z1862⟩,⟨(R u49 Z2902 49),(R Z6560 u119 119),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z341,(R (R Z4200 u23 23) u87 87),(R (R Z7849 u118 118) u119 119),Z341⟩,⟨Z1287,(R Z5012 u96 96),Z1287,Z1287⟩,⟨(R Z2072 u56 56),(R (R (R Z5550 u23 23) u87 87) u96 96),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u109 Z3143 109),(R (R Z6848 u30 30) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u43 Z521 43),Z4451,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1403,(R Z5125 u78 78),Z1403,Z1403⟩,⟨(R Z2294 u124 124),Z5682,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3433,(R (R Z7028 u116 116) u119 119),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,(R Z7381 u16 16),(R u1 Z41 1)⟩,⟨Z773,(R (R Z4785 u23 23) u87 87),Z773,Z773⟩,⟨Z1678,(R Z5268 u96 96),Z1678,Z1678⟩,⟨(R u49 Z2524 49),Z6076,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3886,(R Z7691 u104 104),(R u1 Z200 1)⟩,⟨Z1018,(R Z4919 u78 78),Z1018,Z1018⟩,⟨(R u109 Z1918 109),(R (R Z5425 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u60 Z2960 60),(R (R Z6658 u104 104) u118 118),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4276 u96 96),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1321,Z5056,Z1321,Z1321⟩,⟨Z2200,(R (R Z5576 u23 23) u87 87),Z2200,Z2200⟩,⟨Z3211,(R (R Z6875 u116 116) u119 119),Z3211,Z3211⟩⟩,⟨⟨(R u107 Z558 107),Z4534,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u60 Z1422 60),(R Z5147 u78 78),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2320 109),Z5720,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3488,(R (R Z7128 u30 30) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3765,(R Z7438 u104 104),Z88⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4820 u23 23) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1770,(R (R (R Z5330 u23 23) u87 87) u96 96),Z1770,Z1770⟩,⟨(R u113 Z2617 113),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z258,(R (R Z4068 u23 23) u87 87),(R (R Z7755 u104 104) u118 118),Z258⟩,⟨(R Z1091 u87 87),(R (R Z4966 u23 23) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1964,Z5502,Z1964,Z1964⟩,⟨Z2997,(R Z6769 u16 16),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4374 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1353,(R Z5077 u78 78),Z1353,Z1353⟩,⟨(R u107 Z2226 107),(R Z5608 u96 96),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3321,Z6936,Z3321,Z3321⟩⟩,⟨⟨Z602,(R Z4586 u96 96),Z602,Z602⟩,⟨(R (R Z1461 u96 96) u124 124),(R Z5170 u78 78),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u45 Z2336 45),(R Z5759 u96 96),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3525,(R Z7242 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,Z3821,(R (R Z7479 u116 116) u118 118),Z141⟩,⟨Z927,Z4848,Z927,Z927⟩,⟨(R u107 Z1819 107),Z5358,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2743,(R Z6332 u116 116),Z2743,Z2743⟩⟩,⟨⟨Z296,(R Z4142 u78 78),(R (R (R (R Z7783 u30 30) u94 94) u104 104) u118 118),Z296⟩,⟨(R u120 (R u88 Z1246 88) 120),Z4985,(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨Z2035,(R (R Z5527 u23 23) u87 87),Z2035,Z2035⟩,⟨(R (R u60 Z3075 60) u64 64),Z6798,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z484,(R (R Z4400 u23 23) u87 87),Z484,Z484⟩,⟨Z1383,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1383,Z1383⟩,⟨(R u43 Z2243 43),Z5646,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3385,(R Z6995 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u45 Z622 45),Z4692,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1513 u94 94),Z5206,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5788 u96 96),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3591,(R Z7310 u16 16),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R (R (R Z7362 u16 16) u30 30) u94 94),(R u65 Z28 65)⟩,⟨(R Z746 u16 16),(R Z4756 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1617,Z5245,Z1617,Z1617⟩,⟨(R u113 Z2511 113),(R (R Z5994 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z184,Z3873,(R (R Z7588 u30 30) u94 94),Z184⟩,⟨Z992,Z4903,Z992,Z992⟩,⟨(R (R Z1884 u104 104) u116 116),Z5396,(R (R Z1884 u104 104) u116 116),(R (R Z1884 u104 104) u116 116)⟩,⟨(R u113 Z2928 113),(R (R (R Z6578 u30 30) u94 94) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4251,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1301,(R Z5016 u96 96),Z1301,Z1301⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5557 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u109 Z3151 109),(R (R (R Z6852 u30 30) u94 94) u118 118),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4476 u96 96),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1409,(R Z5129 u78 78),Z1409,Z1409⟩,⟨(R u45 Z2307 45),Z5697,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3439,(R Z7053 u16 16),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R (R (R Z7388 u16 16) u116 116) u118 118),(R u1 Z45 1)⟩,⟨Z808,Z4791,Z808,Z808⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5275 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6088 u118 118),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3993 u23 23) u87 87),(R (R Z7703 u30 30) u94 94),(R u65 Z226 65)⟩,⟨(R u88 Z1027 88),Z4926,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u109 Z1931 109),Z5449,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2971,(R (R Z6722 u30 30) u94 94),Z2971,Z2971⟩⟩,⟨⟨(R u88 Z382 88),Z4289,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1329 u30 30),(R Z5061 u78 78),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2204,(R Z5588 u96 96),Z2204,Z2204⟩,⟨(R Z3236 u64 64),(R Z6885 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z579,Z4552,Z579,Z579⟩,⟨(R u60 Z1426 60),(R (R Z5151 u78 78) u96 96),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2324 109),Z5730,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3495,(R (R (R Z7141 u30 30) u94 94) u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,(R Z7448 u116 116),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4826,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1775,(R (R Z5335 u23 23) u87 87),Z1775,Z1775⟩,⟨(R u60 Z2642 60),(R Z6264 u16 16),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z267,(R Z4083 u96 96),(R Z7761 u116 116),Z267⟩,⟨Z1101,(R (R Z4970 u23 23) u87 87),Z1101,Z1101⟩,⟨Z1976,(R (R Z5512 u23 23) u87 87),Z1976,Z1976⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z6775 u16 16) u118 118),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z460,(R (R Z4379 u23 23) u87 87),Z460,Z460⟩,⟨Z1357,(R Z5081 u78 78),Z1357,Z1357⟩,⟨(R u107 Z2230 107),(R Z5612 u96 96),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3325,Z6944,Z3325,Z3325⟩⟩,⟨⟨Z606,Z4616,Z606,Z606⟩,⟨Z1466,(R Z5176 u78 78),Z1466,Z1466⟩,⟨(R u109 Z2356 109),(R Z5763 u96 96),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3559,Z7255,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z158,Z3835,(R (R Z7513 u30 30) u94 94),Z158⟩,⟨Z933,Z4858,Z933,Z933⟩,⟨Z1833,Z5368,Z1833,Z1833⟩,⟨(R Z2756 u56 56),(R (R Z6368 u30 30) u94 94),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z300,(R (R Z4150 u78 78) u96 96),(R (R (R (R Z7788 u30 30) u94 94) u116 116) u119 119),Z300⟩,⟨Z1257,(R Z4992 u96 96),Z1257,Z1257⟩,⟨(R (R Z2047 u104 104) u119 119),(R (R Z5533 u23 23) u87 87),(R (R Z2047 u104 104) u119 119),(R (R Z2047 u104 104) u119 119)⟩,⟨Z3105,(R (R Z6809 u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z499,(R (R Z4404 u23 23) u87 87),Z499,Z499⟩,⟨Z1388,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1388,Z1388⟩,⟨(R u43 Z2247 43),Z5658,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3393,Z6999,Z3393,Z3393⟩⟩,⟨⟨(R u45 Z631 45),Z4708,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1517 u94 94),Z5221,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R Z2456 u64 64),Z5805,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3614,(R (R Z7314 u16 16) u104 104),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R (R Z7328 u16 16) u118 118),(R u1 Z12 1)⟩,⟨(R u109 Z660 109),Z4738,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1576,(R (R Z5226 u23 23) u87 87),Z1576,Z1576⟩,⟨(R u128 Z2477 128),Z5830,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z165,Z3848,(R Z7526 u116 116),Z165⟩,⟨Z960,(R Z4863 u96 96),Z960,Z960⟩,⟨Z1849,(R Z5376 u96 96),Z1849,Z1849⟩,⟨Z2804,Z6420,Z2804,Z2804⟩⟩,⟨⟨(R Z321 u23 23),(R Z4166 u78 78),(R (R Z7803 u104 104) u116 116),(R Z321 u23 23)⟩,⟨Z1278,Z5001,Z1278,Z1278⟩,⟨Z2054,(R (R Z5541 u23 23) u87 87),Z2054,Z2054⟩,⟨(R u45 Z3117 45),(R (R Z6839 u30 30) u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4418 u23 23) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1393,(R Z5115 u78 78),Z1393,Z1393⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z5666 u96 96),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3412,(R (R (R Z7006 u30 30) u94 94) u119 119),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,(R (R (R (R Z7367 u16 16) u30 30) u94 94) u119 119),(R u65 Z34 65)⟩,⟨Z753,(R Z4761 u78 78),Z753,Z753⟩,⟨(R (R Z1623 u87 87) u96 96),Z5253,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u113 Z2516 113),(R Z6038 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z189,Z3879,(R (R (R Z7601 u30 30) u94 94) u118 118),Z189⟩,⟨Z1003,(R Z4908 u78 78),Z1003,Z1003⟩,⟨(R (R Z1889 u104 104) u116 116),Z5411,(R (R Z1889 u104 104) u116 116),(R (R Z1889 u104 104) u116 116)⟩,⟨Z2946,(R (R (R Z6588 u30 30) u94 94) u118 118),Z2946,Z2946⟩⟩,⟨⟨Z354,Z4262,Z354,Z354⟩,⟨Z1307,Z5027,Z1307,Z1307⟩,⟨Z2175,(R (R Z5565 u23 23) u87 87),Z2175,Z2175⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6858 u116 116),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4496,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1414,(R Z5137 u78 78),Z1414,Z1414⟩,⟨(R u45 Z2312 45),(R Z5709 u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3456,(R (R Z7063 u16 16) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,Z7403,(R u65 Z66 65)⟩,⟨(R (R Z826 u78 78) u96 96),Z4812,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1748,Z5302,Z1748,Z1748⟩,⟨(R u113 Z2558 113),Z6140,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4010 u96 96),(R (R (R Z7737 u30 30) u94 94) u118 118),(R u65 Z237 65)⟩,⟨Z1067,Z4940,Z1067,Z1067⟩,⟨Z1949,Z5481,Z1949,Z1949⟩,⟨Z2990,Z6733,Z2990,Z2990⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4314 u23 23) u87 87),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1337,(R Z5067 u78 78),Z1337,Z1337⟩,⟨(R u43 Z2214 43),Z5596,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 (R u120 Z3292 120) 128),(R Z6917 u16 16),(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4562 u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1432 60),(R Z5159 u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2329,Z5745,Z2329,Z2329⟩,⟨Z3505,(R (R (R Z7179 u16 16) u30 30) u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R (R (R Z7456 u30 30) u94 94) u116 116),(R u65 Z118 65)⟩,⟨Z906,Z4836,Z906,Z906⟩,⟨Z1781,Z5344,Z1781,Z1781⟩,⟨(R u49 Z2682 49),(R Z6286 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z277,Z4116,(R (R (R Z7772 u30 30) u94 94) u118 118),Z277⟩,⟨(R u88 Z1124 88),(R (R Z4977 u23 23) u87 87),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R (R Z1993 u104 104) u118 118),(R (R Z5520 u23 23) u87 87),(R (R Z1993 u104 104) u118 118),(R (R Z1993 u104 104) u118 118)⟩,⟨(R u107 Z3042 107),Z6785,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z472,(R (R (R Z4384 u23 23) u87 87) u96 96),Z472,Z472⟩,⟨Z1365,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1365,Z1365⟩,⟨(R u107 Z2236 107),Z5620,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3351,Z6961,Z3351,Z3351⟩⟩,⟨⟨Z612,Z4644,Z612,Z612⟩,⟨Z1503,(R Z5185 u78 78),Z1503,Z1503⟩,⟨(R u109 Z2363 109),(R Z5772 u96 96),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3570,(R Z7293 u16 16),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R (R (R Z7353 u16 16) u30 30) u94 94),(R u65 Z21 65)⟩,⟨(R (R Z692 u16 16) u30 30),Z4746,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1584,(R (R Z5233 u23 23) u87 87),Z1584,Z1584⟩,⟨(R u49 Z2495 49),Z5855,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z174,Z3860,(R (R (R Z7536 u30 30) u94 94) u119 119),Z174⟩,⟨Z982,Z4874,Z982,Z982⟩,⟨Z1858,Z5382,Z1858,Z1858⟩,⟨(R (R Z2811 u23 23) u56 56),(R (R Z6536 u30 30) u94 94),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z331,(R Z4184 u78 78),(R (R Z7838 u104 104) u118 118),Z331⟩,⟨Z1283,Z5007,Z1283,Z1283⟩,⟨Z2062,(R (R (R Z5545 u23 23) u87 87) u96 96),Z2062,Z2062⟩,⟨(R u109 Z3137 109),(R Z6844 u118 118),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z512,(R Z4432 u96 96),Z512,Z512⟩,⟨Z1398,(R Z5119 u78 78),Z1398,Z1398⟩,⟨(R u107 Z2273 107),Z5672,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3420,(R (R Z7024 u104 104) u119 119),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R (R Z7373 u16 16) u118 118),(R u1 Z38 1)⟩,⟨Z762,Z4771,Z762,Z762⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z5263,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z6068 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z193,Z3883,(R Z7621 u104 104),Z193⟩,⟨(R Z1015 u24 24),(R Z4913 u78 78),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u45 Z1899 45),(R (R (R Z5421 u23 23) u87 87) u96 96),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u60 Z2957 60),(R Z6620 u119 119),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4273 u96 96),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1315,Z5046,Z1315,Z1315⟩,⟨Z2195,(R (R Z5571 u23 23) u87 87),Z2195,Z2195⟩,⟨(R u128 Z3185 128),(R (R Z6869 u104 104) u116 116),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4514 u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1418,(R Z5142 u78 78),Z1418,Z1418⟩,⟨(R u109 Z2316 109),(R Z5715 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3463,(R (R Z7086 u30 30) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,Z7413,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4816 u23 23) u87 87) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,(R (R Z5327 u23 23) u87 87),Z1756,Z1756⟩,⟨(R u49 Z2579 49),(R Z6236 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z249,Z4048,(R Z7748 u104 104),Z249⟩,⟨Z1088,Z4953,Z1088,Z1088⟩,⟨Z1956,Z5493,Z1956,Z1956⟩,⟨(R Z2994 u124 124),(R (R Z6755 u30 30) u94 94),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z406,Z4348,Z406,Z406⟩,⟨Z1347,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1347,Z1347⟩,⟨(R u43 Z2223 43),Z5603,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u128 (R (R Z3313 u96 96) u124 124) 128),(R (R Z6926 u16 16) u104 104),(R u128 (R (R Z3313 u96 96) u124 124) 128),(R u128 (R (R Z3313 u96 96) u124 124) 128)⟩⟩,⟨⟨Z596,(R Z4572 u96 96),Z596,Z596⟩,⟨Z1442,(R Z5165 u78 78),Z1442,Z1442⟩,⟨(R u45 Z2333 45),(R Z5754 u96 96),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3519,(R Z7196 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,(R Z7463 u116 116),(R u65 Z128 65)⟩,⟨Z923,Z4841,Z923,Z923⟩,⟨(R u43 Z1802 43),Z5352,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2725 113),(R (R Z6314 u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z292,(R (R (R Z4134 u23 23) u78 78) u87 87),(R (R (R Z7777 u30 30) u94 94) u116 116),Z292⟩,⟨(R u88 Z1239 88),(R Z4981 u96 96),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2006,(R (R Z5524 u23 23) u87 87),Z2006,Z2006⟩,⟨(R u60 Z3067 60),Z6795,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z478,(R (R Z4397 u23 23) u87 87),Z478,Z478⟩,⟨Z1373,(R Z5101 u78 78),Z1373,Z1373⟩,⟨(R u107 Z2240 107),Z5641,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3373,(R Z6987 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z616,Z4676,Z616,Z616⟩,⟨Z1507,Z5195,Z1507,Z1507⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5778 u96 96),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3578,(R (R Z7301 u16 16) u104 104),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,(R (R Z7358 u16 16) u118 118),(R u65 Z25 65)⟩,⟨(R Z696 u30 30),(R Z4752 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1610,(R Z5237 u96 96),Z1610,Z1610⟩,⟨(R u113 Z2508 113),(R Z5968 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z178,Z3864,(R Z7555 u104 104),Z178⟩,⟨(R Z988 u87 87),Z4892,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1863,Z5391,Z1863,Z1863⟩,⟨Z2916,(R (R Z6572 u30 30) u94 94),Z2916,Z2916⟩⟩,⟨⟨Z344,Z4236,Z344,Z344⟩,⟨Z1290,(R Z5013 u96 96),Z1290,Z1290⟩,⟨(R Z2075 u56 56),(R (R Z5552 u23 23) u87 87),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u109 Z3145 109),(R (R Z6849 u30 30) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u43 Z522 43),Z4452,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1404,(R Z5126 u78 78),Z1404,Z1404⟩,⟨(R u45 Z2299 45),Z5686,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3434,(R Z7029 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R (R (R Z7383 u16 16) u104 104) u116 116),(R u1 Z42 1)⟩,⟨Z774,Z4787,Z774,Z774⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5269 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6080 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3970,(R (R Z7697 u30 30) u94 94),(R u1 Z206 1)⟩,⟨(R u88 Z1020 88),(R Z4920 u78 78),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u109 Z1924 109),(R (R Z5426 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u60 Z2961 60),(R (R Z6676 u116 116) u118 118),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4281,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1322,(R Z5057 u78 78),Z1322,Z1322⟩,⟨Z2201,(R (R Z5579 u23 23) u87 87),Z2201,Z2201⟩,⟨(R Z3232 u64 64),(R Z6876 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z565,Z4536,Z565,Z565⟩,⟨(R u60 Z1423 60),(R (R Z5148 u78 78) u96 96),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2321 109),Z5723,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3489,(R Z7131 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3771,(R (R Z7444 u30 30) u94 94),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4821 u23 23) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1771,(R (R Z5331 u23 23) u87 87),Z1771,Z1771⟩,⟨(R (R Z2626 u116 116) u119 119),(R (R (R Z6259 u16 16) u30 30) u94 94),(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩⟩,⟨⟨Z261,Z4076,(R (R Z7756 u104 104) u119 119),Z261⟩,⟨Z1093,(R (R Z4967 u23 23) u87 87),Z1093,Z1093⟩,⟨Z1965,(R (R Z5509 u23 23) u87 87),Z1965,Z1965⟩,⟨(R Z2998 u124 124),(R (R (R Z6770 u16 16) u30 30) u94 94),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4376 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1354 u94 94),(R (R Z5078 u78 78) u96 96),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2227 107),(R Z5609 u96 96),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3322,(R (R Z6937 u30 30) u94 94),Z3322,Z3322⟩⟩,⟨⟨Z603,(R Z4588 u96 96),Z603,Z603⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5171 u78 78),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u45 Z2337 45),(R Z5760 u96 96),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3553,(R (R Z7248 u30 30) u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z146,Z3823,(R (R Z7480 u116 116) u119 119),Z146⟩,⟨Z930,(R Z4849 u96 96),Z930,Z930⟩,⟨(R u107 Z1827 107),Z5361,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2752,(R Z6336 u118 118),Z2752,Z2752⟩⟩,⟨⟨(R Z297 u78 78),(R Z4144 u78 78),(R (R (R (R Z7784 u30 30) u94 94) u104 104) u119 119),(R Z297 u78 78)⟩,⟨(R (R u88 (R Z1248 u87 87) 88) u96 96),Z4986,(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R u88 (R Z1248 u87 87) 88) u96 96)⟩,⟨(R (R Z2043 u104 104) u119 119),(R (R Z5530 u23 23) u87 87),(R (R Z2043 u104 104) u119 119),(R (R Z2043 u104 104) u119 119)⟩,⟨(R u60 Z3076 60),(R Z6801 u116 116),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z488,(R (R Z4401 u23 23) u87 87),Z488,Z488⟩,⟨Z1384,(R (R (R (R Z5105 u23 23) u78 78) u87 87) u96 96),Z1384,Z1384⟩,⟨(R u43 Z2244 43),Z5652,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3388,(R Z6996 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u45 Z625 45),Z4701,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1514 u94 94),Z5207,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5790,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3593,(R (R (R Z7311 u16 16) u30 30) u94 94),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3674,(R (R (R Z7363 u16 16) u30 30) u94 94),(R u65 Z29 65)⟩,⟨(R Z747 u16 16),(R Z4757 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1619 u87 87) u96 96),Z5246,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u113 Z2512 113),(R (R Z5996 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z185,Z3874,(R Z7593 u118 118),Z185⟩,⟨Z993,(R Z4904 u78 78),Z993,Z993⟩,⟨(R Z1885 u104 104),Z5398,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u113 Z2930 113),(R (R (R Z6580 u30 30) u94 94) u104 104),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4252,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1302,(R Z5019 u96 96),Z1302,Z1302⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5558 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3153,(R (R (R Z6853 u30 30) u94 94) u119 119),Z3153,Z3153⟩⟩,⟨⟨(R u43 Z531 43),Z4484,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1410,(R Z5130 u78 78),Z1410,Z1410⟩,⟨(R u45 Z2308 45),Z5700,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3451,(R Z7054 u16 16),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R (R Z7390 u16 16) u116 116),(R u65 Z62 65)⟩,⟨Z810,Z4792,Z810,Z810⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5276 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6092 u119 119),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3996 u23 23) u87 87),(R (R Z7733 u30 30) u94 94),(R u65 Z227 65)⟩,⟨Z1029,Z4932,Z1029,Z1029⟩,⟨(R u109 Z1936 109),Z5459,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2978,(R Z6725 u104 104),Z2978,Z2978⟩⟩,⟨⟨Z384,Z4291,Z384,Z384⟩,⟨(R Z1330 u30 30),(R Z5062 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2205,Z5589,Z2205,Z2205⟩,⟨(R u128 Z3238 128),(R (R Z6892 u30 30) u94 94),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4554 u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1428 60),(R (R Z5152 u78 78) u96 96),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2325 109),Z5733,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3496,(R (R (R Z7142 u30 30) u94 94) u119 119),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3794,(R Z7449 u118 118),(R u1 Z101 1)⟩,⟨Z883,(R Z4828 u96 96),Z883,Z883⟩,⟨Z1776,(R (R Z5338 u23 23) u87 87),Z1776,Z1776⟩,⟨(R u60 Z2643 60),(R (R Z6269 u16 16) u104 104),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z269,(R Z4084 u96 96),(R (R Z7763 u118 118) u119 119),Z269⟩,⟨Z1102,(R (R Z4971 u23 23) u87 87),Z1102,Z1102⟩,⟨Z1987,(R (R Z5513 u23 23) u87 87),Z1987,Z1987⟩,⟨(R u60 (R u43 Z3009 43) 60),(R Z6777 u16 16),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨Z465,(R (R Z4380 u23 23) u87 87),Z465,Z465⟩,⟨(R Z1358 u94 94),(R Z5082 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2232 107),(R Z5615 u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3326,Z6949,Z3326,Z3326⟩⟩,⟨⟨Z608,Z4620,Z608,Z608⟩,⟨Z1477,(R Z5177 u78 78),Z1477,Z1477⟩,⟨(R u109 Z2357 109),(R Z5766 u96 96),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3560,(R (R Z7258 u30 30) u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z159,Z3837,(R Z7517 u116 116),Z159⟩,⟨Z934,(R Z4859 u96 96),Z934,Z934⟩,⟨Z1837,Z5372,Z1837,Z1837⟩,⟨(R Z2757 u56 56),(R Z6384 u116 116),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z302,(R (R Z4151 u78 78) u96 96),(R (R (R (R Z7791 u30 30) u94 94) u118 118) u119 119),Z302⟩,⟨Z1261,Z4993,Z1261,Z1261⟩,⟨(R Z2048 u119 119),(R (R Z5534 u23 23) u87 87),(R Z2048 u119 119),(R Z2048 u119 119)⟩,⟨(R u45 Z3108 45),Z6816,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z500,(R (R Z4413 u23 23) u87 87),Z500,Z500⟩,⟨Z1389,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1389,Z1389⟩,⟨(R u60 (R u43 Z2248 43) 60),Z5662,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3394,(R (R Z7001 u30 30) u94 94),Z3394,Z3394⟩⟩,⟨⟨(R u45 Z633 45),Z4732,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1518,(R (R Z5222 u23 23) u87 87),Z1518,Z1518⟩,⟨(R Z2457 u16 16),Z5806,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3615,(R (R Z7315 u16 16) u116 116),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41193 ok41193)
