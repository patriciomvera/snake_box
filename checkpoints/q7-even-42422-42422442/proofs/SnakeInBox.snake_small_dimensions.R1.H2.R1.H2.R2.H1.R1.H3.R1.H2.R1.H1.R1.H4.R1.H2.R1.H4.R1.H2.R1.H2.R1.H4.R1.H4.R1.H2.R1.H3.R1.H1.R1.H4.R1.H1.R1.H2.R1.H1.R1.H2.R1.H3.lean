import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s35804 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 8707746011679214305340) (lf 57349)) (node (lf 15503515783) (lf 1008913531129298998) (lf 15503515783) (lf 15503515783)) (node (lf 12819325087) (lf 8855392013067104190508) (lf 12819325087) (lf 12819325087)) (node (lf 778271) (lf 114360215797796) (lf 778271) (lf 778271))) (node (node (lf 92918464454791) (lf 3506497) (lf 92918464454791) (lf 92918464454791)) (node (lf 33538393350187) (lf 113259361976336) (lf 33538393350187) (lf 33538393350187)) (node (lf 57729259986953) (lf 7822320309438543102010) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 129754989428796) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956873) (lf 3457393) (lf 9731956873) (lf 9731956873)) (node (lf 11216124835161333661736) (lf 8264961083723387158552) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 44535523156041) (lf 1098994319367241776) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194343) (lf 7231970443788607258660) (lf 16175194343) (lf 16175194343))) (node (node (lf 7969822186296669536392) (lf 954870333990141982) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524279136297) (lf 8855364983772758523934) (lf 66524279136297) (lf 66524279136297)) (node (lf 974919) (lf 1153022668803866632) (lf 974919) (lf 974919)) (node (lf 16443654356) (lf 7010591507102250238000) (lf 16443654356) (lf 16443654356)))) (node (node (node (lf 1335443) (lf 3178773) (lf 8707746012778725933118) (lf 1335443)) (node (lf 57727649128485) (lf 1080971125838446656) (lf 57727649128485) (lf 57727649128485)) (node (lf 1441187618913452080) (lf 116560715481146) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 942183) (lf 130853024677926) (lf 942183) (lf 942183))) (node (node (lf 7379454313395251101828) (lf 3391821) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103915728511141) (lf 7379562399781945344016) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311039013061) (lf 1080969471202000960) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807751456828358694338600) (lf 129756331606096) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607917) (lf 927825094175735832) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192777) (lf 78074452492296) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 6936741474914936373286) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12684845205) (lf 107213658980392) (lf 12684845205) (lf 12684845205)) (node (lf 1531963) (lf 7379517376979811090472) (lf 1531963) (lf 1531963)) (node (lf 6510288981) (lf 1153055654153191432) (lf 6510288981) (lf 6510288981)) (node (lf 66528306077785) (lf 7674728336952530599984) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1613957) (lf 3522847) (lf 8707908145663846449220) (lf 1613957)) (node (lf 128104447402121) (lf 1008922877850550356) (lf 128104447402121) (lf 128104447402121)) (node (lf 1153027620096901296) (lf 13422755912) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990819) (lf 101166881374256) (lf 1990819) (lf 1990819))) (node (node (lf 1417355) (lf 3490133) (lf 1417355) (lf 1417355)) (node (lf 16040468647) (lf 1080943083460100112) (lf 16040468647) (lf 16040468647)) (node (lf 5302231115) (lf 1080987063388209228) (lf 5302231115) (lf 5302231115)) (node (lf 7315742795) (lf 6789149506826970382372) (lf 7315742795) (lf 7315742795))) (node (node (lf 3691192343) (lf 900827137522073616) (lf 3691192343) (lf 3691192343)) (node (lf 1089973376418857106) (lf 774706002426953758) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1008921229322158224) (lf 17180983304) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303419347177) (lf 6567833617236861780010) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 855771350710796430) (lf 13087719478) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9224227824150620029082) (lf 1080956277062467624) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761931) (lf 8781496933888400261134) (lf 761931) (lf 761931)) (node (lf 7852630077) (lf 8707718984583891894322) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 13355835527) (lf 3326251) (lf 1153055660595642472) (lf 13355835527)) (node (lf 1400875) (lf 92368640737296) (lf 1400875) (lf 1400875)) (node (lf 125907571875973) (lf 7379535399074901999670) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241477) (lf 130853829984306) (lf 15638241477) (lf 15638241477))) (node (node (lf 13892722831) (lf 3162467) (lf 13892722831) (lf 13892722831)) (node (lf 1071953479747289230) (lf 6715389545532692463640) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100949364644900102929465414) (lf 14161428530) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722466349) (lf 6567833613938326896676) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 31337759285257) (lf 878307490654584856) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802505339063) (lf 8855256897381701435422) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632852) (lf 8707610875103090622472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679219) (lf 1153024870108856362) (lf 7852679219) (lf 7852679219))) (node (node (lf 774711505958748292) (lf 15033172003) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738356244511) (lf 131952938975276) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056395) (lf 130851816718356) (lf 2056395) (lf 2056395)) (node (lf 140754267521214) (lf 9002866893062316474424) (lf 140754267521214) (lf 140754267521214))))) (node (node (node (node (lf 1106053) (lf 3227913) (lf 8707800054874742849596) (lf 1106053)) (node (lf 26940786663461) (lf 900822190994817082) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564855) (lf 105565330604086) (lf 1564855) (lf 1564855)) (node (lf 1585320401457348696) (lf 134151425392676) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110512261111943) (lf 3195205) (lf 110512261111943) (lf 110512261111943)) (node (lf 59927477723179) (lf 9664659472) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729796874249) (lf 1008908577555447866) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 114361960628286) (lf 15503777959) (lf 15503777959))) (node (node (lf 11879456905) (lf 3342709) (lf 11879456905) (lf 11879456905)) (node (lf 12953460909) (lf 7822257240352062128152) (lf 12953460909) (lf 12953460909)) (node (lf 53331750412361) (lf 1044951124778221630) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943823) (lf 8781496945983028166692) (lf 16040943823) (lf 16040943823))) (node (node (lf 2080595987) (lf 107212987891742) (lf 2080595987) (lf 2080595987)) (node (lf 66524816023577) (lf 774711502937882664) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777875) (lf 8707709954294892953608) (lf 1777875) (lf 1777875)) (node (lf 2023543) (lf 7010609521500759752752) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409359877) (lf 3326229) (lf 1153035866567475262) (lf 1409359877)) (node (lf 31339370061833) (lf 954873083104755784) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115691389105) (lf 109964048269376) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925349) (lf 97867943788586) (lf 1925349) (lf 1925349))) (node (node (lf 2885804043) (lf 3539277) (lf 2885804043) (lf 2885804043)) (node (lf 130304812916909) (lf 864770301345923088) (lf 130304812916909) (lf 130304812916909)) (node (lf 128106595131529) (lf 1080969471739166784) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608430249) (lf 129757942218856) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1243006692703223812) (lf 3506557) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 132504104607889) (lf 1008889887468552216) (lf 132504104607889) (lf 132504104607889)) (node (lf 101553901283135817486237712) (lf 91268592222216) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992464) (lf 7674638259462424887334) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1810621) (lf 13087637548) (lf 1810621) (lf 1810621)) (node (lf 33539064487979) (lf 8264979106917989695528) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288969) (lf 93468018163726) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543863466033208) (lf 8781587024572645507120) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1105927) (lf 3260709) (lf 8707908152260916215888) (lf 1105927)) (node (lf 101716168319113) (lf 123158389522528) (lf 101716168319113) (lf 101716168319113)) (node (lf 1614019) (lf 16107044940) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 114361021104176) (lf 7315726437) (lf 7315726437))) (node (node (lf 1417349) (lf 3490135) (lf 1417349) (lf 1417349)) (node (lf 12819194023) (lf 7084261376612771282968) (lf 12819194023) (lf 12819194023)) (node (lf 13893197963) (lf 8855446074954330406990) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 8560036937906308562980) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268893331) (lf 1080971122617221136) (lf 10268893331) (lf 10268893331)) (node (lf 31339772796967) (lf 100066161770526) (lf 31339772796967) (lf 31339772796967)) (node (lf 1080987069898621072) (lf 6789140484234552836104) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 141303419347121) (lf 7674638261661448142890) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 417827) (lf 12886237248) (lf 417827) (lf 417827)) (node (lf 1548349) (lf 8855392010868080934952) (lf 1548349) (lf 1548349)) (node (lf 679963) (lf 1153055654555844622) (lf 679963) (lf 679963)) (node (lf 1711434935858593852) (lf 9003074055346641010738) (lf 1711434935858593852) (lf 1711434935858593852)))) (node (node (node (lf 1122313) (lf 3195187) (lf 1122313) (lf 1122313)) (node (lf 10994736881380184383522) (lf 8264898028930557345808) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1026937276495052932) (lf 7822320307239519846454) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676901) (lf 104465953177656) (lf 15906676901) (lf 15906676901))) (node (node (lf 13892706439) (lf 3211625) (lf 13892706439) (lf 13892706439)) (node (lf 1450033) (lf 100065759117336) (lf 1450033) (lf 1450033)) (node (lf 114912858300615) (lf 14161576004) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057873069) (lf 7231916400593078714404) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 84628054252196339615170568) (lf 1080971123154092056) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 100617327796375) (lf 7822257243650597011486) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 8707628889501600137224) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 8781587021274110623786) (lf 16577880243) (lf 16577880243))) (node (node (lf 1026915284114751620) (lf 16107724912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575611) (lf 819749695282135084) (lf 12953575611) (lf 12953575611)) (node (lf 1810525) (lf 8781442893991406600212) (lf 1810525) (lf 1810525)) (node (lf 17248952513) (lf 8707908139066776682552) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1597573) (lf 3244303) (lf 8781695117560772362300) (lf 1597573)) (node (lf 31339370061863) (lf 1008908582051905594) (lf 31339370061863) (lf 31339370061863)) (node (lf 35738356260921) (lf 116560447045686) (lf 35738356260921) (lf 35738356260921)) (node (lf 1153045214430691536) (lf 97867675353126) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 110511187370117) (lf 3342661) (lf 110511187370117) (lf 110511187370117)) (node (lf 59927477723173) (lf 7600878292670588829712) (lf 59927477723173) (lf 59927477723173)) (node (lf 99135754527527676485877768) (lf 8855392020763685584954) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500755017) (lf 134153170223166) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 936845489248256136) (lf 3424633) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11879653521) (lf 900803493458673688) (lf 11879653521) (lf 11879653521)) (node (lf 53331750412305) (lf 140750239719486) (lf 53331750412305) (lf 53331750412305)) (node (lf 1958095) (lf 7674728330355460833316) (lf 1958095) (lf 1958095))) (node (node (lf 1269907) (lf 837761900606865448) (lf 1269907) (lf 1269907)) (node (lf 101717107875993) (lf 109962437656616) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728711) (lf 8707718961494147710984) (lf 1728711) (lf 1728711)) (node (lf 7986896951) (lf 8707709976285125509168) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4630683653) (lf 3473689) (lf 8781713133058793504830) (lf 4630683653)) (node (lf 97318121824421) (lf 1080973874818842696) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197728441) (lf 123158187999296) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925351) (lf 107763548586026) (lf 1925351) (lf 1925351))) (node (node (lf 1400971) (lf 3457359) (lf 1400971) (lf 1400971)) (node (lf 15906349229) (lf 8855337954478412857360) (lf 15906349229) (lf 15906349229)) (node (lf 128107668906121) (lf 8265069196502723313736) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789159081) (lf 130857722298476) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10268876947) (lf 734173610343907344) (lf 10268876947) (lf 10268876947)) (node (lf 11289920813158002606098) (lf 7379454321087469649950) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132506252353743) (lf 101164197019656) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107241) (lf 8707691956389057855526) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10551960982613777399830) (lf 107213927055404) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 94905178115550791936065562) (lf 7600923341861002149928) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 5973286937) (lf 103363622961166) (lf 5973286937) (lf 5973286937)) (node (lf 1007723) (lf 9003056039848619868208) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2617368583) (lf 3211559) (lf 9003074071839315427408) (lf 2617368583)) (node (lf 128105521225897) (lf 7379382255796850196496) (lf 128105521225897) (lf 128105521225897)) (node (lf 46734412161093) (lf 131955220676686) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 134152230699056) (lf 7852630117) (lf 7852630117))) (node (node (lf 43432789811215) (lf 3318163) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040583339) (lf 8264852997332330070040) (lf 16040583339) (lf 16040583339)) (node (lf 59928820162629) (lf 14161084424) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 6789167521225479897124) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671546515) (lf 878294296514854936) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123407855638) (lf 10603823134) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1745107) (lf 8560027915313891016712) (lf 1745107) (lf 1745107)) (node (lf 132506789224625) (lf 1153018273038991402) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1466531) (lf 13423370312) (lf 1466531) (lf 1466531)) (node (lf 4362575917) (lf 100067101294636) (lf 4362575917) (lf 4362575917)) (node (lf 104576584825608356753915930) (lf 96766955749396) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249034431) (lf 7674692312553558081592) (lf 17249034431) (lf 17249034431)))) (node (node (node (lf 40133852274697) (lf 3424567) (lf 40133852274697) (lf 40133852274697)) (node (lf 12550774955) (lf 774698305845559312) (lf 12550774955) (lf 12550774955)) (node (lf 98531217785703672605851654) (lf 8265096208204882935862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041038983332) (lf 129754720993336) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 26939175854089) (lf 3244397) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416605713) (lf 10201169944) (lf 35737416605713) (lf 35737416605713)) (node (lf 131405666967695) (lf 16376291444) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080994218402152620) (lf 8781442902787499622436) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 101715094462613) (lf 878296495940796446) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925142) (lf 864777994974527518) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9002984002601856041108) (lf 7674638242969750470664) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121131123) (lf 1153049059365027882) (lf 8121131123) (lf 8121131123))) (node (node (lf 88859811120682653817520134) (lf 1597560) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691372703) (lf 819749698234925100) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 91270471270436) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 9003083065844430651448) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597575) (lf 3408145) (lf 9003074060844199149628) (lf 1597575)) (node (lf 57728185999399) (lf 900827140743299136) (lf 57728185999399) (lf 57728185999399)) (node (lf 11806208975238779568176) (lf 105565599039546) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 140752589619408) (lf 107763280150566) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 110512261177481) (lf 3408201) (lf 110512261177481) (lf 110512261177481)) (node (lf 11611234469) (lf 837748700628860944) (lf 11611234469) (lf 11611234469)) (node (lf 110514274869385) (lf 8855337980866691924032) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 129755526299716) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10134659219) (lf 3539321) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 1008889885857775640) (lf 16174686353) (lf 16174686353)) (node (lf 44535388905489) (lf 1071984268823871592) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946225) (lf 8781695104366632828964) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12550660251) (lf 107213658619944) (lf 12550660251) (lf 12550660251)) (node (lf 105565532897432) (lf 123156577386536) (lf 105565532897432) (lf 105565532897432)) (node (lf 1630359) (lf 8781695088973470040072) (lf 1630359) (lf 1630359)) (node (lf 2023655) (lf 8560145030894435418160) (lf 2023655) (lf 2023655)))) (node (node (node (lf 11074084997) (lf 3408159) (lf 1153055657777070142) (lf 11074084997)) (node (lf 97318121824393) (lf 116561319460940) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602264933595545776) (lf 113263120072776) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990891) (lf 130853293113386) (lf 1990891) (lf 1990891))) (node (node (lf 13624270987) (lf 3375445) (lf 13624270987) (lf 13624270987)) (node (lf 11879669903) (lf 8265069165716397735952) (lf 11879669903) (lf 11879669903)) (node (lf 8560262138234951729288) (lf 954873080219074632) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1049465172316979368) (lf 17181818990) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14295408773) (lf 13087408144) (lf 14295408773) (lf 14295408773)) (node (lf 133602945163411) (lf 756691606870229022) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085524113) (lf 114358336749576) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192074417) (lf 8560145025396877279270) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 87421510402190) (lf 107213927415852) (lf 87421510402190) (lf 87421510402190)) (node (lf 138001394393267) (lf 900812289551695912) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564368537) (lf 129751902421006) (lf 14564368537) (lf 14564368537)) (node (lf 2056379) (lf 1153051258790969392) (lf 2056379) (lf 2056379)))) (node (node (node (lf 11208302727) (lf 3162411) (lf 8781713156148537688168) (lf 11208302727)) (node (lf 8560118009301034123428) (lf 6715326490739862650896) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 97926681115941660810297348) (lf 14228062292) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 104465550524466) (lf 7852564517) (lf 7852564517))) (node (node (lf 87420906365063) (lf 3473761) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040386703) (lf 7084306412609045069848) (lf 16040386703) (lf 16040386703)) (node (lf 12249124504285802504266) (lf 14161330214) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7315742797) (lf 8560054952304818077732) (lf 7315742797) (lf 7315742797))) (node (node (lf 12282159239) (lf 13087473688) (lf 12282159239) (lf 12282159239)) (node (lf 101717107957927) (lf 131951999451166) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 6494001586253917896712) (lf 1744981) (lf 1744981)) (node (lf 9445818464107209818288) (lf 7231970447087142141994) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10773348921001831055364) (lf 14227767331) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12953559213) (lf 11543347244) (lf 12953559213) (lf 12953559213)) (node (lf 1810587) (lf 107762072190996) (lf 1810587) (lf 1810587)) (node (lf 16846348527) (lf 9002857885863061717048) (lf 16846348527) (lf 16846348527)))) (node (node (node (lf 79791760533807327459983364) (lf 3375425) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15772115115) (lf 102264245534736) (lf 15772115115) (lf 15772115115)) (node (lf 13893165191) (lf 7600923351756606799930) (lf 13893165191) (lf 13893165191)) (node (lf 7449927719) (lf 104466221613116) (lf 7449927719) (lf 7449927719))) (node (node (lf 1225023080250851336) (lf 3342703) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 62126769446953) (lf 131951596797976) (lf 62126769446953) (lf 62126769446953)) (node (lf 1071971074416656526) (lf 950373882396278832) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1957999) (lf 6936804524210208047140) (lf 1957999) (lf 1957999))) (node (node (lf 119309428007049) (lf 878301993499017246) (lf 119309428007049) (lf 119309428007049)) (node (lf 35737953558569) (lf 900806791993557022) (lf 35737953558569) (lf 35737953558569)) (node (lf 729111) (lf 6936804508817045258248) (lf 729111) (lf 729111)) (node (lf 66528306045013) (lf 1153055656434892842) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 15503532199) (lf 900819991971561526) (lf 15503532199) (lf 15503532199)) (node (lf 12953575583) (lf 1080958476085723180) (lf 12953575583) (lf 12953575583)) (node (lf 1843421) (lf 101166076067876) (lf 1843421) (lf 1843421)) (node (lf 3260675) (lf 8781505966376422457404) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 8781532987974186729532) (lf 90119)) (node (lf 127005875298439) (lf 1080963977066709046) (lf 127005875298439) (lf 127005875298439)) (node (lf 1564859) (lf 8855446056262632734764) (lf 1564859) (lf 1564859)) (node (lf 1843297) (lf 127554355527716) (lf 1843297) (lf 1843297))) (node (node (lf 110510650499207) (lf 3522881) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926672416811) (lf 116557896908816) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729796874309) (lf 8265042167208377647162) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 130854501072956) (lf 15638257831) (lf 15638257831))) (node (node (lf 11879456911) (lf 3482023) (lf 11879456911) (lf 11879456911)) (node (lf 11216124826914660876304) (lf 8855256894083166552088) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53331750412365) (lf 950373883201585212) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194319) (lf 7674692301558441803812) (lf 16175194319) (lf 16175194319))) (node (node (lf 972878684850667656) (lf 1008913529518686238) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 66524279136281) (lf 927828392710619166) (lf 66524279136281) (lf 66524279136281)) (node (lf 581655) (lf 7231970428395444469768) (lf 581655) (lf 581655)) (node (lf 134706416615636) (lf 8560118009296671146032) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 1597587) (lf 3195157) (lf 8560226103384309628990) (lf 1597587)) (node (lf 31338833158153) (lf 107215269593152) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115691421881) (lf 123157785346106) (lf 106115691421881) (lf 106115691421881)) (node (lf 942187) (lf 134151559610406) (lf 942187) (lf 942187))) (node (node (lf 7379454317793767399558) (lf 3440973) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879686309) (lf 864770298393133072) (lf 11879686309) (lf 11879686309)) (node (lf 128107132035269) (lf 105561169952832) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487591464) (lf 130855843250256) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 106114751733905) (lf 8265096191712208519192) (lf 106114751733905) (lf 106114751733905)) (node (lf 53331750363153) (lf 6936615357632695353352) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722695729) (lf 8560054953404329705510) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1548443) (lf 11543085091) (lf 1548443) (lf 1548443)) (node (lf 34638710399027) (lf 8264961092519480180776) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385289) (lf 81373390077966) (lf 5973385289) (lf 5973385289)) (node (lf 66528306077753) (lf 8560172052492199690288) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 11074183301) (lf 3178789) (lf 9003056050843736145988) (lf 11074183301)) (node (lf 101716705222821) (lf 1080980471888609364) (lf 101716705222821) (lf 101716705222821)) (node (lf 565315) (lf 13825065036) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 103365904662576) (lf 1597603) (lf 1597603))) (node (node (lf 1187973) (lf 3359063) (lf 1187973) (lf 1187973)) (node (lf 12819243151) (lf 6346391613663047041048) (lf 12819243151) (lf 12819243151)) (node (lf 7181279307) (lf 8265096221399022469198) (lf 7181279307) (lf 7181279307)) (node (lf 7315742763) (lf 6936723459416915230756) (lf 7315742763) (lf 7315742763))) (node (node (lf 2080563219) (lf 107212048007184) (lf 2080563219) (lf 2080563219)) (node (lf 8929061901273685835922) (lf 7600833264370896437278) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1080978823360086160) (lf 6125057697579801018376) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507057856721) (lf 6789194546121779052586) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 303139) (lf 12483584058) (lf 303139) (lf 303139)) (node (lf 9224227824150619963546) (lf 92367030419496) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1007709) (lf 9003056021156922195982) (lf 1007709) (lf 1007709)) (node (lf 1711434936395595868) (lf 8560226096787239862322) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 11208417415) (lf 3178801) (lf 1153052362329145452) (lf 11208417415)) (node (lf 32438613270539) (lf 6862945479326081286160) (lf 32438613270539) (lf 32438613270539)) (node (lf 954873085387358340) (lf 8264979114614571089974) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638241445) (lf 134152364916786) (lf 15638241445) (lf 15638241445))) (node (node (lf 10671480971) (lf 3195235) (lf 10671480971) (lf 10671480971)) (node (lf 1071961176731369614) (lf 7600833261072361553944) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100948774286038799349235726) (lf 12348710968) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315693613) (lf 6789194542823244169252) (lf 7315693613) (lf 7315693613))) (node (node (lf 10330428896601853558792) (lf 900827138058944536) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101717107859607) (lf 819742001653530654) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307415701) (lf 8781397851398063046664) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577896691) (lf 8707718980185845383210) (lf 16577896691) (lf 16577896691))) (node (node (lf 1026915284316102818) (lf 15033720928) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738356211743) (lf 11543707692) (lf 35738356211743) (lf 35738356211743)) (node (lf 1663131) (lf 17181081620) (lf 1663131) (lf 1663131)) (node (lf 140753999085758) (lf 1153025970560024632) (lf 140753999085758) (lf 140753999085758))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 8781587031169715273788) (lf 1138821)) (node (lf 31338833174565) (lf 900827140340645946) (lf 31338833174565) (lf 31338833174565)) (node (lf 12819292319) (lf 109963377180726) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 17181212708) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 84122371432581) (lf 3227973) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538393350181) (lf 6863008529720864587792) (lf 33538393350181) (lf 33538393350181)) (node (lf 99135754527527676485877828) (lf 102262635069498) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 127556100358206) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14026940553) (lf 3252619) (lf 14026940553) (lf 14026940553)) (node (lf 11879686289) (lf 8264979098121896673304) (lf 11879686289) (lf 11879686289)) (node (lf 62127843434569) (lf 1062953972912513086) (lf 62127843434569) (lf 62127843434569)) (node (lf 1958123) (lf 1153024869706203172) (lf 1958123) (lf 1958123))) (node (node (lf 2080595979) (lf 11275624488) (lf 2080595979) (lf 2080595979)) (node (lf 66524279021593) (lf 100066832859176) (lf 66524279021593) (lf 66524279021593)) (node (lf 1777863) (lf 8781496930589865377800) (lf 1777863) (lf 1777863)) (node (lf 8121147507) (lf 7231970450385677025328) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 2483101701) (lf 3375385) (lf 8707908142365311565886) (lf 2483101701)) (node (lf 57728186064937) (lf 954873085252239432) (lf 57728186064937) (lf 57728186064937)) (node (lf 141300197744825) (lf 12885524544) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990885) (lf 101166478721066) (lf 1990885) (lf 1990885))) (node (node (lf 5033517067) (lf 3359055) (lf 5033517067) (lf 5033517067)) (node (lf 15906250925) (lf 900799095412162576) (lf 15906250925) (lf 15906250925)) (node (lf 128107668971721) (lf 927851479636213832) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789388489) (lf 130857453863016) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10182981044251920580612) (lf 3539325) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8855301943827363070096) (lf 92369580261406) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 123709085573321) (lf 93467615510536) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510795824) (lf 8560081975002093977638) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 120958896783508) (lf 878301994438541356) (lf 120958896783508) (lf 120958896783508)) (node (lf 34638576115755) (lf 8855274917277769089064) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120967257) (lf 96766553096206) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543862660726840) (lf 1153035865627951152) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 8781695128555888640080) (lf 1006706695)) (node (lf 128105521160357) (lf 131952335061104) (lf 128105521160357) (lf 128105521160357)) (node (lf 1630403) (lf 983116) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 127555160834096) (lf 7852597349) (lf 7852597349))) (node (node (lf 94567664795780) (lf 3359067) (lf 94567664795780) (lf 94567664795780)) (node (lf 11476983951) (lf 7379409281792660979736) (lf 11476983951) (lf 11476983951)) (node (lf 1053955576127045770) (lf 1080977168320561230) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906726091) (lf 8781397866791225835556) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671562903) (lf 89619862323216) (lf 10671562903) (lf 10671562903)) (node (lf 34638441930791) (lf 102265185058846) (lf 34638441930791) (lf 34638441930791)) (node (lf 696403) (lf 6936714436824497684488) (lf 696403) (lf 696403)) (node (lf 132507057660081) (lf 8560081977201117233194) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1351843) (lf 12885450816) (lf 1351843) (lf 1351843)) (node (lf 35738222026797) (lf 954855488033030184) (lf 35738222026797) (lf 35738222026797)) (node (lf 1007691) (lf 90169885884436) (lf 1007691) (lf 1007691)) (node (lf 1711431637323710524) (lf 1153055656971763762) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 13745036271623) (lf 3227955) (lf 13745036271623) (lf 13745036271623)) (node (lf 10994736873683535806474) (lf 8855193839290336739344) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1630279) (lf 8855337975369133785142) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 107764488110136) (lf 16443547845) (lf 16443547845))) (node (node (lf 13892837519) (lf 3309929) (lf 13892837519) (lf 13892837519)) (node (lf 35737416605737) (lf 102264782405656) (lf 35737416605737) (lf 35737416605737)) (node (lf 131405666967755) (lf 14161674320) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057823917) (lf 7674638258362913259556) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10330573028832560988168) (lf 107212585238552) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 135801968418983) (lf 8264979101420431556638) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834406084) (lf 6789194527430081380360) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846315699) (lf 1153035865225297962) (lf 16846315699) (lf 16846315699))) (node (node (lf 1368103) (lf 983075) (lf 1368103) (lf 1368103)) (node (lf 106115691405471) (lf 7600878308063751618604) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321749) (lf 9002803822876323872788) (lf 6510321749) (lf 6510321749)) (node (lf 17248821441) (lf 9003056044246666379320) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1138823) (lf 3293455) (lf 9003056046445689634876) (lf 1138823)) (node (lf 26940786663433) (lf 1080971125435793466) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738356260913) (lf 123157516910646) (lf 35738356260913) (lf 35738356260913)) (node (lf 123709823844560) (lf 101166210285606) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 110512261111941) (lf 3211591) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879686315) (lf 8855256889685120040976) (lf 11879686315) (lf 11879686315)) (node (lf 99135754527527676485861384) (lf 954865383637680186) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642313) (lf 17181425726) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 16174686377) (lf 7822320290746845429784) (lf 16174686377) (lf 16174686377)) (node (lf 62127843434513) (lf 140750642372676) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974385) (lf 8560172045895129923620) (lf 1974385) (lf 1974385))) (node (node (lf 1269899) (lf 864783498371137576) (lf 1269899) (lf 1269899)) (node (lf 106115288604825) (lf 11274911784) (lf 106115288604825) (lf 106115288604825)) (node (lf 2023635) (lf 8560226073697495678984) (lf 2023635) (lf 2023635)) (node (lf 7986798647) (lf 8781496952580097933360) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 4630814725) (lf 3490073) (lf 9003074061943710777406) (lf 4630814725)) (node (lf 101716168335525) (lf 109964249989192) (lf 101716168335525) (lf 101716168335525)) (node (lf 141300197728433) (lf 131954281152576) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990887) (lf 114360618450986) (lf 1990887) (lf 1990887))) (node (node (lf 1663115) (lf 3490127) (lf 1663115) (lf 1663115)) (node (lf 8707709976289488486564) (lf 927820693310636048) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560262142083443769540) (lf 8855365006862502707272) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992019110461640) (lf 134156257230956) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14295408787) (lf 878288798419763216) (lf 14295408787) (lf 14295408787)) (node (lf 11289920815357025861650) (lf 7600815249972386922526) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709085573265) (lf 103363220307976) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303419363565) (lf 8560136018197622521894) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10551960982613777399822) (lf 1008913530458210348) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 94905178124557991190806554) (lf 7822284270745919422504) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8120901657) (lf 104463134605326) (lf 8120901657) (lf 8120901657)) (node (lf 1007675) (lf 1153049059767681072) (lf 1007675) (lf 1007675)))) (node (node (node (lf 4765048839) (lf 3227943) (lf 1153051260938453072) (lf 4765048839)) (node (lf 128104984289417) (lf 7822104113566684741648) (lf 128104984289417) (lf 128104984289417)) (node (lf 42336097181701) (lf 13825409102) (lf 42336097181701) (lf 42336097181701)) (node (lf 7315693637) (lf 17181311024) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961593089371192508422) (lf 3375457) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040419471) (lf 711652312061558808) (lf 16040419471) (lf 16040419471)) (node (lf 100344827939109294114947140) (lf 14161182740) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 6936741473815424745508) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282159251) (lf 10200834072) (lf 12282159251) (lf 12282159251)) (node (lf 93696104703966975552176150) (lf 113260301500446) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728707) (lf 8707601867903835865096) (lf 1728707) (lf 1728707)) (node (lf 141303419117745) (lf 8707664936990316838954) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1351717) (lf 1335372) (lf 1351717) (lf 1351717)) (node (lf 106115557187757) (lf 102266124582956) (lf 106115557187757) (lf 106115557187757)) (node (lf 1810643) (lf 97866467393556) (lf 1810643) (lf 1810643)) (node (lf 17249001711) (lf 8560136028093227171896) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 40134926016521) (lf 3506487) (lf 40134926016521) (lf 40134926016521)) (node (lf 11611234443) (lf 8855211853688846254096) (lf 11611234443) (lf 11611234443)) (node (lf 13893181639) (lf 8855392018564662329398) (lf 13893181639) (lf 13893181639)) (node (lf 1892455) (lf 130854232637496) (lf 1892455) (lf 1892455))) (node (node (lf 44531361898505) (lf 3342701) (lf 44531361898505) (lf 44531361898505)) (node (lf 62126769446957) (lf 113259898847256) (lf 62126769446957) (lf 62126769446957)) (node (lf 131405532717199) (lf 2097363) (lf 131405532717199) (lf 131405532717199)) (node (lf 131957302050988) (lf 9002803831672416895012) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 101715094462601) (lf 10940039198) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651826838) (lf 7822284265248361283614) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 8560081958509419560968) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306159701) (lf 9003074050948594499626) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10847144912192639614982) (lf 878304194132918326) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953575607) (lf 837764096744439852) (lf 12953575607) (lf 12953575607)) (node (lf 761941) (lf 93469494558756) (lf 761941) (lf 761941)) (node (lf 3195139) (lf 1153055657374416952) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204363) (lf 3457297) (lf 1153051259596275772) (lf 1204363)) (node (lf 57727112241161) (lf 107215269232704) (lf 57727112241161) (lf 57727112241161)) (node (lf 1441187619047702584) (lf 109963645616186) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843877) (lf 114360350015526) (lf 843877) (lf 843877))) (node (node (lf 110512261243017) (lf 3424585) (lf 110512261243017) (lf 110512261243017)) (node (lf 130303739125925) (lf 7600896307069098344464) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035271) (lf 900825486644019264) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487820872) (lf 134153572876356) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766697) (lf 83570937397272) (lf 106114751766697) (lf 106114751766697)) (node (lf 62128917192781) (lf 1099005860212703315) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 8781713118765142343716) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12550627475) (lf 954870334661230632) (lf 12550627475) (lf 12550627475)) (node (lf 101717040758936) (lf 131952670539816) (lf 101717040758936) (lf 101717040758936)) (node (lf 2023575) (lf 9003056017858387312648) (lf 2023575) (lf 2023575)) (node (lf 2023607) (lf 8707718983484380266544) (lf 2023607) (lf 2023607)))) (node (node (node (lf 13221568645) (lf 3440927) (lf 8707800059272789360708) (lf 13221568645)) (node (lf 128104984289447) (lf 123158389325900) (lf 128104984289447) (lf 128104984289447)) (node (lf 1153027620231151800) (lf 116561655005256) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 134151828045866) (lf 1925315) (lf 1925315))) (node (node (lf 13624500363) (lf 3391829) (lf 13624500363) (lf 13624500363)) (node (lf 16040468651) (lf 8855364976076177129488) (lf 16040468651) (lf 16040468651)) (node (lf 8560262142083443769480) (lf 8855446071655795523656) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080992019110232232) (lf 17181868148) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 954846693886673028) (lf 878301992559493136) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 837769598262853778) (lf 94568603549726) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132505178546321) (lf 127552476479496) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419363537) (lf 8560226090190170095654) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 104464276209814) (lf 12214255651) (lf 104464276209814) (lf 104464276209814)) (node (lf 138001260109995) (lf 7822320299542938452008) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272265) (lf 134149948997646) (lf 15101272265) (lf 15101272265)) (node (lf 16846315707) (lf 1153052358302613552) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13355786375) (lf 3195179) (lf 9003074085033454960744) (lf 13355786375)) (node (lf 8560081976655523119240) (lf 6862900443329807499280) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 97926681115943859833552900) (lf 131956428636256) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 114361155321906) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731956871) (lf 3490145) (lf 9731956871) (lf 9731956871)) (node (lf 16040583311) (lf 7600815246673852039192) (lf 16040583311) (lf 16040583311)) (node (lf 12249124504285802504260) (lf 14161362986) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 7584194661) (lf 8707628904894762926116) (lf 7584194661) (lf 7584194661))) (node (node (lf 6715326495144419672198) (lf 878301993096364056) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957911) (lf 10604183582) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135043605) (lf 6936723444023752441864) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464106941382832) (lf 7674692304856976687146) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10773348923200854310916) (lf 14228414548) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 105565801365676) (lf 113261241024556) (lf 105565801365676) (lf 105565801365676)) (node (lf 1728715) (lf 114359142055956) (lf 1728715) (lf 1728715)) (node (lf 16846348479) (lf 1153024871048380472) (lf 16846348479) (lf 16846348479)))) (node (node (node (lf 79791760605864921497911300) (lf 3408193) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633913990596238000266) (lf 105562780467216) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503777927) (lf 7822284280641524072506) (lf 15503777927) (lf 15503777927)) (node (lf 6912794663) (lf 107764756545596) (lf 6912794663) (lf 6912794663))) (node (node (lf 1225023082331250702) (lf 3375473) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 62125695639569) (lf 10201530392) (lf 62125695639569) (lf 62125695639569)) (node (lf 1071971074416623758) (lf 1044951123838697520) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1648379043718709350) (lf 8560118002699601379364) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 828746454143238280) (lf 878307491057238046) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953558553) (lf 8855337962174994251806) (lf 35737953558553) (lf 35737953558553)) (node (lf 680007) (lf 7231952413996934955016) (lf 680007) (lf 680007)) (node (lf 13724918087124272316500) (lf 8707664940288851722288) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 100616656707719) (lf 900827140072210486) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819325111) (lf 94566053675052) (lf 12819325111) (lf 12819325111)) (node (lf 1810645) (lf 103365099356196) (lf 1810645) (lf 1810645)) (node (lf 3293443) (lf 9002866895261339729980) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 9002893916859104002108) (lf 155655)) (node (lf 8486322021408760414342) (lf 1080971125167358006) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819325087) (lf 1080958476622889004) (lf 12819325087) (lf 12819325087)) (node (lf 12986944728738600517712) (lf 129753378816036) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92919001325703) (lf 3547567) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538124898341) (lf 123154966773776) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535120437257) (lf 8855337977568157040698) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 134153036005436) (lf 16040911015) (lf 16040911015))) (node (node (lf 14026940559) (lf 3506545) (lf 14026940559) (lf 14026940559)) (node (lf 11216124835161333661712) (lf 7379535382582227583000) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 62127843434573) (lf 1098994320172548156) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974511) (lf 8560136017098110894116) (lf 1974511) (lf 1974511))) (node (node (lf 972878684850651272) (lf 1080953531370700830) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35737953443865) (lf 1080950780041494558) (lf 35737953443865) (lf 35737953443865)) (node (lf 974871) (lf 7674692286165279014920) (lf 974871) (lf 974871)) (node (lf 134706416615636) (lf 8707691961886615994416) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 8707800055974254477374) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 109964249628744) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115691421873) (lf 131953878499386) (lf 106115691421873) (lf 106115691421873)) (node (lf 106994141370981130044981282) (lf 17181229094) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793767399556) (lf 3457357) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130304007577765) (lf 7822284257551779889168) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455598217) (lf 8265069192104676802624) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205353373736) (lf 134154378182736) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 46730922074131) (lf 3441021) (lf 46730922074131) (lf 46730922074131)) (node (lf 132504104607913) (lf 8855392002071987912728) (lf 132504104607913) (lf 132504104607913)) (node (lf 62127843385361) (lf 81372987424776) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722499121) (lf 6789194543922755797030) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1548437) (lf 11544059948) (lf 1548437) (lf 1548437)) (node (lf 34638710399019) (lf 7084387486198430908456) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901717) (lf 90169483231246) (lf 8120901717) (lf 8120901717)) (node (lf 13872496543863466164312) (lf 8560226095687728234544) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 13221666949) (lf 3195173) (lf 9003074065242245660740) (lf 13221666949)) (node (lf 97318121808009) (lf 116561319755860) (lf 97318121808009) (lf 97318121808009)) (node (lf 581699) (lf 14227767372) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 104465416306736) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11611021445) (lf 3408215) (lf 11611021445) (lf 11611021445)) (node (lf 16040583345) (lf 86871619387416) (lf 16040583345) (lf 16040583345)) (node (lf 5167996939) (lf 8855392031758801862734) (lf 5167996939) (lf 5167996939)) (node (lf 7449960491) (lf 7010510435711887654948) (lf 7449960491) (lf 7449960491))) (node (node (lf 2080563207) (lf 1008913528579162128) (lf 2080563207) (lf 2080563207)) (node (lf 1499191) (lf 8855211861385427648542) (lf 1499191) (lf 1499191)) (node (lf 1080987069898670224) (lf 6272631650169745866760) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507057856689) (lf 6936768498711723900970) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 319523) (lf 13087752250) (lf 319523) (lf 319523)) (node (lf 9224218816401005428890) (lf 8855364989270316662824) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 761883) (lf 1153049057485979662) (lf 761883) (lf 761883)) (node (lf 1711434936395595836) (lf 1153035865762168882) (lf 1711434936395595836) (lf 1711434936395595836)))) (node (node (node (lf 13356032135) (lf 3211569) (lf 1153055660864077932) (lf 13356032135)) (node (lf 58827831877675) (lf 756683907336044560) (lf 58827831877675) (lf 58827831877675)) (node (lf 1026930679425286276) (lf 837769594302578742) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443613413) (lf 17181327410) (lf 16443613413) (lf 16443613413))) (node (node (lf 13892706443) (lf 3309923) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176731336846) (lf 7822194189957278826520) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100949364644900102929465358) (lf 14161477688) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315497005) (lf 6936768495413189017636) (lf 7315497005) (lf 7315497005))) (node (node (lf 10330573011789929414664) (lf 107212584878104) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135802102669479) (lf 7084387480700872769566) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771093) (lf 6936741458422261956616) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846332147) (lf 8560226092389193351210) (lf 16846332147) (lf 16846332147))) (node (node (lf 8412490009117514285188) (lf 15033983072) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638576148511) (lf 6863008545114027376684) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056347) (lf 8560081965106489327636) (lf 2056347) (lf 2056347)) (node (lf 137455464202430) (lf 9002893914660080746552) (lf 137455464202430) (lf 137455464202430))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 1153035866433257532) (lf 1204357)) (node (lf 22542605918217) (lf 107214866579514) (lf 22542605918217) (lf 22542605918217)) (node (lf 1564831) (lf 12214435894) (lf 1564831) (lf 1564831)) (node (lf 1585320401457315920) (lf 93469628776486) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 92918464454789) (lf 3260741) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926672416805) (lf 7084369458605781860368) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135164195684672269221896) (lf 8265069188806141919290) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 129755123646526) (lf 1908841) (lf 1908841))) (node (node (lf 14027202705) (lf 3375481) (lf 14027202705) (lf 14027202705)) (node (lf 16174686381) (lf 864774696439644184) (lf 16174686381) (lf 16174686381)) (node (lf 44535523123217) (lf 1062965523287736382) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040911055) (lf 8560145024297365651492) (lf 16040911055) (lf 16040911055))) (node (node (lf 3959676955) (lf 13087604776) (lf 3959676955) (lf 3959676955)) (node (lf 106115288719529) (lf 102265856147496) (lf 106115288719529) (lf 106115288719529)) (node (lf 2023641) (lf 1153024867827154952) (lf 2023641) (lf 2023641)) (node (lf 8121147495) (lf 7674692308155511570480) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 4630585349) (lf 3408153) (lf 8781695118660283990078) (lf 4630585349)) (node (lf 57727649128457) (lf 1008916280780783688) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197744817) (lf 113262583201856) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876163) (lf 103365502009386) (lf 1876163) (lf 1876163))) (node (node (lf 1171595) (lf 3408207) (lf 1171595) (lf 1171595)) (node (lf 12684992677) (lf 7600959357463881646096) (lf 12684992677) (lf 12684992677)) (node (lf 119311039013001) (lf 1008916274136842312) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789388457) (lf 134155988795496) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1243039678052057092) (lf 3383707) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1466419) (lf 6862945487022662680606) (lf 1466419) (lf 1466419)) (node (lf 132505178595529) (lf 96766150443016) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488242360368) (lf 6936804525309719674918) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1302559) (lf 837764099630121004) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665754) (lf 7379562412976084877352) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288921) (lf 97866064740366) (lf 6510288921) (lf 6510288921)) (node (lf 13872496542763149099064) (lf 8707908134668730171440) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 2617319431) (lf 3326245) (lf 1153049061915164752) (lf 2617319431)) (node (lf 128104447385737) (lf 131954482544752) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663171) (lf 116562057658446) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 129754184122416) (lf 7047258181) (lf 7047258181))) (node (node (lf 1171471) (lf 3391835) (lf 1171471) (lf 1171471)) (node (lf 16040419495) (lf 711652309108768792) (lf 16040419495) (lf 16040419495)) (node (lf 44535388921925) (lf 8855446078252865290324) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726059) (lf 6494019616045590200356) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268893319) (lf 107212048367632) (lf 10268893319) (lf 10268893319)) (node (lf 93694038668630720082395158) (lf 105563719991326) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 680003) (lf 7010501413119470108680) (lf 680003) (lf 680003)) (node (lf 141303419314385) (lf 8707655929791062081578) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1368227) (lf 13087801408) (lf 1368227) (lf 1368227)) (node (lf 4362575931) (lf 1008898683561574440) (lf 4362575931) (lf 4362575931)) (node (lf 614427) (lf 91269397528596) (lf 614427) (lf 614427)) (node (lf 17249034487) (lf 7010609525898806263864) (lf 17249034487) (lf 17249034487)))) (node (node (node (lf 13745036271621) (lf 3309875) (lf 13745036271621) (lf 13745036271621)) (node (lf 90068884532266470469812234) (lf 94567664025616) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5302198343) (lf 900819989085880374) (lf 5302198343) (lf 5302198343)) (node (lf 16443547813) (lf 114361557975096) (lf 16443547813) (lf 16443547813))) (node (node (lf 7600770206283894702214) (lf 3342697) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 26941055115281) (lf 105563317338136) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912858300559) (lf 15570985064) (lf 114912858300559) (lf 114912858300559)) (node (lf 131957302051044) (lf 8560081973902582349860) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10330573028832560971784) (lf 878294296917508126) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 7010591510958326464662) (lf 837756400163045406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8117540287063797563540) (lf 6936768480020026228744) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9224480056519836713138) (lf 8707908131370195288106) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10846928731713944436742) (lf 1335416) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12953575611) (lf 8264961094718503436332) (lf 12953575611) (lf 12953575611)) (node (lf 6510321741) (lf 6936804515414115024916) (lf 6510321741) (lf 6510321741)) (node (lf 141303419248833) (lf 9003074058645175894072) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1204359) (lf 3326223) (lf 1153049060572987452) (lf 1204359)) (node (lf 57727649128487) (lf 102265521111098) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738356228145) (lf 131953610063926) (lf 35738356228145) (lf 35738356228145)) (node (lf 140752589652184) (lf 103365233573926) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 92919001391241) (lf 3293511) (lf 92919001391241) (lf 92919001391241)) (node (lf 130304007577771) (lf 7084387473004291375120) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455614661) (lf 8855446063959214129210) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642281) (lf 114362363281476) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1812111379) (lf 3473785) (lf 1812111379) (lf 1812111379)) (node (lf 12953460881) (lf 8855337958876459368472) (lf 12953460881) (lf 12953460881)) (node (lf 53331750395977) (lf 1062965524495695952) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 8560226089090658467876) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1532059) (lf 878307491728326696) (lf 1532059) (lf 1532059)) (node (lf 864792845495894168) (lf 113260972589096) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1728663) (lf 1153035862943596552) (lf 1728663) (lf 1728663)) (node (lf 2023667) (lf 9002857881465015205936) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1122437) (lf 3522841) (lf 1153051259730493502) (lf 1122437)) (node (lf 92919941079177) (lf 113262784528460) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197695665) (lf 12885884992) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892547) (lf 127554758180906) (lf 1892547) (lf 1892547))) (node (node (lf 10403045515) (lf 3539279) (lf 10403045515) (lf 10403045515)) (node (lf 11879669927) (lf 1008885487811264528) (lf 11879669927) (lf 11879669927)) (node (lf 7969930299079227113608) (lf 8265096218100487585864) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1080992019110461608) (lf 17181802604) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10268876933) (lf 878294295977984016) (lf 10268876933) (lf 10268876933)) (node (lf 102816619585683) (lf 8264898036627138740254) (lf 102816619585683) (lf 102816619585683)) (node (lf 132505178595473) (lf 104462731952136) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192107217) (lf 8707709970787567370278) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10551960982613777367054) (lf 1080971124496269356) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 138001528627387) (lf 8265006128515753967656) (lf 138001528627387) (lf 138001528627387)) (node (lf 15101272277) (lf 114358739402766) (lf 15101272277) (lf 15101272277)) (node (lf 2056435) (lf 8781713125362212110384) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9597689991) (lf 3309863) (lf 1153052360450097232) (lf 9597689991)) (node (lf 128105521160329) (lf 6346391609265000529936) (lf 128105521160329) (lf 128105521160329)) (node (lf 46734412128261) (lf 123159530176596) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 101167015591986) (lf 7315693605) (lf 7315693605))) (node (node (lf 87420906365067) (lf 3408225) (lf 87420906365067) (lf 87420906365067)) (node (lf 12819161231) (lf 92369177608216) (lf 12819161231) (lf 12819161231)) (node (lf 12249052440094493458500) (lf 950356288330924052) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15772246187) (lf 7010528450110397169700) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671546503) (lf 10939990040) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730989123407757334) (lf 116558836432926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990867) (lf 8781388844198808289288) (lf 1990867) (lf 1990867)) (node (lf 9445818464107210014896) (lf 6936804527508742930474) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10773348923201055662114) (lf 1597516) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12953559227) (lf 105564659515436) (lf 12953559227) (lf 12953559227)) (node (lf 1810635) (lf 103364025614356) (lf 1810635) (lf 1810635)) (node (lf 17249001663) (lf 8707709980683172020280) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 40134926082057) (lf 3359035) (lf 40134926082057) (lf 40134926082057)) (node (lf 15772000427) (lf 774698308798349328) (lf 15772000427) (lf 15772000427)) (node (lf 15503794375) (lf 1008906380142968886) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 134152767569976) (lf 7449944167) (lf 7449944167))) (node (node (lf 44533509398543) (lf 3162479) (lf 44533509398543) (lf 44533509398543)) (node (lf 62125695672337) (lf 116558433779736) (lf 62125695672337) (lf 62125695672337)) (node (lf 1071971074416656582) (lf 950356289404665892) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 130307833233580) (lf 1153018272636338212) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 101715094446217) (lf 13087522846) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653868811560468630) (lf 8855301933377975222302) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729159) (lf 1153018270757289992) (lf 729159) (lf 729159)) (node (lf 8121131109) (lf 1153051258388316202) (lf 8121131109) (lf 8121131109))) (node (node (lf 12282306727) (lf 878307492667850806) (lf 12282306727) (lf 12282306727)) (node (lf 12953575583) (lf 8855337969871575646252) (lf 12953575583) (lf 12953575583)) (node (lf 761933) (lf 96768029491236) (lf 761933) (lf 761933)) (node (lf 3227907) (lf 7674701321951836094524) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335435) (lf 3490065) (lf 1153052359107919932) (lf 1335435)) (node (lf 31339370061861) (lf 954870336271843392) (lf 31339370061861) (lf 31339370061861)) (node (lf 1441187619047702576) (lf 12482871354) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 876645) (lf 127554489745446) (lf 876645) (lf 876645))) (node (node (lf 6198790635083801870468) (lf 3457353) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12684992683) (lf 8264979093723850162192) (lf 12684992683) (lf 12684992683)) (node (lf 114912455614601) (lf 927847081589702720) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751488355205487820840) (lf 17181474884) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833321) (lf 7822347312344609701912) (lf 132503030833321) (lf 132503030833321)) (node (lf 53331750395921) (lf 1071986467847127148) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856913457) (lf 9003074047650059616292) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12550627467) (lf 1008913530189774888) (lf 12550627467) (lf 12550627467)) (node (lf 864792845495894168) (lf 11275272232) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1108004269683425430) (lf 1153049057083326472) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16577781943) (lf 8781505959779352690736) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1220741) (lf 3473695) (lf 9002947964452679057476) (lf 1220741)) (node (lf 101716168335497) (lf 131954482479180) (lf 101716168335497) (lf 101716168335497)) (node (lf 1153027620231151792) (lf 123158724870216) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925283) (lf 17181261866) (lf 1925283) (lf 1925283))) (node (node (lf 1187979) (lf 3424597) (lf 1187979) (lf 1187979)) (node (lf 12819243175) (lf 8855391997673941401616) (lf 12819243175) (lf 12819243175)) (node (lf 8560262142083443753096) (lf 1008919572671742028) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080992018976014504) (lf 6272640672762163413028) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1237015) (lf 878304191582781456) (lf 1237015) (lf 1237015)) (node (lf 1089973376620322978) (lf 6715389548831227346974) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132506252353681) (lf 129751499767816) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419363505) (lf 8781695105466144456742) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 104464276209806) (lf 12215148598) (lf 104464276209806) (lf 104464276209806)) (node (lf 7010609527555859234970) (lf 8265042157312772997160) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101272217) (lf 17181032462) (lf 15101272217) (lf 15101272217)) (node (lf 16846250171) (lf 1153055656837546032) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10134610055) (lf 3244331) (lf 1153051262549065832) (lf 10134610055)) (node (lf 8560118009301034123400) (lf 7084261372214724771856) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 125908377215173) (lf 15033368672) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 127555295051826) (lf 15906709733) (lf 15906709733))) (node (node (lf 10671497359) (lf 3514795) (lf 10671497359) (lf 10671497359)) (node (lf 855780697633505422) (lf 756688308335345688) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1695823) (lf 11811840048) (lf 1695823) (lf 1695823)) (node (lf 7584194637) (lf 9002776810074652622884) (lf 7584194637) (lf 7584194637))) (node (node (lf 1253401) (lf 878304192119652376) (lf 1253401) (lf 1253401)) (node (lf 135802102669491) (lf 7379517371482252951582) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632900) (lf 7010510420318724866056) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818463007429755056) (lf 8560136020396645777450) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 95119098552453) (lf 14227767363) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564735) (lf 116559775957036) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 127553281785876) (lf 2056403) (lf 2056403)) (node (lf 140754267586798) (lf 7674701319752812838968) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 79791760605869319544422404) (lf 3440961) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 109960827043856) (lf 1417261) (lf 1417261)) (node (lf 8486430125394151096454) (lf 8855301948771138011194) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 114361826410556) (lf 16040927463) (lf 16040927463))) (node (node (lf 10035389090457605750792) (lf 3408241) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 62126769446929) (lf 7379517368183718068248) (lf 62126769446929) (lf 62126769446929)) (node (lf 1071970524325265550) (lf 1062965522348212272) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13503521126143666995278) (lf 8707691955289546227748) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 972861642219094152) (lf 900827138461597726) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 66524816023607) (lf 900806794946347038) (lf 66524816023607) (lf 66524816023607)) (node (lf 974931) (lf 8560117987306438590472) (lf 974931) (lf 974931)) (node (lf 134706416615636) (lf 9002812845468741419056) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12282290311) (lf 107214598144054) (lf 12282290311) (lf 12282290311)) (node (lf 105015911309471) (lf 927836089292013612) (lf 105015911309471) (lf 105015911309471)) (node (lf 794719) (lf 104464611000356) (lf 794719) (lf 794719)) (node (lf 3318163) (lf 7674728343549600366652) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 8560226102284798001212) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 107214598504502) (lf 1384489) (lf 1384489)) (node (lf 12819292319) (lf 102266795671606) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 130852890460196) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187370119) (lf 3178821) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403964965) (lf 131951059927056) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 900822188109135930) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 17181409340) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059465) (lf 3277173) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879686313) (lf 7600896311467144855576) (lf 11879686313) (lf 11879686313)) (node (lf 44535523155985) (lf 950373883335802942) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194319) (lf 8707709969688055742500) (lf 16175194319) (lf 16175194319))) (node (node (lf 1269787) (lf 1080971123556745246) (lf 1269787) (lf 1269787)) (node (lf 66524816023593) (lf 94569274638376) (lf 66524816023593) (lf 66524816023593)) (node (lf 103367511432038938879508502) (lf 8560136001704948105224) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443539668) (lf 9002839867066505691184) (lf 16443539668) (lf 16443539668)))) (node (node (node (lf 1089541) (lf 3293461) (lf 8781587032269226901566) (lf 1089541)) (node (lf 57727112224777) (lf 927851487487967304) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197744829) (lf 12483231802) (lf 141300197744829) (lf 141300197744829)) (node (lf 1892581) (lf 96768432144426) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 3490125) (lf 1138699) (lf 1138699)) (node (lf 12685025453) (lf 8855301925681393827856) (lf 12685025453) (lf 12685025453)) (node (lf 128107668906181) (lf 8855365002464456196160) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404841) (lf 17181573200) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 46730922074117) (lf 3473789) (lf 46730922074117) (lf 46730922074117)) (node (lf 132503030800529) (lf 954846691940007960) (lf 132503030800529) (lf 132503030800529)) (node (lf 62128917192721) (lf 90169080578056) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129454063665) (lf 6936768496512700645414) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1810581) (lf 11543273516) (lf 1810581) (lf 1810581)) (node (lf 34638710399003) (lf 7379535391378320605224) (lf 34638710399003) (lf 34638710399003)) (node (lf 5973385241) (lf 91268994875406) (lf 5973385241) (lf 5973385241)) (node (lf 13872496543863466164280) (lf 8707800048277673082928) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 13221798021) (lf 3227941) (lf 1153055658179723332) (lf 13221798021)) (node (lf 128104984289445) (lf 1080987068958376032) (lf 128104984289445) (lf 128104984289445)) (node (lf 614467) (lf 15033172044) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 107763951239216) (lf 1876069) (lf 1876069))) (node (node (lf 1417361) (lf 3424599) (lf 1417361) (lf 1417361)) (node (lf 16040468623) (lf 6862900447727854010392) (lf 16040468623) (lf 16040468623)) (node (lf 15772278987) (lf 954876378753957966) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 7674593222366639472676) (lf 16040960235) (lf 16040960235))) (node (node (lf 3691241495) (lf 1080953530431176720) (lf 3691241495) (lf 3691241495)) (node (lf 34638441930803) (lf 774706005379743774) (lf 34638441930803) (lf 34638441930803)) (node (lf 8855446076609906933904) (lf 6493992579054663139336) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419347153) (lf 7010555475006696325162) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 352291) (lf 12885426211) (lf 352291) (lf 352291)) (node (lf 9224227823600260169882) (lf 8265096200508301541416) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 680011) (lf 1153051256509267982) (lf 680011) (lf 680011)) (node (lf 1711434936395464764) (lf 9003056040948131495986) (lf 1711434936395464764) (lf 1711434936395464764)))) (node (node (node (lf 7305658333200028598407) (lf 3162419) (lf 1153055660998295662) (lf 7305658333200028598407)) (node (lf 10994520700901422022666) (lf 7600815242275805528080) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8412670170696942895236) (lf 7822284278442500816950) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 103366441533496) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671480967) (lf 3178857) (lf 10671480967) (lf 10671480967)) (node (lf 1071961176328683662) (lf 774702706844860440) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100949364644900102929432590) (lf 14161510460) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016382146554406048989228) (lf 7010555471708161441828) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10330573028832560988180) (lf 954870333587488792) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015642841239) (lf 7600896314765679738910) (lf 105015642841239) (lf 105015642841239)) (node (lf 134705007206549) (lf 8560054936911655288840) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662515) (lf 8707800044979138199594) (lf 16443662515) (lf 16443662515))) (node (node (lf 1026913085091496068) (lf 16107462768) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115691405495) (lf 7379517379178834346028) (lf 106115691405495) (lf 106115691405495)) (node (lf 1126020867216195738) (lf 8707655917696434176020) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 17248952545) (lf 1153035866164822072) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 8707908141265799938108) (lf 1335429)) (node (lf 57727112241189) (lf 954870335869190202) (lf 57727112241189) (lf 57727112241189)) (node (lf 1581121) (lf 113261912113206) (lf 1581121) (lf 1581121)) (node (lf 141302345474257) (lf 96768163708966) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 92919001325701) (lf 3293509) (lf 92919001325701) (lf 92919001325701)) (node (lf 59927477755949) (lf 7379517363785671557136) (lf 59927477755949) (lf 59927477755949)) (node (lf 99135754527523827993837576) (lf 8265096210403906191418) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66528037642343) (lf 130854635290686) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 114910844559497) (lf 3408249) (lf 114910844559497) (lf 114910844559497)) (node (lf 12953460905) (lf 864774699392434200) (lf 12953460905) (lf 12953460905)) (node (lf 62128917192783) (lf 1071972722542493758) (lf 62128917192783) (lf 62128917192783)) (node (lf 1958119) (lf 8707718976887310499876) (lf 1958119) (lf 1958119))) (node (node (lf 1302683) (lf 878301994170105896) (lf 1302683) (lf 1302683)) (node (lf 106115288719513) (lf 105564391079976) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777815) (lf 8560145008904202862600) (lf 1777815) (lf 1777815)) (node (lf 8121147447) (lf 8560136023695180660784) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2483200005) (lf 3424537) (lf 1153049060707205182) (lf 2483200005)) (node (lf 57728185999369) (lf 1080973872671359048) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115557171377) (lf 116561118134336) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876131) (lf 104465013653546) (lf 1876131) (lf 1876131))) (node (node (lf 1269899) (lf 3440975) (lf 1269899) (lf 1269899)) (node (lf 15906218149) (lf 8265042144118633463824) (lf 15906218149) (lf 15906218149)) (node (lf 128107132035209) (lf 1080973869248512072) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108474212521) (lf 17181769832) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1243039678253408260) (lf 878285499884830736) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 11289668611578869858322) (lf 7084306415907579953182) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 114912858284177) (lf 97865662087176) (lf 114912858284177) (lf 114912858284177)) (node (lf 13577312604388730732592) (lf 8560118003799113007142) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10551960965571011592206) (lf 900827139401121836) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 94905178124558541550600218) (lf 864783492532666408) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901705) (lf 101164599672846) (lf 8120901705) (lf 8120901705)) (node (lf 2056315) (lf 8781695110963702595632) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4764803079) (lf 3162407) (lf 8781713142954398154832) (lf 4764803079)) (node (lf 101716705222793) (lf 83572547584016) (lf 101716705222793) (lf 101716705222793)) (node (lf 1613893) (lf 123159127523406) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 130853695766576) (lf 7047258149) (lf 7047258149))) (node (node (lf 17043571204103) (lf 3490139) (lf 17043571204103) (lf 17043571204103)) (node (lf 12819193999) (lf 7600770210677578252312) (lf 12819193999) (lf 12819193999)) (node (lf 59928551710789) (lf 1008922872817385556) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846282987) (lf 6567806592340562624548) (lf 16846282987) (lf 16846282987))) (node (node (lf 12282175639) (lf 878288798956634136) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730989123407855654) (lf 109961766567966) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 679955) (lf 7231862342004387381256) (lf 679955) (lf 679955)) (node (lf 141303419314353) (lf 9002803834970951778346) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1400995) (lf 13423108168) (lf 1400995) (lf 1400995)) (node (lf 4094124077) (lf 1080956277599633448) (lf 4094124077) (lf 4094124077)) (node (lf 1007643) (lf 93468420816916) (lf 1007643) (lf 1007643)) (node (lf 17249034479) (lf 7231970454783723536440) (lf 17249034479) (lf 17249034479)))) (node (node (node (lf 22541666230281) (lf 3359031) (lf 22541666230281) (lf 22541666230281)) (node (lf 10994736881380117200906) (lf 7379472327789397770256) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6912860231) (lf 8855364996966898057270) (lf 6912860231) (lf 6912860231)) (node (lf 15369543845) (lf 127555697705016) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187857) (lf 3178861) (lf 1187857) (lf 1187857)) (node (lf 62125695672361) (lf 109961363914776) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912858267791) (lf 15839420524) (lf 114912858267791) (lf 114912858267791)) (node (lf 1080994218402152620) (lf 8707655926492527198244) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 84122774184073) (lf 774708756708950046) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925158) (lf 7379562407478526738462) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406036) (lf 7231916385199915925512) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 9003056036550084984874) (lf 2007157) (lf 2007157))) (node (node (lf 10847144904496058220550) (lf 983107) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12953575607) (lf 8855256905078282829868) (lf 12953575607) (lf 12953575607)) (node (lf 794717) (lf 8707800032884510294036) (lf 794717) (lf 794717)) (node (lf 141303352131776) (lf 1153051259327840312) (lf 141303352131776) (lf 141303352131776))))) (node (node (node (node (lf 1335431) (lf 3375377) (lf 8781713131959281877052) (lf 1335431)) (node (lf 31338833174537) (lf 107214866939962) (lf 31338833174537) (lf 31338833174537)) (node (lf 35738222010417) (lf 12214796342) (lf 35738222010417) (lf 35738222010417)) (node (lf 140752589652176) (lf 104464745218086) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 110511187435657) (lf 3375433) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915460059301) (lf 7379535378184181071888) (lf 103915460059301) (lf 103915460059301)) (node (lf 128106595147973) (lf 1008908579166224442) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 127556503011396) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3422724115) (lf 3506553) (lf 3422724115) (lf 3422724115)) (node (lf 16174817457) (lf 900803496411463704) (lf 16174817457) (lf 16174817457)) (node (lf 62127843418185) (lf 1062977069569114216) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946257) (lf 8707908128071660404772) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671579275) (lf 900827139132686376) (lf 10671579275) (lf 10671579275)) (node (lf 105565532897448) (lf 116559507521576) (lf 105565532897448) (lf 105565532897448)) (node (lf 2023623) (lf 8707908112678497615880) (lf 2023623) (lf 2023623)) (node (lf 16577880247) (lf 1153024870511509552) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10000343173) (lf 3359007) (lf 1153052359242137662) (lf 10000343173)) (node (lf 101716705222823) (lf 116559171977292) (lf 101716705222823) (lf 101716705222823)) (node (lf 869299194305118384) (lf 13422395464) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892515) (lf 129753781469226) (lf 1892515) (lf 1892515))) (node (node (lf 11476787339) (lf 3244369) (lf 11476787339) (lf 11476787339)) (node (lf 12819243179) (lf 1080943082922934288) (lf 12819243179) (lf 12819243179)) (node (lf 8560226109437932765320) (lf 8855392028460266979400) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8855486620552901755048) (lf 134156391448686) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14295441557) (lf 10939924496) (lf 14295441557) (lf 14295441557)) (node (lf 133603213631667) (lf 8855193846986918133790) (lf 133603213631667) (lf 133603213631667)) (node (lf 132506252353737) (lf 107761266884616) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363561) (lf 8781496947082539794470) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 86441664369572064459407374) (lf 94568939716652) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 103916399648939) (lf 8855301938875533361192) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564368585) (lf 127552879132686) (lf 14564368585) (lf 14564368585)) (node (lf 2056427) (lf 9003074054247129382960) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10134560903) (lf 3326247) (lf 1153055658985029712) (lf 10134560903)) (node (lf 6789194545579406164104) (lf 86871082516496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 97926681079912863791333380) (lf 131955623329876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 103366038880306) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731956875) (lf 3440993) (lf 9731956875) (lf 9731956875)) (node (lf 16040583335) (lf 6862945483724127797272) (lf 16040583335) (lf 16040583335)) (node (lf 12249124497688531386436) (lf 14161313828) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941613) (lf 7674611236765148987428) (lf 1941613) (lf 1941613))) (node (node (lf 12282224791) (lf 10201096216) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091763) (lf 123155906297886) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728659) (lf 6272640657369000624136) (lf 1728659) (lf 1728659)) (node (lf 8892402629997261095088) (lf 8707691958588081111082) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 88255274378863047984037892) (lf 13826023502) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685107373) (lf 109962706092076) (lf 12685107373) (lf 12685107373)) (node (lf 2056413) (lf 104463537258516) (lf 2056413) (lf 2056413)) (node (lf 17248936127) (lf 8781496956978144444472) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 79790579942186610048679940) (lf 3350935) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12550758539) (lf 100065222246416) (lf 12550758539) (lf 12550758539)) (node (lf 13490512007) (lf 7379562422871689527354) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 17181376568) (lf 7047274535) (lf 7047274535))) (node (node (lf 44533509398537) (lf 3285391) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737416572945) (lf 123155503644696) (lf 35737416572945) (lf 35737416572945)) (node (lf 936862535504150670) (lf 950367285326413872) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 131957302001836) (lf 8707664933691781955620) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 119309428007061) (lf 819744752982736926) (lf 119309428007061) (lf 119309428007061)) (node (lf 1515577) (lf 864777997927317534) (lf 1515577) (lf 1515577)) (node (lf 974937) (lf 8560090965708674318344) (lf 974937) (lf 974937)) (node (lf 8121131093) (lf 1153052357899960362) (lf 8121131093) (lf 8121131093))) (node (node (lf 11342766215) (lf 900819985864507427) (lf 11342766215) (lf 11342766215)) (node (lf 1581247) (lf 900814491527741484) (lf 1581247) (lf 1581247)) (node (lf 15101305045) (lf 97867541135396) (lf 15101305045) (lf 15101305045)) (node (lf 3252619) (lf 8707718990081450033212) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597579) (lf 3522833) (lf 1153055657642852412) (lf 1597579)) (node (lf 26940786647049) (lf 1008913531800387648) (lf 26940786647049) (lf 26940786647049)) (node (lf 1441187619047669808) (lf 113262180548666) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 942181) (lf 129753513033766) (lf 942181) (lf 942181))) (node (node (lf 7379382255801213173892) (lf 3490121) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15906218155) (lf 8855274904083629555728) (lf 15906218155) (lf 15906218155)) (node (lf 128106595147913) (lf 1008911876090331200) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 127557308317776) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013756563) (lf 3375485) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766673) (lf 8855364980474223640600) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843418129) (lf 1099008065611399276) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856716849) (lf 1153051257985663012) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269909) (lf 1080971124227833896) (lf 1269909) (lf 1269909)) (node (lf 105565532782744) (lf 6863008542915004121128) (lf 105565532782744) (lf 105565532782744)) (node (lf 1777753) (lf 1153051256106614792) (lf 1777753) (lf 1777753)) (node (lf 66528440295481) (lf 9002866888664269963312) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1351813) (lf 3490079) (lf 1153035866970128452) (lf 1351813)) (node (lf 128105521160359) (lf 13087211596) (lf 128105521160359) (lf 128105521160359)) (node (lf 1153027620231119024) (lf 131954818023496) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990851) (lf 97868346441776) (lf 1990851) (lf 1990851))) (node (node (lf 11611021451) (lf 3473749) (lf 11611021451) (lf 11611021451)) (node (lf 11879637135) (lf 8855446040869469945872) (lf 11879637135) (lf 11879637135)) (node (lf 1663051) (lf 1080977167783411788) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 6494001601647080685604) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080579607) (lf 878307490117713936) (lf 2080579607) (lf 2080579607)) (node (lf 1089971177395601554) (lf 6862963501421172195358) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1080987069898670280) (lf 134149546344456) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507191877809) (lf 1153051258119880742) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 104464276177038) (lf 12214362166) (lf 104464276177038) (lf 104464276177038)) (node (lf 9224227824150620029098) (lf 1008898681950797864) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564270233) (lf 6493992582353198022670) (lf 14564270233) (lf 14564270233)) (node (lf 7852630109) (lf 8707709977384637136946) (lf 7852630109) (lf 7852630109)))) (node (node (node (lf 11208351879) (lf 3309867) (lf 1153052362060709992) (lf 11208351879)) (node (lf 8560118009301034107016) (lf 8855148803294062952464) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 117111478853765) (lf 16107110512) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 129754318340146) (lf 16443580645) (lf 16443580645))) (node (node (lf 113810124972175) (lf 3539297) (lf 113810124972175) (lf 113810124972175)) (node (lf 1071961176731369638) (lf 94568200896536) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 61028331806735) (lf 14161412144) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584194605) (lf 1153014974101405732) (lf 7584194605) (lf 7584194605))) (node (node (lf 31337759301641) (lf 864780748853870616) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015777091751) (lf 7822239229252087496734) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762089264516544363790356) (lf 8560036922513145774088) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1990771) (lf 8707709972986590625834) (lf 1990771) (lf 1990771))) (node (node (lf 125905692598437) (lf 14228676692) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356244535) (lf 123156845821996) (lf 35738356244535) (lf 35738356244535)) (node (lf 1728667) (lf 129752305074196) (lf 1728667) (lf 1728667)) (node (lf 140754267586750) (lf 8707718987882426777656) (lf 140754267586750) (lf 140754267586750)))) (node (node (node (lf 84122371432583) (lf 3473729) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055131685) (lf 9664299024) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646665) (lf 864793391090106426) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 127555966140476) (lf 16577798375) (lf 16577798375))) (node (node (lf 1225023082331250696) (lf 3441009) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 11215908654132547092496) (lf 819738700165857304) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1712209) (lf 1071972721602969648) (lf 1712209) (lf 1712209)) (node (lf 16175194347) (lf 9002839860469435924516) (lf 16175194347) (lf 16175194347))) (node (node (lf 972878684850667668) (lf 107212987531294) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 31339772715033) (lf 927828389892030494) (lf 31339772715033) (lf 31339772715033)) (node (lf 679959) (lf 8707691939896383438856) (lf 679959) (lf 679959)) (node (lf 16443654372) (lf 6936804530807277813808) (lf 16443654372) (lf 16443654372))) (node (node (lf 15503646887) (lf 954870335600754742) (lf 15503646887) (lf 15503646887)) (node (lf 12819325111) (lf 8265096202707324796972) (lf 12819325111) (lf 12819325111)) (node (lf 778319) (lf 107763145932836) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 8560172059089269456956) (lf 3326211) (lf 3326211)))))))
set_option maxRecDepth 524288 in
private def p35804 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x55c203907ca3c3038c01251df8a6a13ea8eec5810921476e2d485230c0d422e1f5908aa34321e4440892d11ba20dc46d91a1036147668c1813f11be06c4420c885108121c64898870a3af059c8eac8d723a7244c41751d18dba41928e7c5f90add45968b281b0a31f463c20d51cd924624843e451cb90f2220449688dd106e236c0d885c50c114726200908aa2bf10048af51c78e0613d28e2c3f9037617943ef51c182820f948e051c387f241f28ccd199106d47062d685fd031a46ac0d851bf8f6e1ed432251bd8bfa1454303483f907e463c20e51bb8f7210143f2456f8aa215ba8dcc14722ed46de73484171c8946d60ab907ca367048c0b351b18aa215aa8d7c8dd11b546b608d833aa35706140b351a9827e45da8d3c40d234b1c143f140a588ee1672051c0a3001202928d1c7b907b546862bc8608a33f1c2c3878644a33b1ecc1e687c6a3371bfc3808644a33324b446943f187e2055c0dd4b3982aa2ce28cbc5f9035545ce2d3854b22e5465683f91938836464646d918f91ba22028c6c1230355462e06a80c30049462609b81aaa30f09e4322518587fa055c84551838b5a18228c0c92d10f2106a8bfc135026200928bec473097545ee85187c6a2f3248c49051778c020f840c681b09177230446e89290f8d226645d8923113122f648988bca2eb152c2d085610d4a41fa8b9c56102ce45c645d8923105945be20187dea2db1f1c30490a3a14624828b5c0d101f945a646e883ea2cf236c46e8916a2cb106c8b1c837125a21e28b0c14f0f360dc28afc14b2115075e01981d6a2bb16dc2fd856ca2b70e242d9816a8d131a24343859ca2b31ee48abc79b0fbd24260e686891211455648b915391ba20ca8a8c8671085453e32e86b4a29b197c35a514b8cc2125c35c51498cba1bc28a3c40f07b544860e780b1224145160e183ab050e43ea8a1c6330efd450631c877e83b3070c0ec513f868a0e5a88fc6cd0162447a892c1d10ed20dac8928204a27b1d1432e868304761ad287fc1d121fd44ee3629139815209aa89bd0e3108544d60e88767067d44ce0e8876b067d223e468888ea263213c42141db8386076a897c6650efd44b633f8644a25711dc01251298886156c22c41d583860752893c1d1002a0cfa892c0150685448e1f083df1691448614e827aa23f0a7c13d511d8b6e167288dc1c30c9e076a484c065040915a602285689003200448451198d8e1bba0cdc19d0336009288bc7330ddd445633190e6a227105c18051118cc607a2887c85d0fee430a3f8c7f1000d1fce3f9800691e3242c478510d8886195c2ad845a90cf246c433510b82d620164028834a21321ac485885c83cf072c33181e6a20f19a4882c1cb03cd241e030859c88d3112423442ad911a23dc48341e1839600fc15681e090b3216448d8886a20719b40f1c1cb03c544060e5803f03cd43fe08d90d691e72004479484f9236213a87ec1cb008e19bc0f348538cfa1ad23fbc7f710a543ee3618268a1f31bb487bc6c90d96179a87ac84f1236218a101c645004a080c32280250f3a43ce0ac8372a1e31d9c3bf50ef90a2216e48e885aa1db072c01f81e0a1d7045c19741e9839607a2873c1cb21cd43a60e5866d21cf00fc0f448278892011c33784648ffb1ff441350e58396198c0f150e392362162870c85110d3247443450df839200140248331068a081286ec5b721b717ec2b750d99216222a86bc7670681435612190d383960782868c1cb008e19bc0f250cf91e2211e4858846a19b195401781daa1971b5405d827aa19317dc2da86128def0ac4379c6f30c521bda863c2a90ddd430e0e3805103dd205e40b90bd925a20da556caad218642f428b850115752ab686390bd1562141455650c7a18e32bc2838cb2a18f147c2898caaa0533f9c8068411205143160e88191032a0d02861c5250a32143465f5067a0ce4182860c5170d26412285fca8915f601c462050bd95662adc2858aaaa177013433b81ee97132e2434b8bf6a0cf419438a9066a17302ec2f350b78cbe1df25bec0b90bcd2dee20f8b379222244c43e4b31966e2cc45be869516f542d6481889ca16716ec29c8612970b2d3c5ad869316b12ce606c90ac966f2e1459c8693166d2e1634b869917091af63a686bb8d7a189c35d50b18aa216d42ce50af842a08246a850ad831e06e224bc4a7092e167267bccf70b3942ae1e284bd8f7a1eec3224197832e009225bc4bd0b1612da2b4c4490ad219ac23450a9839619bc0f446cf8da21b3c2f350a78322064c01250a58b7e060a352c8d50d47248c45d461b8d4a186c35150a392462352850c4c109a9427e26484fc916737fc1218e468f9b16743e685e68fb716743ed85e69007200c459509d8a56426e23984faa13311cc29584f6a12f1ee43f050958f361ee43f282d30785424e3dc876b06810efe0b58185906e24b4415417b830a163c0bd43bd877e17941de50918cea1b1437e508f8cbe1aca846c0c70de1422e0cc81baa113165c2c69087813612e2842c9f113da1912841c5b307061ea283cc3e320f1420638d8717201d41fe2fe85a10bd6182283ec18f037541ee57d8c3506f6305a83cc147036141de2fe85270b5a183283ac5ed0bfa1474839c5ad0c0941c6057906f8166179a836c63d0c52010c0f4506b82360cfa834c1c303ad3c6e329865b1e35) (ReplayFast.packedGroup 6 0x1672854c5f70c2142560a980249ac717fc94549218bde2482496c5fd2395248e2fe91a0923b073486f491b8b7e49e2489c5eb22e9244601f90a892170fec84a49038a5a358a47cc5fd23b5075e32d81d691ef071489c48f58d92431a476c213215d23960e490ea91c7086c85d48e1838e43ea46ec1c3219906ce30081b283db07140f6460d8bfa1832198c1c906610cce0e48332865f072419741ef838a07ba0f9c1c503e509ae0e3826a84cf071c133426d838e09b2134c1c704d109be0e3826e88af110c22b44598886116222dc44308b5138e2ff84e28ac3152c2b0455d8a961572305c5fd0c1506de30081b6835f18040d741b58c0206d2273c5ff09cd13862ff84e089cb17fc27245d191ba174244ac8dd1129207646e881c913f237444f47f592161fd2404c90b1011232648e88c88fe724743f94889923a2222411c91d1045211648e8844914b240c452481b9206206a2c3c9130b0d23464898910918b248c46248a192462282463c92d118d21d6496887490ef21dc47c48cf90ee23b2448c877112111c6468847090272344409480b91a2202a412c8f71049189648d86248fe3246c3f848cd923623d2312c8e10c49232e47286249193238c31245d1919e1742463c8cb0ba1231646685d08b0f231c2c348959192161a449c8c50b0d11c644a84708fff224c23840078ffe001a3fcc7f9000d1fd63fa8006a55319dc0f8c1c503e118162fe8604a54f197c3bf52a5828e06c630081b0a54716b4303c5fd0c0d4a863b3811d06b60cfa94fc18f253b052c0dd50838f1e420a83cc60120f1499e2df9266a4b314b492c51ad83a246b28aec55122b944963439124a21b00c4886513b838e44ea86bc1d121ad424e0e8909288cf1124233476d8aaa1db2090c557024107960e581e4840b073410245738aa215ca2b6c5510ad915c62a885708997113426544638892118a232c44908c911f6225847c84f7073c13d434183a20d021a1c1d106850cfe0e8833e8677074419d433d83a20cf2835c1d120d548be1fe922ea23f073c88f50cb839e432a94dc0c3017a4a66012917f029205f229ec5f90a794a5e0c7929582ae101c0e0529387ba4692948c4750b394a3e59c80bd020200940a890aca51b146c36e9052a51706bc2e684e2a51311cc29784baa50f1bcc36e8eb4a50b13042695283802a04ea839c5ad0bfa05ac8ea9072a50316b483f910ba216237a93fc0dd033210040de527d806a027293dc6330d6949d60a08354a30717ec0d5813922df04cc47840d98d320362478c0bd0049236e239859c914f113c25a482f8dba20ba445c8f11115227646e88a690672214494482f8df21ca22b5c7b922dd123e2fe918311b6235c46e8913122e20bc92b40d98aa201d42d9838b24ea16142c0816b106220cc48188dd113a245c24787ad089e1dbc2b540d581aa036401252578b660e2c03a869924ad18262fe8608a4f314ec04b817d0b3212ea490c5ab124149de1c0878f0f5149d62a885b307161a6493a87ab0b06245448b890311ba2274419848f02c6113c091856ca4eb16cc1c580750d3205ac8aa87aa924324843e352738c0204fc0d852718a12494a20ccb37083149be8e9816aa4db048c2b748378af220da44dc913113549ae8ea8162a4d320bc489887d083529be03a8a6ea4af495c0b552678296025c0be52598e0e496292ec70524b921ae485886aa4cb459c3d552638aae1672930c78f0f55497e2059156a4bb10343f0525b82da225a92cc0eb2135157e2a5855ea483490421052158c02485241bc601083e21e443e892d122620dc48881b124af16143d552558d2a1a645fa525388da1242928c72f249f244448988fe8ff7001c46887faa3b318048ec524d827e059a925c2091c81492604b853b0221491e037816aa48b05ec921c17d029e0e5a6b1c473238d35562cc817c918342d4418488591ba230240fc885103d22ae6cc8d55041e358a0b6c92d1155058e0b6857902c520d641a85ff09ca221445a524182ce48fe8e9887ca47b1a642d7807308da1434248523b91be48e644184209203240c48052378a5a426a8b2c60122c924863d4836f86de24828b1c3e1027e106c8b19176a46b45e443d523387fe066484a922ea44b16cc9125231a41a1ea2917c157245b06640e051598f360ffc8ac922b8f72489e91387e4a45312fc2f352278e0a1fba912c16722aa1ea21b7c923121d0db61b6859b06dd488e09f9172a44347743d2521f826e053c2dc817ea43b175c2ec83c0a437152c3bb8560a4330f3420d521787fe456290ac1b122c6107a909c6930dba3aa2908c0972149483e3f6853ca41b1a8c487520b811601fc0125209831e06e459c80d5020e45fc0be516d8bfa16ac2f7916ca1bb154486e520781fe0ba4902c3f7086d480e01a80ca90df24b44375201921e1ea28c4c5fb231147fe38591faa3fb0fdc74948c3925a230c2c351fb8f2a1e64322518187c646048dc51f9a322107a86dc55121b547de3b787a8a3eb14dc2dd8610a30320dc1e69180a3e70f7c2068e6891072214441518d879246328c7c8db079a463a458c903116147c6038816a8a7b14f430b51ef8d261b7480751ed8b5e461e34987aa897b12f48c351eb87ce47a61ea843687e3063c1f846058b521484302518787f60f041e18337230d479e29180711a7147968388024a3c7)) (q (ReplayFast.packedGroup 6 0x304c57493e72445157e1c9855f27ea0e34a02812306ee5124a148c54a8931e3c1bb93f08ba3174449454478f023aeaa22c0f11b75510e1fb843ca88306341f291ab828e46ac952543f87ee50fa45dc8bb0ac150fe3f5830f034a10f29fac39327e950f63c793f0a87709ec16994398f6e1f922afc38d182e5014613839302460ddc2af93f5a7ea470a8e0c6e50f91157e5698afb18b22d6c2f9818d07ca470462e85f90fd64fac2af883b0361157e6208afb0b4e22f42af8451189550de358853b096d50d62c78614a823483c8599410a8671ddc62a543184fe0a341458f5ea85f0a141438f9082b704640ad528380124a0aa16c043285719b40f452238bd6488aa14caf518222d548e08c20a84b16aca125427827e46ac9394ad3828e050456954258b4a16cc59154238be2158224dc4ab09361672a10c6810cfe1672a0fc5eb0ac1333e59385ad199d507645084d8a83717c426c92d10ac15066142828b1ea1505e33482af03d1475e8eb9074a82b05040b354139cf210ac743541198ae1a4c61d540f88a2157a810c451204150368d78606a8171ea4a04d1670c0d501e3bb932aa80b0e4c1ea83ed27ba046c9f954038b6623448e987ab0b0a059aa00c7b927ba1f7c3b4906a96c704fc5b142678152099a9ffc5310c2d4ff62fc8614a7f70fa49fcc27107854fde2188614a7eb05449f9c03d02754fc62d287770be64caa9f7c14124494fb62288e9aa7d716ec30a53e98c2a108c2c781baa7cf1ddc60b485b90b621929f2c4730a5a12ea9f1c5270c154f861f18147125a106a9efc09b0722053c85253dd832a0f029edc45f027245729dbd3b709654f668cc93a694df2e1c0378a6ea7af1ddc3d453d5a5d2061499f53d3a2f220e29e8c00b013d4f2e34993caa55f0c3c95740079122001a9e7c06f01f94f36174872aa7970ba439753c981d613f29e3c6dd09b14f163128886a7871e6c8d253c1a606139a9dfc3ed277b1c143f053bb8baa1842923c38b248d49f602c927ca7730cfc00d800d01954ede01d8468a76b11342f353b3871a0c9421c53b1a73e18229d7c3ed275b1c1484b53aba5564ea68b3907ea74f17ac30353a5a33241fa9d1c3c90f8d4e861fb87110fc54be6038869325f14e7e1f2818d11a642f495246af8cd2439a044c25d0112024c01246a98d521abc322539d80de0e2c839539b8eee2f8a9ccc71105c94e5e465888f08ad0f063dc83c0a72b22848bc9312a72701bc9c6838b122e4e468a9816aa71f41fc46b88d10f521614940538d87161a543d6538b8e221f9299cc0d1267213929c4c27907854e1e06881aea70b1b745ec538388ae076c386c89110991c2638687090c894e0648f87c2a6ff0344973537d8f66231a44ac895122d4d0e9a181aea6f7210448c5379a35e18229bbc7650efd4dd63dc87e4a6e711cc27a5371810a05340be536f8b9613629b6c8d11136476a9b5c5ef0a36181c46a88a122f24c3e36e930f09a54da649491af0c154d9e04b817aa6cb16342cd817ca6c7010423153618b3605fa9afc46d21f54b3e2f585a10a2a114496752d5a5aa15829aec1c126b7038c0738024a6b31e8c738535788da358a9aac0730d3248828efc70723bd4d4e04a817aa6a302540c1534f866e1db29a6c66f08d14d2e74f8e1b041e38029a4c8b111b14d1e0a58182a68b0e5c0c153438b06138a9a0c50321f54cfe1f2933d831a4a9299dc14d25314ce62e681aea66f11cc2a252098296482299ac44f0ede46c2999c59709f94cc620581baa65f15442b6932d80824bea41ac13f01a220d40b3532ba4621582994c04108c94c9e3b5906aa64b20cc3e153239142136a990d1d325ed4c7e05680caa63b166c0dd531b8a5a4bb298cc5370bf216ec309531788da034497b931591361242989c6dd26231364987c5cb0f8549be93792f6a61b055c3cd840b06e14bce2d8876f0ae6113c24992f309194c2e3cd840b0fc947de8fb856ea613015404f4d6381a2358a983c40d260b1ee43ef5303916220f2052c05d01494c062c287a8a5ff1a3425c52fd8b9a135297dd071019542a62da90a8a5f34ba48aa9260913322642ae52f7907622bc6b152f5a5d2455484152f38b061e8c0b552f1a3f61f72977c0350196004c04f526d8ede49b2279c6cf09e6132a930c38324c14bb623984f6a5d7114496d52e982820e0c0b552e788da138a464c8c911d14b9601d8462a5c71a4c91052e18cca1bba84ac15921294b7e07084f8a5bb038408852db8bd61ddc83f86a58d4a157296cc8d325af42f40d752d58d46235430452d389a64b4645288bea59f157c35188d50c0d4b3627087291007200c482508f8cbe450c84752cb82a20092964c6dd0e554b1e2d6860ca58b163c85652c388a23a62960c9250f8d480633584648f0f48342ae47818f0e18ac3c051738b4e1ddc2f9856122e61a8c2c29200a57f17e430952bd8982138a95dc5cd09c54ae62f587770c0e1a942b052b78902230a95ac66108c94ace0fa8372a1e707ec87951dba3b61e92958c8d12272472c227876f0ae54abe0fa825ca55b1fc441052ab8eee420a945c16b23a6468293cd1670c19476e2c0848aa3971a4c3d651a191ae18328bad0bd11a6183289cc89b11a21a4c24585810f5543ee26084e0a1d7011423250df81ba48ba866c1f506d9431e01b803b0ad942ee0ac90af80b6) (q (ReplayFast.packedGroup 6 0xe4c57b8377071a304c0a08c5d0b66059c09183f713ca278c08a948b8e0a1f8c3f0858d0f32175c2b6856f0cd646faa0bd41701a9024e0cb8db3037e117c04994791a6a09440788e44a9130f3ca43c0c717bd51de59c9182a82f0fd406e944b282e06f2a37c3f90879505e2c785d9275300f4020856c81ab51a406a538b832a4f743dc906b0bce18e43b4938b09954c9e1e19327077947fe853918281ab03540cbd469037e06f40aa8196a31747ec3f140d781ae036c01243bf8bf641f4a34818f0b1e05540de856d015a01040124151807e505a08ac3bf022a4ea462a838d182631743bb815116ae1e048c590831d76243421587e9217a316c99f8c230f7206541e1827117be1bcc36f8eb2a317108c1ea8e910abf0f946114151877e04542af93a918ba31541c68c130be61ddc0a88c468a9f1ecc3e34151a386166c1fc89e513c6420c48788a122f205442e587af28921fa48c58c5b150a147c9e34151831e1f0c3e386dd0792316c0d587e9263904569d4838d022a305c62c878106ee05442158431086a1fa462f938f18be17ac4f689f10b5a181c46988d511ae237c85e88a123a6207c2a78a8923fe2d6c0c791c328d206f40aa80cd015a03ec01282f501922f8a8ffcc5f267e309c3dc819527f62f8c37986df05ea39322a7c5eb028216b42a78166a317063c59c9469231606f22a7cc5f1896031c36e86f309b6156c7594151a3fe04542a78a8913da27c462c838d182e4ea42d6815116b64e9c46990bd267e51b661383ed272b0f5498951ff822a153c54491ff18be4e3e28d8c4aa3ff47fc6208515189547fe19186b108e2314c2818c4a8a9f04542a788cb8a3a312a2a7d3a9022a31641c68c170b5a0efc9d388d3217a153c38988ca93bb1f7c8ff87e091970fdc46590970fc6309c2cd933f23862d6a465c8cb0e22314a465c0ef09ba1514753454fa752045462c838d182e05041bb85ad274e0e4c46a88a101de17ac83990bf18be0c94358847118a61c1462f87550dae312c26084d888e314b4381875a82a3063c59c946e822b04542f58151275216b41c683770eee51dc83f92db271e235446b844f00d223448e587ad18161a3425b84ff272a303208ad3a90b5a17bc30493a9071a30440a0878f13ba27640a885ad06ee234c46a88d711a2474c8c3908324c21dc43ba868f02d6059c622804f805222842f785fd0dba146c02784d308b2221c4468625104a1ec4096854f022a2312027c5c70982130c46188cb009e11c29e2c4d909b6130c9e2845882a34ea42d6838d290e3044a3688d711a2420c0a89260a8db17bc9d489db8b5a18220a8d4872912311462b8c3b0d1a4ea41bb838d182205042d685ef0c12235c8e9816b00d2235445088d3217a0c940a88b55267e30843f483ed07aa10f20a8c5ef13b6277c0a88a830a3a51b42279479238551b626d90a10f821b946268bdd0a5a0f6473e4151831e157c1c69437018602f459c802508d251b40a881210c560cf2a44d4870eea1dc42f793a9071a30440a0878f13ba27642d683770d22311428a860711a6235446b88a123a61b6628a85ef0b5a17f483981670052120424388c30b8e153c26986d911961ff40965487a75216b41c68377040e17ac83f88d511ae1a8c8bc88d10eee4aac3d4855d0ac21eb44dd89bf0b0a1e2c3c68127290e120c2439072a90f193434f88e711d2189444487b108ae1b643e154858fd21f7a947c0c3251d520e34f88cf10994ea61df8393071a0ddc57d8af715ea2ba4a12878f0eee4ea43d454818a362bc2a3fc4ff0a0614545798aef0e061ac43ad547d9c7e390c1d48e26a8f706640de54798b1e166425c53a5a74a4a92407c889101d3b561468ed4a8ef4ea4841547596a2140c5a95313864610f2581c60711aa235c450917911a21ea43c78aff0fd24c4c5815437813250daa39c2d303814b562f592d4a8e3030c478546f87f2470c0de8151231551b60a8908aa8d71ea41b787caa8d3054483e5467831e06aaa32c07b28c7202c475546189e21512a2fc50328bb1304272545b84e20ef2a2cc147267e06bc57580d1212e1c4457954578bc21f82a2ac141027e2d225b1c14116c54b2e0aa92caa8a703740de54518de64192a27c5a50b5e2c4a8e2c7eb2389513618d86f2a8970fd406e81bea38b4c7430a858d0b1e471244ac8950f554c762ec85d707f24c74a24c3f90fbd4c2601a9308a88f0fe42c687dea4631ddc918543f8e0a1d52a14c3d327f5504646887aaa7d71b743d987c895a703ac0de43bf877e4fac56953f588a248c6918855ca2e345c42ae53eb8f024fa63bb8d118fd63aea569d3f5077e157c2fc922307262b4c61085f927d22d5457a94110c0206341f285b30f66498448787eb0c2e14cc6228c4d0bea0fdc2608d1111894f560c890218996179a569c55f27d22d543f585f927d630ec2fc86150b3e0efc9fa855f24460e4c5418c2115ea01c49ea43bf98b21fac1c9855f27ea2bec2d385f92446309c9f4837727d60efc9079020877f2d6c57d8ad3217e0efc99f50218abe4fd462f85f927d631049118c2727d22d6c1f2830f07ee10f462583d90de64d8c36e9020a7834f040db5405832206aa9fac38d27ea30429f4c5f9031e06ac21893e8a7eb0e343f593e7288d488e0ca83d50355157ea1f93f5071a157c5a4838d0726157c608812306ee) (ReplayFast.packedGroup 6 0x1fe402781470f1e20bc2d585fd022a15641bb83251376181c46988d7217a21bc8e9938516c6254ca47816b0bae1a3c1ee93bc96c70ddc3fc9489012616ac02785ef072620bc19289bb0c0e234c85e933f275e2baa4dfd47f15e126ee27f878f0b56182446b88d10f561a34382875a92a71e3c0a388d310de4e1446b91d3217a16ac2fe855907a6523c0b5858d25261a3a41dc5ef0c111dd6358809927c91a3e0149273036a17240c581890096161c0968445255915c69d88aea809f20bc3fc9489012604541c9838d15d2254c60681ad28aa16ac1bb85ed0c12234c46b90bd23a6523c0b581231076048c2f685ab0c12235c46888d522f2234c60585b7137a27044df89bb0ab22d8c60387b9212e1f7c3c487950f521eac3b787750ee215c422e919b182a1a3c0274b63937a27043d9948b182a1b743e1876f21b5254e1c68c0d2912024c1c9838d15d206b4a2a882f0ff216ac08a83770bda1454304907311a6235446b8071217a45e48e98a77291e048c41d9489012617b41c69313272a0f241ec8c0717a21ecc8e0483b87ba108c93981870bf606aa417d48901261fe42d5811507260e341bb842b16c620ec57489531816148434991870c1a1e2446b88d911a244e4a0189012396113c091876f0ae6175c3f2882f1819254e1c6839310762ba45b1948901261fe408a8377181a16dc0d694550b5617b430488d723a6523c09185fb0ade15b43b7844f26d520ee5b18435086210aca4480930ff216ac08a8377028e254c66e883b0b6e17bc30488d70bf60f4a41dc78f10764cfc8c381470b56306c2f792a50c1133760a38e4507ca33721e9c8d123a60f4a66eccdd0f1e461c2d585fd0ab217bc30488d311aa235c43788c311a2474c9c2844521064984a47816b0ede1dd43b8868f0246013c61b85b70ade30742eb8d90a30f16ac2909279230d36469938d90a70b07140e483529b231c4c3798d0b9c9a2c0e36f938492a71fe43c78b630e2610d4218842b2912024c2d5839306ee2c0c1f28aeb0f7217bc30488d711a247b45778af10dba4c9c3798e4d16c60e4c21a843108561fe4a448093022a0e341bb8adf05ea293c04c89529607051c3c785ab1c8a20ec99f81b115d6061c2e2860911a621bc1a8832d078120ee2d5883b217a234446987ab0e4e18324abd41d11a9254e4aa8959018647fc00985fb15d215442ac895307ca2bac9c589ea92a717bc57481470f1e255c4a987130b5617f406d811109fe031c3038adf15e21bcc58188d311aa235c36f8d0b0eea1dc443788a111a2364426d88c306aa47b4016867b27892d8ea4480930ff204541c9838d16c61fa460a52a591ae474c4f7948e96c72d8c3f48af896c7051c2d583770fd217bc30488d311ae42f48e9933f291e27bc61247f98ff22d8c3f48c5e96c75224049839315f616b41c681ad16c6305c08a8377271e183446988d7217a474c99f8167184e27be09189eb8bf6488a3fcc9ef0ff20c8ca44809307262bec2d68377071a06b45b189eb07ba49cc41d91d302d601a408a8423217a234ca4884ff022227b44f880c301b647fa4f7ce93071a305c3fc83e5272a309a4f5c7f9031a51b23fcd48901260e4c57d85ad071a06b45b189eb13de305c08a855906ee2a244659497254a17140c581890c0e41cc46b806d00d6474c3fc8167104a04b2a4bd0bd11a6524695185ed18954a9699f92a5035e309c1ee80d12922314aa49c83d116220ec3009492a92b16cc349807102d62304249549381a211b42c385c709c552463889096a91f16cc0b35489822a4fbe2da85f70fd6185297cc5b325f149b645091790f861dbc8d8844f09b50f4e2d983d3210546ae227849287a749b40b3411f8f1e4fba049c11507260e3462e830f07ee047c049843115ee304c4f289e306ee52242d989e513c60f4c62d83d5184606341f291ab0246522a1e9ce531d260bd41f28bdf07a6308aa46c33d0ed61da43ef53fb85ea2f7a993c19527f5024e08f83f7071a304c4f289e3022a024c9938c2307ca52265ab91e1a8d20efc83e818f037a04e40aa91e0a64f03bc2fd9223032a04e4993941784e209dc06551f78efe19ac2b6508d8bae17641e1409387ee0c3c21e839315ee0e346098c5d022a0ddc0498c2302821e3c2d985fb2446048c0b3882b10de0d444f0c32d27b9024e08f83f718ba0e34609839315ee16cc08a8093187a4be43f48c5a812717ec4f289e306ee16dc9ed82ff16ae51a49ad809285ff1e3c2d9933f031a20ec8d588d1024647da08fc3f7071a304c4f289e3022a2a14a0b8b57291a10c408f8c2307ca522473c411fa91a1fa462d811f0dba311a08fc38d18ba0c3c1fb8a85291a10c43dc87e918b6103c103811f049608cc124815113c239347548e1f1a7a1a4c471804d10aa213c405886300f60bfc016827d12223a6208fc11f1c9a3a04702828b17be09c4159411f823e09c4379411f877a0f0c08f833f0c5618e4846548d950a5234415882d100a42f4450891907ee0e34609948f18b61c143f190970b36308c99f91c316ad523e1fb8c5d071a304c3c7839315ee16cc08a83770f5249843b7868d0d2630f42db80992512311c62786dd0bea130428284d3089e46c425c85d70b2e1f7aa46ca85291a316c1fb830f071a304c4f289e3022a10f4749941716ae0f9461183d317be1b7c3798eb4a91b)))) (q (q (ReplayFast.packedGroup 6 0xc02a52d1312931528e00c8644a9230134a4854a1815209aa0f8c04d03e151860829460a93f1b1413554838c9e1c7433a948303a9527638e949b8cea1a7aa4cc0512921525e02881eea92319e40f754898e264ec2a40c0ad01d951fe028867703dd4e9e2d093a6a8db07bca2cc69f28ab233c42b544ba26e09aa77fc5bd0c293bce77f8feb04423e1a1a7c22b044a3bca1a6c34f0b0a0d326b5c221044e35aa87ac4a5104d0c0e0288677060643d40f7544980f62244406544787ea514a9f2c46d0a12138a51bca39146e00929ecc315086d32ce6598caf0a1232fa655c51b19554f16282850b195932ae2878521195532ce281851519654ec636386ec88cf12a4330803b08cd4e5604b891b02fa1aac2cc846909694e3e2d4860ca71704dc2fd85b90ada15bc33580c3017a119404b933b02f94c9e01d86610952119298ec6950d262ef2949ceb11c9e1c8c7555289826e15b292ac90111b1472e194843c9ab311fc3594d4397361a4c5c847018e02088410a822d1a851c063808227041e3562380c7011a8d3d2e7a58f5d1e0a09fc7c74f4b9e960a041458ed89e973bb41428f4aa37b34ec70e820d1c052e265c39255171230128d9cdf71c22083c72e51a7850a3a1a8d0c731229d3dee524869314593d063468019002211244cf89a1013a12e434989969def207c46f4ee1a67e3b762d093d89d9f0e042e34d91822a0e6a689c04f0735273e61383e516b526fe76e8f1d05063bca4ddc3ab1c79232ea0487aa8eeb0a1c6ef470184363afa2e3c5ab0d2a499430443bf848a434a0adc15b077e3dec13f8ef6877f0a0c1438ee082b73d4c7a0828d1d9d024e33481e2811b17dc2da8614809f02341c980930856013c562895912aa478408a40d5808a0092049c393011a013c562931d009e0e4c0468ac507f2522404985ef15f60e34574878f0b5625644aa811506ee0efc57c832501aa1ab44df860711ae23443d4876f287e199c8d8815b288d0efe2f785ab077e235446b88a111a21ea48f6876f15de16dc8d88af1089e146c36e84da877f520430341698b82181a0adc5d72362047e2c691a681ab03543f087e30f3246fa06ac6ff0e0247ec8df9448811b522404985ad009e04541c68377023e11242fd808d137a2d2406a818f14ee364430688d723a6470c09e83be811b013c0ad8b5b2912024c2d6811f06ee0e3408a89bb14ae1dd446b88d124c21a3446a88a1089e2d442f6808d169e273c04c928916a651d4850408da912024c0ad804f16a217b45ad85ad023e05041bb838d022a26ec52b877511ae2344930868d23a6235445088d310de1fe422785fd08fe14545c2808d024605a424088c30b8e1352046c82706460e3402787f9022a11241bb87e911960d540f5825b011a1194333810b0eb9232e4b983dd29151dd60279489012604545a887750bda46f44e7477596a217b430385150a3651d45a7877516b1056e0a081150bf6047c2249489012616b41bb818f02b627b406a8a891196183446b91d3077f0efc0b340d581862ce406a43bf824606ac21183be81ab035421191fe82b7045408f815b028217eca4480930b5a0ddc1e9856391ae20ea0adc18f0bf6163c2b1907d084606aa08fd4890126013c08a838d06ee056c08f89bb96b626ec5a4411f822a17eca44809302b60ddc689811f230f163c8e14d13822a17eca44809302b616b41c683771b22183446b91d32386163c09e91b30ad9047e0a085ad0ada46c4091876f02ce047c8e988cb2341056e02781150bf6344c2b681390266056c52b89371272063c8e18155004a02b41fc81bc82b704542fd8d1323621dbc2b681392912024c2d6804f07260e3419191cb2526461c9938b4902b6420c040805d122e04448d784ff16a24dae2f68606a64f0fe495680d5262718bc320877ea55b18b431f877ea5271dbc1bb83c908460f540d094532525472e08a85fb1a2646c43b7804f2912024c1c6837723960f2421183d520fa4a4e5a58b5b0ff224863d98920a3970e3408a804f239617ec68991b10ede15b409c9489012616b48c39083122e46bca259293169e50dc5a88b59254b17b428d8606a30f27c44f68b5b167247fa689c04f022a163c68989f113da2d6c8c38a889a270e3408a804f0b1e472c68991c314ad344e08a85b70b1e17eca4480930b5a013c2fe8377139e512c94988d711a2420c930876f170a15cc3f481231a254a4e5a892798bda46f2689c78f028223448e9926102d2121c2408d130b0d472e4e089bd1692461c53b49cf8b6e163c5a789cf13a2461e83e818f1672108c8c1513981e236f26c8c51d181926ee5b18b4f0bf626ea5b1c5ad0a4601c430691d525d126ee0a085b707a62d4446b9074800f001c22c48c991921a7a4a9c1cd0396096a417c68d28f11fe65ad878f1691013e4a9839313762be4a4480930bde1fe4027878f105e16ac08a83770c12461c46988d511ae2bbc85e88a111a216dc99f87a90f562bac3b7868d07da2bc436e851b16c61734269844f19bb17ec8d84b63a67e2bac3dc87df0b2e425c2db895912aa5164527870b013247ec22e84b8937720bc08a85592912024c2fe87f90b56013c3c7814706ee17bc30488d723a605ac46990bd10de4e14a47868f07ba254c99f8b6313760f4a5b1c58d0b6e1f7c3dc8c25230e306a4ddc5fb0229254ea4480930bde) (ReplayFast.packedGroup 6 0x2e1aaa9c3cd27d648d4210503b831a0f8490a4defa0a237bc2ad903aa6df1f242e1c5c326dd554609981390049507626080d1035e03ec2e2941d1031553e36e87c4830b0f8409f94c9030a456aaa6c5b307121eaaa9fc6e12132427425f86f909b254fc44e8904aa971e94aa4c36f0f85551e0e780b100491a9e35386ad237d5516382840905c9550e28b851f15414fce9f981aa9e9b3bbc9748f4c9f83100c3dc8f5e9f7f1ddc6174d1d860e07d484a827305b9345e67e8d170e3a34727afc19507ae4fe27a9cf531ec63f041d48ff69ea73efc7af83a31ea53efe1d583a51f7d550613d862903d14f5600d855727a954fe370872a92a718bc31b86b312a51e1e2d28786aa23453c32e94c4a6770b0415e87e49f634a242dc92012a593dce2c7933a9e9f036c0fe9510937f26fc7a7828d04fe3dca7a7cfb7050e3d3a7b7cfb120b60a0c7b7553d8c5218c435c553b82920482a9cc5890b2a05fa9b0c58d26c150bea178204a48716fc04b924326cd4b76a7e85bf012e030c94d862f0c6e11a435a947886330c6429a92dc9aab162c6aa551188ee019aa7ec0972a2253f2a9bc4bb096a198423455358bf616e4a97522b80aa00d4050456b880648ac2b54fc58b7e05f40bf809b072d3dae7b58fc507524032a99c5bf251204dc252817c9573147c28d850515714df62a585f11189200ea2e88030e5922662d785f508a21ddc3d3c899091515de3d385770f594c962f885a5264946363c7837d0eee4632992c69308a21e1e3c387aca56706349be509f829e02541c88182905f16943bb855d0f5a113c4174a938b4a4c92548c4090f36053c1c892b292f3039484f497792ee25e40124a8b8c022a2c5488a9328a61ecc0c684c10ba154c60a6808702f954be944952d0cd64ea4232552d826e436aa1ac1bd037e1764a1a552b8bea16ac30388d52a5345e445087772a1d4bb6070852f25d9549e383909aaa4b141426086dd0d2654728c6c5a528d646349f855238b7614ac30955218dba1b945a2551f8bea11449185021810611dc25b84b90a5e1624810551d8b5e17d43bb845126da228c26948338bea1ddc228919d10661572a73c53329ce162c30954e781c21c4427d54b98a66184c2c5858f09ee178c0dc540f8be2503a0aac15502320092a41c22129050c0e10a83029d9f1e3c76753eb8bea4faaa1dc0b72875491e2d99246a5eb16cc97a52eb8b524baa9c6c5b3271902e62ea80b8a85f0734a5c4cb3995632ca9e2c50f2789214e32f88529ad708946b552e984fe50ba667d425199d4b6e2d092daa4c316cc93047ff8b664ba2222c4450ffd513e2fc94e6a4fb08e493e51a18cfa46821dfc039077d4cc62d9944e83af055c99841c38386075aa8dc5f921651f2e2da87caaa33240439755178fd210e23ccc7990f2a46fc8cd87e0a23b154488e551588da1382a89d0bd0c021ecc8bb818d0afe231a279c5510bf6179c05cc0b909e553fe224863f0c5a17eca7f53e589824f92a29c3cd27d546de8db841108263902a23c18f28a53b2e0c794469177112422586350c5a16dc765434f818e0d3c9a98323117642161ea878587d210da1a7c62d0c761124944863f0c6a5444842862d0c7e1e14779834f065218ec31686f5131a27a44da869520b53bce3bb89de869f2634316801103d218ec37a8ef3069e26a44ea86e520b5544631a862d0d7223b435a48bbaa22048c22492890c7618fc31a862d138a277c1e787b30be642143bb85a511755036a068928aa23031c4d4550f8bea4c424dad50f0dba1b944da550f947a1b7c4d8550d87aa06541f683c0aa1745e43e152898bf64a22a84c5b50bee46c2a83c44d089614cc07084f6aa0b112422586350c5a16ec29c8ecb896612d404c86b49b331ddc83048ab9b3222ac10d82271d95540e1fb843eaa03112431f862d0b7253fe3bf91b0a9e7168c2d78a44a64b1ddc992504ba0923e9438c904a9ef718b431f863b0c6a421279ec5e503553c664b5869312c536666cc8f3d041a3c626afcf7b148d23b629d94f68e031c04a7988ed1d92087c6af54fd8892112c2df84b8a9f751e485254f99f0a3d5c1468f429f0b09fc1438f84a10f16fc224844b0d62421aa76c553089628d63cd94ec944f28d42818515144d28d651a850914494a262dc9288a9ef112422580970b7e12d2a7ac535238d4e562df9394a38f113422591c6a9e71c046b98eed041a3caaa78c24721c93b862938ee0a9df17ec2b654ed829e167276ecedd036153ae0ab8372a9d30e24a4754e78a66185a992c5f3264a1582a72c51f25911f2e2fb856c8f8b1f142e187caa9c71b7c3954eff8bf23bfa95cc5ab25710bfe1f2838305fd53868ba81b4a9bf0fa488f54dd8012004c06554db808253663338468a9af07440e783c491c7071447154d5a26207628a8d151066549f6084927ca9a7016404e54d1839e09ec31d8024a99f48ec83f54cd8d8a09a2a65c761066553260c69272a98f198c126803903c952be12094aea98b18c437854c38e8a0caaa51c27504e652e4a518204a9831a1410254bf8e82453aa5ec4af014152ee88488e4a97318d41008024a96f1a0c10254b580b2015417054b396e611445b754b1a276217442388dca95f1a0ca56c059040952ae361826aa9531afc373485b89be424201bc03701410c1642d8304a94f012c03d43018e3a)) (q (ReplayFast.packedGroup 6 0xf24a8b55ad8566032aac0c0892b0256b2ad7caeb2812031c56f55ada6762ba2ad5caf525d62bbaad4cc4d26be30eaac0c08926765602ad0c5150a3a29f2ac0d57511a642f4ad085fb244627044de8c0729920f74ac05477a8ee4cec5a455a796aa51d48b78b3aab4b1ddc61055a38c5a3d3c01255a18f02567c3f48ebaab1707d468e8372aa4f14b4a9344cd899a22142ae5477a67651daa42c7e9242d51dea3b8ae90aa217ec86e915d08ba52123ccc799234952162f685ab0c12234c85e877f26ee1d8ca428c0707aa562aa42d4c907ba5212ac5c1950dfd51de2f685ab0c1251dcac58c10a8ef567c46a917928ee0f241ea83d90f8a1b945f2559f8eee3042a3bcc071b2251daa8bc3f32a2d567628a940d28131ecca0455818fd2522aab9c1cf05651ba637486448dff1fa41f687b9212e42e42f386ff0e06132a9dfc5d70fd24efaa3bc7e907da10eaa21c3ef086d50261e791c0a7871ddcac1533b87e64cde3f493c2a59f1aac3ac84c70de945be372952aa0e71fa4a214c6b87da4c12592c6e509b128be3f483ed087102260448a2f18662c560a591c29563160c8394a2f811230cc8b78c5b259e2c542d583f1145e5604ad08928945f063c517958d187e2be44f489e716c651dc5434a2f8f1e16ac0c78b252ae61ea448b91af26d6145428e8a2f146251dc5584b258b5617b45928cb721061454a044b158b5617b458a87770d492c561f88c6b27562c52635c5590b5617b43bb8c6aa2df316c99b933b22de4b3aac4c14123ad45be1f89573024616acac693db15f227a44f3814123ae2a1c59c916ea6774cdc3b790dd2b1905560c7815520f94cde2d583f12ae64b3c3c787a9122e46bc9b5851d1d962a1a0aac1bd015a0552967c3f11829481e9ef9242957b12e499b84b694e7033427e482f8b6e0f4a044cc3301122d6462d85ab105e0e3c90f958d0f02053c30085f50f36481c1ea83d92b02247c49491af110a4dac28a851d0a0629cc9088c85196e06343d9854b0aba13344634a738de617d455e8a73157616fc3728d1f11b5481e1c7879b029e0fcc1b99161086e2814639c13121264cea55ec54918de2af43528ab098df14747524a058f360fcc0a7838f02f605fc2df9588914f04dc903482f98b617d42d5882f2b0224a48d7888526d6147454388a7024604dcace48a78b56560449491af26d6140c27f892511a222144538a03a51217ec2dc952d2a0219ac3bf86412715229e2d585f52b1a229c3c792770f520ddc9a98b9a914f31cc6358c6f0aba16fc04b8473114d20be2d585f5105e280c0918137026a567c9b584ff0a064b3c2df80972a6e11cc6284a038b5617d4903958d14061e3c502837707261ea496e89172b4346bc9b58515187d28160bd81092409280e5018a052afa31ae63986a518d520be2d585f5105e048c09b959f26d61474543559f91aa1a8caced21b18ad20be4179207a51217ec2dc952d2a024624020866b1f621dfca988641214d20be2fa85ab0c12237c40f88d711a2235435187812b1a33c4543851d1d4a15242a285bf240e0ddc3d487890f1e236c6398173105d481e0bd8069240d562601a843706e6042411c805901414df68bc86a30bea16943bb855d2b124df2352c51508a21a9430352078a3a481a044cb590112316aacdc3bd06b20b7aaccc7110fca1784ac3c4f909fa11cc2a45439a76250e437646a98f9e0b92044d5870b5617d430488d311aa235c85e86a322f2474c044812324361aa457c558f8bce1b3cac746a98246560409f924d02ca0ddc19b806918ae04e42fd855113ce27a409f83f30f3643ccaa890a7217230940c681af019a0c3c35481f504ae0dcc3318d1d03d142e63dc90b90785022657c85f50b56182446a91792b020222acbc6e520c956061e483d507b2560461255958dca1f12ac0c5f50f6656043e440898112031c379959313d630945f086e5079e3a02ac9c6f30f0256345f095918dca3acaac0c6e517c102261f9813f0bea16ac30488d723a6234c85e8089031a06bc54380cd01a2491c62895811735022604483f3184a17ec2a8879b032a1ee49ba83c30bce1b4c058958f8e22132a19bc38b173502261f9813f0bea16ac30488d723a623443c0958d184a4f740448377071a0d642bb816b1c46086c5cd408987e606543dc93dd07860cd419b8fc12b1a1bcc0448be0ab1b1ddc62b40898dca1e047f6808918ae4bac61f558b8bea16ac304854b25b61ddc46a917911a618042fa818d0f66231cac4c4cf0f85561e2d585f50c12235c8e995732b0e048c9268af8ab0f55cc2fa85ab0c12235c46888d3217a30543c7933f0f521ddc61289eb18ad561609f9246ab0745e445085f50dca4c42ac0c1f5061e4e62abfc8270ae54b3e62b92cf187d55f604b85bf2a624a6a96ec5bf012e54c496e817caaf7145455855798ede55de2dc952ca55f0fbc9ec46a9871a4aba13cc5b302d61eac034868d04b902261bb838b173627a40e7830f03ea09e413b86a9011155d62f689daaae72be41c18c14aae34934ab7d1d513b555b609b8fb1218e05f2ab5c7811d661ddc61d556986de15daab3c777264955961c48aeeaac70bcc20f5561879a458aaafd2350f8955762fa83cd28a6556e91a841ca2fb16ec295917c906f06341f088372075556626080d1035e4c0c2715557a4a21eaaaaac2f905e6) (q (ReplayFast.packedGroup 6 0xc9436e80a529161f7475a55cd8746308aae5c79b0fc55726585838318c54e063d992b3270156ee2208eb52b430aac37947dd8bf656e4adf93b10dda1dfc36490db0b1a1f72052c5fb2b4227ac215948b081e06b419286dd014a17d4add95c921ba15cc2a493290cc2430461e55c986ee1dbc61187b30f86249446885770d2a013c5cc55c7a19602c4ae2c5e72b871edc13d55c183ea0b72addc5fb2b7e1bb43db95baab7f1994adec6670ae556eeadc877f2762436c2c687e4ab7318ac31c86ecab432bdcadc948b014a103c0d683252b7603242fd81ab0dba56f4ad090dd22ba1174224877f0c821d8c8538477223a0564aa48e70ab7b0aac90255bb8bf606ac0c986dd0de6032c9ed95a0a7f74fec54255b9a9160f6420781ad064a029437986dd0bf6568486e915d0b6e1174adbd377265d56862a48a850a3e3a82ac4cc6317da2e8c7c8c3cf05de3e421b8c6bb263a3aa2052c0a50b6a473c3e5951b0cd6030c23240a5a916031c379840f035a0c9436e8eb50bf6488c06385512b1243748ae85b727b61174224877f0c8218e43b18371086210d421591ff017a11dc052827b223a018c16e4371ab1243748ae845d0efe1d8c320844927b6522c20781ad064a1b7406386f306e247fc23b911d02b2304c57b83831ce10dc6ac490dd22ba11743bf87630ece19049ed84490ede103c0d683250dba0f2421387c5124a234457b908318260dc405e9094ab13103c0d683250dba522c06386f30bf6488cac48431086a030c02786bb263a434c7d6900f259e3c5aac4d48b081e06b419280c70de62bdc36e95891ce20e0c1c58b9918260c8ca2155898dba0f2421984271ce20e2c5cc8c23187a4fac3498517124e240439486f92a0655261c18c12aa071e6c3f287b703ea448416f548b881e06b4389844526321fb404685f90c2e13fc91193ff241e1e0475d93b38eee313457a8c21150630ec09f818d23ed4ace30092b2996b16942d78cb4a59f0a2c5ef4b5386521fa42204571829e304a222c089088a0c945ab8571158a16ac09183832b12295c1a283291a261bfe3f495028ae32b142b89485276515c65a486ff14ae1fa41f9879b0a3a41d43f1857111a61be4381858302da43ec5a946ff865216ac3cd86ff259d15c62d581232a9215c452b87e907e60c84a4591d6aa9316ac37fc3d90ae317b4ad089290fd20fcc8d787e326d61c0ca3a43258112111419285710dfd5106281936a8ae315c41a293b28ae3048ca00857088e31fa423845718b5617b42b85401828e55d41c191d5291d1bfe04484450dfe0c929d9c3d50fd20fb4a0046ff95ee048c9d99441032a0f54a1985510bf61bfaa20c78f0706051c91253b382460e0c2d992dfa882308a192c44501124b7c19293b315d1472e1ea87e907da472a9d9d33b011128beaa487a8887302c40654325887216ac091957511ae474c926838b06ee4ecc1ea8b8b064a28ba9d9c3170b56048caba88d723a656dc92644398b56048caba88d723a649341c5837711aa45e446990bd0bda4ecc6038b8b2992502419287e907ba2f441ec8438a76716ac091957511ae474c926838b11a605b485e813f0fd20fcc3cd87e30fbe1be438187af2b724ecc8e58a61172a147499c55b986ee0f248b6843f0f461ce475755b786ee47aaadac66d2209560600991fea9170ddc21c459387162e62222c44516ae522c22280890b265602ad9c5fb2aff4374abf55b18cca1df22c9caf7070606541ea83450fd231ac2c986ff0bf636443c094331fe511c63818470ab573d847a8828b1dbd569e23c84fcab032bdc61183f7068a344c1f283830fd23f8aa8bc5fb0bcd522e22292df81124cec60945358a6a1c1c96f547799061a645d4538588e64472978ce231c1239441048b98a59f0fcc93cc7e9087947de236955896cf09c416f482f8bf6208e8fb90da8db31e0473a46ab8d3217c42288786890302dc172445581d20092222c08928ee1204562844508aa16ac5a786d924f111562228b4f16c6295a222c6ab018e14ec1948445018e14ec19484552b4d111686e89eb0ede111236cc0c70bda235446b917911a2568495589eb16a91aae0a0838314ae41d49d588d716aa17ec4174481a8ee022424086d912b22554ad587e90d551b6636c80c70a760ca42d5882316ce4dac281845515e52d9e29d83290f1e235c46887a924ee1e941bb8ad50d1a02643f4825f02a21d7236cc5ab0bda208c36c860890471dbc3bb90dd15e91b6646990bd11aa293c28e9583267e153656f8fc115d512060a3957511a6235446b90bd114223448e9933f24c2420c411864b0ffe0e0c3c7886f270a16ac2fe92ab0ee22d9c34884810db215344614b67987627ac60d4823aaea235c46890830ede43741c1957511ae1e3c0a388d310de4e1485e85ab0706474c92687ff267e23440a3878f0bfa4aac610868f07ba545a355c3f7291511c648184710bc2131c35592f08cf70fb484b44458b5617b4841890f122e45e48d7936b0a06111422ac7e90e06240c9678470888b2d9ca048b4280a7152ca11855d1186045c22a80530cf604a44118444aa2f1fa49d65477ab022b14ac0808928ee16ac2f68b49290a545c5a785150c0e23548bc80c72b432d2ca048b3aaa2f17b45a78a572b422d2c83a80710f66123c97588d716562d5444d91d3064a0e342fd92f322da) (ReplayFast.packedGroup 6 0x3f263c09433067627948198fc9223e4c74a988025285e18bcaeb531da456028402c82dc9f8f3f1c0e8833b067a005401195b9253216fcaf04fc793ca40cc7e38fc9a03257347e44fc7a6ca50e4317865d1ee605f42df931d202657347e35033ab9e3e7a2afc6f32b12157c8194a738c0206343d9937c852b56dc453840f0f0250cc3f480890dba29cc0ca878507da1ee41e18eb3052a1bca539c40f0fd2022436e88a7286617d4adb80a50c0257d41ee87d707e631546118c130a9616940c687b327021e3c0a3937d097e130441c8893189e06dc2358a72abeb50cc3c0843718aa308c3d98a9302462814ad08c1307ca40caadbd5b7114e1e04af9d4331d7556de4538781081e50cc3f4808909b62e22453c0a5114e57cc05292890b7254b433581372b6d57ce50180a4ab6f17ec1ec95b6abe3011c9a655e780e23502aefc6290c621ad2aeac04322095726370872eab7712bc35d43b3838e07241d9551982360d02a43c5fb28a315cc86e95bf26514fde18d908f2a114ece2da91cf24021f2a9bdc4a5218e119296fcfed1f0e1c8c7f55085862a421295ac4772239486e1458f1e810302040fd825689b70f6437944d789ae170426d5021a10611169bd933e86e31b8473840a586e2029495a84450dba40849fb4bbb8d2a2eea810c4450e261bcc1ec921b1b221fac1f99020a4371ddc57a921b172e0e2c3f58e76924f5464493521ba4365754222521b822a111438986f307b2486a95ac0a528660dc27c8c3150f0902969f780a496174ecc33385e70f7a1bb22c9c7132b750c6e25192b4814b17ec2a883710ede111436e871315ee02941ea819507da1ee485c93dd0786179c36a84cb06362e642c992df0d2a031c3798b0b0e220e6c1ae937486370f541f6804f218102961b88af70ede111436e80a51732164c34a92df17321c4c18d8f53062a2e6461194511f22521aa28c3d908622f7c1778fb8863717ec18d8b0aa5bf2e6434a813f2b9e2a1428f92470e5e24044184b0b9fd21aec2db91b121fa11742548efd0d6a35fc10686831e610c6e37983d9063e4812052c04f014a111436e871306361bcc585830f27f63932585c3f72bcd0c6e0278af70b66048c1ec831b086e0fccaa492df18250dc61b88b0b0f02344290dc31b2bbd3fc62d2921a964704548604b0b888a1b74af88eb30bea0294091844506e23fc436e8b230f662c2c389920d9f821bca585d425191e2c2c5d4921b241a4e32591ca930f862c8c5e3892511a24e32a26c1950f720f0a7f8c371014a111436e8713024617d4af8944d2bde0454a1283d9063610dc1f983ed0fae57247c38ff10e3a15dc48786a322f2486c3e187b3191d513608a94510882513483255f186e21e02ae4d5c92be21ecc5498c70abe357241c187b315262c8a1b8d3ef06e157a60cf85e6ab0350a406553b38cce1b2c37650c1861e10da55ec38b15bd0dc622286dd06e22af2810d5a108792af63898ebb1cc63ad21b8cabd088a10d41b89021009e573c728502186e2111436e87131d663d4e06386f290a71c449ba4371888a1c4c55e84350dba398c1b8804f2b9e39321b8c0a50aca53fc8a084450e26398c2b48abd085610c409981390bf6154436e958107361e6c1b880c71ea606543dc93752172430442990209ea704e487f8c231ea6073c9d943718dba1c4c1b85581809e2af29d9d58104f543069ee90b903a2009255ec4450e261b749d9954907e6164c55e90c1086e0c6caf750c187b257ba55ed5e9014a4ecc2c984450e2655243cd83f3027217ec2a886dd0ad21594a7f90c12be210dc55e836d06e6074487f8767218a42e484a4abd847208ec55e55f18b2655241f983d521fe4332860c7131cc6152461e908f218157a605295e9276557be3798eb2abd355241f985932bcf0c8c0d28436a44316bc349851724414ece73a84450e261b747318e7098d718c43764445abce31acac6840f035a1114af48d10a41f350489cd1391ca531ae20781ad088a17e43f686150b1a185c27f93192bce483c9ff8c6b2766103c0d684450fda57a475d4c018dca3002af6c7c120b957ae3728e70abd31e04af3c40f035a4fbc2225225827e4892af2c1f704b5576e2fc819f20e2179c065948b8a66132a8a0c6292281455e06884e29cc756e48974337a4521362052c0a51cc60cdca4581150bf2576c0d585e522ad578e02a809cabc31aec82d95bb8d2a350aa45d5db0dba522c3f595baabb7522c1ec86f32bab1b749fbc7eb1d692e2636e8eb2866f575473180a5066e17e4a458b890356179408a915787361fac1f99156971304542fc83d927ee10c4ac686f30b76419435d86e51712418219bd5d51cc60294a4595db2b1a2be4ac9831b066e39d2aedd5db2bbf1fac22055ddabb239c2aedd48b07b2564aaeccddf02c234f2aebd3b105bd573e54282fb17310a9615286f28b27164c57b5549aa922bda978c36d06e6054c1a052cf83fa0dca731c40f035a0c9436e80a52916573c3c094331d7650cc3c08eb3086210ac21a94330f020454379829f055e398c84692229cc70e6c7428e9125e257341ac8e629e3b50cc86990191f6e4b3c78e545187b250cca2855cfa916029420781ad064a1b74aea95cf0de60f64ad09204abab02943c055d3852610e2ae8d5b92b61573ea198eb2814b4fbc05247dd827e4e1a052c40f035a))))) (q (q (q (ReplayFast.packedGroup 6 0x3fb62fc918327e52a86937857d106a04fc7f694951f7e2a848aa8c28a92b550caa54fed8e261ee40ca85f9018e06ac5ea86f301861b84aed87811f7e4fcc7f6811b07320ffc9ee541d8bf247de2da93a9276520d62be813f07ae2f54b0086e1292a546c41a837707160e0c5c78a7b1812147c17a83fb03ea0db41dc90a90df21c443958c2d11f642f4a0e4835a92a546c2be83d72c021c4c3798bd50dc216cc3dc8a7b0a3e39c41cc90a90e221be461684c123ee20d409193b6a92b15f41eb8bd52c021b841e487b9292a0e0c6148c090bea1a4c28b879b07fe1f9437c872911fa22848bc87c50f921dbc7df85cb2a165422a4ac57d0f720f5cb00813f1852559c28b8c2f2c0e525453d56078186576eaed90c8ac0317e49378a2f18654ede3b790dd1f7d49be2be926f070630ccac58c08a4df4edc09f85b30bf229ec6198c29256a1464038926f1859562e3f39216a76f57f4619517d8a5611cc2dd93b722f92a96333865d09652a8655293251541552e09f8a7b292a30a2966c4c1259954fe128839ea66b234444d87ad266a122a987c389027e1e3c1f1887122e321f420f50a98f3610243f24fdd8f3610248d24805818242522bec57d0712558409f85b30bf220143c08fdd2a3628bc61286dd14f2147c17e8c210eee47dc9c98e51183e2e34987830717a53f761c495610bea04fc2d98fdd1836308403884510eee45c48ad509d8fce46927eec3891836308453c95672bfa3092402c57d071255842fa813f0bf215442da94ff21524f6c517953f1fba309460f86dd0a3e13048fb876f23624374227812309a653a440288a89fbb0e24a9f85f9145e558429589c3184a132428f82fd0e220e64603909d1c820f8c1618fdcaa7f546c9ab50a98afa0e24ab0813f2a9642a4a9f8a790a3e525460d50a98bf215f4aa592b521514d5e1c4956114f142a63f390a909fe0e24ab08a7918360e24ab0813f00e2456c41590bd02da4d5c60f554b8afa0e24ab0954b0dba031c1ed960107a22f4aaa5d5fd2a7f0e24ab08c24a91f147c37084d8a7ff205c07d530f8a3e17d49e182f52a7e206406680faa56b1f9c9ff526d83ea0c4caa248a391462494987457b8c0215ea63cc81901f515ee26080d10a0e55640d7857b118a20e263bd0a7212a1e6c95a44c98f3617e446d84730a56056484a8611214e13242f387cf09e928be3f391f48afb581c09f86012c1e15f47df8a2f07160e0c5c78c1914f630bc604818d0f664df441c9273035e0f7406680d103ea0c1c9cc8c2c945f04fc2d98601183229ec617818d0f664df441c890f105a06bc3d6816b01a21a340348071185a45f4614457d827e17e42da94ff0afa0e0c60c8a7b181206343cd8a2f18661b7428f8c190f660e0c604838b171e0ddc2fa813f18ee30a49ed8c7924da20e263ccc19031a272409f9273035e0f74066958a98ef16cc038869318ee1dbc8d890db089e048c24988c102c931de3e1954b1252160444f8490945f1f9c85491f509fe14c463c457d8bf231dcb0685f918ee16d42fa813f183229ec619818d0a3e5254614857d0ede46c486e844f0246523c415882d217a22840d784d3019a034425f9099185915f63d9818d0bea04fc2d987c3145e47dc48f857d185a42f495981af097e58560669098a92b52548aa9613889e58463b79508aa17113c26952d78f9e179a8fbc5f5027e16cc06891f70b0228bc3d485cf25ae24328fbc0d1098217d4aac84e30b9e542c45651558b6601c4349816b22aa15da63bc13f0b661f9c85491f509fe14c463b818d14f631e661491f7185931de09f8a9518ee31e4038926f81a211b4937560f818e581ab06c6dd1865582e29990c8ac1331ec63e956718ed581e1ed8bd50dca57fcb0056058f3610243f1560384fe3c2ab00ce871d021f9c37955ff879e3062aedd3b30b6a15442fc95db0c52450499491b0abfb1f9c29e55fb86fa4fc2afcc78f06fa1ea2afbc5f5281121c61c488d123a621c4930908329d2456c1a883550ec2045cafb550387c2540aafbc33321c2238aafac7770f8d57ce2fa83d10dca106c8b291cd90f6173c8e65227a44e1f7a7e6caf72be655240528399280e304c0528c3107c604fcafa8fc108062f7c1e88fccabeb17d41e483d7083645945ef887b0b9e1b948e655f3a80e57860529158abaf07d418882dca13714bc84d55cf911e1162a08c09909754b3639492cd11fe1604a0855cd916222fa927c577249e1ca2463c4c102da231c2bd90faa80f0294a03550387c6318a79ec79b06261c14a8187e50bae3cf2adbc79b0e0a07d43f287b525e1435e00a81fb02b2435c1ba51438c4e450aac4d0952569501e6188af718460a561c49560814b029414a87eb1dfd3fae7f58699196d4fee3728beea63b1a2410250338c5a18d435a4c6b8c4e31aa7e4c62d0c6a1aca7e3c183029a0d3c94d4f1d889a13248bf48a78c5e18dc35a42598c5e18dc0e681cb0d66096214ac8a70f020a54af9455f89fa1cec27b4295ab6e229c052840f052a0e4c21a842b0abe06543f480890dba1ee41e194330f023c74063829f20653c76a1987810de63c747db80c327f5157e45380a5052a10ac21a838f06ee17d4adb840f0fd2022436e855f0246315460985a50f1e501a2afc393071e1e04a19855f018e03040648fc702f23f240c8953b067a56e4819d5cf1f6d) (ReplayFast.packedGroup 6 0x1842267c2b30dae1362264c1b5260622a21d9c55d117e1a8c85a890f23b505161b8857f099e15fc2be83b306e2294c0a284c88a0b1a542bb44c98f0213241c38af315ea2be456a80d10a0e0bf45728e51060e2b7a264c89f15d6347c282414594a615fc2be83b3028a16ec2fa837108e614ac264854d06fa1e045758af915d2147c36e879b07fe41445529438963b1e3c1f18b0796f61ea22a6c57d0766347c0a285f509920dc42a64ae585e24f0c63c4a538bf228bc0a2489f87c215ec58f82fd2ab920e61e683e1233a48d420d457f8bf215441b8857d076615fc41c8aeb032a1ee42f38145113e06942018a518f7242e4462c3c3115b1b5426548a385fa108244fc5f90aa206543dc85e70b76436c3e5914108ba132c3bf80bb0ece21fe20183c6907315ec579457f828a17e4a9145059f822b7a264c18d07c2467448f90bd2a2612fcb0a81b2888f141436e84c10bea13248ce43b3828a0dc4a8d8a4e828b15f41b888a307662bbc2bf8839028a111a41cc5190bea1ddc58e84c110fe15ec4568b0911422c947e08ae4828b4cc42fa814524de2c24583845110fe57342ae41458bea05148ce457f9a06133c223c44715f1133e3bb8af48767228c2be83710766133c577457b81a213042fa8601031a0f843d981b30af620e42bf88c4899f0dc428c84cf15f20bf436e86930e5e2bcc47d816d10fd22764689300899f1f9c0464145828a0f341f0818d0a3217d448f8929125642f4a89889f110645dc0d984cf083a160c078848c87670dc457785510afa228c2fa83710bf214641d982fd0dba1a4c0a2872f11fa2284223876f15d654240ca844f09a6114e3dc9228888f0bf428c86dd0d261cbc47e91791142543a1d9c37115f214c486441458f660f341f0818d0a3217d43e4891f125224ac85e88752a26227444181b107660ebc22384c3098a10740a1814505e209ac26b885d08a61fd2451c57d06e2345468388a31fbe2bbc99886dd0bea1a4c28b80c715ea549422887772a3a2b8c9b685cb07a24b02451d3310bea294c52884510eee1a4c28b936d11453f7e2fc94e69a0f34546838371149e432406380c30de64fdc9098aee9a2b341c1b88af89a0f0dc4afe8a4e9a0717e495a48a98a0e138a43fc51909824dfa2bec37115d913ce2608517099324a444e84d886e315f41b88d0327660dc44548d0305fa0e24279857d0f7206542fc879b07fe1f9437c870b0e224f5443f8421079213249f9487f90fe2404a724d0386e222a42fc84f3145e546c2be87b91f82340c2a893db25f5340e1c4958d1a3e2f82454c57d06e213cc68185f9145e546c1c488a907323f042018b030de63f7c1f18a769153340c2fc8a2f2a361ee409f879b07fe1f9437c8fc10e161c4437986dd1a0e22a42644d07871229b417993ad225522a62dd8389032a17e42a894ff0bce132c00e80bb1fda0f1c09194e9219239c441884ff06b60d6448093cd1151340e2fc8a2f2a362a1a67cc69324c11da63c7951e89e70dc42be84f31a060e6468a8d071f8203bc3dc81950bf2100c93793dd19f24ee43b487e49a0f0e241eb840324de1bcc7348e7107c64fea681c0ef0f720e240ca85f90f360ffc90b87e50fce1be4a4a851f05fa33e41e4842110fe24049644cf98f720f0c369871104ee0aec2a18aad0996179c67c8d070826340aa4ad2170fce1ee43cd83ff0fca03bc3888543155a4324ac687811d49347e178912a89e70dc42be8d1f09e64ece1cc8d159f8234529d6c7771505345638983890de62c0c73844f39a3e1c4c2be87b906e206542fc879b07fe1f9427993dd07860cd436993ad1f821c4413b86f30dba150c55684cb1a2a179a9d6c1950bf2031cb0393f289e71ee41ff879b0fca1c4c09f83c907ae1bcc27987110a862ab436e8ea089e71c4c37987b907fe1e6c3f286f9071206542d985f9275a539c38584f30dba1ddcab58c4d0d26145c96653ad8e261bcc3dc83ff0f361f940ca85f929ce1c2c279878116063aca279c3890bf2154406184f30bce4ecc2658123017653a4aeb91d32aaa21f42104d1f8afa1ee41b883891a3e0e649378a87018e030caed9311ab1a1b62937c7e7244b100c9d652218b6a473a68fc57d0f7206542fc879b07fe485c3f287e724420f0c3698fc10e2209dc15d86f30996179c2a8878117c25634682cd051a020a3c68f52218afa485c3f387b906e20f5c910958d2c0e2a1a910d2170fce0f5c54387b907fe1e6c3f286f9242e1f9c38895930712065409f85f90aa2030c86485e7276613fc25f812329d24894415858102da138462851838b7611cc29584b4a2570f44372955f084143ce225912a9fdb15440ca85f921ba1f2c8a0914308ba19149bb87670bce0f1c13b84ca95430f44aca48a986ea0ee41db85e705ba02e416f4835914245e4988437186e215f441a87811f7e22a41cc87291ce922a60ca85f907fe4f7419a93f2892703ec40f88a886e315f441a84930bf228bc2648c3307320dc4394c38318110dc62fc8a2f1f822f543798370899317e40ca87b90aa2179c22693db29ae16ec3cd83ff09921f9485c83c30da6132a249c8350afa065409f85b30f72535c9378aa106ee0e2c1c18b8f139a30a460486930a2e1e6c1ff93dd0fca43cc36e83350df21ca448288ff22a6227c4688fed14f601c40b292210926048c7df844f0f95)) (q (ReplayFast.packedGroup 6 0x42cc9ef95230b9e1aaa452c2f90d2a3332355ca63088e299a2e7c6dd0f360ffc9ba86f9249e1a545304561817605140a780531dfe1f9c2de856106ee0e1c0c18a87012a2e6a2b0c561028a02ec77f80530fce16942de85cf187e1aac4198bab213e2a7a2e7c79b029e3bfc3f385a50b7a17e430984ff07fe4dd437c8c3f0d561144a8f85cf0b0222e445f816d216a43ec246806903060e445358533178915860a280bb1dfe17e402987e721662a1a029c559014a014c7df80530176051477f87e70be2152c2de85f90c2613fc0528c330dba0ecc2b08c1918524e04a9184c1185915860a280bb0b7a17e430984ff014a3bfc3f380530ac230cc1d986dd0be216942a586011422243c604878f028e34543d28c2911262e3c346952308d6026c25c8c2d089e130496985ce876717c4228869307651b4626088a88ac3014c05d81451dfe1f9c2f885a50ab216f42fc861309fe02940a78fbf0da20ddc0bf81230ac222fc4528c330dba170c5494a11832a169435193c328462f54091880387ae06aa368c0a50ab202ec0a28eff00a63efc3c0879b029e1f9c2d285bd0bf2184c27f8cf11cea16741c8846b09921b440c68a73121e15dc3d485852ab2200c9928695175a548c5d84803976e329c355852b19311b466789609174a31f424d86951d59014e05d814500a60df436893e7028a02ec02986d106fa3bfc3f385590f02305417e86dd1ca2568475946d186ee15642de85f90c26053c0bf81830f021ddc3cd814f01de33c42ce90bb093a2a4401b40538eee1b440a285f102ba014c4018839180d200e0a2815d00a61b4468f87ad9f822f42368c7770ab202ec0a28eff0f021e6c0a787e70be216f42fc86131cea33c41c8859d09921b4435e8ead0f5a1a646a147ad90722e9c34a8c848da311ac2f885a50b7a184c27f9523093a05f40918561265622e42c290bd02da45dc2b8cd63183d1326678879b032a1ee41ff85e726ea1b442748181a0e2132a05dc145225602ec2b88a53028a05740c080532a6a3152029c3e306fa1e3c2d285f127ea014a0c0cc13028a06046618a52830357840a2814f017613243d68a91178e41440c047adabc2132405d8a53028a16945488ba910662ef2264c0bb0ae2294c0a2820705ee11d464194770a3216bc35580730f5a31e464740bb94a602ec7ef84c88b9f16942f8855c8993294c05d84c9182646046114053828e1e3c30085a50be21ea4486890f217a21bc35181b506aa0d4406880528993051489584c90f7202ec2b88a53028a02947e088030b9e0bc45ff9289026e43742b5845d0f2a1dfa2e7c14707c61e3c201841f242a21e443d85c50b9e21bc8bc8351065a4e8c9ee480381de2c1a264c5f10b4a132405d8a530ae205140528fc110060bc417e8bed170e300c3c786b10ad6422422792309007169405d8a53163a304a264c0bb0ae2294c0a282f71006540c20f8879217a13243b795770eee323c99f8c7089930bdca81841f10fa234443c90bd08ea13242bb8c630d2a051c64a81b5019a034491b8c8c9007200c2b88a53017605142df80a508063f045084ccda4a21eb2508c20718260e5c1f18a10960f31c42a893db0bf64bea508c2f7040e03bc2648fe31fc23e049ba87630656165c3a9874f0f021dfc22e84b2817705145298cc30176200e8958144817705148ed857114a60bdc05d8475960e15e481d40bb8ae2294c17b8ccd01761e6c0a285bf29da053c5088c8f0aa24a2488e88db08ba11ac23a8c8d237e034428384c109c622d4441841f07ba200c3f24ccd828a33348ed505187222e62666c57114a602ec2d282f718462c1e1f0905090070bdc37c84c923820f843828711192a200c64640bb8f3605140a785bf14a606543dc83ff26ea330c5838551251217ec09b90dd11b6179c367845d099602ec3bf8767078d330e1c391da960f0ffc3cd9375028a294c2b891ab160e2a445e34b078df20bdc8e087050e22333466188038d2a034440144c985ee107c583887d0af215d426451ab87fe1e6c9ba81450b4a46ac8edca91173146ae37c857123821c147e0871118b62f7c62786950dc24b32583c2f7083e2c1c43e85850b02132646884c90aee1a548d54a5194a2179a8e0c5070a3e46ae38287111991060609b8180a2571dbcabb9432a0a340ec2c28b06a00b1e7494844c981a213042644fed828e03440da4fdf86fa304a5d1c38706fa2e8a7e6c299087134563c782fb0d2a0e04aab4d078d2a02220c0c5fb0b723ec4863818098f3245494490b523552dee39d889f8f360ffc9ba45718ae22a123b4c2f90d2a0e1c41b43b38b5e0eca2bfd28908924e2a2b8c14514a615fc3b4837706fa15c49084769828a025c2df80a514061da4091813518aa2b942fa8ff127e2152c62788b90f121304959856b18451da60a285bf012e54c44f189e5253515fe5298145113e15fc1bb838717324d4c09a8c3d0f023154231943327d915fe0a2876902461e0462a943327e215fc3c78af318251da6a198cb5028a31543b4857e954b1e3ca35457f8be230f45cc84510afd1da65528c3d0ed2304a58fc45120092bce1c88e7495cb11cc29795369237490c358891a954b0e449a94a53814a30c244fca0315091e1e2fa83d1238118462fa919c8aff1a643c34145814a05147e6457d83ea096a249c51f0926523a2a6c5bb0a56) (q (ReplayFast.packedGroup 6 0x17c42d286010076182446a92eb14e602ec60d46ab87ba489a300c03b0c021c0c47d86aa8c0300ec2f685ab0c12235c46888d50d46180c3c0840f0eee3fc4975885302461804afc8c0b1f8a166c2b5468f881e45622b8c517076502ee02985ed0b56182446990bd017618042b88c2107c2532457a457180a602ec30087810bda16ac30488d723a62344469816d217a235420786030eee4b6c5398ebb089e1fbc2078aeb071204fc8ad8e750f5215dc034839f0b021a3425b943709fe14b42b88a788c031e042f685ab0c12235c8e988d3217a103c30088bf0e060e6447d8e752b3e276457a878f07c605043ff868f280123ee1be8c10917f1e04207877710a60e6473a88b986fa0e2457448538c061ddc75d87ef16f622e205dc78100a617b42d5860911aa45e420786030176214c3f78ebb2b1a1ddca298c2090a702ec3c080530bda16ac30488d522f2234c85e88bf10a6308499f959f2339214e02985ed0b56182446a86a3081e1ddc96d8ff114e63aec227812312363f1447d874d10a651e41e48173013620dc73a8387173d23ee2f685ab0c122354539877718de29e245fc0bb0f02014c2f685ab0c12237c44193df117e173c61088db87c2486245fc14f0b7e014c2f685ab0c122354351840f0eee3fc45398cf10246481c0be879b11b6167424e8c6f1d4a140c54d48a9870e0bdc20f40bb8f02014c207860301761fbc75d958d0dba483475a40bb8f02014c2f685ab0c12234c85e80bb0a5a14ec45488bf11f6214e2df80530bda16ac30488d50d46103c7f881231f8a16643bb92db1d763a14227874d0ea612e47288173082e39d205dc0bb0baa1e04029840f1066298c42981a71235298e02985ed0b56182446a86a3081e3fc4091891b0eee31bc752850312062a02508c503257922e63bb92db1d4a3aec2688eb30f360ffc39993748177065402985ed0b56182446a86a311a642f405d852d0a7622e445f81ab02463fc447dcc11150631341f18fec917f014c1e483d7106e304427f916f17a122e605d88a996f6485a05dc5bf00a617b42d5860911aa1a8c469816d081e20cc05d8123026a3fc4429809715ca54dc626859908d6140c26084e3242203341cb83130221214e6088a8307c614742018e88817720cc0ca878100a606ac1e48837182217b42d5860911aa45e405d48378b560df49f0483380a61c0e20785618c0645620a2c703113d02ee3bb87c525b613447524053828a02ec02980a5826e17e48fb85bd026e4a242fc8613239e19ac9bd84490aa24f6c2de817d029a17e442940538076014c0528c2e89930f341b793ea8077014c0a280bb0b7a17e430984c90ac20ddc1be8c11251204dc419803a8ac302ec2fc81450b7a1584a978836914b0f841f18c068ac315840a280bb0b7a17e4309809b106e15449ed9289026e473ca99950108ba4dc4429d3770efe1904853906f1ee520de2648053106e30448c08c20906f014c26486ab98220f8c0a395f31f822f722b0c4c90ac2014c0a280bb0b7a17e43098eff014a0e5c35586bd007620dc4528e6e906f1e045e4958d1fd500ee9448fb1026e00ec0bd46ab814a13241cb8145017616f42fc861321661aac9448137106712940bd46ab814a13241cb856100a64c445cb82f90d2a39042798837184113ce7e0832a899302ec2fc81450b7a053c264956d00a613cc54885ce89e702ec2fc81450b7a053c264956d00a61aac279909f150513ce35580bb0bf205142de814f099255b4029861309e614cc54144f38992051405d8eff0b7a17e430986bd0ac2053cab6805309fe150c41988530bea1b746268c3b184213cca2948a58d262eea429c78119222f24662958d196e184434c85f50982247c68d92b290671e6c1ff80c726ea1be441995550dba1cac47d816d2b5120ce37987811792563465b8c010d32416a355c0bb0bf205142de814f099255b42b080530d56315c17e955318411aae0a280bb0b7a17e430984c90ac203bc2a1879b07fe214a2e7c387172d13260a280bb0b7a17e4309814f2a6642cc0298a83028a02ec2de85f90c26053ca99952300a61324626857b184113260a280bb0ac21e6c2de85f90c26053ca9987812a46014c27f83ff26ea1be462680d128ba05b447d84c92b1a0bf4a7244c98f3633c4264859c8ac3051405d87e71dfd111e853919680a702942ac80bb028a3bfc2238fbf00a61f9c2de85f90c2613fc53d853918660ecc61444478eee051405d85bd0bf2184c27f85cf07661584029844706fa29dc29c8c0a888f156405d81451dfe1e042de85f90c2613fc2e783b30ac2014c3f386ab14fa14cc4198c1b088e30e2419c5a50dba22941d985f10bf20654063918d0de62f9c5d082f306223eda355c5cf0dba158402980bb028a3bfc3f385f10b4a152c2fc90b32a461aac545878f28d60f3453c46ab8dba17c40ca918d14ed173e2b080bb028a3bfc3f385cf06fa30522e7c0bb028a16f42fc86131dfe1f9c2b085a50b9e14e43558c3f10663092355c5f10b4a17e40ca80c7182a1e3c8c6951f0dca2fd22e7c0bb028a3bfc3f38053150d15863bb80bb028a053c2d285bd0bf2184c27f85610dba173c1bb817f02462a4c2e5941a8b9f173c2b08145017617e42ac87810b7a184c57984ff0dba169445283b31721173e0a280bb0b7a17e430984ff0b4a158402986dd114a) (ReplayFast.packedGroup 6 0x146c30388d522f256bc2d585f50a36181c46a91790dba54ac18f80c7184257dc5ee431f8b5617d428d860711aa45e445088d3217a1b7438989d906ee0e2c5d6831f07062edc60394c927d60f741e48436863f17d418f8323170e50245c64bb7834a510a5d6c3770bf6031ca8786f30ede1e8caee8573264e3aa24ecc5fb0b5617d428d860711aa45e445088d70dba2c7409180c713b2543c3b790dd183657dc5eb4bab80762bb4a03803b2aea23548bc8c192bee031c5ea4ba7925246bc30244cda8124e042668928974b17bc8ec4ba18f660f3c3e34b7b8e921bca58ec5ef2ae12c2e2d293d68ae31ddc2b8436f8b4a17cc3bb95f906de4672583c02b03b12bce1f1814724292a6e1288e8a952707d4aa2489da7fe06ca419c5f30ee31ddc8ce40bb8176106a360c6c10b5620ec46f888311ae2344469886f217a1e3c1be83e3028e20cc44e907906aa1eac20f81b50ee206240288677042a0ccc87081ee8d8311d43604a8b8c5a0092533c79b0812489a360c5ab1076237c44188d522f2234c43a90bd0bde06341f083cd0d81298e3d7868e93c31ee434749d98a424ac23d6c12328051b063d9919d2a2645dc1d781b3083a0eb43e487710d82050c054833105061eb24e9c8830839246637286dd17dd187e199861f03b5243632d81da91f748fc210483f82464fc20d8c83f0361236e280935e917f467c85448af83ea1e6c2048372907316ac41d47a18be63fc2396c5910bcd106620c85768b9717cc8ce44e189c232bc34c8bc089c31a543498bb885f30e248b1403b807613842e584e105f200ec6238c1d0bde06341f082951246236c1c388fa85f3138401d82f90b973074606847586fa460217cc03b09c20be460e8c450be61ddc48c883885f300ec27085cb219202342da87e705f21dbc8e795090246011460e8c49063606342048e8b0f421e8c34a942711f50be604687e70076138460e8c491232558423a82f911f5172e1f08c1c89c300ec27085cb188e16ac20784030ad61e6c606837d106e20cc1e489e08b971cb43bb876f0b96138401d840f181a31141be81470aa202342da85f72a121f9c0ca952d16162bc41cc83d31ce221f43e0841a8e5b138493784031d22100c270872c8b9722bc1ff803b1232172a457c3ff09c23a44ac5872d807631247318e8d1f822c0a270c03b081e0f8c2709159181913861f1803b181a00ec48c83dd09c2172e01d879b26ea1c443dc876f269e1be4ac587771892274c4ea8c451886467c86485b50bee542427f845d0cc2199c61b85430d26173c2368ea910fa22bc58187c10842139c13882f9019a575c5c944e187c600ec60688bf07ba00ec3cd958b26ea1be462487110d26310c285846d09c224642bb44e1921a243c48a816d22f22404270872d0b96170420987c6917f0f8c01d88bf181924661c3838911f72e4c5488af0917f0f743cd93752b161ee401d8c49186e1c44621951b1ebe29fc58186f305fa034472682c71b7121ce9ed95892aa120ce3c7814706a221cc8d7916910652276afc890d122e42f48d78833a0f2171430446ab8b56502a347c7052151180691c8918860715e498040bb8c02459201dc5f5007616ac30488d311aa42f443a917911f617d444e803b0b56182446f888311ae474c46990bd0d560c0c05d8a790d1e0f244ec88bf06ee0df41c48833180d22fe8e9841f05ee0bf45c68c25117e301c3c7814720f221c40c3918915d522fe548840915d622fc79e49d9879217ec20783dd114a10443cd92270bca46240d58aeb117f048c926468f860617d401d85ab0c12237c44180bb106e301c34788bf08351a3e181889d007620dc603879b0d5629e42fa85ab0c12235c8e988d522f202ec1ee868f0f5e45b43e4876f0dba55dc6128aeb071204fc923924d171a048c79e46ab8bea00ec2d5860911a6235485e887522f21aac47dc18d07c20f343d9951322ee4cfc8ce95f7075a0ebc26184c502861dc419887ada21209aa355c3030f5a0f4435547ad860617d444e803b0b56182446f888311aa45e405d8837180e1e6c3d688bf86ee0e24419d21f15d51eb620d868f0f5e1e1c355c0c717a51a3e20786aa866f1b942e18786860717d405d889d007616ac30488d311aa235c46f90bd10de228446888830f5a0f241e888bf0d1e0cdc389883320f257e418185cd0f82147426c48338b5629dc0ca85fb035646240918ae9071204fc8eb4337913a00ec2fa85ab0c1222fc34788d511421ee405d840f0fde20cc2fa855114ee30540ca85fb0a3a1b7419b48bf8f5a0f442fa889d007616ac30488df1106235c46888d310de42f4077868f117e1c4c18180c717a10c0e3c7837d07c6051c1aa87ab083e0c0c0da48bf913a1a3c20787ef117e20ce1f184031d251eb62fa889d007616ac30488d511421ee405d8551106e20cc3478a770a3a06542fd85e7097e2c943d64833807620dc2fa85ab0c12235c8e988d522f21ee405d8551106627044de88fb032a17ec9c580c70dae179c57487c50d960e24926876f0dea048cade48fb881e27044de938b018e0e645748bd1071257aa45fcc15018e4a1a44ec60300751c0e388854289a717d43e485cb09a5180643e85791139173e34985af11a24cd42c091ec8177180405d85f5007616ac30488d311be42f44418c2107c24cfc46d94c91822173c5488af48177)))) (q (q (ReplayFast.packedGroup 6 0x1fa49de518193b61714939516f80e230ea58ec5ad16390dfe1bf816aa2d305b485e80d1036a06cc2c192baa2cb04fc0da512b8b5a20ea870c52721c143ee09190dc8e531ca457650e1a3221832540c503150133361c48af0897b0fec66684bca17754f43ab45c38a36170a7e6c03f1f9941be3b795771f7d41463bb83869fe31be4a714fed87121eb25cac5532769298609f83892075141653080d117290e1e1c385049fd7149c3064fe3a14e179a7efc62d0c7e1e0a7dbd08315d93e463d985ef10763e0685187c89ebf20944464bad8f661b7c5d64f4f8c0615aa79ec2f105ee2e1a6f7c2f107a210826c9c5b70965358e35884b29a3f148c03880f89803148c038928a8f5b16ac3498c010a42235c3d692b09a3740343e0905288ab039422a4d158b2e019a666c1ff05c9331644488e889cf03442734cc385ea5722384c70909f90e2e1c585c6996f1b7453f4ca780e24b8a273d3390b06139a64cc6df05ea1cba458d43b05bd05a641e90bd1162234c0b484e28e5b13f40c9872c992317143034c8f898203449a14121866a0482646cd931e2a083479d4c858b2a05348f24c83875238d2633cc7b07ca319a63ec19529ad31e63708c2a98e32bb41c58b8e98df0a1c7164c639c1608247124c0f805619540ec4bff97fe39da0eac65503a92c061be838916010f2e1e58c0d85e61072601c92308393006290860c97ff394c20b8e8697eb509c92685c52add2fbe43b885697db15b4900856e97cf11b49c788d302da4d025e4c053177d2f169bc8880977b010c8694bbb870e0e2456a4bb9828e0f8c0da4bb783a207341ba4bab80a6311a588c0531621105638f8e6c8823104420a8e42974f42f48bb4ba1aaa243725a9d1b71cf1294e04181591e9d276638487e4923707440e783bc9217010cada48f181c2477a45ac5d70fbd123623685010919020601d8c2b0102180c029489585c6221602f820490a7199c33291b0908322d442081ae8e1f16cc1c1878f112913362cb858d0d62504225dc0531855114e29d84ba86bb089c70541fb87ca2e92040c03b010207ea191c6ef137d02061ae85ab0102114c0918137026a133442985bf012e2b94442891b01020d742298137026a133442980970b7e2b9444283d50bde16ac6228c4d0a06181c38788d7242223440a78c110f0a49dc1918b96910b17bc2d58777188a313428184c10c0e235445091cb278e5632429c35d099a0f540408453024617bc01d890b11e24ae43d086a3121e214c4ec8885186d276628d91cb011123c6485835d099a0f540408453026e17bc2d58c3b188a1454303870f11b224048e588f118ad242e1ae84cd07aa02042298137121523c63c286dd279513360408453026a04dc091835d0b5613342df809715ca23c43bb891ba5721e8427f86a32a6e243c2cc921106ee0e3c3d4878f181a140c60748f18bde30846228c4d0a06181c46a91792bee031c5ee488596a6148462448538b560ddc1c787a90f1e30343528c0a8e1f0ddc1c786ab0f1e3042229c35d0102214c4f5845326ce1c3c1c992dc88a70d7442989eb07aa1e0406385ef0b5600ec9b1891b08a623c48e586f3110a30dc62486df0a421a4c6f7905b021a1aec027878488a717bc61d8bdd188a1b9428a8452923702041ae885307aa27ac485c0c70bde16ac3bb8c3b17ba311437285150c0e236448091cb2b1a1a4c39782e905de1e141c98b9690a70d7404084cd26ce0e4c50192dd0e1f14ec0619394899b0d7406385ef0b56020401d88530e1e13344788885186e30746248ba7176d22168b7851b0111133606385ef0b56133430388d522f223c48b78ba11839133619480c70bde16ac47884cd186e30743d983cf0f8e24a4492888511a2157424185770f4a0ddc3c78bab181913362a585ef0d4a1b942668c1a91e32f643528bd68e1f280c06385ab0e1d214e06385ab0ede1ddcabb870f8bde30845ee8c452b3a30ea1aec5ef0b56020401d835d18561e047df8c2f0d4a30a42df80970e1e048c09a92b915ca140c616470f818e246c5ea87ef0de6565a1aec5fb2a0227249c5431f8f1e1aaa040c03b010207ee5298c4681030c7c01d808106ba07ea192c5ef0b5606b419286dd0a36114e303883511a90d760ca85ef0b5606b457883250dba146c303952b11aa2bd445085510bf6114c26c43278f72179a0fdc08100762bb2040c31f01020f542f789db11ae474c09f85ab0076472c1ae81fb02462c741bb8f9083f707ec193435d835a0c9462441fb8212031c37981fb160610d4aee432787aa065491185d729ae02f406185d313d6031c3c28377022a36440b590d307ce01a490e833506ba0d6c1ac93750e22242c38781110a7e126cad18701131a12f2040c31f007602043f78c3303f7031c3798b031d69020601d8c2b007627344e485ef13b6235c8e988d111aa04fc2d5819510a617ec06180c717aa1b944ec81230266500458e816518120ddc1c58069171e0c9c478808103f607a4356825c90a71e047df8c2f2106214c60449d9a2f222842f781ab07921f143e493b70b861454614431f93b20c7c5784bab8fd20fcc21f49d993b20c7c62349d993b20c7c06385ef13b623548bc88d3217a3074a64933f07ba2eac5dbc7b316062f645d6c3cf0f912eae60693371891276618f803b18550c7e5d594070b5617d401d81ad064a) (q (ReplayFast.packedGroup 6 0xbc32a8e9b0886222c75284d1170234fc025848508ae221c3f880a9056a38ea5c0d4af06be0ad45c0488b8ea2126c35d47bf86621d8415f8683022e0af415a888b04d6336c665914b1c621efc1a2934f10da219c4478843221a1b9446e47bf99b61a0c3df8e3d086a1d3c3f785bd0739332e2c783630f7d09ae9c586c3050e210c871914504d602a46d9488b9b4a37f46f986c311152e067048e911c764e2c89b914486632e041984847a77239e41d183ab1c59187e42e884710d6187a5c0c2bf022e197c32e8eb31b721d8415e82b505823a3471b8eb10d8a222e05483ab04de442419943318d0644f435a874f1d6904ae9ca877f276638540958e1f055219743a294c5274504ae3bf939510b24ecc70a842f119637c4196888b1c46197c1cb839f068a05740a7837502564e2c9b6412b805e045c421884910ce2094198812b0ebe15643c1488ba72a1dfc4658df1005e4ecc70a842f022e222c421884910ce20949a78345073a0574982488b919637c4017888b1c424ecc70a842f27162374706827d1c4a1d3c35d832b0572043484d8da71c361c5c26f8ccb01022e04933929707394ece4658df1005e4ed435d847f2766191c330865f0cba38647118e1f0ab64ef43868458a77b0a4446e53b399b24ecc71284350e9e0e7c35d86b5029e16fc80253b3a7660e5a445c67d1115486690c9104a7730e8c1d48e2ea6db0adc70651018c660cfa3bfd3950efe232e33191008f7f242410280630b391dfe6e88df5005e383c3418cdf10b24e543df834506c60d648a58e3f1c8e045c32d88cb1ca2197c35c847f093639249b68e4d09a2115c443886706621d7c3bf536da97e394a465c65b022e00bc2ad934f10da219c4478843221a11640ed847f0dca1ae432e8e4c8f7f37443418cdf06ee1a3448494af040a0e6c6968063244e16748a586b90b7a16e4723865f0cba3944726855b18aa31646088c3b0f7e1e3c24288ca90b34e542c6859b10b20d949b6817d07354ede425855b2b9d21669ca8dcd1c1e21649da8d29005219fc9d18e1f0b2e163435d86b508fe191c33186610cbe37c470c84b51c46156c22c888f1096237413e82911c2a0434217832a91174e8c70f87390d761ad423f86470cc6198432f8df11c32388c2ad8459111e212c9c582bb1c1921669ca867f1c1e4e8c70f8dcd264a386444582c70e720aec6d386bb0d6a383425786630cbe1b0c70d8df11c461344143910d10b25282445d3951c1e19fc9928e1902124e8c70f86531c424ecc9db86bb0d6a0cac257865f04fa386c71184d1221a222c9bc53b79c1e4ed63a78e24a76710d471253a38e8a453a867d0cf03b54e56128823f1c1d4c962549324a72752940ec538b850e23729c0c2a929854dfe009800b01414dee009800b01390d861b0825508520e5a9bcc71729514db61b294aea6bf578c02a929f01d94d560bc84b1014504ae08b812a895712ac35d534f8ec20cc29a1c659005e07629a0c0a922764ce6069881310bd4cde32781d8800707bc001826a9d273a1c74984251ca54cd60ab85d9266717940e0532f86f64662995c37b28294c9633086b8a3e316c48f85235824648d2991c15701d606fa0dcc53303714c4609b89ea93773a4c4dd8e64a60b045c0945303803e00440655301803a003c06552e38cd64ca2263c4c709f94b7638e872320c54b6e635914ea5a713042a585d0919716ac46549578bea255a966d0fd220a198c25c52c9a2f24faa4abc4c10a061b744ab860aa4e7147491b8ef79dee03ea928d25124e5350e2028199260a425c2cd94728f4b16ac349860522ce1e92545c1cb151644122c9c5931a861a6461f52c1a5823ecc38d8faaa5831c7c38e904c836f06340a383e5036d4af632688e308ae222442852bb8cb621140ec52b59bf609fc7164a518f722942248c5790b061242240c48104f5057e2d8858302be12427f1c17b030604d42ca814d1fc54ace67585e6a563063c5ca52918b561832945c5b307121ea290fc38f243d4a1e01c81e6a4ef3b8c77d82151d8149ce6fa8df90456380a0dec18f037949469288221043a39ba928ce4b044a3902927c55b1889490e7048dcb0ab637fa91cc40f117241ea91bc5ed0a3a182a689c40f0101210668983988bb31e6c3f241b981be52e42ea85d909ee16640dc44e7871e4842272c51109ce234c42084e48367234c0d95219801a002419f8633040946661ef921899230bf491d93e2917f4cfc8cc88388b83048c0b092f2836b46fc45f41b3836a06cc2bc8c9089cf05b485e84e689cb182c30685c109c945a62f7860a8aeb14448b488d30ae92eb62f78baca2eb45d4a644d919b220e6205cc5e3017146361fb918ca46b1684a0f44cd8a76133265ac5ab196948ae2d1940ea453040491552278b7e54c290ec5f1264548560e694a287a70e0c1e952138bf64cba7a0c44b1e8148362d99392a3ff16bc9aa51f78a1a524a8f2c0c323fd477e2fa9452a3af00d404f5027a6661f8a0b4c5a90a4603440b45025a04e409438a90228aeb034428891d70c1a17142e0857503664c0c8ab44e58af21392420c5c50c151396068884109c9476e38891ce93a7274c46f416988da05a28ecc51122d1475e288860b22d2234a8e7c40326e930361e88c0ca38346bc41d51ab8b5a0dec9f051819056474c85e88d723010dfe037837ea31b) (ReplayFast.packedGroup 6 0x5fc01b817d047a095404a809b011e4dc405287f913b23bfc3f390170bf2222c2a1844709da13c42778cf50bbe06442ce95470faa0b7a67ac1ab0f9a1bdc67d8cff0e2a33f2401c1951005111e64280370b7a05f404d809511163bfc3f38543014a1fe40bf823d011e4dc44ec93990fae0b84886829d088d321605287f913b23bfc3f585f9190a17943db87d10f721f3c0d5912119ea0f6c0b980c101923dcc0e682de990b00dc05287f913b23bfc3f39017190a032437980c91a1532160a485bd26e217e4aa38c850c5e072c31e8cf704b205cc4a94cf78b2a17e4838888b2a3614ac06586ed0122068c1594cf5806e3bfc3f587e70b7a06940bd937102fe023c04d814904b244c401280c1234513a63eb87d50fa2167483885e709d2132c456863d004a019403082e09547337c2f34a8b94ba014c55149d99de627c23fcc7811ca11efe5a487f916b657ec5aa450594f6379452b43798bea2c920c0c7cf20e213ac2f340b59f323e7438a8f9a810f003c0088041018612e43388543237e276201bc0371dfe1fac3f385bd0bf2222c9228135026204dc3c08087072e060c0cf81a5016a1f4484984111f7e3e1c7cf8f7d068e302205ac595172a321483885e70c5e072c0e7863d29161bb415992fa812316545ca8c8520e2179c31e84ca80f322444068078810f3bfc3f585bd006e491409a808721a604c40e58091259a030487940919dfe1fac2de8037248a04d404390d302621f9c44580c11516031c2a1847919be28d2043ceff0fce021c35d85bd006e1fac92281370f02394480b8e4b0d76164c5ce8c410d2e392a043c5bd1dfe1fac01b9245026e1e0409a87e70bf2222ca8d8087033e337ca76879b029e28d4802849b092a11dc048801d018241c43798671237d024694c80cb0c5e073c87c82b2810f16f401b8eff0fd6069492240379dfe1fac3f385bd111656ec01b8123030211fca8d849d01221294295915d0f02021c8cb915103c236ac37b80b5029e1e6c51a8cf71a0233d467e9017249e1b843df40b583c21e040918fc5072e052c2828b4916b62d545958b59169a0de43bb92de810f16f401b8123111606042958091010e1274a8d8eff0fce56ec3f585df0bca064c0c78191016a2a2c6d58a351f8a0e5c282897312ea44c2282d2510a09379601d8a8899ab053485746cf80a613820c0c88b1dfe16f401a810b245202840a6805b00b2337c8a2859c806f443c6e88eff0f0239443f39017006e222cadd81751c9639043d18b9d02df1a5c620403791163bfc3f585bd093a12949448781006e39442ef8fbf1ba205bc0ba81a1240d00de2de888b094a4a243c0852b093a00dc77f87e72b7617e48a58cd51bca465c6f586f7202e379c38a8de90f9e1b3c0c085e6a29705bc8a5520788221f542ce514b99be1f342ce85e10faa1e6c3e9914a806f222c0838037012214ac8a851b799be1f328a8c055015a03b4206935e806f015401b8dd0816b02d40c780eca2971f941728687295945163ea87d305c944f69d68a889f7f3efc61a5135893a016c23e51318bf23212887c5f9111616f494490c7094a3ec2583c659160d44360e681cf05c13d1620181950f72227c17282e3172a3d140e6827722fe44060fb8059268942063bb8b54a02f563462f4c8582923212804c7cf2b1d13ae36784eb09953d1620182e526ea4d849b2823d072d3c1e0ba809b010a096478e85429dcb3b9484090070e2a4022772d00b20221c8480b4ed39da650c49748f449da73b9478382831da54296af69060a137088c10b8ec2a03700cc9c14f6187e61e6c8b090930fbd3846236850d01a24f026f0c23f296d3316014864b090e156c22c8cc50d4107c601581f1226241a2150c2a1077d376e01e81549baf146c3054dd3a38224a26d1c3f5086d2f162d485152bee2e06851936a96a72f1420e48f78bde16b45e2932e91e70b6491748dd881a4a7a445c5bd257d21662039322901f053404390a48f0705041c181668eff406c78582871ec11d9e8638bec8c47110c9cb441196a646dc2088e668c3b0fa413d4497a21e23da1adc61d0c4645440ed43318d865282135c4d1090a115a095d39510b21dfc465812b04d60cc41ad8497296e0e5c4208317244e1aea24bc2bf06b237dc6d682b5058238a4730828729610d6e198826b1c224ed44658df119b21aec23f87671c461e0c3df8e190cc2125c35a835b023a44023c1c27d052238542178397073e481c19547678d76197c95087670d6a50842db87828f7f195401793b711b90cc613588cb0662387c3a282ab2a210ab62ad9129055a1dea198c2bf0d0644f47028e5f19de36e40178359199652bca5b888b229634f415a82c1002a01247508e991c6e3ac489a848501e6196c05484df1d66034c407912884d7232c6e58dd31b9a0d6413587be82574e5442c877f119604ac6e58dcd06621efe89e8dde8a531c5c294433184d60d7c6eb865519a61a0c66582b50582373c6f08287228a21844798cd31116452c6ed8dd909a24de2135c2bf1b46334c3418ccb295e52dc69282b5058201246e78de111160a1c6ed80f309be4d02095d39510b21dfc465812b0d060cc43df865f0d6a1ae413594b7062e489c1ce426b8d06197c35a874f057e0d7c15a8e3d04d6382a294c4df0a511efe19882bf0d06045c0e487bf19e238246dd8ccb2296))) (q (ReplayFast.packedGroup 6 0x20a424981a903461d8487b86f48927124c14092b48ec306a43b0482999be09fc66b4761834a20a433387611bfe09fc72348299ba209fc6e547618cca1974323827d00621d847288df51c9620046968227160e121c9db48018ab600c401a80cb002620049a1820726fe4dec23f815d22523d7c09748018ab600c4424884b104a223c097912902ba1dee23f809e8ec309f437981a52b7e199c332827f24862a0c3b08d27006a1dea3b0c0f70ec11dee13e81a52b7e199c332827f24862a0c37980cb015a369407a87619c021d1c70546918c4a09f41328cdb1c4e37cc1458e2d034a06a40d18dcf005e43dc37a86470cba19943338e351c7638c4110855b03b221244258825111e04bc894815d08fe121c9778d2a8c4b0544132c27d115a24c46778e37038e0a0413f8e811c0a06940d4803f1bbe4bec065942b003602b475995b3116236e49a68e5f1d32045c3b084430cae156c0188a83025a03c441088291a7a219c4488801298e0ccc894877b1d5209943488624926309f4147828d050637cc716803f034a373ca1595b31c761b948738c450cde156c71848b187721dac1a048ad9c4e393414382891bea390c0d2827d0dca374401f90e7285619bc72895b3249e391a438c78f10e1124624891f0907f16943bb9199166e57e21e9c14107a520d67d884628e1b196c22c870d03851fe6965859c8fab0e3c3cd83728f9b130459247bf86fa4662396c7190e463462384c77725a91aa691f816282cb515c813415fa5e6048c0b181650f46057a282c47f08a214649b18e9489e7141c64744ef9dee182a276d1d322e113ae0c68ba489d34fbc3f58d91087d13262ce849f03050db60e881cd06d9125e0cc87b9080a0f0a001c6790d8a000a249ce271c860a146fa44798cba1bb20b8c40d01d61f942f085e509fa16640e0414b83ea2a4c38288b0811f49ac3044087879a0f445f94037810e11e4047803705d2312c46e8b5b0296309c1e6861107c2556a0a5c08711ba2d6c77f87e718be05c4544808f006e0ba42de888b0f72124c7e0814a88f3021c0b8808f006e0ba44458eff0fce1dbcabb9017227a11e48af8b5b092713fc62c8c4b0be21b742498c530a563104228921d10f623f4a7286f9113e305c1f18c0d092d124e26080d10926125e7e08be288f3021c23c88dd16b511e604780870ede55dc61383cd1dfe1f9c80b803705d20f8420e887b22f2477c62544479d1a1c5474743b3879a2d2a1c8c6770d86125a1c3c1d1039e0f1a043c135010e23745a843238f1e20fa0a5c137242504d601d808e814b051c81d4087814a3bfc301805302e2023c01b888b0fd61f9c2de85f9029614ac3c080870d7623748408b311d5903965a7845116a9021e3c084ff11ba0c1c54881352a420df404381230f7d021e18386f30e22237404883230486093c9b280871aaa13f42f085e30fca06ac20183da810f4d9438884ef01ca0b0c15f87e50d16032c3da808686472e147f4414b9dfe222c3f387eb011e05c4301805302960c8c2a183451f8a048c46e87be864723741918eff0fce180c0298b588647180c029832311ba2d52191c8dd0eee3bfc3f387eb006e023c0b8888b0a86180c0298b4927be13cc5958b4b09920e1a0a5c60300a6052c0a78b490296222c301805309fe2d645aa878f06fa09662f886dd16161ddc41a890e82e300dc086888a826b2d7c5ae8b610eee0eca06dc14b2159024635d825104a605ea01bc037011f3bfc3f5860311ba019661a8c2b00c3014c5a6403780c2019401b80c7134900de0328037011e0bf44a5803b11ba24c2032c8dd006e01940478eff0fd60bf4282408f91ba3bfc3f38c5f00762d62042c98700762932032c0611dfe1f9c2de85f91116021403280c7011d01962de85f91dfe1fac01b80611116021406380652aaa427c04a929b001200540a680db220204d40338591030213a4172408f980a00ec5a24085831e4a7c90487d11729018646e803705e20bcc13e8eff0fd61f9c2de85f91116023c030951b0a661bcc042952f0f02405c13e82590186041408580bd034a3414804809103063d14ae389bf05c208cc869409182e2111c0484259818606ac08591a3012205f2042c0c3032206540c98085026b064c0c88025029a482c0cf817c811f26145258081128d021613e80190c5a18eca808fdf13b253440f4832280cb26e401d897080c32b0401d8a5e806f222c05287f913b2023c01b8061010a019405984cb0c7a45fa042c0ad020a1f52032c061011e067c05287f91dfe17e455189d90fa21f3c171910d016245fa030c037011e067c09881350b7a02943fc89d91dfe17e4445814d010a018466f87cd0bce13a403286a880c301848db4085829a004c2ed84eb115a13a4171805f05bd00de047819f0b7a3bfc3f580370bf2222c12c814d010a11e40c1839119be1f34276910100cd09662de80a50ff2222c299852b011e06940cf8131026a276477f87eb1f7e1f9c01b85f904b2254c8bf8f1d015a02c438481710e220b8c66f84e88e133f8c223c7d1082109660d281751e0e0964208917f0fae1f44056872c811f16f405287f913b23bfc3f587e70f0200dc2fc888b190a05f40bf808f013602541248255088e4c7c67a92e50de6032c9808671032602cc0d591a320e216442aa870899eb1f9c2a147d591ba03b2223c5bd190a) (q (ReplayFast.packedGroup 6 0x19dc66288b08d3b01246f985291c62194c057847f040e09f4713803f285638ec87386631c6a1c8c3d1861b11d222244588651806244a2294c0491be6116e13e8910815f01246f9827d015e244471840af809237cc057845b0a52090c1238e351a56121c7158a5f1c761e8c6204529809237cc233c27d21d9116e0248df304fa00fc8698e27051e38b40d280491be602bc6958dcf000a209c71840058052081c13e80491be600fc713942b1c76194422d888d111e224441288eb101a119c7158161000a121c88a8e3488cf081c119824b1c1a38d433b84870e461a7a22dc02904fa01246f9803f285638ec3289129090e444471a40af809237cc36b827d0072531c71a8649015e389c391942b1c760efc10382350492383471586770f461a74473884f292e36a40808264877f09f4097c03921a502be0248df304fa0efa024c6d704fa23d4598828d0caa0a1c71385291a5600d4084812f085e093c19581d3015e028405192290092016c02c817502f216747068775005e07644b8820f0cee53540f741d98e720762057c0351c4e042413e80af0195074e02b8173013902be23f8e27049e042413e88f5085e0cac3898b31002602bc05980ad26f64c6c6d4817302ea05e41b0897103a6383498e868905820d942ce913503522a021b0c739093e04ac2ce81eb03b30d8417341d3841e19dc028946c825f074c549828d050e389c2948d2b0caa1b5c59888f504fa21243ba812f021200d4414412f850e1b5c32a828d1c4e14a469581d3152621244008e330eea00bc084894b025e119c4b882250f461c840ec884d119e2d7c34e412f850e1b5c47a894b035219541468e270a5234ac42488011c661dd401781d3154615cc2ad84d108b622344478e3d104a212c219812f26860e14617446788ce094c2549577014520063ba8109116e252c01a827d019620040098ac1094a20d404f48b78eea042401a8b3111ea09f4414c0cb035241c43b28829254e38d2414c02f044a0764421886710522d841ed8e2907420ed447283471c5d212636b81a511e920a62198e3c8a530a1c36b88f50a522d744584529851a0a1c71386d711ea10bc0e98849154609f44148251128e0cac294810d090a38ca294c02b0caa0cac0778103021a30ec6d48e33041a09ac2688e0d21b20b0445b85291c71251e3a78e3c90531b5c0e98849154600ac143828d1c4e19544b88227090e251c4148c3b81de040c0868da91c66012ca24826a928f1b5c14682871c4e23d42178849128e1c4c71e87810fde06943e54b5f8cee19d470682c11c71251e36b897110920a1c1468e270caa074c5518487044e00ac03488f5034a2d7c11b8e0d0cee251c34f4b5f885e0e7c92285bf17212126143828d1c4e195436b8b3111ea09f45af884902ba06a40d2877502c238ac2178c3b1c7619aca9f897118de0e641cf8345046e383433b804d2552215c467869f190b11fc9944c6f8cd601043908e33021a4ddc97d4c3b851a0a1c71386d711ea2d7c42481a50eea0584715842f02ba4d0c421884f073e094411b897111c638325bdc11729952d7e0d28b5e90930a1c36b88f5116219544244b6187720f6a424c041005621240ec4b5f844e088c1068e35025638aa424c84910962094405800508fe04bc2ac846296bb074c549812300d204a60bd8b5c800b01f4002812896bb05843728af0960f11fc9714aa3958237fa549cdf9050e38aa52fc27d21d126fe44488cf08ae1b8434f49539be638141448dfa929738ec1438eb29053124c13e894b0cb220a43468953137e38f43128a5f050e10bc0d481a51d6a51446f194db1d3a2a4c400855b0e96350425b8487187526fe4a9827d129620a424989bf11ea0f240d481a5034610cc3ba8aa31582010406580b3160e2cc666d828719dd2c1e8d185e695034c649b991a325662c1c53f8a8115092c1e58385070a3a313a583cc470a22310a560ce99050e38c2551c7a305d209f422785730ab6493c5418c2f084221ec44088a122f246bc91b8c5515264c6461d8519066d2a4e019865906562a4c103888f10964cda3bac7751b9d2a4e2ad91290d26315a4dfc27d16f6124a4a9c27d1296124c4a989bf16f6297e8d38e3c937f06a45bd81a51bc65144a6d8c59130b156c74e495398962a244a5849311ea0f244a98c5d0bda147430588d5114245e49b782870dc238cc71e875318bd254e0d283c918960ba49108c5912a6317c370851f1bbe3a8475a855b08663a6490e8c3526c621ec21084a506ee57640bd8afa92a73164625931926c6310422885050ea63a72414c82911ea25c40d4895292e338d41438ea892a709f447a81a51296124c4a9857312e20a1c6e78e31249e156c37084d118ae1d4471949538cc2254a4b8cddf0cb20ba42b98e991002156c69e897104a204ac1068b9692e357740bd8af492a7010423290dd08d123d647a829118dd23d671b82851d0120a613e894b092620a44a9828511ea38d24a9ce7f11eb1d143794829835206940d18b7b28a2536c75787450cba20a44a9951111ea1b2c12985e719a633a4a9c8ce519a2156c0b08af49297124c13e8e3b050e252a4a9c7452291252e7598b7b1d75251e95d88e89263093c0ba839e916306946e74829885e09449c04807900e1d8642788e28d233acc9ac8ea88c4b3abc3d18e768927099413e86250d22) (ReplayFast.packedGroup 6 0xd1ca5d826e812301f403c80050506024422d8e471cd609f401f942b1d3606946ec94f11d2e1e8c1508d3702f6058457d409180f20014144827d122239ea03ec079000a0a0c14480490dae09f403e89531cf6390c12190d080fb01f487381e10cde22ca03ec07d0c92335c6fa8dff008204ac0488e01019606a40d181a5016602b405782ad040e08dc6f8867711c6215c467811308fe1a7c38a8e0b0302381a089c463240248845f685490a82162c39f84fc815f380469384a5015d0246095804119ae0244693824f03a6044c6f8805924fa02840bc849903b316741b2931c8227093c217869d1b4a0cac39080510cee07640f9885710ee216c0898e0683b3093c217913e81231c843248489012236940ec82bf1be209141638e06848b19d434f876111cd076610d8492812301a406680a9009603cc048412b8c9203bc0848103021a349c6d28e010152012c39080918122381c26f90910256034a048cd271b4a122404881c7858237c2089c73d1c15024633b821b0d3e5154861407d822601f470180911bfd04ae43b8814812337d421782510d8602440ec832a812337d42178251048a380403480ef02063694054804b01221c4c39c8e0709be034c40a88770dfa19e40d2812a8123071c128842f034a02442539244838f10bca9f407d84c624447234079800a0a0c024827d048e01f412981c700f2098c88a8e4a84c7090c0f040799bea380c2178251048a38040ec832b0206369403c815d073d09163a8810d0655071e129806900fa091c0028283009209f430d8df51526380c34d8dcb02f605840e38df104760afc6d280791c021d44086836080f3012c0168653090a09ac0798078838f00b422784431b9605840e38df704c6490c12242638cbe43c20e3c217022e071c026834903da214443487f304c60cba34dc1a5048d186e129807d048e09940d2827d007e50ac7568e6f00d2113c6ee817b02c2156c122c24515e9099613e911484a701f41238005050609f412982651a5a53c469d426584fa531c1508e4a84a70124693804900fa380c13e8005048e0a0c6fa8253021209941b0c2390655099603e80491c0600141418df503b31d3c705411384ca335c6fa8d271c0610bc12780350212074c9aa832b0d3a044c05180a100b2076466a4113885e24c41b0407d848e0014141804904fa01f423f84870906069408980af815e09960f08243049234b2057cdf51a4e02bc127803526fe032a089c07d090e091c00282830092044c6e58d2505423742089c04902262a4c123844f04ca01f424180491c0200141418df5048e113c3c08e0b0f9610cc2b9c7530fdd099670492430ae5044e03e8483090e091c227800505061b5c52f81130ab6186c6968e490216099230dc113054234c42b9c7a318b209160d48572822739441508d3e815f04240868d3880fb091c0028283009201f405781e11be902be03e824703c2091c0028049022637c432986c30582381c38a8675048a0694057844f08b215643c09242855b10bc19587531c15091644388cd0df508e62198e0a822701240898d270463086c34d4113846219dc024800500fa1a34123827d021208e46fc8109085e1a746d2832b006a074c0f58cd70ca61b0c0d481a3034a372c08984d101963804059937f0e7e12b424e87db05cd044e02880a903d6110c0e3862308ae1d7c443884f0fe2430c0f98113022e46cc1a2833e847300d433b827d04322004861931f1b4908c60248247015f00c441a407d848e0014024807d005a00c441a80af0506091430d40af85060ab4696407d800a0a0c024827d00fa19dc1188df51c1e00fc11982352856390469680af1ca108c603e8677009209f411c8775048608c4709803f285602bc7114775809201f433b8675104d01f61038247000a0a0c024827d00fa1dd44058df5055a383c01f861b046650ac7208e510f4633140d28dd0901701f43ba827d101608c46d3803f104b02b408180ca9017012403e87751b4a124e15f8df080fb081c40082470ca6110c0028283038e012405490c3104a239c47488eb1112202c22c84930472012c03e87f1024a20a41188835834a372a414c1a51b99124e1038005050601246fa8e0f092608d407794a71a592096103865304fa1a8434f8715104a37d4707803f046650ac72087a31ca1209641288279be20b047034825848608c470987a3007e50ac7114239847234a41188d26847308e41228df09003194c42889bf10ad1dd6103869b048e0014141804904fa186c3ba82ad84fa37d401c8249285639040d28e51055a37423bac2451b4a1a7601a8109263d186e13e8d271a5a090c01f8d312856069469f8d25055b1e8c1564247800a0a0c14480490dae254c721861b040e091412382311a6639fc70a869b8cee121c0168653257a238c37094588c371b5c024846712a514a613e90d2855b00c43298651055a223c36f862111d61a6a057c7a30ca600b411780af0dca115a057c88f11d61b7c30d4005809209f46f980af1c560014716803f051e43547134005815e38ac2948e31009237cc0f08249048634ac00288b0815f14a405780491be609f41bb869d21a6078c02180390cc6373c69594fb1c6a08bc0b08ad48d3b01246f98a5f0d3a38b43e08e3a8d3b081c2948e31009237cc13e869d14be53c415082311c7638d46958e0d0f46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dec052848b02ae16ac22585110c1a23548bc879b223a17bc3b889de892727347bd803b091627347bd89d7010a02942e585ab1266144430688d522f225fc2f684928b97478c040897f0b5617b4a2088d522f2124e3b888571301122e042848b014a02142a9844b0b7e28d2052cf7b010a2734249848b2632421c4768a01174626744a282f711ba02944c1448b891627922d4c78f08921efc43e88d12bf22c2c3b785091481122ea8d848a89273dec04289cd13ae124c4e045098b6e3372249c50910ae124a284c37d0f1e16ac22480110046112c00f80190a761efc43e888111a246bc3d5907f28821a346c98a3689271efc44091af20fe4a442888a8289171124008844b003216ec412853710d1106603492fe85430f7c3f941859306036e0298a3a810b27c431f862d010a273406d87ef030a1df47e482a11abe366452042a193ae273406d8085030a0a842878cb50bde181c46a917913b24672150ca31149a291c5218509274e1ddc2e588d4830b27a44eb8185149228cc287938f11aa45e48ef8a3e830b17ec0c2950112b106162fd838913ca1eb44e841698f6617fc26082a0810b274406d89cd13ae11b40b48185104e0214285841901021a4c4c0889912fd10662ff8989148a28fc3d985f523be063496941858bf24ac406e818482d3275c23680371f9217fc0088019013e05a48f18827081a41f409e848b125e25ac4b4896712b60f3417e8f190eee0df41ef84188917122c4a68949150624ec3498492891701c469d8d3507be30543498a06830b42b40de858f0fa24ff20b4c0370022006404f8fc913ae18fc00f862d01da209ca79877d02d206144c48933130e260403886930eee366a0c2c185052a25320c2d1a9107a206c09f818d07c2143403880d11c22061498b80fd0e3a29320b4c63f0c5a1df47e4892f12d6253c4b4896701a23c643bb8dc281b727344eb801f0032036c4e895fd023e03b401b87e70c7e18b4413877d02d224bc4b58967129e1ddc0688dc882d318fc31688270efa05a40088019006e027c3f382951266260403887771b41047e3f3811e82d311b451f894d1312140440a40db93a227944ea89d70b525104469816d27ca033485e85ed098227340b4848b1016281c1ef80db267a262206dc0db11ee25aa405d513252e26223a8c9c111ee259a245c5a92882234c0b688db0df24f9406688df11060204443416993ca27544eb85a92882234c0b688d711361304284846d139a112400880190a8205a40508889101624d434c8751091601d4228892f25122a0a405c46d22ae48f44b68d3911ba202c4a84889929a26840398d3882d316a4a2088d302da236c37c93e511be220c46b889b11aa45e42f684c10a1211b43d983cd178a1f2436b8889129a26e40b4831d0eae1a3446e875100e225aa444c939019a455c443c7bf138220a44ba414b88121e6c189814a90e318b400881e90ec226a20b4ca49131228cc28883e102d121a604e84b490af16dca7f48498f9650b4a84483586ee22ba414c40b2669209e2da94fe904b112422585bb0a6e358a08fc11f27f920560c6813f2ab1203e205925f02ae4cca405c07100de265a404c5a10d49200673c93b91cb11f760c687dc8fe706349d247db9292477c4a147a78f7217e40ca8b948ef32c2c3bb890f0b9745e42e5477583322e52384c5ab0e111dce12692868ec323d44a9475f89fe53dc51347538bba16723a8c5a924e1091609f82448dd31bac374474f90ee2182387c2492b691bfe6958d2f075234ca34ec46d08a21304246925b09c51a6e280846d0a9617c4228889311424282276c14109d9186e1bd837d15cd1746438887c89db01c42d8837b09da05aa248c0710d2614948f68915122e42d48a984908b93082c7c14587980a014c5fc44a782ae22ba24cc1410f1e498495b87fe8927152c38743b9881a511a1dac5bd0fda4ff206fc0df215907c601b81f086ff2954538805314e90a862e893ea83e32f5c0f88ade84c716943bb8aa483e30a8413181f086c30b1c16281bc855b03341ee81bc83e3546c536951b17b22f5417e87130de61b74726832b040e2f54156834503ea387c1978e7104a2090c1278ea91c0a34f433b864f03e10cbe1c48be2855b2f541cc8e7107120dec5f842a1a6322f82137c7790ee62322131c26317ad09ae1fa81bc84c716ec3f593fc84a747dc2c385c9270d091e068850d08da04fc99091f0848b16c403893168367168c228850108da1e9a0b4c0d102d247640d940d5812e4844407817b0292035211cc3170dfd08de1f9837283e73cbc1108f24838f426c6ad412b9be2088470e4129843e37c2089c5570aa2177c9f940af8b5a02460a0837e80fb01d45fb4079879a2f4a03bd1d52655012632e87310ddd001613e86d700920014141807900fa024466b89531bea2a4c6ff81a9034a372c0e383db00ee0ed499681090252349a03bc6d7009202444a9827d038e0f6c1d0800500fa0a0c6fa8a9300f237fc0d28dcb0352335c36180af07724cb40778109020604346938da51c02012c0b080290152044c1378e0710ba04ac4048076815f012404886d712a609f4002807d050637d454980791bfe06946e580410d8637dc41280ae838f012404886d712a6001414182391be902be6fe83ab015d04ae10b81c6822702a426f933904dd02be6d280a91bfa) (ReplayFast.packedGroup 6 0x3b222a3c209041e17220ddc5e70b2a06ea1fac5031575002e0f190d30c52002c13d426b87b20fd413590cb016e570c0c7907d0b2a06a42f34493aa7a1d5220cc5070f990fae94983b5876a1c6438e8ea8876b393438a8e4a82ab063c02181cb28d206ec94e858f027605542fd862d08922e549bb91b0869f3ae475387171d690c9e5b9877716ed0c96315927a836747242cd91ba82e31c440b840db881a2b4a011c3eb0b5206542268553004617ec19340239ef6008c06d81b308323bcc207832513a9036e20c802301b63dea0d9c4190b523dec4eb9311076a0d3c08a94fd1de6124c5208a3b133a28b42fa86990365124e2d493111ef610641da834f022a53f465a8ef306ee1d7c40588d711a215dc8e58474876b16a49888419032a008c0d68f7b13ae004400f801901da0ed44a28a830ac24ae409192230bae56021dac63f0c5a4c443be8ef3076910663d385a887d7008c7bd83eb0926014c50d43eb89263dec01183eb0832275c2f78081127e20e428888d511421f3450d4493804600ec7bd441980762f521f5cfc10b5104d62dd93fc8047008c4e281350f4e279209ac975026a2c547bd802308320fac4ae8a0b07e227cc5b18ecb12790fae845858f29fe0faca3d927f230a106400c8011013e180c7bd89d70c6a18b42f4830f062e0afc18486b90de211d42a3849303ca3232378c99b131e4eac4a845e99b2247a220cc4191ef6215c77945618a22140c4a1441990ae16a41f58f7b13ae00441f883d528f610644b3895b0bde1e3c4b2850325721aac0918377244610dc84681032ba510661f88f7b13ae15844ff878f070617bc20c86aa8ac316a47bd83f1033216ac4eb85eb20fe4b5446a88d70246228446892232106175c37884c10a062c94a1489aa826b25d409a85a889671ddc51541358f721dd42fd863f1ef618b43be87b90eea17a42d586090ac2235c46884050c06275c224844b253e1bc428191c90b1e166c98391bb0fde1be439d873717ce12cc09a8a2b255627ea378c9fd12ca4eac51c46cf80d203e2352c39326a11a6e11582251a8d16a601189c48a7f1a5c929448b8e923a9a011c0231ef50fe63bb8a40826b11244b2896312ce14043bb8451207902963f680858bf218542c683f72139008e05281350742008c31f8343010a18ec00f87e91cca0fe41ee83a313763a1c1ec827a87f347f40424135814a4cec04240a593d2029424583f913ae143c04284490c7618b409a853f0dda16a41ec89b5255a3acc28489d88b530e8431d801f018e09ec43841358c7618b406386f1136a3a82052c9d70916143c05283f9026a06b400f801901da15146da80d1125e143c94888d3217a1f7449c448b87f2279223ac4750d261a644cf447594621a544cb44478eee290a1fcc085063f209c7ef89d91a2104d60528085089218d43169289026a0fe41a783930d6a53f47ef831f0c0627643678eac863f1124944808507f20d3c1c78377026a275c4f289d913be17ac4f489c10a1e0c7a1fcc0a5035a275c00f801901da11249448fdf13b224e41dac0d11b7504d6052808513ae008c09a83b50fd20fe21dac3b508924a244ec89390b56112494488ed088e27fc4fe89fb0bd61a92223c78f028e17fc4ef89d50d3627421dac3b513c90fe61c78f60826b006405281ad003e03bc07689d701a211249448fdf13b236ea052c975026a0214052831707e2470c1fc87e90b1e10fca7f8d908833140c51c43cb9eb63d241458ed6826b021409a91c5079604d64ba808507e2029409a83f929fe106408a90c1079227644e089e512b21e3c1c18920883318b431a86b5010a0e741fc91c3026a0e84011863f07e20d0c20784490022006420c809d28f2151c5568447204641247e183a3136a0f64803444789c2341c7a044199d9602121cec63b0c5a1bb209ad1870109029658a8085891602947bd89cd010a0e744f28053147a0bf409a8a6112c90e761ce91e312e90f2e4bf89870c7618fc31688270efa1bb44c08777171102161ce848b014a3dec04283cb0832478c4c14419aa0a478c49943cb80a628eca828942873b122c0528f7b010a27344eb839d0796014c51d950508ea24ea1e5c9e901a206341f0851305fa22721cec48b014a3dec04289cd0022008c00f8019073a30544bb8a012a0a237449d895b05fa27f41c49552873b02944f489cd010a3dec052848b07960f7c1be878f0b960bf443e88d123a610641ce85a91616167ca7f8a40873b0df42dd93fd11ba17e4958863b0c5a1f3c3e886ed1cd239142238a9b07391066224844b130616ec01b894f24c210643ff43cb8ea20f2c43d91790fb654148ef8a3a8ea32524a828a4687970f7c1e589392a0a031c4d945cb85fa107a245c0a51ef602144e689d70022008c00f80190b56122c3b884930ea2237430688d311be220c3f985cb130e25dc49982fd06fa107a3f9d0bd07c24cfc8ec893a8ea3124c2d587510c191dc62458f7b0b562734052808513ae02043f98751252251042878a3c8ea31dc442b87508ee323548bc85eb0ee1202e9b593a714711fce46e89748b970044011801f00320f741ef929f12ed124e288850f1291122e7bd89cd010a00ec1e687b3089245b43b787770a12478c4c040a593ae27340428f7b014a122c2e5844909261fcc3d983cd22da1dbc3bb850915051fce4eb89cd010a)) (q (ReplayFast.packedGroup 6 0x9fc3578dfa8b9f14942e745cb86fa172a24dc49b0d651ea60fc89cc8c0318043d445d18282174259bc41b166e4a2a2e4c3e10b9119e633c86fc977742045ad4931881e222242dc42f1261174e38d885a8227174c089480b8b2a202a5d3c2cf28752676225899c94030fcc50043c78f720f1a5d1c041063512662d9849882bf16bc0af45058ab21412264c5bf09911f3629287cc84c717cc13140d5889203521b8c15d06e12056283881489d300dc27442458a1a09125c4c38915892e0620783991172399a446c4df11192d9e35c81f296c30df45a44b5f98360a545a74b5d92222122598ccb7150d2c96206892695a7485c804889e89831304569499d8c5a18fc4ce4b15a37e1f924eec44b089a274a493c92713b92b961f081b095c3584caa745a986f60f8c2d4489584e22252569c50125cd1b460b686d09583464c91b460b8a06182ca2f4abb8aa2214c87c460ba692182a27bc4f700451cae36e872a955b16c451b4aa5839a073c16e469da1ee1bba2d1c5a30a021a7206bc02301ad26764ce844d2792008a33ec67d05c1060e0a6807f030503960728b509547066420093f8912b22545b346eb863a1baa54dc79b081653aa0cbc40d02e305c4a348023032d05c6206817101d6166c0df46519cf637543288e8495032a048dd4a938fde1f8a540c4050b3648b21e3c40503320f1a538ce0f1c96086c6964a6b91960aca532d17b107529563888023233d29067bf8f8906963c9a51cc579174d142e92f85e503ad01d628580748e57146c3954a3786f649a499546eb8dd61ab43ae4a358d2a491c2c2954c945b160498a4a2b8b7e025c5724a2785563ad2503c4bf0abd28061c7916093fb1c8c74f49f3ab0e15124f4c5852739279638d8f8e8b9716ac2e5493ba73e3faa46dc93b27c508de0a7838f0f3608dc1f987e911b6572a4efd1672bf1274e27e80228717491c2c2838a84f31e3c1c182788b973fac8c885ca92770bf44e948eb85fa48ea29fc5f70b6a423c475893a80eb16c403a853e93af18bc989893a93ab16d473188531275271631e862f222d270601c9106811f16b404746998d3241ea444c69915f6222461a43cb8796271414289c0938b271478149d187264d4a4e6c99d05bd27161e582811dd527067ad827f1f1926fe4df89c1050a0a2c71349c19bea0a046f949bf9bf638b413f8e42937756ac4dd96031f2d26eea0c82811de913d6225844d09ea008a4d9ced3136626ec140828f1db526ee77782891d9926ce769943105223d324d5c0b104f52686058861c933f267c77c8f5504fe3dfa4cfc99f1e860a2c768499f850a0a04771499d8e0e008c8cd498198c6394a4b8c98112e125de0028e70832f4d6c0cb497192e23b8a4bac97512ed256e8698bbd12b5266e28b845109ad263e0028997131e39324cbc0051c6d263e13f8e04931316ac3034983939e305a4bbc9771dcd2606a7c8ed105063bf24bbcf9b050e3d1a4bac9751e1e09fc7b1497585063b524b8cf851e8525b675a84331c9925ae0ca83c28fab0fcc3ea49699a4e083c69449678a4e3bdc83b49658a4e1cba490c3bd22660f0a423c84714d6146c53248478a4e14745e048019002211c49083a51c51258e293940c92bb17e430b495b811605ea4a9c953044608a477649539f06087c77d49518bde477c28d93689297173c4924949a0ea04fc96c49478f720f1a33ac7170e3e393230dc6750c362fc24a2c7ef212d248e0c683e11246106a49ec157080e4d7249dd50921d6488247dc8fb02d524c62188e52878310141e047df8fbe03d407b8d208fbf34b40798daa8e7b1f9439e87de925f333ca1285a10b4e2ca2493c7b50f6e467c8c545c18a4217043d64921908e395a48bc51b17024faa37dc6fb1ab5245681c8fe108623fea0fdc18d03f523d61c688ae91db428c3e1475590a61d54475c6610cbe46c246dc2c1087d23262c693a089cf053c27348a5a24622945a546fb8df63cca463c64503fe4bc245bc5b510451bee1138ec28dcf1b7449391de8d7b195486786e68ceb0e2430d8ae0895f12bc35e461f8cb2076a1adc6c5293e1c7433a886110ee1bea136c35b0c3e09b2180c22b060122ce12581e691631d1c37648998c9e083c33b869e814711fc0514809890e20222aac5550aa242da449cbe30eee2f72448c04b01e201ea446c67929322fbc37e4889870a2e72443c5230a4e32ba438c5512a2d21a6434851f0a362aba434caab0a4e32b241ecaf1158a014c57d482583da43bc47047978f2e44b21e0c1990781202e2cd8cca901300b495e47f38b6230023afc9e10ebd16962f985a48f0716cc3c144198bea1062386c0330e191f560a787d48caf17b4404433185060cc2024c6c70091194632b86508ec71d8c95345dbaa0e008a05cc5db01711c3e01c870e8fdb0a8ca7847db855e024a3e8d4f5004512f688684bc8f9b16bc653420386da080a3bad5f91f6d1dc62ff88c68ebf1024adb475187f6566a2d2c5a524611cee28f8cc28de316b45fa419d833a42e234ccbbb18e117a61c78436883b0bf40d8841d0af243822e4c18d0bde0f3460145a985fa2bcc20f85c5110246bc9f1456183fe0dca2a9c24b2b69151e2a385531dd6085478a4553841e08247d245479e763ca41108ec683e707cc2a392770422086477641f38aa607cc10e82251e55154e7608ebf0456) (q (ReplayFast.packedGroup 6 0x2c362fc80370172478c3f387eb182a0e6491c91f3184928e651c891e95534c6400b4787984e2a245ad8c4b0af6314a02dc78710f5015602b805b2161005e00b801923ad005e8eb8ce90012005c02a8ca8951716cc1c488330ef224a42c293908997144c8b542b185622dc225dd4c105c5041e0de81071a0d0ac65b78b770ae22dca153c4bb1869039607287eb054e0ddc15884cb23c61bda158c7eb01ca1f9c6198aa90fd60a9c1bb80e50c0600dc5648bf505622a2a554c7e70de603943f58bd518020a9c1bb8603006e2b24545c1a52bb91ec6562805315e11ca653f805314ad1bde394907a899716f49a342a781ca1f9c3f58c33054e132ca8d878a899700dc3f580e50996478c1cc86d889971f9c07287eb054e1e047df83c915521b7426583d72bdd132e5b28c350f66546c0408b6f18c62dca153c7eb01ca1f9c61982a723c6063c01b87eb0bf203943f383990db216d455d8bf51ce10a9e3f580e50fce30cc3f380e50fd60a9c3dc83d7034a132c2da921289972f5436f8fbf0f021bdc75942a78fd603943018a8b0fce03943f581a3034a17e41ed82b1054e030406487b10b6a5074910882f2a4645043da84cb10e11ec63018037159217e47df87810f6216ec3098eb31ca233c438c81811d6d1ec63c08fbf161a118c58c87b0961b12ec5f38b0d1935318e3498c631a09328e6968e4b044e37d2554cca301022dc2545ca8b155130366148c2d048e2bb2097c551025d1b667df86d897f70b4ca3d4b5f87a621f43df4ae18f1e49d20d8c6df05e630340d885c52399134e36e917915c2134a4a5c7771889075e36e86df168200ec5fd40e58fce075c01b80e507723482072cd150772546c2fc80e51a6e2cdc5af8d13071215c428b8b4b16aa477c2da894a81cb0f5c58186f32a361e2c9b187811a8e03945dd90449a8f546c20780811882312c9618c589a2b103c2fc8c5f01022d6420780b9018e0f6a685cb5b1542309a59bcc1d052a2d420ebc40f006e0f2459b8d0b1a8e063c0eb83992472103c1ed83c915ca29e453f8a771a2a46626aac7811a6239d485f913d0eee45ba6a3cd211a6e00ec1c48a5716a22d2c68a88a29a6f312c692cb5b1876309a685cd19006e342c690cac500762bea685c3d7166e2c0c20787e7006e1bcc6778d3d032a17e468585bb0c2606940c095dd113e0e62685d0bf0076295c0388b4e966f1f9c01b8af918be0e242d983c900762d640c781d71a32305461283df0f1e28dc59b81231a1534662fc80b889a722848bc84d29a2b4b2443d45878b0e2d12685c76f2442405a4a3c403128d300e13e83da961b01c469e48ff91fe1cba0ddc08116b102e60c787b9080a06cc0dd80b903792b9617e82a71c812a8609f8ae48f8b1ccc27a47b1980641123c6cd2d1c8e121c725478b834a50723c3d1790f0d1b8e2fa8c448c47039474d455d871237bc43e91d311a221ec8bc86a30b661ddc2f991731616341418187c515421574093878d0f161ec48f886e30c452b265868ac89a0f17e483e858f0c2534162f995f49a0317e4962861291f716cc1c4813f11f532de23f86b8995732dc6554cb3895a1d4a1b1c627196507661b181d88eab16343aa4cf787ea2afa659c6310de93296283851d194914066598cbb198214046644cf5823a0cea655d0071b0a121c7fe4bcd99562f3227bc44b089a13da674c01327a13356058920299a714745d7474f8e9e1bf2668c05902e60e3c0bc931c991b32347c78f7f045e35b22e9c74f0ba5333e2cd8d14991f323c7214ccb88fe1522657c057215d19ee15d82b70cf632ba4e9c63f089a29544e94cc580e22b52661cf551faa0a1c77c48698a4a21a20e3ccc3038e3cb2661ccc3041a426c77c4cc39a96082c6bc4cb7996e3ffc2448d82996f120c2428d86996b32d48074cb19a9636241438d648df732c437d4cad995a3cd265acf05050e3d72658ccb1041e086c6a54cb19e0a361c1068f32995f570c3f0488d841a2232656cec3050e3c82654d2cb2159070696581c0991f323c6d843bb87761dac1a14ca78072534a650c0b7120f03b4483805d01d9000e8718002991f03c46994c8d991a361c1148fd2991b08b41158d7898ff0a3480741d380b200d408581d298f311fc2a149d38896274a232c47f08c90d962438364956f1fdc471404984fa0122474c05904822ada44cc21303dd0006110864f0cee226447388e9109e21140f7800120d1224692a92a486cb00b4326889128c652720ecc3650b39074e0e980a1093a12b40ec4ab7806a042ca5e4aab9556221e28e888687eb0fd455b4c0f908a303a63ac715293531c6103910698df512c0e14aab9556146cabd4aab956e14845554b298cce4ca2588cb8916b52b2e5888aca96032c04594837b18e9032e13e80ca81bb03742069434865709f41954bcda78a32c428b8cbc9793145c55a4b1196222c5a587cbc917992b960c68ae4961b2c340298b0e98c71ddcab44c3ba3be4f4c8d44b198dba2dc2568cb1915a2014c5944c058c5618e43774b6598fe02045b24c03a9662dc23cec0051d011a7636f86e5198104be429869c808704bc869804302f515863ce8560980331e43728ca0876f0edc8664bf7a826399a5fac6dd18552fbe248858522a92fb621a8e8697cf32a436e8ca297b72f4c5368bd1113e03443888bda88a7025c22946af84fa) (ReplayFast.packedGroup 6 0x1922072c5210d261eb42d580e48cf71dbc1ed46718ea61f921c0c3811615192631689d28c470ca4220460ba4b230b22ffc85b0bfd0d2673b8e65069238921c1c7151f5109e62c68795104507ae13c81eb07050e2e6138c2507162e320fcc1f9059a2c522ffcbed1c8509e60a082788bb306cc5fd8496837717bc0dd45c1872633420e9c23d03a5000613f80008b47002c733438387062b822c3d2390ded02e614980b88a032f34280454381de21a21b2c22d06c914f63248c7488a716fc229414b93c2052a286c235194d13de321899c8633042c08084f70631142e2fb89d482ab10ac0aa44bd93ba12f2274c5ed0c1513862fb88b689a71ef49c444cb8b6e0f4a25fc4351c950c6606184be812b0c6429a88f101c21c1c04a90cb12120b8225fc0bd195112ae2888c9c8923156c723446d8a2203f21edc5ef14c90cde2f78dd30a9d057e038815e85f348dc85192370a3a2354450833685630bc45a942a9907246446f742a79072235c46887091616048c1bb936082cb0c5c0b242598bde258c5d6425380e2148c0af41bb9f0220e20b4c0051d6905963f48705231a0fdc8d289270bae1d520b0c6c70bb10216292807111a2226c8e9808481cb17040b091dd0f4902e6058867a810b057c3e64075881a1c4407581648017039430180b907b24fbc8e28781010a1bcc00588930b0e2c0c832400b81720f6404286f327de1e0407283d50792094c00581bb2b2247149f78eff0c0644f480b8bbb289e014c61387b302d22c9c9f781351972513c663818d12ba13fc9fe858f0b1a0fdc18a87e309d21be447a87711796225c03a4169831a152c0b48c52801702e41ec808507aa039412c93ef0de61e040058c4a84b323249fe400ba7de091409a895d0a86008c9fe858f0b1a4fbc1fb831509d22edc47a82a726c612ac2708f6f001619c2129c0b9010a03944ae93fd0b1a04d407793a10a85091662287771895021605c80e50109037638896048173039412980b90a7a037412280dd01ca094c05c853d2a36096404082a884b3037407282530f0200ec5dd8eba81bb039412980dd017311b405c8259048b039477f8c5f186a2bec1228d3685530ac45ba4259817211b43018729055209163c080e51dfe485c12c83d70de6039477f9217073248e41228b031fdd0aa607286030f023bfc1ed84bf00a62eec5ac8b4d05fa1b7472882a920c902e60728eff0a1604d400b8399017241ec85f8d80817317e405c80e5026a4d8c77f80170a16124417c84d284b33efc12c446d81ca17e48fa8d031dfe180c2368399099617fc91c850d15122bec6208c53048e2d6a286c5a30a1917fe53d8b4d0dee30322d1d2390f02014c5dd8ff28a1b30dc5a88a7f15e2068462144cb81ca3bfc23683990bf247d405c8aa926c61244269923905f2355457d42f98732132c17c44d387321bdc36c44cb9172132c5748aeb107e2bd2265c4cb08a2579c54144cb8f0235ec7f2807122790be61cc8c292aca355417c4491986e29fcaf38af088db17e48fa8d031dfe180c90b850b097e132c236878709222a0c5aa8af503423132248c7b100a61242236c46d14f512465a68a5709222d2a265cb4f183630a4620829515dd12fe6258c2b166e2bc2248c071151511b65768b4d185230b4038846d01a220542d18c7a891b180c394436f9bc6261475d4163aa124884227812302c6123202dc05b1bdd0c0e80b8eba85f32c5c57e8b0506de2c4a153c409124d09666c886f71fe5094e072808c820f01c42d88389020d091690b8781202e0e6491c8ff282c723040b141a188da14342ff85b3027e0344123824525ee1e7c12941078a4a228c2488693145a21f2072c1a1020e1fac0728603006e2b244af8035032d068608387eb0342075c08387eb169a0ee40d041d7810230d20d0c1070fd6180c15381070fd606845a685f90b6a0394863815d002e432425295092626065a0d0c1a1020e1fac0728c33169a05742fc91e3002e1bdc61a85bb0c2613fc6178c2b18121e3c12c41bb8be61b8a0d0c15d020e1fac072860315520192087c7dd102e132a083c107006e06ec690410785f2546c3c5810f0fce06ec08382f92a3603949728d3707ae2d6c37981d71a8d043e3f587e70376041c17c951b0bf2039403483c901020e2418185510b6a582c4ea90c90ece14fc27f810f024606841f583b502c61f3c415882d0bce05b426984bf16f254545bf43038f024b94840862283770ee417c41078fce317c1e480e50fce0be43f581bb0372041c0118a4b251d041e1c48069020e0f7420d887d23a6456c09e810121590be601b8303149e0be41818a8885f30f2418188fb15ca0be453c4ae595ca0c0c52b48fb879203940348ae5161a0c0c1eb8a5711f60bcc5364303806e0c0c57d8603006e2b943d88303961a0bf457280e500d20f241818b3107ae342a598c3c901ca01a45728b0d06060bf46258b3117c50c0e17e838911f6228c43d887d11a2474c8ad8b510606147c26990809663147c07f8819114245e419b40558b6a431c02a809e961b1f9c5868a86963300ec62f4b0d8fce2b9401b80e500d20f245ac8c5f15f223ec14a82f1184a0f5c5f04ae581ca17e401b80170b76184c25280b923c61f9c3f583c9161a0e6491c83db15ca293c5988a8914fe29dc13185b30bea1e3c541961128d52b968f1923915c9)))) (q (q (ReplayFast.packedGroup 6 0x7c45ea81c517a106e600b85ad1076235c9d581b8838b005c47b8bd2824f00f40cb402997a203bc0f88bd5002e16b42fe814106f6158c83f928111a6235c46f90bd10de474c441932b11ee16bc1f190791772107c0c58125134e00a2092c1c503920d32014c04b024a00a42a58141024e1fec4088855009621bc069833311860d542378898866721b442a87910f260ccc44c834c8b7307440e789ad0f720f122d7c3b91675158e0f88bd506f6050400b85ad17ba17ec2d7818f0356048c0b391d30ac516be59d81f117aa0dec0a080170b5a0f8c8c086f102d600a441d8ba511a6062c0c490bd025a2ee4410804b1346269c3f841f197a216bc0f8801703f62f4a2d7cbe317a2132e59d80170b5a470c2c7883b2756235c5ee83098bf60f4a0f8cbe3002e16b441d88d723a607c4091878317a107c600b85ad1076235445089eb24462f749d5877717d24efc60a89190b8607c209ecb87070a005c79e80af00de107c5f2816b07ba04f491680cd01d61f3c2888bea83e316842f58308820f0fc459d401797be041c5ea8017010f2f8c01d8b3a802f00dc2fc800b1a32063c8f181f10356186c091801717e62fc404383df155a2b9a00bc0170f4250f445e8be506ff2494419410797be4fbc3f5810683732f742fd84ca82c70f3455041078f02224c75d409b872616e404d825f122251e484484b70d4a4e142a240798bde0f34491401797ba01e400b81b9004607c423f800b13ae036659c91e4802f005c536407997ba005c301837f27de020459d40178bee002c3f980172a0201e44b78137021e507203cc0170bee002c3d8401783e24fbc56f8bd50b6a17dc1c480170d26149408382fd17de173c3e088fe802f16d42fb8bd501b22e1c1c480710b5e11fc3f980ef002e2d146818b411686058c3b792f502962cf200bc00b002e346403c8d328fe7180c0298bd88bb310142ec47cf970e3cf49e7478b85d21e2c3cf477f8efe1f3c78f82891dbd1f3e14282911ee91ec609b94668f5b4b047dd905f0e4e41521c1c3831f4a3eb438b8fae87070e0c390871b1f690e0e1c18fa68f3f412c38f872520b11e2e38e8727209d1e1e4568281132d09fe7058e9304fe38f23aac75505160a4472647559bea0a3c7024729871a4302385ce41045a34c20b0c12f10a617940b086ee8be726cc058827b2b861c2c85445c7957a2f8a070c2bb0572277206bc0e101ad14be29788ba8a87150c5558aaf17922afa2a1c8870a85161690f83f1140a2eec91a45438a8632ec28c8cc0891b032440243d986da231a1d3d17926fa0e9c6824127824e04943fa410f821e4622184c6dd11da4a920aacc5d11ba055206ec30907b20374902442ba86631721c5ca9b11e6227a190cb571756317206ec0dd06420f6483943038e522a220aacbab16ad043e09b93db0f1503761ec80dd11ba0c24a3783d901ba0fc46c885fb0192063c0d580c1022610ac83e81550b1e16642cd94ff157655cc3fc40dd87160c0c1c68b9d091a0e2c1818fc1018e317c1c78afb184e2d6c544806f05f6043c62987eb01b912fe2d6806f221641da246c38b06060e345ce838b06060e3c063837715f631742f78c5d16b61d54544439b811231221c5c0c707164fbc1c58303071a1e041cd93e9172d0e6e7e08303071a0e6c25f8781071612342c290171a2116163d9858521024e34487917916aa17cc3e186dd16a11616301813f00a6091490644bf969630945c6813f2b4a483453c439b87160c0c301838f0f610e2e1c5830307360ddc1ec838d097e2d5c1bb83d9071a2eac25fc5ef097e295c5958b59102a149c4f444bf8bde17ec09f8b1d13b6030409188d70356474c06484bf0fe61eb454344bf897e491c4c5898d18ee2e4225fc937127231dc53e439b86060e3c57b837706060e3c1c685ef0716030456a895512b2293c57c869505f6171c25f8789064a1aec2db8873105d0e2e7e08303071e0e341bb838b07361614a198b57027e2e64542920d18b516163c3908114ae2cac5ac87cf0b0a48323c3c5ef13b6192446a878700de2e5c5398b928f0f2a0c5398a7e87370e341c7837707360e3c57b439b95f22b5457a86950eee1e1c83f438b925e2bac5a5813f07162a74a198c95241a2ea21c5c5ef1076235c8e9838b14f10c0e027839b07b20c0cabb9289231204dc98992ad0cd60324994878ba44e429a181c0c706061e2c01b8c128f170c0c3c5803718b91e2e1818fc10f160c243c0803707262e6462d8b57150a50cc17d83e50f3d1e2e01b882c86070e4c7e080c70bde0ddc1818a77182a2e2c3c58c16860717bc42d8303151231645ad8ee118bd0c0e2f7885b06ee1e3c18187cf8bde295c84087cf16b10c0e3c785ab0bde0ddc1f283030d5644f449d958c86071e0444b88690605225e3c0842b10d2405c74848698a4e146c53f485b984e2e346038ecf18490cee8d69405067520b65b58c9700a632223c5c5270f1520ae56a838f1715205e5cf838f15ad20562d5869524ca3faa3e7c5270d551f361f28bf68ecf328c3b38d27045a380a3decb0f16691e960448bc08f3f3e7c2158fbc8f1716acacf86950c0e1e1e8b385768ee3085469447679946088410f8d3a8eab01bc32444bf897e3aba0b7c593173a05bc62f46f79a6634fc3e08d3c8dc73a7c70d82151c9119262d6813f2216276a290c02301c2) (ReplayFast.packedGroup 6 0x18b431a80e10d660674005863f0efa11248308da1208e407c2438a311466250423a83d105fa005c1838fbc803f01d4011801f01fa14c43e240fd873a007e07080fd003e3f2207ec19d01c201d4005863f0c5a1df4011917d01fa06e45188a330dba12cc3d39019079a282a0dcc07501c203f43d3819d00ea002c22481b9079a06ec36e91ef2002114452241bb80ea002c31f862d0efa112452181c5163d06e65098a170ae2283a07ec62d00ea008c8be819d001618fc3be80fd147e28f4512869320260f343d38a0c833b06e403a85db033a286a0dcc07501c2007c18f81b8803f18b431d86ed00ea002c01184490022113400f9505230614ac84c917d09ea0b1c1699033049a56b20dcca23143a28642b88a2081c306e403ac023089a07ec12e80751446287450d87770cae286448181fb00ea288c50e8777143618fc316877d0c761bb43f791d1144101d64ec807509ee038451f803b12fd038603a825d00461c1c22689030666291432b8a3280eb07ec01187ef01c2293401d8075130d03860fd87ef0c5a18ec376863f0efa008c22680e113b23ef483282fd0e461b74830894325da3f2207ec94b147d03860dd80e101f906ee0fd87ef0c5a18ec376863f0efa26d40dd40fd8c5a18ec376863f0efa0c1c1859033126a25344a18a830d2a1b743bb905a81c3038417481fb0fde18b431d86ed04ba17bc31f877d0a4e4f8c46b88df11b22344441881f12020d3413e830706a21b74a72895112ca3dd437c86c513ba09a415f80cd10ba3cfc55b80fc86a328fc622905113310d362938017136a0be464c8def20ca1e8c51f433384ba17bc2d584f509fe181c46b88d111aa45e430895f90666195c507889f13fd0cce505889f13f50cbe448872a84bb061427b8a3b14920fe40fd863f0c5a1df431d8a470dda1fbc8e841fb833a07c63218520838b111c52641bb93b241920dcc0230a62471a0cec0dd260506160c28a48827b0c2c00b410780461134225855f019a347c4be40e585223bd2047c7870f39021e7e0801680f3168412c4029800a3a0471686af1c85005e5f18029010e2f4403c88dd16760f2400b883717aa0f5445f8bd2810f00a403c88dd0792005c0438be317aa16ac1ea921f17a6224c19b407980f200a41e4801715be2f4c5f1808f17aa1ecc0dd80e517a24cec5818be081cb005c0fd84ca811f00a48a3807980520f540728079002e00a42f783d517aa0f2456f832f14da2f8c6488be113c201f40e28bd080fb06543dc85fb172a10141c391e080f316bc56f802907aa005c0408bd50792180c8d5915917e100a60148bdd00fa01e453689a50afd00a60148adf011e01e4536408f820e269404741078ab218b431d80110892008c3e889b50dde28ac4d88e9908a226ba047d39b002e244c0918be317b24bacabe8bd6811316ac4ef883880f300a403c88dd15bd01e6014801700f2041c3cd889f0df204f40ce883911aa1a8c0dc84e50112023c00b41b9802e2b0c2c2921f17b9067603c81070f363d3c00b413d80f2041c44f86f90f36005c5a384e523b62ff2083cbe3167601e40ca8029002e00ec5ea83ed1072235c4688bd1020e462456f41078f1e2f745918381170d01e659d801700f22f4c5f18839273e2f4203cc07d00f22f4a047ca05243e048c3848bdc80f3005c03c879b152210245c382fb0b922f545028a010faa31cc2f44079829e2f8411b8bd5002e01e42e48377115e3cf2044d1db15c501f656f802980fa00a41ff944d113e0d141d0808905a606542dc9233020e04f42a885fb033a0aec3dc8b95002e17bc3cd80ef13d610dc091887306ee0e34537808e827b03bc3c088931b762f6c59d410780fa00a491980e5810e2f52044cbe300520224536808103e1022603e802907ce103c00b8603290a227ca2682bb020e2e1c072808917f1041e1f3838d086d039600b85ad1076235c468815d0b8e4e3434a889313de500a03ecbd317c6005c014813d17aa06e4275807d07e62c8c5c38bdd0f664cec2d6883b11ae234446a85fd0eee0e9c9c68bf880fb04f45ea8029020e01f49578a6c80fb06e400b807d0bf604f45ea8029267616b441d88d723a6226c2f78377249a29b45f089a9134a03948f28a5317ad01f60dc813f005204f45ea80170b5a20ec46b91d307e629d44db89b927b247941bb838d14a605ac03e8b86820f00a409e8bd5002e16b441d88d3217a041c09f87dd031a09740d780cd01de4cec00b879b07e6180cacc8bfc84bb04fc00b85ad005204f45ea883b11ae474c1f992470e522e1a0dcc029027a041c5ea413d97a604f400b85ad065e06e20f8d1e3167506e68c7883a827b04f41f08bd2827b0f7401491b5167500a60f88bd517a204f40dc802907c60f7c59f402983e200a45e8813d03722f5400b825d11ee2cfa12ec37b0282005c2d69181125a05ac20f8a6d01e203dca7041b98f7200a40f8813d17a22f5420193dd065a06e42c6878906f6050400b85ad1076234c46b886f23a60d4499583e302462d1c90981c5a7562f720dcc7b9032a100c1e181f102ba2f549ba82bb0732104209ec1c5092e350c206891b031e134c1d080db004607c45ea8bd106f6050401480170b5a0574301883b11ae237c8e98883103e05ac03487ef0ad61c148fd8a810596097409e8a6f037229d212ec6ad062607261cc825c838b)) (q (ReplayFast.packedGroup 6 0x22e148808b1afe082c6b0408b84460834798407f844e37e2021c0431e2e0a147b6404385220a2476c40198086006404d40438022081c00c804300fe577c35d832501ba02f4007838f016209ecabe906b2a1901fe10380dd00fe030c869407f802202f4021800f0032081c058876700fe025c0458175021648a490585570b82151c44590a70a0206ac2ea871109f1068e0d18f0518fe3e3a0d1c1a305160a447d641a39e2e0a3c77640bd8032081c06e90ed0de60072021c20701ba010c05e40d581ba268205ec0bd086e006410380dd01aa0074058861d0c5218c435a826a81ab037400c86f2817b006410380dd12b606ea00cc20706520064273838f23d602f41f7843f01aa54f439b81a5224205ec91482e281ab037400c838f040e0ca40219250812b03748764019812a0ca400c83e924f102f6194820701ba010c06a409587aa0062009c0110f32189c3148705090209ec00982048033025405e843101ba108c1948207034a00649b291a480330044007957d0216006419e862b0c6618e435c86f50eb902f610380dd21da081c3f48329087a037400b89bb017a0b3c92440bd81ba005c4dd80b129be09ec1688492812b0ca410380dd008603541038095121206a42298329017a06940bd953900fe48a40d184ba835303741038043295e05ec0d281a8812b03741038043065207cc04a8589035202f40d1843f0e6e0b7a0d4c329040e03569ec82030c45025606e82070086025419481f3001e0354a9e80dd1f8e48a44d5832905c20b7439880bd0039035629d9249012e12d405680d4812b0ca40f980dd0b1616642cb85910d02060c264809508f902f6008800f01ba0fa404a81a9034a02f40bd920b00320cf431c876b27a9080e21392af044a025c101862f0c6e07345b34225884e08940f8825d0e9a09ae16481f284bb0b3c08842258e821d1c0f982d50221080e04b842701ba042c101801b044a07c430e86d321750896914842701ba005c59487330e82537c7a581f3133e0f2c112822b12123ba47788dbf09f6120c26f8c388407004403f920b016200743a08363040a07ca0fdc271002d07c606e8761002d07be23f86b680bb00442ca805d03362df401241e1801610aa0dcce0b050a38f204dc0dd00d62c0c26d81b901ba07bc2f781bb03c243a4873804f0cc601ac58184db01361a44625409b80d6002c1e480dd0a3607c446a8605254a4b1c9d385ab15f6316404d8c4083e322848bc85c30f9107be00584db01ba01ac58181bb03c243a48738663009e1a4462e41c587aa09aa0ddc4db01ba005c0358b030376263c67781a2837703740358b0309b606e6174896c834703741ea819da19602c40d181a92b89056e0ce815b0372141c2888cc0837333dc0cecab9033a143c2898ab4833b2ae455985271979056e66483f50a3a32fa010c0051d41003e0078021139103f60ca815a804300844e180fd037225cc08388dd137a23dc4aa4021833a00820dcc03b13d906760e781d1078d06162f781b105e615e45a9415b839e07444a3412791d63faa07ec0fd13c5041e3cd81cd03a2102c0ab837481fb002c083803701fa25544e189ed079a0a544b991e31701041e3dc8c7c81fb003c4e440c1860e005a010c9ed007625ca00ec2b31366005a007c0c101fa109c21980dd039e073400789c505bd003e008863d0042030407e8431001e00743178641084e080c21980dd002e073c0e581d112e2056c4ba8347137903f6008863d00420304083842f001e00743178641084a080c07e89bc820f072c0e681071302262a083c04f01ba030421f83dd03960f2400b81cf04fd03f60e681d10691037e06e80170c7a073c0e5862f01bd030606080dd002e18f40e781cb0c5e1bbc3b040c181ba005c31e81cf039618bc060832901bf1bd44d940c181ba4c02057c0c1002d01ae00880df16b2279c0358c5b015e031a070c127018d037e0358c5f00a63122063c5f90016519a057c40d1bb501ae0638107150e037c61980e115f2317c1c485ad0bfa063c06d8c510a22183446988d710de23448e980fd182a05043c190830ffe1e3c5b19261015e048c3b7806b187e192c86e8c570a96230c237869f11ce213c43381ef06a60d541ef8b7a820f317c06f808107722d6207ec0df0c061e6c2048a930e22314437c8c5f186600ec3f78b59101e03342748c4881c32374063cb59018e037e20786030736317a063cb1918650066008807f0116429c00c402387ae005a00fc0c7002d0066a9d94708023008c27b81f1003e112494494ff0b6e163c41381fb13e206142f78011127e25ec50c896116c601c424789f50c9220d44ca4011803e112494481f1104e27c40c2883911be207c008801929fe16dc04f80230076253c4be8933020e579a011c1fb13e2008c31d86350c5a1bb407080fd0d66037c50c8a1b1442145c34986dd2092067482e40df81c203f40fd89f1003e008c224928929fe17ec413858f01be0614040894f12fa3fb44c3419d8a661fba07ec01f0a5e008a070c01f08924a2400f882703f6007c3f780e129fe007c22480110c6a18b400c859f0b6e027c2a186b30a92413481f8d9509ea357c24386f91282289451882fd065d03860fd87ef0c5a18ec376801f143e286c510928d10ae152203ac3cf066d007e4ec802300ea007ca278eff002200642fc854d013e) (q (ReplayFast.packedGroup 6 0xa847c8833711a642f443a951322ee0eb41d780ab02864d3c88494aa813f237413882630176103c007800b079231641dc8a8903660ddc420839f024e055c205879b00d606fca6782e905e2008c613870503ea299c0738f9106ea0b7c12e90930dae0a5c006875704b6027c24e8cb28367237420781b30b0e129c49841b381760ee4544827118b2237457d82630792049c03594cf05e20bdc0118b9d184e1d7c47b8c168177103c0d9815d053a02ec0dd8511065106ee0dd8261065306cc89588d522f206ec41988f704e2304442c8c4c837702ec19e83c9036644ac46a9179065216ac093806b037630849d58d0514c6301a0ddc33d079206cc89588df1106106c1ee800f03750cb686e8c1a84c306cc89588d522f220cc3d988f70b5602ec1e48337067a237c441842105ee0ba420d83dd11a605b443a85ef0652103c601812700d6003c138959f172e055c3cd868f0e0a07d4936825d06ea0b7c066832d04c20a5c1d8825b0b9a01a455884e286530f2419e85ab0176008c17884210553470444041b381760cf419488dd03662bac154802283670ca446e83c90b560cdc3bb827115e902ee19e840f079206cc2498079010229e41f09163031a465452780bb2af22a0a249c3b9036616ac1e48a79066e09c489e41b3867a0f24011803b00f223740d98a4f2256235c46f88d111061084179806b13c209c453b92ab150506ce46e8023067a103c00590df108239dc20281b30fde1ccc0de82d312ed123e8f18a76867b0ca420788dd0b0e055c41a8930865300ec03c4271801e10340dd42638b4216b457a407980ea002c131807922b2300a03cc02316961ecc03c800b16ae0f245ad830922d901e603a800b04e22d5a03ac26300162d5c1ea8b4b01ba01d490f823700262d54035807914ad01d60058b57158a16b41ea8b4b01ba003c1e48f9100ea1b7c5dd816500d509c614e8b5a84c7002c5ab8b510bda2d241e4826301ba2d340118b4b11ee2b1413888d522f2153c184c76f2aee2eea138c01f00162d5c91b8a5684c7098c1ea827084c72d443728b4d16a22d240058b57001e0f245ad8b61053a0be41318a570afe2d52138cb4b00162d5c5a885ed001e026c5ad85ab178a57dc5a78929235e181c28e947514ae0ca4138429d853a3484576429d9072235c8e988d3217a0a745a68081027e29ec9238b8f067a002c8ac856b073230242c3858d06121b6219ec13f1832300ca64818d07ca1f741ee81af181230b406681f501824e6214ec03b1072237c44183c90712108446b91d311a2234c2fe800b091e0a7401182eb1bde2cac52b91590ad60e645a484cd19c612645a7429d891e00ec41c88df11060f241c4841b07ba108417488d723a623442d5800b180622945a5879b066e299c3b78bbb0f6e1ed414e839f16560cf492b8b4f08ba142214ec70503ea0a7416f448f807620e446f888307920e24210806b05fa0bcc246c01f14ad0cd619a80188903013c220447d8e5e4954306438387061e2c391879e8703002c5808c3084fb09f41c0447584fa26aa0cec27d03390d1e13e85f2802f0d1c00b416184fa0582238d45b002d037606e801686c709f41b1445584fa4c7a097c27d025d114e13e94dc889b09f466a444b84fa3012224c27d16b9111e44a8016887f2a8c00b4439944e005a218ca6b002d10be3758016885709f44244307860e005a213c27d1779109613e9118829709f40a54423899e005a1fcc27d22050fd6401801687e709f430e43ef84fa4b821f6c27d0871080e101801687d309f4aa043e784fa531a1ecc27d21c90f5e90a8016879709f4581409384fa024a1e3c27d174d0eae13e942c874f09f4909439d84fa43421cdc27d20d90abe157801683bb077400b41e984fa07a214cc299002d0a7614e801685470a8c00b42ab8556005a14fc29f002d0326064801685370a6c00b4297852e005a149c293002d09d613a801684e709cc00b41e384fa078a0f2c27d03c90c7618e8016861b0c3400b439384fa1bca1c7c27d0de9077e0ef8016817f02fc00b40c5818a005a1c6c0dd002e0f3c3e64387861e02521c0c48105bd0d561fd92ce86a700dc3f743518016043eabb9289021e4b8a001c84f00050d360d395e88693037400b80d98eaa3a046fd828d1c85004600880d8821f004408743478022123219ec01107b10cce0088454836b00440da41f9802207e20b2c01102c9070600881c0865f0044592431f802224f218cc0110f310c2e0088796860f004437442b380224b2a13fc011174109ee008887284e30044238426b8022376a12ec0110d4d089600895508407004468e41f3802242520cdc011033506ee00891e0835300448bf4183802247ea06fc011237d030e00890a6817b004485540258022191200cc0110049004e00983930179004e00980191739004e00880130032057406e8017017a0ddc007882b173615fc36f8b970f021ddca1e81232afa1aec2c98f5320b5004e5018019172e472c05e800f0652280c3c0838f0032057406e80170186004c5ce40c3879e2e32009c7e90eee3ef41bb80dd002e407c2118915002652347bc8fcb07560a0c1318816817b02f418a9204817b06940bd81090186002c06f80bc8187003c0bd831901ba27449b390850032005c1908b8d17262f145c840bd802216f495f818302164a6a00cc3150031) (ReplayFast.packedGroup 6 0x23740448841024e001491981270816055c0df80cd0112103c12988dd031e180c00780df079a0e7c150883b1f220cdc46f86d70ede207c06d87050d1e052c0fa80e301ce0c3412e82df0eae13fc2a08fcd04fe06ec367913c81bf094c09388dd01120ddc53c8aeb2256237c4418def103e103c044812711ba0e7c18e825314f2102c0ab81bf019a063c00780db0e0a1a3c0fa8c1f04ba0b7c2888fcd01f201a40dd408984a6049c46e8263054220ec46f88830112037c5758a79184e0e24175842105ee1d7c5c640df83d60f74093808902ae06fc9868a9b04a62374150883b11aa45e42f78263000a003c1e687b31f22467433d86d70ebe1a3c2b082bf059624c42eb87b52126037c00e9519001a19bc0f3850d1bda55fc7e78c8d0ab62e5a044c40f04a6049c46e82a11076235c8e9800504c6161c04483cd1ccd02265758a79184e022460342eb84a6098c1e68a79024e237457581eb08260f74150883b11ae474c0448c0702ae06fc066927318390226044878316c61dbcad28123065907ae129812711ba0a8441d88df1106235c8e988d111a621bc13182eb079a2bac53c8c27071222a420f8b8d05d21d7c0f58c0685d7049c46e82a11076237c441841b081e049c46e85870ebe2222150c5ad0b562bea13cc37b23f1098e09388dd0c06103c00281270782098c2fd838b0ad61e54835827884c7049c2f782530c06103c13186090ad6237c4418781000a125c207879b0b0e07ec6f783d1227a3f6213dc7b9080a4724208859b0e79049e301812684a7180c1dc812683bf48ac968899a824f077c01d82530542049c01d8c27182e09ec8dc90bd11a648dc6254127881e314c2b580870b2e23c409342a180760a8417580051896489404384030dca140c1e88ff70e8e3fd2175c3e3182d0a86452857504f7229401d800f184e305c54484eb05422bec2bf8c5884a7077c01d8253079a278461342538f36103c2b581df00760014613840907c239e20efcb5b0bde20e446a88d711be45e444d91d31106077c13d8b4b106646743df8b5506122d242fd8ac50d1e17844818535169e094c52b41df83be09ee0028705080627848e793dd169216343ca906b011220bc84041df9072237c44188d522f217bc2078b4b076646743df830916922e243cd841b08420f7453387b50bca20e446f88830f7e2d2446a917910662d542f7919d11ae474c44d8b5128ea57dc0ef8273091a2b142fd800f000a057c5a7827b0355077e0078005003e077c52b82f7165508e60fd8238856317b46eb42a78d52107a02ac5f700a90a7639a9460852f00cc486405f839a017a13ec5fb0f6109661f980dc83630f440d841df861a07d412c89cd060e077c00e4271801e09aa130c20f1ab90966319862706261ea20ccc1991add0926033801884730fec1b68355066a0ef211bccc3046e3b441488f56846f0a141448efc83c336346d087c11b3d075e3ef8e491b6a03c469c41c59c9239342688e46837715f41cc825e83671b3432e838e833b0a2c78941998516353a0c2c28b1e2105966948d2d0412349a056c4fb09f2162c9dd405f815a017c00c413783360f1205dc249077d01f603e8780813f08746b9409b8aca1e0203ac95300ea089c771407d826e0e7a03ac22d12a5008e28f806a800b00140058c5d000a002c03a8c31004601e601d8b568047001400580751862237457b83b9150a0f248f18c13070201e401182f118ba16cc3c7860100fa078203cc0750016001461888dd23c60e046098c2307be10341cc8e6880eb026c1e482390bfe00140058239009e2e6406e82ed150a004e99d80130349001604f807502ca29ec002800b030a01e40cc80db185a2374288916911ae234405d807d0ad6456461787890b0e2c2a0c2c09f00ea30d40d680050f72059403a809f00160a742b580230b1a1e241538c2f026e0e9a0b2c075013e059493f800482cb075c03c40bb813e30d403ac3d5000b061404d800503660612002c185000a309c007809b0fd208dc603878f07ee46940b282a7184100160c280bb033a2a240028075031a06ec04d83f701ba003c3f48237062e0c6438281650472305c313862918b2013c4e7814704fa3b7444294ad0fbd06ee06e8afb0b5a096403581b38fd23f740d2c8410471001605d818501ba0f2446e8afb038a16b4002419d817606140098afb0b5a03741e48f910dca312a002c0051f2102ee0c285ab01ba0f247c886d70dbe01ac3f480ba830b027c0c280791832300c04f8c350b560f2441c833711ae3efc44d91d3033a30a40d28515185506962fd88dd15da057c00f8a7a833b17ec46e8aed0b6e0f4c8f18c08830b027c60c8c35035a16ac04f83c9053a41bc19b41438b5a45d205dccf3033a05a2055c8dd15da23e49518c290a22182a04fc09f00f202ec207800b0156050c1f19159182d050e0558023017617bc04f8079081e0f240a18c590b4241fc8ca8b530562234c1bb82e905d62a2485e8b9d030a06949a9418586ee2bec2c3916507f603341db95c08287103c05d809f00f202ac01183c9030a01ac2f7800f02862d4c158860905d62a2446f8b9d0afe220c20d814b0b0d050e00785ad15f615fc093cc4b05f22a22055c0bb0bde027c03c840f0792300c61383e10f6613ac57d80ab18b255dc3b783db14721f1a055c7b3031a0f842f785a120fe))))) (q (q (q (ReplayFast.packedGroup 6 0x89c1078d60835f06bc78641b7843637c20d7cec5043635320d2ccd317690686315882e826b00fc09a416d80564e4a0b3c6d30d8e00720afc0051d0d055e0138572829708ac8894145815e006209ac1e901b9049e1ac94ac823f00144df40f981ba039e008839281bf080434540db845e1a6a05cc00500510246013800501ba00a60488028814b02c43b04027862e01ac06e86df0fd6009c05c830f062a0c5c21a80dd014a0e4c7388e1f01b6037c10583e71c090296423806b177e147c5344027814a009a071ce331cfa0a147004027870e009a06dc0db1ce1037e7388e1f042e34f206dce1f04323aa2056ce011d420a4473e408b8b2a16442ab82488113162c2c78066804f036c05c8315086a10cc06e8027089a071c0458df91be2085c693402781120c3c18b840f004e1e945e74027862a037421a842d01b6022418782b9037a1ef4ae98041004e0aec05c82e9015a16ac36f8e051c3e36e47588e9908fa19349c940ad97861b84ae9844d1ce202b401e95d915b9036e21981f081ab35141448d52817310cc05282b501ba0e1c3b040a5862e036a044c7eb01aa022405280df01ba002c05c80db046d037e06a80a50852037c071810d0c32185c2c688b481c704d4381895c81bf1f8c3f0858d0bae185206dc39301b9035605280dd00160352044c0a501ba002c04480d587260362044c7eb0111024e13580c68113022406e80a5072502261bb80dd001610ec15b877e8087010c65a404f8d9a19a41c740138d9a0962008c04f0112004c00880dd000a024200dc01b001a032a048c08f01220a2c14081511be50246713828502a237d2044c011062e0014009801100520372027c3170021004e00883170022024402780dd08ce004406e801300c3001406c401380c20044048804f06ee05740448005002620ac59587e9071a48945c640138022024402780dd012603543a487410026004406e80ef089a1d9a06ac01101ba1b3491284748123004418b8090815b00d401e817a8123004406e800501220014008834900221b3406a8011000a10da055c33319410246058803f00df1e141f4406180de0182044c089002101c60dc8e8680df4cec0084061834a00460088c2b002201bc61a80610022047c618406f8026004491b88d711a2474c0378b4d11ba2bb42d68071181230d45b187750f0630a43b790fb1f7d01c6008806f169a063c94a80cd0026237442c8c2d09d248dc469816d142211bc2c0858308d61304203815715da235c8e98071171e07d461a879b002230a42d68013246e235c8e988d111aa22842f6851d1396271c389911d06e630bc1bb86ab0f56059c137855b0d7e036a038c0130022491c61a406f802648dc46b91d31136234428e801100e202440669527185201bc604926d186a2e3cac291ff20de2bb2037c01101220334038801300de48dc46a88a111a642f428e933f1832476c0438597140e0de2048c071002648dc46b889b11a2234c85e851d0022024460c818d036e25246048aed0d1e2a442f08c35171e240c83791ff18510246048801100e2004c91b88d3217a17340d78147028a3022048c013246e2354450851d06f2021a038c013246e235445088d302da42f40088c2d09e6063460c8419010d01be00980ef002201bc618811f0bf23bfc6158b4d23ea2bb461480710a32024461681a1186902462fc91f51dfe14c43838d39261202b2037c013002201bc5a692251fba3064604933f217a234c91b8c2a80df00440738091002617bc05588d522f201bc36b80e30f8501be00980110bde02ac46b88d1031e237403780df287d039e3d7925c81c7004461a84ff002617bc05588d723a6226c46a88a111ba2bb43b78fbf0bf6057c61492590a1230ac616844f01b5037e0088c3515da1a349308fdd1811024600980110bde02ac0c788dd00de003c38287590eb61974197406f91be207c46b91d300222bb42d6801305d20c4c5c7806f0122302442c9295185a0334236407983e6498c00c4013802601e40088c3501020ee45a640db8a064a12009c01300f102261f888dd000a0c5c4208da280f3004453d87e9002229ec18b80dd000a4ebc220843d14f20ddc1ee83cf17ed01de154841e80b716b403b912a80ab3a1c75a82911c15004600280e30022016c02a90df108209ea02ac05501120c8202dc0550112317403c808900aa2a140088005246600442028005092e015404480e31082304c382808715020b2c1e882f105722902008c08900aa31740718af70712001461180df079a00442fd878128663f648f188408023022402a8c5d01c62bdc1c480df000a003c02d91e30022519c609832318a9016e044805501c62bdc5428c5d0712037c0c78c230f660f340028c4700b6036c382830d189e039c07c878118aa50cc419877915163e5448f858101e21b4207cc18f18ba003c2db93db16be304c985831f0f6a04cc41140e7988e2a140c780db189e141c57b8005187a15040388fd11a7221048eb80e71051038e02a808902a901560448037023e20f401b95fd0fce047c2fc8a2f000a038c52b8b4f16b62c44038926f16960ecc5458fdb1b1a2d54420879b00a9038e01b95fd1a0617e4517840f01c603e46298c4b188215ec1238c272b16161a07cc7e701120a5402992251839038e2078a8906e229fa06fcaf716ae55846114089824e) (ReplayFast.packedGroup 6 0x2d3a1f0c6dd03c9050e1f08142881f0fc453e840785fa02aa1f8c013185105160648144872b0bf44b3437f80261fbc0af4365992202aa02ec0c7024600f42fc91e306ca31a44fc87a100ba22f41bf8c6086cb031c091803d071200dc99885f9287a28a4049805d07ba32041e68a36825f07942da812e836306c404343379ca212446e8430f87a2157206fc47b01bd0a361ac9127040907060c781c084df0b3400e40bd832a02f207cc01304de147425540dd802630c204ac01307290156a32853c8027004c04a80dd01f20152072c30f01ca0a3419b40e581ca486a187c2dd01ca3ee209ac30f03c9025609a8094811f1f6c047430f85be1c541b2413580260c3c1f84005800a04d2202c00519550456002811481af001406b41ab800a06aa0dec00503790fde0028bfe8493001412443f3800a1bea0e3c005038d059e0028166821f001408741a3800a068a056c0050159035600280d483c300140f04239800a08e2021c005008504de002813687e3001424043ef800a10fa1edc00528f909f6002827c87b30014a26433b800a0cea1eac00508e10f4e00286f68793001464743c7800a29421e2c0050f390f0e00284308783001432843bd800a20021dbc0050dfd044e00281128763001421143af800a125a1d6c0051dc90eae00284bc874f001468d439b800a10421ccc0051ed50e36002908c8717001481440bd800a02f21c3c0051b050e0e0028f58870300147c54379800a39ea1bac00520050dce002900a86e300147c9436d800a362a1b3c00520210d96002901c86ab00146e04351800a3fe21a4c0051fad0d1e0028e82867b001479b4337800a3c2a19ac0051e110cce0028f00866300146fd432f800a352a00ec00500390cb60028e56865700146734329800a0f0a191c005200d0c7e0028d86863b00147c74319800a3e3218bc0051c290c560028d5a86270014721430d800a34ca184c0051ccd0c1600283bc8607001471642f9800a348a178c0051b610bae002900c85bf001480a42dd800a3e5a146c28d03c9009e013847481cb0a3c0724071800a01c2154c00512d50a4652a82908543001473e40e3800a038a148c18315250a161d2834b10490996085844c84bb296c5af8a5882c31ab412e816084b300146564247835254ea11bc663046b004435a42338e3602aa10dc3d9053107960028e80820b00e411b82350c4e0792048c0050bb101ee0028e7e8053001413281510052390c73f8e81005b1c8c0554029800a00fc01481510a52081c22d826501de02447238e4b1c9a086c082810b1b5634b43c6804b005a08c403d8e0f101a0b34467853d1c9d086e724872101550246002803f00520544294820708b609941478e991d52024475082038e4e02aa048c28f01de04140858db91a7a080c1b28091059a3ac2047c005011d01560028054843300143b0407580ea086a03fce6f00fe34c20fac2d91c4907a62e9913a83c70c1419841bf85a60b440df416f82de417c82e87191f6505be96e8fb90e2a1c8c7dd41359f1a27947c941158c5e18f437682488017478c2fc80370156004400586030dba045409a805307662c445a591df124a24ac468888311460c0ca8d8b8502de2eec2bb41358156349457d411588121e6c0ca8219113e021c8ed8a5105760bcc1c98cfc81b3333462540d7815e08940d140bba0a641343918faa8123387c1478e0e8113004c3f7406f9a2e1cb467d871519fd009e31481e28027009c00280dd0122004c07c80d9007e02c4037803f01ba04d433695b3022a14a2009c02701ba001400983ab03d1004e05d8091004e001407c80b1002610dc0cf803d039e037406c845b084e0fa408a823319ba04cc112808905a6035c123401381ba004c12c839b01b102ee01380dd000a02ec0f4c0f901b102ee048802701ba001405d80dd016210dc12c8629006a07a20d5d0c50356046c9f941bda0fa06f42ec859b078d02d605a81f50e461c6481641f583ea40aa0dcd1bd11561c540dc8e0484df329464f42438b32165496b84fc843735f46b58d4884070134243802d100e01ea0fac71d206105860c187e4816f0d9c67a40ab802201aa052c0110fdd026e3ab838300d501f6002800f00fa09bc0528781073204e4099879b081207d410d809b04320b7c16e90d70e22035ca40409b801e026c03e80a504de0e643c08551027204cc10d80b70812159c00280ab01ae080c1d58161068e067c0588ad28157003c04d807d04de0e643c08551027204cc10d879b01560fb4101c1f508121e6c043820321fe0dd205bc1f508121e6c93687050666035c05b40a580fa1e0409c8011018245041f782430622001405280ca84ff15140ad8ea684f707cc1ba426f8f0215a4944426b80220caa131c3cd1719098632c865b2085094e6848d0f0e2a3432124c1cb039e0072123d4170ea224820e3c8c50bcd02de48380b705bd06be0e381ae846f08d4a5641bb8666569c00c4119800a06aa02ec05d0232472202ec7b9080a472402e81bc834706ac9d480c282df0014007808d0fd60d442fb90b321920044285853f021a042c00f8449034606ec0b74197801e065a10dc18f063d0866201944c81ab32c406a8291050a35a210bc4df0e9d080610d8ebc83e30104ae941eb83d63c8c1068d6683d7089c1078d56838f071c79c820d1b1d071e11382608373)) (q (ReplayFast.packedGroup 6 0x69c0da811301b6069c31e86310c72007408f801f033e032405783070d921b2c0b381bb02b615149594113803a1b2c36480db006e044c1a640db81b605c400e41b58aae43e206dc11f019202bc31e86310c72007418386cb02ce04640c880c301b6022412c40db823e032400f80db006e06d402f884100a6095c21b82271c8106d601b811f003e014c31e86310c72007418381b501b6059c17083c903ee4b6c04a807504c60e9a136c035296a030a0dac11f003a05c40da42598192007c0dd827e836b18c431e86390c5202f406d906b07e9036e31c86310c5218f40da409f82e2179a03ac07501b6254c04f8d5084773a8475187191c9106fe15981be8463022407241f9832a21fa0dbcd97090a41020d0c3df07ca0e7a09dc1b703c9035616481f8816705bc05540559f42121c7d2404b8f5a01aa021c313061a08b403d401b80220dfc18e804308560bd43f681a1021a004401f801b009600dc09d404b85ea0c7402187ed03420434025803f08aa032c05989f30bf2072c22980c30231012e18e82f500861fb40d0873f009619a4212404b84da0bd2021c2f500960b0417a804b0576010c39c83c50cba1092021c2f500960c740d0873f07260c7417a804b0576079406a804304b208c419982870705012e17a830300aa0ae4025405585ea0ad4181404b80960154008839300220794035831d0dc20c9202ac31505f20cbc18e83870066196c1b682f500960684086826b040e4e4a025c303063a0bd402a826b040e08ec0258387065e0db418a80330cb60ae41bc404b85ea0154135823b04a2081c181831d056e0ae41b88295062e0cd41ba83551e360d2419e83510056012c1a594d503d90c5e198826b040e08ec15c8371052a079418b9491181e21421b8c37100a50de69c982f886070c0c1bc839286070cc40f2828706050de618e82f50e961d140d0432586f201ec404831680270c94aef801286e30a8407982f0863b010402a83ed01ce0f1202ac2f50622015218cc4b900b90bd6008839300510a563a1839284f70bd4055426d85760f120dbc1b706e21c8c1b3422781560bec17e83a6843302a41364109859e09ea047c08f023d040e08187250e2e0dc2081c3190e320dca02ac10d0542040c1788109061a007c00880550fda0cc47a981e5078a0aec15a8347062e1afc38b888c80ab007c084830d02060bc4025810d054203bc0d0807b073a3d4c24482190662079415d8227005601541a342918662088403d419385420de4241807a8287064c0a181188327064c01f819507d106de38c87150639068625b840500b903f61e8843c80b7121c02e4053836e379452b81b700b6003c029405b950a0a4407e848f11ba293c02d81230c060a540d08a82852b2374527848f27562a22148c8dd149e123c89588d711a2016c09188f700222a7c54493ab210633e41488a828343063c3dc83af10e21b54218858d0342060a148c76f21ba017212ec47300b904fe052815e80ef1b7c09f405381260a44544840d081200dc527840326ae180c2fc8037149e014c54185b504b9014e1c4807700a60a5454c42ff8b760172148c011081e00dc5278a89081a102420184110832104c148805d088a33e2148c037149e17e42dd902105fe4eb2009c0130521029600980a4887b004caff407d802601f20d2c0130349019600980648877004c34c4437802622221a9c01306a50c9e0098326886b004c7df44338026319a218c0130ad50e5e0098396885b004c5da44298026264a135c01304d5108e0098bae8843004c615441b8026327a20cc0131519104e0098a948823004c52e440f80262a9a1f8c01318590f2e0098bb0874f004c5c7439f80262cba187c013176509e60098ad88393004c60c41bd80260e7a0dbc01314f506c60098c2e835b004c576414d802630d2031c0131699015e009805700c605340e44197a37a089c0db418d874e415a06bc5fb01ad05c62fd81a729b60044adc95b102e2004c2fc80110fde0dba0b8c0130bf6050c00f80110bf202ac2ea8c55185e2a0c622895705fa49cc62680cd0e22561a0a1c0e7002617e400881430fde3ad20a1c3cb015500a605c806100523f3204bc09700b904fe1e881e4825f12dc02e407794b220fc52d40719d5e3a9c2418e9c80bb02ac038805d010e01da048c0af0192259c040c0cd038101de03b8c1a80e301dc07e8a0880bb017446e808080bb020400980770e2602446438b0500ba10340b881bd0fde00fc038405d831e1c4c1f885f900ba1b7c1e8812e80ef020403b8c3d007b031c01e819680ef04fc20783f1010204fc0a183df11ba01dc2e58527162e051e13c92c680ef0fc4527837b0b5a01da040c081169d04fe04083b9169d02060098411027e051c547808118d9051e1f881470d8231020a3cc3d006e06b456581471882004c1f8813f01020a5454b414787e20f8c0a381b0827f06b409f818d187a00dc565418d87e2050c1f185cb1881050e2088c0a827f004c1f882fd08221c4c09f8c3d0a4e41dc0a188d9120216a46308403010e3fc44a2413f87e20bf4208813f061e321c636818d06f62bca187c3f105fa1044530930f18c104fe09f83f103620fc417e84130b660e2409f84110e260f8c4fb808707a21b7c187924103ca31a4091844b09c1104e1f8841118da0f8c09f81b088230fc4620803b23c6) (q (ReplayFast.packedGroup 6 0x39c41158ea881a700240a080d3000e0fec48481cd020e0164a568687006a04dc04a817302f21d4a0b5c1d30fb6026a083c0430ece00fcada87db02070f4c1168ead0f823aa2004c14101a6001c1fd94af296e002414d81030452087c0f38df8820734c410e8d270fb60f4c485817b0875034e0a082d505ae023c1d083db019e0d7c0ff810707520c241788125068e08a410e80a90d8a44ec1db833110ba217c430886b102621dc1a387db11d20794150810309be03d437e80d30c422472092c309045601ea067c14105aa049400380cf05e20ea46d440cf824a050416b808f000e0f6c0b583b701e208a4116821f018a014c0c38e351be6033c7154187875202a4184807b068e0cc4a4f86831746198caea855310ba32dc86c83c082d7001ca57816b190601ea0b5c007045608840b58e2b07520c220b5d4af05ae023c003816b07520cac1a381d303d20a820b5cdf319b638e43ed81d30e3a1d5c03541258282023c00383db1c520b540928dac82830ef41828006824b33840928d2f00b252bca608e5d1cc207a41158e5b03a63952092c0f1045208b410f8e551cba37dc067c6830cc6575440580ce820f36b471f82c9011e041c1af94ad1a5e03c400f40cf812a32dc0674107859238a46d6808f05ae398489d90e310c638fc1968e55082e0c0472e83a7065a38fc20b8e291b5a08a410e8d2f1bee23a43ed8e5b1cbe03d438f81e2804f0b2c0e6810700b200d4013911f016200640308247013a007a083cdad1c7e34bc0788027223e018400f40fd9d1637f41108e4481c30f541328304818f0e8c003406d8bf205aa003c1250392031c070806d0c06004403580070281031e00880c681030a1406480af010213ba063c0c701c303f460340c780d604940e480e102824be403682fd05fe2d2c2fc8389018e184c09184ff0f0620c48e9881b10fa03ec156841e81c303f40e48a1518ca01b408380e116d9041e0e480fd18ca0044092806b028201b43018007024903f60e480fd0022041c205809318464a5c066812503920a141ca806a80f31e6c03c4183861a16720b5c2ff02d505f612c90c881ab060c06a413191a2474c51a4125824a2baa05cc131035205140588111017104960e488dd01fb309c01d8b4a812303f400d406d812201b407e801e8123024461183450156237445285cb184d03ce36e80aa819f044c04b817c80db01b4067827d01232bac0488c22819f01b400780cf04fe308c0798ac70123004404840f3984646ac57540cf98462d2c1f1801100d6236c2e2841c80db01b41be8c2680db01b40678c230bde0d9414240cf868a308c06785a1232a4f8456393ab1305033e6118b0923562da2036cc2300da0d1406788a5232a308a067cc2300da2da401d8c9280db0a1494f83dd232a2b04622400785fa0dec1f1841f0ba2325c1f182fd06f6107c43c90bd22ca033c437812510fa474c43d88a10ba22bcc0c581890b9a17140c384ed03ee493415385a700da03cc64584d909aa194c221800683ef17e40918118828f097427d414186f601ac0a083e3028e17e40fb81230232007c0c382f315e507de2fc81f7249a474c43e9563003d07de2cf85b102d7096430941478122308a0a0c28516950246048828b003d02462d6837b028201ac83b88d723a605ac0348287068a0504035837b097e0bf4293814707be41dc46f881f07ba16a43018091165a03047208e4901f609ac066871105ca0b8c72781f71bc20a7c1da409180d6149c17e814707be41dc46f881f07ba05041bd84bf012203ec4c880cd01822a92145c28700d20a2a077c0ef0ef5028607780a086a303bc63c434d81de332a04ec0ef0139032e07780ca84d703bc2a240ed81de03b2051c0ef01450446077826a80a7044402940998132014a041c08300a5025e04b8052827b04f402943118a66014a085c10b00a50a2618880528203040402940bf817e014a062c0c500a50a161dc805285070a24142426384c601ea12bc257054106fe0e781be832f01a40cb42478322091a02bc15900ad078e14181e2853708fc1cb40d981b210820d1c5fb034509860208468809f013c14d4027804e0a620f8c64f04c1043608681f0814311fc050434988fe118a19ec47f0d75017622f805c866b14b402e433389460172197c4a500b90c9624a805c863b1ac402e40998132017218bc45d00b90c56230805c861b127c02e430789620172181c4a900b90be6250805c85eb12b402e408381060172170c5b700b90ade23b805c85670954add40d5839a0352145d12b0b5a05041bd910a850f0f4400d427f8afe014a00fc01f00a506d61ec81f907fe41aa0a9c1b51b2904860a9812084b3017429c805283b314dc02e419d83b202520ccc1490289015625b805d0332067402a8d70833b120c2448d6e833312dc13f805c830b12dc02e801b030a09640cc84851ae60a2c6a84199833a3e8a0c2c4b700ba006c14381990912061402a41998332006a143c483090e34e213fcfa51ae612147d1426d851637fa131ce030516392a12ccf1505163e9212bce01051639220dad04d090e40fa0d3c5250155016e25b805a82e314ac02e416784ea027a0adcd3f288a3942089c5bf00b9036e7298ea70e4e3aba04fc63d02ce036c136801d0d92047ca5a81450aae1b2c04f40db823e18f43188639003a0c1c31480db033e) (ReplayFast.packedGroup 6 0xc4103833d002a00e40298009006201ac17d80970216081c8d081bd00bd00e610387db00b2014c01a80310cba0054017808f19be39041598e4901420c1c35a867f284200e46578173013900e604b8083060e18dca10803901290286018865d00a600540358207005e002429281ef020219f202fc05f0422388438f8e1a80bf105473940539a5a005403582fb040e00bc047801e802b081c0048031002a232c0294015802a00c40178207011e1d041e14015801200544c0402f801200c4103802f0436014e0b28043808608341098df4808700240948e0e805f0024018820700a6010c02c802f060e028402f8e12814300c4017830700a6010c10380a100bf05e4051801e805f014c0218031040e017c257802f1bea02e419e83031c8e00cc32d82971096223c22b829f038902e610380311bea12bc38987410e6e393472786bf01724c9c0e240b980621af401993271c8d00be103803100be014c01784af0086082470080b900d61d0439b8e051c0e1afc95f93271bfe194c268937911de233433c84dd09be369408082f701f102e638f87251c0e468470240a180b2492c6fc405f80a600244c0402f80a600244c080090062081c01784af1c3500be01880091c1e081c0178741234201ac38f8e20805f00c402980590012384c6f88e0f0086081c70f872500d61cdc71086bf037a33640ba81731b9a508401793250d7a134470c405980120164707821d1be10166108820b1be9014e01882070435009e75a80198f823aea004c0310012081c46540158ee600c2004c0310d060734103800919be37d400a8e41044634b4a578059004e023c00e809f0cba00d4012830b0072006405f80a1060e060a00cc01904720ce41ed8006807300d40a781f3013a02fa013c009006237d400a8e41044634b44748e4900860b34727829f002219d4035401580120c4c0188683040e00e402182c91c8a009c1ac82cd040a111c00a912507761f9201cc0310d06081c00e865d0072049c1ac888500921d0c35a4039806205041af829a801300c401c805300be0124a57800906b20d7c0a0400980621a0c01c801d0cba0734103805300be012404f8025006a0164a57808f0172002419c8019044e02fa05cce2b043a37ca02fc0310072007432e8207011e1a0c0e682d5110a050404f80250672089c062805e80a700c401c801d040e1a0c3a1914e8093075c0294043806206cc030403980620b2c05c80c700c201240218039295d031e0fd80b9840e447c03080a7844e007a021c03100c20bb414a8052807307ec0ca83ab0cba0182018c207014e00c401c8767017204ac0e68059008600740308035016200642ab80ce808700c401c80b902561d9c05382070086023c063822119ae033e01a8059039a007c0a280c3013a05d4a9d817902e60d6498e40c78072081c0478767006202e40958059039a0a440538ced1c6a074c74f80c7028203f41d28145000e046c1c683f4818f0d7c16b94ad1d560b5433986c50e3e36dc10b913a817308541048e028087010c14f402783f6001c1d18026808700c417780aa8073081c3ed80b90072031c01880a7040e010c14c814105ae034c66d816a808700c40218207007e56d408140b9840e109c0a1808e807300c401c80cf040e02e201cc0cf007231c2063c031014e081c07080cf0072441c06340e186b2038490c40c7840e029c018803f220a189c06380e1019f033c116877081c318ac313828c819f38741098d3a818f00c40538207024e02e611380ab02161b8c39287271d5100c60538e4b006229c4707820f1bea1c3c728820706261f6c05c4031814e081c0188359072d00c618980a71c7e00c400380cf07460d7c7224031818e03840538207006204141ea82d7055e041e1f580aa820b2424082839d0f1a0c64089809480630e846e88e3f022e081c1a2835f11ca0f54436839d07f21ff47238337006204b2070c0c7039a392c18980a70ece0164070835906be38fc0a080fd0746001c13b80350336048400c40e19ba237d4017805919be081ca5694c10c66393c08380e1068604743448179012903866fa83a1024a03840fd4125811e389c88d91372999041e10394ad1ba237d40178e3f022e033c1d0810705920b540478e27043236aa083c3d501c30d8c03040cf9c7e0c4c1038007019e0e8c1648e44818f029c10380c70ece05d404a8207014e031c3b38e4b06260d641af8e3f028203f41d182cd000e393c1ea80e10466095a063c313084e041c1ac835f1c7e39141ea80c6820f575431390fd121252b404a878d02ee0c62053c0a71c96390411781071a59029e10392510fb6029a083d251040e041c4e080a6820f494401c8207077e0c4cada8e51055e02e63e08e4c814f081c083813704560854391870b1c26029c0bd82d905ae0b346d7839b03c638aa053d251040e04dc115870b00720854709805919ca041c092828f013a028408980b90c4e18cc34286891ce6053c0a4942f07ae029c1ad8e2a8173081c09b822b24a21c2c10a8e1300b200e404e80a1022608140a7817f049202e209bc125020e0a3c9288e6f0452084469d8e1d00b204dc102818703130bec055418780720a3c0bd82d7059a3a2c0a08e35074a0dac1b480bf0472001a0bdc10b013504de01c86850136042c342809b00b233b4124809d01420bd40cc8688820f)))) (q (q (ReplayFast.packedGroup 6 0x114192801f002209ac27e85e30bc21754263897906660cbc17c808305ce023c1308025804a15a408c40258ade08940338ccf01be00943b68403016d023e0418045008e01cc008806b00b20ccc19786470cce19ac0ab813520ce1f040f08f1f1b8e3cfc0b6906281070114039801100d6008419982bd0106199c044902f206e1c5481a4083808a0c9400f8073002209ac27e85e10bc60af419485d505f209840a080d703fa0cea039c073008e00743338167003e011419788b1241d01ce0078047003e011417c801d29b6035c0748071802209aa010c13f0042007c030c0110e2209aa010c02100c20044035804506660aac71a8e370e2a38e2030c047008a0ccc0b3801d0cce22c47a88edf1eee520c7b8405f83d635141008ed880b703ac135405980220114199832f008e0224757835d1a81015e8de819712d101461e683a6808b011400f404d8bc606440dd404580220d340228667190901160268b070089013609e804c808b01140208348808b16d486d804508ca18ac0268011063601ac099810d00a21ee40da4051806e001c1a080c1014610dc0de8d3100a23312026c01100820d242da84650cd6436c046819f0aa22e8c2fc805700d5001602680050e4e1c7c1b340538e2a0d1a023c011008e0224029405783020faa029c04700a601ac151801f055e05bc004805900ad002600480ba80b313c41354057808e014c035801f055e016402d8057001243d4829405b8e461c948268dc521ea03c46ce4059808e01ac151801f00123eac87a91391ae9015e6e380f11b3d011e337804708ca00c433790fd008e57c423282af054601ac02982e103960c9404680d700ae42c43e983ea80a719bc02384650666009e013801e8013147c00440198032057a028c69700e635dc18f83a91acd013e05e8006809b0014191871d06e500ae015812e8087021c003403583f6001a017c2d1003900ae292815280530e8404840278062000c011c011003701ac01180098a4e311a000c00312ba00ac729801b005e010c07b80f51a8236f401a80091d5e036c014806b053e0abc217875b1c7a382c013800103e9002672980f71a8200241268255264e382c1fb8e9d0386196c019884b111e013422b831d0045013628c85230835010e015801b003d00ae015803f80225682015c02b002201ac01f801e805702ac4ae80030a4e144c28f8cbd00561c441a7402b85562574001801100d6149c015403f869e0aec0b4402b87261a7475a401b8036394a013c46500e100560af865d0cbe009a001cea7008600540718ceb0006081c01f802b1cda0134067934a809b000c1038011067a00c4044402b8056210c87180030012010c00a80e31c0238cc1058e1b05823a8c15f913b1b6900ae00a8e0100563a5402180e3052d00fe0018009040e004400a8e0100563a54019804301c634e401f820d1c361a0c9d1914d1d423a94027861e8093207407d4003808638cc1508021009239247448003058a3a8a001c0151c0200ac74a804301c6070c4218e3300060af470d4049802201ac0248e9f0e3a3a8c00a804305d20074008808906a656e43eb90c90bf206ac0a04049802a010c174801d002219740448c6b1ab200c2015c049008600540718e01264e34e4015804d003a3a8432a81db009f210c8718043002a038c71982a12956238405483a51b6a0b0c744404d8092198402687451c9200bc020846506390136a6d90c901123a9a024c043002a038c7008e9f0092392400e866700821194a418ea71d461ccc9d840498022010c00a80e305563a840358e9f0e2a3a8c02680431c660a84010c3dd074a0f64003401580860054024802109160a92026c2c51d1101261518014807f3a7c69c805b1d290056724801b055e39240178ea1002a093401f80aa802b010c71986c3002a392400d802f03ba002415080491a720b6c16c8e891c360e94134804d10ba0a0c3fb8e6d11c622cc74f40159c92006c15780150155010e0278e4900360a7c14c802f0086073c0b382d3059e005404d816100d5010e021804f85763a8c14980e71d4202b43f68e9f0e2a02aa021cdb500123924024802f00360a6414f8e011d4207544218845109e21940218e1b00a25264a3f81ed1d463a7c12a8e6d06960b447444043854208f41208e6d1d3e052c01fc72513f900a606d875d00d5006e014802f0036054408f806101621b341c9838f063a199c0c280350196026200dc02f0086006c08f80610d9a0e4c1c786ad00b1006e0148043009e19a401f846500a60a0400d40539c62120c2428e3507ce34aa021c2a104ae0a3c1408ea1009e38ca00dc19307ce006a017c02f00a6047c03086cd071e00bc029825700c2010c32e80598cce098c0c9848304d9014e004801f00860164029842d08464324282830e80b3002400f804300a610a42118505061e043c05191e704f1014e203801e808702ac0178059003a002402980c9015e010c01882fd002a069416981bf1b6a0e7c0688711079501660048053005e010c01886d7053e004403582fd085a108c0d282b10bda380471988d511420ec426b84c3098a31ba029c02f04f6010e00f80e700c100e639280aa806317e417f8612805f00fc29480a6801300c4103802f011e0f0c0048043040e1f6a00ac23b0cea393c3928eb0801300c40178009003a1dcc0294009802a) (q (ReplayFast.packedGroup 6 0x760038eba8013059c0304007800e197c0048251228608d2004c083000e197c02b878122861d8c2aa85fb046a00bc12582e1003a4ea40588009006e21040f98071219100260528781000e197c8a1802f05c217ec11a824b2752002402b801d016208fc12a90f10ec6020c065920f02122102004c0070cbe015c3c09143046a00bc125817d0112007a003c009019a0a243c080072192001c02b8009014a01543878a5f008e00e2003c0090046001c052805514be007a003c009001e1e0413f88410bf6154406683110b6a02343e987d700fa001c02c81a28047015c083400980fa010402b87810bf6002452f80890052014408c40098f02015c02080a5019a022c004824f005619ac8789377004601aa045c093002e025a035c00905260e6404540418bf21e0427085510b6a15b43b290710082184a029c66500a6154403540cd837a032e007810f0f01015600f80e701c900b675a8e53005a3aba01cc055019a04bc1018039036d00a6088824f0051010600b8041019503360a9812e8093012448240c788b21ddc35040ab806e311a02dc05b0155002600480aa8127024c0554091812202aa002c005015500ae01580aa811302240554083810602aa062c1df0155030e15880aa810b021405540c1987602aa038c071015501be03780aa817f254405540bd8dce02aa05dc917015501ae03580aa80c30184055405f80be02aa05cc73b0155017602e80aa80af015c055405380a602aa05bd4e5015502d68ef80aa8167522405540ada7d602aa054c71d0155029e36d80aa8147145c05540a18a3602aa04dc51f0155023e39780aa80ef02ac42c808e80eb02ac03a8076813302ac27f85270a4a147c0188c46812f0b84a7740959f7a0b743e08fb880cf0adc18c400780ce001a049c713069902463898350811f1c4c135408b83f2001a044c7130461021e68c800681071c4c08a407fa2be001a03dc3ef000d01e6154800680eb1c4c1c9407387ea001a038c713093501be3898aba80d71c4c87c40618e2611e202fc71325b501763898c6a80b30e8486b40578e26398a029c7132ba101460ca800680971004003402187fa001a00dd0a505bd004e1e6814c80230e841d980628007000c0208017002243241a440118006005c01840038042000c008801b0279000e01080030586004406080510096229c009404b802e008400182b90586021c003801100d60aac02540518042000c15c82c3002201ac00b86670cc2012c021400380060144010801100d604f400b85250a3e144c29381471979014600180510042004403580c1027a0ba400b8525028e00dc02982e707ba340402b8403000d015e035851307e2144c02b8b3302c62b6a02bc057159e1da45904057870a107c43c887d217a04c48d48b8280a70a4c010405180420afc00b801100d604f40018525028e01ac289851f1885012e1d69025074a3d9c7b287151ed1000e00b8002808b1d6c025402f80223562013c0112b71008600b8021190a009a010c6670cc2026a00bc045066600840ec806b00e2005c1f580c1002e008402b8071008a07640358333010e001c0288052802f0084039860f00ae02bc038804502e20ccc192832f05f2011c037802f00b2030416382bb06c2050402081d10116017c02e8007032a0fd40e387d90f761d4c00b906a80bf38bc7468e8b1c2e0e446d9405d834240245c58061018501660238071005e01bc0108057015e011412c8333064a0cbc17c8249003a096c020809303f60b4c003808b00ba06845c5806100f100be162802e80af01c40228333065e011c02c8057000e01bc38082c500bd01be160826e80bf1c041f981af05760e9402f405780b201140388333065e011c0fd801d0582015a02cc04500420764035807106660cbc02381b9040e00840388059008a07640358333064a0cbc17c804700f601bc0ce807480f70084038804503b201ac19982bd056a01ec2ee85df04a6336c1948007074a0caa03dc0470082073402c804506660c9419782f900f60184057807880f7081c04a843b00fd01ce02282f927fa0082038c0210cce011ca6d829f0556023404f88b080cf06541e3406182b21e6c2ce405b879a0f82029c07b00a6079202cc037004100968c280068043008414f805b008a0ccc010802505a602940594025808e016c0108275039e007c0228333064a0cbc17c80592bca096c16682c900c2199c18a80b3018600943f286710bae17841218070804b00840e78273008a0cbc023805b0666016413a825b00c20c5400f82c9038219ac12f83770afa00940fd844f0f120f240ad805d1306019c19385a50865019e1e6800680c3073c06a4059803e01c402d8025008a016401081fb008253640038333066a01ac3888051027501767228d3501e236ca02dc293004100960108293008a0cbc199804700b6096c00f801104d601ac17c8059004209cc0fd805d00c2001c0e78325053e009416780eb01d202d40d0807917150096022833305f20cbc00f802104ea09cc18b805d00c2073c008826b00b601342fd832509fa0b942f0802480b7011400f8011065e00841658089241d008600f80610042016400f84ff089e01cc17480c10022019c066805b010603ec40c881b114223648b48bbf166a2f1c44e85f125f9020e00f801104d6019c074804505f2003c06b4067801e) (ReplayFast.packedGroup 5 0x108403a8001002e3a7400f84070126394c1518439014e406c70540078842001c625808700762d42003c4210016001c0ae83cd01b2168a003caf10156180c21080a5000e057c1e6801315fe00940084013884201d400080172512032c1228eba80231084566803b1635001e30180a50842001c73b837d189500360068c5d01e6029400380131fde009c0088075001a0c8489782851fe6026ca198fe7002e0072009c00d0026026400a4013801a31740068013002b0a14190401380220e240528007001a0554aa4801505d60e2c1e68012802b01dc568401395a20084aa4401181ba0036008800d018623548bc8012801b00443d9800d0142001c05285f501e626242d588d5017645e453983cf0f8603cc0008eb50c4a005c02e805f002a3a74103802f0e1a05447054011814a004400c80f300a2008c0008eb501ce005c0d885fb00a6007400f40238bea02844c488d501e654a200cc14d002301d4021400d800e029400680110046006414285f50142262446a917901e61f0c3d788d9120200a403d40198022008c2fa80a1001a262446c890111ae235400380a50ede0a140148019009601fc03d82710bae10d40d690db010a0b8200cc285001e028400c4023802217d4050800d131223548bc80f30f6602d4afb87c30ede262446b80a5050a063c21a88dd035a17ec04282e1236201bc00b9052802317d4050800d131223548bc8023002202b2011c00d004617d4050898911aa029400388d91202010c014c0f301ce02e4ac187a31fdd008e031801b80ea007a006c00d16b602842fa800f029a01d405f8019880e012c0404013802602b2006c28516b5001e00380a5001700dc00683771082478c00c801b00162d4200dc0752ac2010a00cc0370c0620f2006c007014a00dc301884123c60192003c019000e039c75a40078032001c01f8eb4800f0034016800d00523a7400d8e0b000e003401480231ca6007c0c48407019207c401981c31096213444788cf007211642ac802b02ea4a0c04e823d1d5e3aec7128677018d00e6064801f034e00ac0ba80ef25060074753402ba90e0dbc0d84023801a006c7298029000e007c203802b0046007421a90608053199c00b80b30089008e01580a91d72483c14e82d9006e096c0de401b801a001c01182af0035008e00380190546011c00f815120ca02541018407031a007421a4019800e006200eccdd2a12024c170400d800e006475a815f00c21b3402e868d003a00341e684210046037405080c311b224040478029049608da014c2e9013d008e0468434801b018436486cd0cba009c02e800f009e01e41ab833f001a22cc073803f02cd))) (q (ReplayFast.packedGroup 3 0x5c403a8017079a02d405e89290d1a2074006806901fd0036008800b00ea02bc17f800d00ce03b415583c8800f00640088001002a01d400b800b0622101c007801b08a2001c1e682ab0701001e0088001002a002c03a8017001e006c07980070022002c2fc807500e5006e005803715ea0004008801b00ea0304021401b801a2d52007c01100ea02bc00585f90b6a1f2c09c800f009a01ba009c001002201d40094015802a1c4400cc0910036004200ac00100221be4005807504b2004e20380b7008623f48bc80b4800f000409180c5000d0046005860300ca003601e800b801a0002003c1710061000600380a5000e) (q (ReplayFast.packedGroup 2 0xe008800100ea03cc227800309ae1be445088fd016d0026008800100ea0014003813d05d2016ca668267009202da003c001002201d4079801f080e3932002c01100ea00141e68042800b001c006801100ea054401f80090009003600880750df2004c00f4007800e004403a8043000200440058259080e) (ReplayFast.packedGroup 1 0x2002c001809b014601b2001c0010022001400382e900ea04f4001800d0546016c01a80f31c0a38dc14b91370011003600080f31d31)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35804 : (runProg 6 (evenMask 217) (s35804,get4 s35804 0) p35804).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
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
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6681 := (m.poolC false [51, 57] [40] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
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
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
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
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h62 h64 h70 h78 h80 h87 h90 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s35804 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,Z7778,(R u1 Z3 1)⟩,⟨(R u87 Z981 87),Z4496,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u87 Z1612 87),Z5495,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7301 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z173,Z3618,Z173,Z173⟩,⟨Z1097,(R (R Z4831 u26 26) u90 90),Z1097,Z1097⟩,⟨Z1847,Z5719,Z1847,Z1847⟩,⟨(R u113 Z2604 113),(R (R Z7366 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u70 Z380 70),Z3829,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1223 u23 23),Z4997,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2050,Z6486,Z2050,Z2050⟩,⟨(R u127 Z2818 127),Z7454,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z615,Z4232,Z615,Z615⟩,⟨Z1422,Z5294,Z1422,Z1422⟩,⟨(R u43 Z2222 43),(R Z6847 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7644,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3412,Z7799,(R u65 Z31 65)⟩,⟨Z1002,Z4576,Z1002,Z1002⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5602 u26 26) u90 90),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2496 49),(R (R Z7317 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z190,Z3672,Z190,Z190⟩,⟨Z1132,Z4859,Z1132,Z1132⟩,⟨Z1874,(R Z5764 u102 102),Z1874,Z1874⟩,⟨Z2652,(R (R Z7384 u16 16) u80 80),Z2652,Z2652⟩⟩,⟨⟨Z455,Z3874,Z455,Z455⟩,⟨Z1242,(R Z5039 u124 124),Z1242,Z1242⟩,⟨Z2066,(R (R Z6732 u16 16) u80 80),Z2066,Z2066⟩,⟨Z2852,Z7492,Z2852,Z2852⟩⟩,⟨⟨(R u78 Z703 78),(R Z4304 u124 124),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1466,Z5354,Z1466,Z1466⟩,⟨(R u43 Z2243 43),(R Z6883 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3066,Z7667,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3467,Z7823,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1025,Z4676,Z1025,Z1025⟩,⟨(R Z1677 u80 80),(R (R (R Z5622 u26 26) u90 90) u124 124),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2519 113),(R (R Z7333 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3713,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1181 87),(R Z4898 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u45 Z1892 45),(R Z5828 u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2687 49),Z7401,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u43 Z522 43),Z4016,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1305 u90 90),(R Z5214 u102 102),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2097 u102 102),(R (R (R Z6778 u16 16) u64 64) u80 80),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2877,Z7567,Z2877,Z2877⟩⟩,⟨⟨(R Z776 u111 111),(R (R Z4424 u26 26) u90 90),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1515,(R Z5393 u102 102),Z1515,Z1515⟩,⟨(R u45 Z2299 45),Z7142,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u62 Z3176 62),Z7708,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3525,(R Z7848 u64 64),(R u65 Z127 65)⟩,⟨Z1042,(R (R Z4786 u26 26) u90 90),Z1042,Z1042⟩,⟨Z1773,Z5654,Z1773,Z1773⟩,⟨(R u113 Z2551 113),(R (R Z7350 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3765,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1197 87),Z4954,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2017,(R (R Z6250 u16 16) u80 80),Z2017,Z2017⟩,⟨Z2750,Z7423,Z2750,Z2750⟩⟩,⟨⟨Z579,Z4084,Z579,Z579⟩,⟨Z1393,Z5254,Z1393,Z1393⟩,⟨Z2178,Z6802,Z2178,Z2178⟩,⟨(R u49 Z2902 49),(R Z7604 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4449 u26 26) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1575,(R (R Z5439 u26 26) u90 90),Z1575,Z1575⟩,⟨(R u109 Z2325 109),(R (R Z7185 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u127 (R Z3261 u111 111) 127),Z7746,(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3353,Z7783,(R u65 Z19 65)⟩,⟨Z990,Z4518,Z990,Z990⟩,⟨(R u127 (R u87 Z1616 87) 127),(R (R Z5588 u26 26) u90 90),(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7305 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z177,Z3633,Z177,Z177⟩,⟨Z1104,(R (R (R Z4835 u26 26) u90 90) u124 124),Z1104,Z1104⟩,⟨Z1856,(R Z5727 u102 102),Z1856,Z1856⟩,⟨(R u113 Z2617 113),(R (R Z7371 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u70 Z391 70),Z3849,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u87 Z1229 87),Z5006,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2054,Z6610,Z2054,Z2054⟩,⟨(R u127 Z2827 127),Z7458,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4244 u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1432,(R Z5324 u124 124),Z1432,Z1432⟩,⟨(R u107 Z2226 107),Z6852,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2999,Z7652,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3420,(R Z7807 u64 64),(R u1 Z37 1)⟩,⟨Z1006,Z4598,Z1006,Z1006⟩,⟨Z1656,(R (R Z5608 u26 26) u90 90),Z1656,Z1656⟩,⟨(R u113 Z2507 113),(R (R Z7321 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3679,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1136,(R Z4865 u124 124),Z1136,Z1136⟩,⟨Z1879,(R Z5783 u124 124),Z1879,Z1879⟩,⟨Z2664,(R (R Z7388 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3878,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1247,(R Z5048 u124 124),Z1247,Z1247⟩,⟨Z2072,(R (R Z6765 u16 16) u80 80),Z2072,Z2072⟩,⟨(R Z2861 u64 64),Z7506,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R Z4320 u26 26) u90 90),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1471,Z5368,Z1471,Z1471⟩,⟨(R u43 Z2247 43),(R (R Z7055 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3075 u64 64),Z7675,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3493,Z7833,Z88⟩,⟨Z1029,(R Z4700 u124 124),Z1029,Z1029⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5628 u26 26) u90 90) u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z7337 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3722,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1185 87),Z4927,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 Z1931 109),Z5843,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2712 113),Z7406,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4036,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1362,(R (R Z5235 u26 26) u90 90),Z1362,Z1362⟩,⟨(R Z2101 u102 102),Z6783,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2881,Z7572,Z2881,Z2881⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4430 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1519,Z5404,Z1519,Z1519⟩,⟨(R u45 Z2308 45),(R Z7172 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R u62 Z3182 62) u64 64),Z7728,(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3555,Z141,Z141⟩,⟨(R Z1064 u23 23),Z4794,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R Z1782 u102 102),Z5674,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2555 113),(R (R Z7354 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3794,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1201,(R (R Z4979 u26 26) u90 90),Z1201,Z1201⟩,⟨Z2023,(R (R Z6266 u16 16) u80 80),Z2023,Z2023⟩,⟨Z2764,Z7427,Z2764,Z2764⟩⟩,⟨⟨Z589,Z4108,Z589,Z589⟩,⟨Z1400,Z5262,Z1400,Z1400⟩,⟨Z2201,Z6814,Z2201,Z2201⟩,⟨(R u113 Z2934 113),Z7620,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4456 u26 26) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u87 Z1600 87),(R Z5446 u102 102),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨Z2329,Z7235,Z2329,Z2329⟩,⟨(R u127 Z3299 127),Z7759,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3385,Z7788,(R u65 Z23 65)⟩,⟨Z994,Z4534,Z994,Z994⟩,⟨Z1626,(R (R Z5592 u26 26) u90 90),Z1626,Z1626⟩,⟨(R Z2482 u111 111),(R (R Z7309 u16 16) u80 80),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z182,Z3641,Z182,Z182⟩,⟨Z1113,Z4842,Z1113,Z1113⟩,⟨Z1862,Z5739,Z1862,Z1862⟩,⟨Z2636,(R (R Z7375 u16 16) u80 80),Z2636,Z2636⟩⟩,⟨⟨(R Z404 u80 80),Z3860,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u87 Z1233 87),(R Z5021 u102 102),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2058,(R Z6625 u64 64),Z2058,Z2058⟩,⟨(R u127 (R u87 Z2833 87) 127),Z7468,(R u127 (R u87 Z2833 87) 127),(R u127 (R u87 Z2833 87) 127)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4270,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1447,(R (R Z5343 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u107 Z2232 107),Z6859,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3015 43),Z7656,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3436,Z7812,(R u1 Z44 1)⟩,⟨Z1016,Z4608,Z1016,Z1016⟩,⟨Z1664,(R (R Z5612 u26 26) u90 90),Z1664,Z1664⟩,⟨(R u113 Z2511 113),(R (R Z7325 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3684,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u70 Z1141 70),Z4872,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1883,Z5797,Z1883,Z1883⟩,⟨Z2673,(R (R Z7392 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u78 Z486 78),Z3982,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1278 u26 26),Z5199,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2083,(R (R Z6769 u16 16) u80 80),Z2083,Z2083⟩,⟨Z2867,Z7527,Z2867,Z2867⟩⟩,⟨⟨(R Z747 u16 16),(R Z4340 u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1491,Z5375,Z1491,Z1491⟩,⟨(R u43 Z2251 43),(R (R Z7059 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u62 (R u45 Z3113 45) 62),Z7680,(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3500,Z7838,(R u1 Z100 1)⟩,⟨Z1033,Z4742,Z1033,Z1033⟩,⟨Z1742,(R (R Z5634 u26 26) u90 90),Z1742,Z1742⟩,⟨(R u49 Z2527 49),(R (R Z7341 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z309,Z3756,Z309,Z309⟩,⟨(R u87 Z1189 87),Z4932,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1955,(R (R Z5966 u16 16) u80 80),Z1955,Z1955⟩,⟨(R u113 Z2719 113),Z7413,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4060,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1383,(R (R (R Z5239 u26 26) u90 90) u102 102),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6788,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2885,(R Z7577 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4436 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u62 Z1534 62),(R (R Z5431 u26 26) u90 90),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u45 Z2312 45),(R (R Z7176 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u127 Z3241 127),Z7735,(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩⟩,⟨⟨⟨Z159,Z3575,Z159,Z159⟩,⟨(R u87 Z1070 87),(R Z4805 u102 102),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1807,Z5693,Z1807,Z1807⟩,⟨Z2574,(R (R Z7358 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z359,Z3813,Z359,Z359⟩,⟨Z1215,(R (R (R Z4983 u26 26) u90 90) u102 102),Z1215,Z1215⟩,⟨Z2032,(R (R Z6286 u16 16) u80 80),Z2032,Z2032⟩,⟨(R Z2783 u102 102),Z7431,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z594,Z4196,Z594,Z594⟩,⟨Z1409,(R Z5269 u102 102),Z1409,Z1409⟩,⟨Z2205,Z6823,Z2205,Z2205⟩,⟨(R u62 Z2947 62),(R Z7626 u64 64),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨Z960,(R (R (R Z4460 u26 26) u90 90) u124 124),Z960,Z960⟩,⟨Z1604,(R Z5451 u124 124),Z1604,Z1604⟩,⟨(R u45 Z2334 45),(R (R Z7293 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3317,Z7766,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3393,Z7792,(R u65 Z27 65)⟩,⟨Z998,Z4556,Z998,Z998⟩,⟨(R Z1647 u64 64),(R (R Z5598 u26 26) u90 90),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z7313 u16 16) u80 80),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z186,Z3653,Z186,Z186⟩,⟨(R u70 Z1127 70),(R Z4851 u102 102),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1867,Z5757,Z1867,Z1867⟩,⟨Z2648,(R (R Z7379 u16 16) u80 80),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z434 65),Z3864,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u87 Z1237 87),(R Z5031 u102 102),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2062,Z6678,Z2062,Z2062⟩,⟨Z2844,Z7480,Z2844,Z2844⟩⟩,⟨⟨(R u109 Z660 109),(R Z4284 u102 102),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z5347 u26 26) u90 90),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2239 107),Z6875,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7662,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3462,(R Z7817 u64 64),(R u65 Z64 65)⟩,⟨Z1021,(R Z4628 u102 102),Z1021,Z1021⟩,⟨Z1673,(R (R Z5618 u26 26) u90 90),Z1673,Z1673⟩,⟨(R u113 Z2515 113),(R (R Z7329 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3707,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1177 87),Z4884,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1887,(R Z5804 u124 124),Z1887,Z1887⟩,⟨(R Z2678 u124 124),(R (R (R Z7396 u16 16) u64 64) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4000 u26 26) u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1296,(R Z5205 u124 124),Z1296,Z1296⟩,⟨Z2093,(R (R Z6773 u16 16) u80 80),Z2093,Z2093⟩,⟨Z2873,Z7541,Z2873,Z2873⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4360 u124 124),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1499,(R Z5382 u102 102),Z1499,Z1499⟩,⟨(R u107 Z2272 107),(R (R Z7064 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7684 u64 64),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3517,Z7843,(R u65 Z117 65)⟩,⟨Z1037,Z4772,Z1037,Z1037⟩,⟨Z1755,(R (R (R Z5640 u26 26) u90 90) u124 124),Z1755,Z1755⟩,⟨(R u49 Z2531 49),(R (R Z7345 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z331,Z3761,Z331,Z331⟩,⟨(R u87 Z1193 87),Z4942,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z1967 u6 6),(R (R Z6238 u16 16) u80 80),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u62 Z2742 62),Z7418,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4072 u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1388,(R (R Z5243 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2155,Z6794,Z2155,Z2155⟩,⟨Z2890,Z7598,Z2890,Z2890⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4445 u26 26) u90 90),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u78 Z1559 78),(R (R (R Z5435 u26 26) u90 90) u102 102),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2317 109),(R (R Z7181 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u127 Z3248 127),Z7739,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z163,Z3614,Z163,Z163⟩,⟨(R u87 Z1083 87),(R (R Z4827 u26 26) u90 90),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u107 Z1828 107),Z5710,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2588 49),(R (R Z7362 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z3825,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1219,(R (R Z4987 u26 26) u90 90),Z1219,Z1219⟩,⟨(R Z2046 u111 111),Z6470,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2787,Z7444,Z2787,Z2787⟩⟩,⟨⟨Z611,Z4208,Z611,Z611⟩,⟨Z1418,(R Z5277 u102 102),Z1418,Z1418⟩,⟨(R u43 Z2214 43),Z6839,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2960,(R Z7632 u64 64),Z2960,Z2960⟩⟩,⟨⟨(R u87 Z969 87),Z4478,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u127 Z1608 127),(R Z5484 u102 102),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7297 u16 16) u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3323,Z7773,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3337,Z7779,(R u1 Z8 1)⟩,⟨Z982,Z4498,Z982,Z982⟩,⟨(R u127 (R u87 Z1613 87) 127),Z5499,(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,⟨Z2435,(R (R Z7302 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z174,Z3619,Z174,Z174⟩,⟨Z1099,(R (R Z4832 u26 26) u90 90),Z1099,Z1099⟩,⟨Z1849,Z5720,Z1849,Z1849⟩,⟨(R u113 Z2605 113),(R (R Z7367 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u70 Z382 70),Z3830,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R Z1224 u23 23),Z4998,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2051,Z6578,Z2051,Z2051⟩,⟨(R u127 Z2821 127),Z7455,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R Z616 u80 80),Z4236,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1423,(R Z5295 u124 124),Z1423,Z1423⟩,⟨(R u43 Z2223 43),Z6849,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7647,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3413,Z7803,(R u65 Z32 65)⟩,⟨Z1003,(R Z4580 u124 124),Z1003,Z1003⟩,⟨Z1652,(R (R Z5603 u26 26) u90 90),Z1652,Z1652⟩,⟨(R u49 Z2499 49),(R (R Z7318 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z192,Z3674,Z192,Z192⟩,⟨(R u70 Z1133 70),(R Z4860 u102 102),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1875,(R (R Z5765 u102 102) u124 124),Z1875,Z1875⟩,⟨Z2653,(R (R Z7385 u16 16) u80 80),Z2653,Z2653⟩⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,⟨Z1244,Z5042,Z1244,Z1244⟩,⟨Z2067,Z6739,Z2067,Z2067⟩,⟨Z2853,Z7496,Z2853,Z2853⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R Z4317 u26 26) u90 90),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1467,Z5358,Z1467,Z1467⟩,⟨(R u43 Z2244 43),(R (R Z7037 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3067,Z7668,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,Z7825,(R u65 Z69 65)⟩,⟨Z1026,Z4680,Z1026,Z1026⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5625 u26 26) u90 90) u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2520 113),(R (R Z7334 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3716,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u87 Z1182 87),Z4922,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u45 Z1898 45),Z5838,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2688 49),Z7402,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4020 u102 102),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1306,Z5215,Z1306,Z1306⟩,⟨(R Z2098 u102 102),Z6779,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2878,Z7568,Z2878,Z2878⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4426 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1516,(R (R Z5394 u102 102) u124 124),Z1516,Z1516⟩,⟨(R u45 Z2300 45),Z7165,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u62 Z3179 62) u64 64),Z7718,(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3545,(R Z7850 u64 64),(R u65 Z128 65)⟩,⟨Z1050,Z4788,Z1050,Z1050⟩,⟨(R Z1779 u102 102),Z5658,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2552 113),(R (R Z7351 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3767,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1198 87),Z4959,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2018,(R (R Z6253 u16 16) u80 80),Z2018,Z2018⟩,⟨(R u62 Z2752 62),Z7424,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z586 u16 16),Z4088,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1394,(R Z5255 u124 124),Z1394,Z1394⟩,⟨Z2196,Z6803,Z2196,Z2196⟩,⟨(R u113 Z2921 113),Z7608,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4450 u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1578,(R (R (R Z5440 u26 26) u90 90) u124 124),Z1578,Z1578⟩,⟨(R u109 Z2326 109),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u127 (R Z3262 u111 111) 127),(R Z7747 u64 64),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,Z7784,(R u65 Z20 65)⟩,⟨Z991,Z4520,Z991,Z991⟩,⟨(R u127 Z1617 127),(R (R Z5589 u26 26) u90 90),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z178,Z3635,Z178,Z178⟩,⟨Z1106,Z4838,Z1106,Z1106⟩,⟨Z1858,(R (R Z5729 u102 102) u124 124),Z1858,Z1858⟩,⟨Z2626,(R (R Z7372 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u70 Z392 70),Z3854,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u87 Z1230 87),Z5007,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2055,Z6613,Z2055,Z2055⟩,⟨(R u127 (R u87 Z2828 87) 127),(R Z7460 u64 64),(R u127 (R u87 Z2828 87) 127),(R u127 (R u87 Z2828 87) 127)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4262 u26 26) u90 90),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1433,(R (R Z5340 u26 26) u90 90),Z1433,Z1433⟩,⟨(R u107 Z2228 107),Z6853,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3002 43),Z7653,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3432,Z7808,(R u1 Z38 1)⟩,⟨Z1007,Z4600,Z1007,Z1007⟩,⟨Z1658,(R (R (R Z5609 u26 26) u90 90) u102 102),Z1658,Z1658⟩,⟨(R u113 Z2508 113),(R (R Z7322 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3680,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u70 Z1137 70),(R Z4868 u102 102),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1880,(R Z5789 u102 102),Z1880,Z1880⟩,⟨Z2666,(R (R Z7389 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨(R Z483 u26 26),Z3879,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1253,(R (R Z5195 u26 26) u90 90),Z1253,Z1253⟩,⟨Z2080,(R (R Z6766 u16 16) u80 80),Z2080,Z2080⟩,⟨(R Z2864 u64 64),Z7507,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4324,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1477,Z5369,Z1477,Z1477⟩,⟨(R u43 Z2248 43),(R (R Z7056 u16 16) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3077 u64 64),(R Z7677 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,Z7834,(R u1 Z89 1)⟩,⟨Z1030,(R Z4710 u124 124),Z1030,Z1030⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R (R Z5629 u26 26) u90 90) u102 102) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z7338 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z3733,(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨(R u87 Z1186 87),Z4928,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z1939 u102 102),(R Z5847 u124 124),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2713 113),Z7408,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4038 u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1365,(R (R Z5236 u26 26) u90 90),Z1365,Z1365⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6784,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2882,Z7573,Z2882,Z2882⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4431 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1521,(R Z5405 u124 124),Z1521,Z1521⟩,⟨(R u45 Z2309 45),(R (R Z7173 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u62 Z3184 62) u64 64),(R Z7732 u64 64),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩⟩,⟨⟨⟨Z146,Z3557,Z146,Z146⟩,⟨(R Z1065 u23 23),Z4795,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1784,Z5676,Z1784,Z1784⟩,⟨(R u113 Z2556 113),(R (R Z7355 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3799,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1212,(R (R Z4980 u26 26) u90 90),Z1212,Z1212⟩,⟨Z2025,(R (R Z6270 u16 16) u80 80),Z2025,Z2025⟩,⟨Z2773,Z7428,Z2773,Z2773⟩⟩,⟨⟨(R Z590 u16 16),(R Z4112 u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1401,Z5263,Z1401,Z1401⟩,⟨Z2202,Z6819,Z2202,Z2202⟩,⟨(R u113 Z2937 113),(R Z7622 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z936,(R (R (R Z4457 u26 26) u90 90) u124 124),Z936,Z936⟩,⟨Z1601,Z5447,Z1601,Z1601⟩,⟨(R u45 Z2330 45),Z7236,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u127 Z3300 127),Z7761,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3388,Z7789,(R u65 Z24 65)⟩,⟨Z995,Z4540,Z995,Z995⟩,⟨Z1627,(R (R Z5593 u26 26) u90 90),Z1627,Z1627⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z7310 u16 16) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z183,Z3644,Z183,Z183⟩,⟨(R u70 Z1124 70),Z4845,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1863,(R Z5740 u124 124),Z1863,Z1863⟩,⟨Z2645,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2645,Z2645⟩⟩,⟨⟨Z406,Z3861,Z406,Z406⟩,⟨(R u87 Z1234 87),Z5023,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2059,(R Z6649 u64 64),Z2059,Z2059⟩,⟨Z2840,Z7469,Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4274,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1456,(R (R (R Z5344 u26 26) u90 90) u102 102),Z1456,Z1456⟩,⟨(R u107 Z2233 107),Z6869,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3019 43),Z7657,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3437,Z7813,(R u1 Z45 1)⟩,⟨Z1017,(R Z4612 u124 124),Z1017,Z1017⟩,⟨Z1666,(R (R Z5613 u26 26) u90 90),Z1666,Z1666⟩,⟨(R u113 Z2512 113),(R (R Z7326 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3686,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1143,(R Z4876 u102 102),Z1143,Z1143⟩,⟨Z1884,Z5798,Z1884,Z1884⟩,⟨(R Z2675 u124 124),(R (R Z7393 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u78 Z492 78),Z3984,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1279 u26 26),Z5201,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2084,(R (R Z6770 u16 16) u80 80),Z2084,Z2084⟩,⟨Z2868,Z7534,Z2868,Z2868⟩⟩,⟨⟨(R Z748 u16 16),Z4352,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1492,Z5376,Z1492,Z1492⟩,⟨(R u43 Z2252 43),(R (R Z7060 u16 16) u80 80),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7681 u64 64),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3501,(R Z7839 u64 64),(R u1 Z104 1)⟩,⟨Z1034,Z4745,Z1034,Z1034⟩,⟨Z1744,(R (R (R Z5635 u26 26) u90 90) u124 124),Z1744,Z1744⟩,⟨(R u49 Z2528 49),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3758,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1190 87),(R Z4934 u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1964,(R (R Z6170 u16 16) u80 80),Z1964,Z1964⟩,⟨(R u113 Z2720 113),Z7414,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4069 u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1384,(R (R Z5240 u26 26) u90 90),Z1384,Z1384⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6789,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2886,Z7584,Z2886,Z2886⟩⟩,⟨⟨Z883,(R (R (R Z4438 u26 26) u90 90) u102 102),Z883,Z883⟩,⟨Z1547,(R (R Z5432 u26 26) u90 90),Z1547,Z1547⟩,⟨(R u109 Z2314 109),(R (R Z7177 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u127 Z3242 127),Z7736,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨Z160,Z3578,Z160,Z160⟩,⟨(R u87 Z1071 87),Z4809,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u107 Z1815 107),Z5694,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2575,(R (R Z7359 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z360,Z3817,Z360,Z360⟩,⟨Z1216,(R (R Z4984 u26 26) u90 90),Z1216,Z1216⟩,⟨Z2038,(R (R (R Z6290 u16 16) u64 64) u80 80),Z2038,Z2038⟩,⟨(R (R Z2784 u102 102) u126 126),Z7432,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z599,(R (R Z4202 u26 26) u90 90),Z599,Z599⟩,⟨Z1411,Z5271,Z1411,Z1411⟩,⟨Z2206,Z6824,Z2206,Z2206⟩,⟨Z2949,Z7628,Z2949,Z2949⟩⟩,⟨⟨(R Z962 u23 23),Z4472,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u127 Z1605 127),(R Z5461 u124 124),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7294 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3319,(R Z7768 u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3395,(R Z7793 u64 64),(R u65 Z28 65)⟩,⟨Z999,(R Z4560 u102 102),Z999,Z999⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5599 u26 26) u90 90),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),(R (R Z7314 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z187,Z3654,Z187,Z187⟩,⟨Z1128,Z4852,Z1128,Z1128⟩,⟨Z1869,(R Z5758 u124 124),Z1869,Z1869⟩,⟨Z2649,(R (R Z7381 u16 16) u80 80),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1238,(R (R Z5033 u102 102) u124 124),Z1238,Z1238⟩,⟨Z2063,Z6681,Z2063,Z2063⟩,⟨Z2846,Z7483,Z2846,Z2846⟩⟩,⟨⟨(R u109 Z663 109),Z4292,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z5348 u26 26) u90 90),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2240 107),Z6876,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7663,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3463,Z7819,(R u65 Z65 65)⟩,⟨Z1022,(R Z4632 u102 102),Z1022,Z1022⟩,⟨(R Z1674 u80 80),(R (R Z5619 u26 26) u90 90),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2516 113),(R (R Z7330 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3708,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1178 87),Z4885,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1888,Z5807,Z1888,Z1888⟩,⟨(R Z2679 u124 124),(R (R (R Z7397 u16 16) u64 64) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z509 u90 90),Z4004,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1301 u90 90),(R (R Z5209 u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2094,(R (R Z6774 u16 16) u80 80),Z2094,Z2094⟩,⟨Z2874,Z7552,Z2874,Z2874⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z4421 u26 26) u90 90),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1510,Z5384,Z1510,Z1510⟩,⟨(R u107 Z2273 107),(R (R Z7066 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3150 109),(R Z7686 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3519,Z7844,(R u65 Z118 65)⟩,⟨Z1038,Z4773,Z1038,Z1038⟩,⟨Z1756,(R (R Z5643 u26 26) u90 90),Z1756,Z1756⟩,⟨(R u49 Z2532 49),(R (R Z7347 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3762,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1194 87),Z4945,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z1969 u6 6),(R (R Z6242 u16 16) u80 80),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u62 Z2745 62),Z7419,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z559,Z4076,Z559,Z559⟩,⟨Z1389,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1389,Z1389⟩,⟨Z2175,Z6797,Z2175,Z2175⟩,⟨Z2891,Z7599,Z2891,Z2891⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4446 u26 26) u90 90),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z5436 u26 26) u90 90),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2322 109),(R (R Z7182 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u127 Z3250 127),(R Z7740 u64 64),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z164,Z3615,Z164,Z164⟩,⟨Z1093,(R (R Z4828 u26 26) u90 90),Z1093,Z1093⟩,⟨(R u107 Z1830 107),Z5711,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2591 49),(R (R Z7363 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z3826,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1220,(R (R (R Z4988 u26 26) u90 90) u124 124),Z1220,Z1220⟩,⟨(R Z2047 u111 111),Z6474,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R (R Z2809 u23 23) u63 63),Z7448,(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩⟩,⟨⟨(R Z612 u80 80),Z4216,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1419,Z5281,Z1419,Z1419⟩,⟨(R u43 Z2216 43),Z6841,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2970 u26 26),Z7639,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z970,Z4480,Z970,Z970⟩,⟨(R u87 Z1609 87),(R (R Z5485 u102 102) u124 124),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7298 u16 16) u80 80),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3325,Z7774,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3339,Z7780,(R u1 Z9 1)⟩,⟨Z986,Z4500,Z986,Z986⟩,⟨(R u127 Z1614 127),(R Z5503 u124 124),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R Z2456 u64 64),(R (R Z7303 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z175,Z3620,Z175,Z175⟩,⟨Z1100,(R (R Z4833 u26 26) u90 90),Z1100,Z1100⟩,⟨Z1850,Z5721,Z1850,Z1850⟩,⟨(R u113 Z2614 113),(R (R Z7368 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u70 Z383 70),Z3831,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R Z1225 u23 23),Z5003,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2052,Z6594,Z2052,Z2052⟩,⟨(R u127 (R u87 Z2822 87) 127),Z7456,(R u127 (R u87 Z2822 87) 127),(R u127 (R u87 Z2822 87) 127)⟩⟩,⟨⟨(R Z617 u80 80),Z4238,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1430,(R Z5307 u124 124),Z1430,Z1430⟩,⟨(R u43 Z2224 43),Z6850,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7648,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,Z7804,(R u65 Z34 65)⟩,⟨Z1004,(R Z4592 u102 102),Z1004,Z1004⟩,⟨Z1653,(R (R Z5604 u26 26) u90 90),Z1653,Z1653⟩,⟨(R u49 Z2505 49),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z193,Z3675,Z193,Z193⟩,⟨Z1134,Z4862,Z1134,Z1134⟩,⟨Z1876,Z5769,Z1876,Z1876⟩,⟨Z2654,(R (R Z7386 u16 16) u80 80),Z2654,Z2654⟩⟩,⟨⟨Z463,Z3876,Z463,Z463⟩,⟨Z1245,Z5043,Z1245,Z1245⟩,⟨Z2068,(R (R Z6748 u16 16) u80 80),Z2068,Z2068⟩,⟨Z2856,Z7502,Z2856,Z2856⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R Z4318 u26 26) u90 90),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1468,Z5363,Z1468,Z1468⟩,⟨(R u43 Z2245 43),(R (R Z7053 u16 16) u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3073 u64 64),Z7673,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,Z7828,(R u65 Z70 65)⟩,⟨Z1027,(R Z4684 u124 124),Z1027,Z1027⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5626 u26 26) u90 90) u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u70 Z285 70),Z3718,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u87 Z1183 87),(R (R Z4924 u26 26) u90 90),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u45 Z1899 45),Z5839,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2694 49),Z7403,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z530 43),Z4032,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1360,Z5218,Z1360,Z1360⟩,⟨(R Z2099 u102 102),Z6780,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2879,Z7569,Z2879,Z2879⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4428 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1517,Z5399,Z1517,Z1517⟩,⟨(R u45 Z2301 45),(R Z7166 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u62 Z3180 62) u64 64),(R Z7722 u64 64),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3546,(R Z7851 u64 64),(R u65 Z130 65)⟩,⟨Z1051,(R Z4791 u102 102),Z1051,Z1051⟩,⟨(R Z1780 u102 102),(R Z5660 u124 124),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2553 113),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3773,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1199 87),Z4960,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2020,(R (R Z6254 u16 16) u80 80),Z2020,Z2020⟩,⟨(R u62 Z2754 62),Z7425,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4092 u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1395,Z5258,Z1395,Z1395⟩,⟨Z2197,Z6809,Z2197,Z2197⟩,⟨(R u113 Z2924 113),Z7618,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z932,(R (R Z4452 u26 26) u90 90),Z932,Z932⟩,⟨Z1584,Z5443,Z1584,Z1584⟩,⟨(R u109 Z2327 109),Z7233,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7752,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R Z7786 u64 64),(R u65 Z21 65)⟩,⟨Z992,(R Z4524 u102 102),Z992,Z992⟩,⟨(R u127 (R u87 Z1618 87) 127),(R (R (R Z5590 u26 26) u90 90) u102 102),(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7307 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z179,Z3637,Z179,Z179⟩,⟨Z1108,Z4839,Z1108,Z1108⟩,⟨Z1859,Z5733,Z1859,Z1859⟩,⟨Z2628,(R (R Z7373 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u70 Z395 70),Z3858,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u87 Z1231 87),(R Z5013 u102 102),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2056,Z6614,Z2056,Z2056⟩,⟨(R u127 Z2830 127),Z7463,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4264 u26 26) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1444,(R (R Z5341 u26 26) u90 90),Z1444,Z1444⟩,⟨(R u107 Z2229 107),(R Z6855 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3007 43),Z7654,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3433,Z7809,(R u1 Z39 1)⟩,⟨Z1008,Z4604,Z1008,Z1008⟩,⟨Z1660,(R (R Z5610 u26 26) u90 90),Z1660,Z1660⟩,⟨(R u113 Z2509 113),(R (R Z7323 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3682,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u70 Z1138 70),Z4869,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1881,(R Z5791 u102 102),Z1881,Z1881⟩,⟨Z2667,(R (R Z7390 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3881,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1254,Z5197,Z1254,Z1254⟩,⟨Z2081,(R (R Z6767 u16 16) u80 80),Z2081,Z2081⟩,⟨(R Z2865 u64 64),Z7522,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z724,Z4326,Z724,Z724⟩,⟨Z1489,Z5373,Z1489,Z1489⟩,⟨(R u43 Z2249 43),(R (R Z7057 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3078 u64 64),Z7678,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3496,(R Z7836 u64 64),(R u1 Z91 1)⟩,⟨Z1031,(R Z4712 u124 124),Z1031,Z1031⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5632 u26 26) u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z7339 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z300,Z3735,Z300,Z300⟩,⟨(R u87 Z1187 87),(R Z4929 u102 102),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1944,Z5853,Z1944,Z1944⟩,⟨(R u113 Z2714 113),Z7411,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4040 u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1381,(R (R Z5237 u26 26) u90 90),Z1381,Z1381⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6785,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2883,Z7574,Z2883,Z2883⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4432 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u62 Z1523 62),(R Z5409 u124 124),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u45 Z2310 45),(R (R Z7174 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u127 Z3238 127),Z7733,(R u127 Z3238 127),(R u127 Z3238 127)⟩⟩⟩,⟨⟨⟨Z152,Z3560,Z152,Z152⟩,⟨Z1067,(R (R Z4800 u26 26) u90 90),Z1067,Z1067⟩,⟨(R u43 Z1789 43),(R Z5677 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2557 113),(R (R Z7356 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z348,Z3800,Z348,Z348⟩,⟨Z1213,(R (R Z4981 u26 26) u90 90),Z1213,Z1213⟩,⟨Z2026,(R (R Z6274 u16 16) u80 80),Z2026,Z2026⟩,⟨(R (R Z2781 u102 102) u126 126),Z7429,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R Z591 u16 16),Z4192,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1407,(R Z5265 u124 124),Z1407,Z1407⟩,⟨Z2203,Z6820,Z2203,Z2203⟩,⟨Z2942,Z7623,Z2942,Z2942⟩⟩,⟨⟨(R Z957 u23 23),(R (R (R Z4458 u26 26) u90 90) u124 124),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u127 Z1602 127),Z5449,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u45 Z2331 45),Z7248,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3310,Z7764,Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3390,(R Z7790 u64 64),(R u65 Z25 65)⟩,⟨Z996,(R Z4542 u124 124),Z996,Z996⟩,⟨Z1630,(R (R Z5594 u26 26) u90 90),Z1630,Z1630⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z7311 u16 16) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z184,Z3649,Z184,Z184⟩,⟨Z1125,Z4849,Z1125,Z1125⟩,⟨Z1864,Z5743,Z1864,Z1864⟩,⟨Z2646,(R (R Z7377 u16 16) u80 80),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z411 1),Z3862,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u87 Z1235 87),Z5025,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2060,Z6658,Z2060,Z2060⟩,⟨Z2841,Z7474,Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4276,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1460 u90 90),(R (R Z5345 u26 26) u90 90),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2234 107),(R Z6873 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7658,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3439,(R Z7814 u64 64),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1018,(R Z4624 u102 102),Z1018,Z1018⟩,⟨Z1669,(R (R (R Z5614 u26 26) u90 90) u124 124),Z1669,Z1669⟩,⟨(R u113 Z2513 113),(R (R Z7327 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3688,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1175 87),(R Z4878 u102 102),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1885,Z5802,Z1885,Z1885⟩,⟨(R Z2676 u124 124),(R (R (R Z7394 u16 16) u64 64) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u78 Z496 78),Z3988,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1292,Z5203,Z1292,Z1292⟩,⟨Z2085,(R (R Z6771 u16 16) u80 80),Z2085,Z2085⟩,⟨Z2869,Z7535,Z2869,Z2869⟩⟩,⟨⟨(R Z749 u16 16),Z4356,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1496,Z5377,Z1496,Z1496⟩,⟨(R u107 Z2269 107),(R (R Z7062 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7682,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3505,(R Z7841 u64 64),(R u65 Z115 65)⟩,⟨Z1035,Z4769,Z1035,Z1035⟩,⟨Z1749,(R (R Z5638 u26 26) u90 90),Z1749,Z1749⟩,⟨(R u49 Z2529 49),(R (R Z7343 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z328,Z3759,Z328,Z328⟩,⟨(R u87 Z1191 87),(R (R Z4939 u26 26) u90 90),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z1965 u6 6),Z6186,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2726 113),Z7415,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4070 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1385,(R (R Z5241 u26 26) u90 90),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6790,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2888,Z7588,Z2888,Z2888⟩⟩,⟨⟨(R Z905 u26 26),(R (R (R Z4440 u26 26) u90 90) u102 102),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u78 Z1548 78),(R (R Z5433 u26 26) u90 90),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2315 109),(R (R Z7179 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u127 Z3244 127),Z7737,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨Z161,Z3589,Z161,Z161⟩,⟨(R u87 Z1072 87),(R Z4810 u124 124),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u107 Z1818 107),(R Z5699 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),(R (R Z7360 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z363,Z3818,Z363,Z363⟩,⟨Z1217,(R (R Z4985 u26 26) u90 90),Z1217,Z1217⟩,⟨(R Z2043 u111 111),Z6302,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7433 u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z605,(R (R Z4204 u26 26) u90 90),Z605,Z605⟩,⟨Z1412,Z5273,Z1412,Z1412⟩,⟨(R u43 Z2212 43),(R Z6828 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u62 Z2957 62),(R Z7629 u64 64),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R u87 Z967 87),Z4476,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u87 Z1606 87),Z5477,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7295 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3321,Z7770,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3397,(R Z7795 u64 64),(R u65 Z29 65)⟩,⟨Z1000,Z4568,Z1000,Z1000⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R (R Z5600 u26 26) u90 90) u102 102),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2491 49),(R (R Z7315 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z188,Z3656,Z188,Z188⟩,⟨(R u70 Z1129 70),Z4854,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1870,(R Z5761 u102 102),Z1870,Z1870⟩,⟨Z2650,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2650,Z2650⟩⟩,⟨⟨(R u65 Z446 65),Z3868,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1240,Z5036,Z1240,Z1240⟩,⟨Z2064,Z6690,Z2064,Z2064⟩,⟨Z2847,Z7484,Z2847,Z2847⟩⟩,⟨⟨(R u109 Z664 109),Z4296,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1464 u124 124),(R (R (R Z5349 u26 26) u90 90) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6877 u64 64),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u107 Z3045 107),Z7664,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3464,Z7821,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1023,(R Z4636 u102 102),Z1023,Z1023⟩,⟨(R Z1675 u80 80),(R (R Z5620 u26 26) u90 90),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2517 113),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3710,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1179 87),Z4890,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1889,(R Z5818 u102 102),Z1889,Z1889⟩,⟨(R Z2680 u124 124),Z7398,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z512,Z4008,Z512,Z512⟩,⟨(R Z1302 u90 90),Z5210,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2095,(R (R Z6775 u16 16) u80 80),Z2095,Z2095⟩,⟨Z2875,Z7558,Z2875,Z2875⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z4422 u26 26) u90 90),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1513,Z5385,Z1513,Z1513⟩,⟨(R u107 Z2275 107),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3151 109),(R Z7687 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3521,(R Z7845 u64 64),(R u65 Z125 65)⟩,⟨Z1040,Z4774,Z1040,Z1040⟩,⟨Z1771,(R (R (R Z5644 u26 26) u90 90) u124 124),Z1771,Z1771⟩,⟨(R u113 Z2549 113),(R (R Z7348 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3763,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1195 87),(R Z4949 u124 124),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1996,(R (R Z6245 u16 16) u80 80),Z1996,Z1996⟩,⟨(R u62 Z2748 62),Z7421,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z565,Z4080,Z565,Z565⟩,⟨Z1390,Z5249,Z1390,Z1390⟩,⟨Z2176,Z6798,Z2176,Z2176⟩,⟨Z2892,Z7600,Z2892,Z2892⟩⟩,⟨⟨Z921,(R (R Z4447 u26 26) u90 90),Z921,Z921⟩,⟨Z1572,(R (R Z5437 u26 26) u90 90),Z1572,Z1572⟩,⟨(R u109 Z2323 109),(R (R Z7183 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u127 (R Z3258 u111 111) 127),Z7742,(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z165,Z3616,Z165,Z165⟩,⟨Z1095,(R (R Z4829 u26 26) u90 90),Z1095,Z1095⟩,⟨Z1833,Z5713,Z1833,Z1833⟩,⟨(R u113 Z2602 113),(R (R Z7364 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3827,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1221,Z4993,Z1221,Z1221⟩,⟨(R Z2048 u111 111),Z6478,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R Z2810 u23 23),Z7449,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z613 u80 80),Z4220,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1420,(R Z5282 u124 124),Z1420,Z1420⟩,⟨(R u43 Z2217 43),Z6843,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7641,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u87 Z979 87),(R Z4484 u102 102),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1610,(R Z5491 u124 124),Z1610,Z1610⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7299 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3326,Z7776,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3351,Z7782,(R u1 Z18 1)⟩,⟨Z989,(R Z4504 u124 124),Z989,Z989⟩,⟨(R u87 Z1615 87),(R (R Z5587 u26 26) u90 90),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R Z2457 u16 16),(R (R Z7304 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z176,Z3632,Z176,Z176⟩,⟨Z1102,(R (R Z4834 u26 26) u90 90),Z1102,Z1102⟩,⟨Z1853,(R Z5722 u124 124),Z1853,Z1853⟩,⟨(R u113 Z2616 113),(R (R (R Z7369 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z386,Z3847,Z386,Z386⟩,⟨(R u87 Z1228 87),Z5005,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2053,Z6606,Z2053,Z2053⟩,⟨(R u87 Z2823 87),Z7457,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z618,Z4240,Z618,Z618⟩,⟨Z1431,(R (R Z5314 u26 26) u90 90),Z1431,Z1431⟩,⟨(R u43 Z2225 43),Z6851,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7650,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3418,Z7805,Z35⟩,⟨Z1005,Z4596,Z1005,Z1005⟩,⟨Z1655,(R (R (R Z5605 u26 26) u90 90) u124 124),Z1655,Z1655⟩,⟨(R u113 Z2506 113),(R (R Z7320 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z194,Z3677,Z194,Z194⟩,⟨(R u70 Z1135 70),Z4864,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1877,Z5770,Z1877,Z1877⟩,⟨Z2661,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2661,Z2661⟩⟩,⟨⟨Z474,Z3877,Z474,Z474⟩,⟨Z1246,(R Z5044 u124 124),Z1246,Z1246⟩,⟨Z2069,(R (R Z6764 u16 16) u80 80),Z2069,Z2069⟩,⟨Z2859,Z7503,Z2859,Z2859⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R Z4319 u26 26) u90 90),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1469,Z5364,Z1469,Z1469⟩,⟨(R u43 Z2246 43),(R (R Z7054 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3074 u64 64),Z7674,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,(R Z7832 u64 64),(R u65 Z71 65)⟩,⟨Z1028,Z4696,Z1028,Z1028⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z5627 u26 26) u90 90) u102 102),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2522,(R (R Z7336 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3719,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u87 Z1184 87),Z4926,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 Z1930 109),(R Z5840 u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2708 113),Z7405,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4034,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1361,(R Z5219 u124 124),Z1361,Z1361⟩,⟨Z2100,Z6781,Z2100,Z2100⟩,⟨Z2880,Z7570,Z2880,Z2880⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4429 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1518,Z5403,Z1518,Z1518⟩,⟨(R u45 Z2306 45),(R Z7169 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u62 Z3181 62) u64 64),Z7725,(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3553,(R Z7852 u64 64),Z139⟩,⟨(R Z1063 u23 23),Z4792,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1781,Z5666,Z1781,Z1781⟩,⟨(R u113 Z2554 113),(R (R Z7353 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3793,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1200 87),(R Z4963 u124 124),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2021,(R (R Z6258 u16 16) u80 80),Z2021,Z2021⟩,⟨Z2757,Z7426,Z2757,Z2757⟩⟩,⟨⟨(R Z588 u16 16),Z4100,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1398,Z5261,Z1398,Z1398⟩,⟨Z2200,Z6813,Z2200,Z2200⟩,⟨(R u113 Z2928 113),Z7619,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4454 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1599,Z5445,Z1599,Z1599⟩,⟨(R (R u109 Z2328 109) u111 111),Z7234,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R u127 Z3298 127),(R Z7758 u64 64),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,Z7787,(R u65 Z22 65)⟩,⟨Z993,Z4532,Z993,Z993⟩,⟨Z1625,(R (R Z5591 u26 26) u90 90),Z1625,Z1625⟩,⟨Z2475,(R (R Z7308 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z181,Z3639,Z181,Z181⟩,⟨Z1110,Z4840,Z1110,Z1110⟩,⟨Z1861,Z5738,Z1861,Z1861⟩,⟨Z2633,(R (R Z7374 u16 16) u80 80),Z2633,Z2633⟩⟩,⟨⟨Z398,Z3859,Z398,Z398⟩,⟨(R u87 Z1232 87),(R Z5018 u124 124),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2057,Z6618,Z2057,Z2057⟩,⟨(R u127 (R u87 Z2831 87) 127),Z7464,(R u127 (R u87 Z2831 87) 127),(R u127 (R u87 Z2831 87) 127)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4268,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1445,(R (R Z5342 u26 26) u90 90),Z1445,Z1445⟩,⟨(R u107 Z2230 107),Z6858,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3009 43),Z7655,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3434,(R Z7811 u64 64),(R u1 Z43 1)⟩,⟨Z1009,Z4606,Z1009,Z1009⟩,⟨Z1662,(R (R Z5611 u26 26) u90 90),Z1662,Z1662⟩,⟨(R u113 Z2510 113),(R (R Z7324 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3683,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u70 Z1140 70),Z4871,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1882,(R Z5792 u102 102),Z1882,Z1882⟩,⟨Z2670,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3976,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1275 u26 26),Z5198,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2082,(R (R Z6768 u16 16) u80 80),Z2082,Z2082⟩,⟨(R Z2866 u64 64),Z7526,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4336,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1490,(R Z5374 u102 102),Z1490,Z1490⟩,⟨(R u43 Z2250 43),(R (R Z7058 u16 16) u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3105,Z7679,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3498,Z7837,(R u1 Z92 1)⟩,⟨Z1032,(R (R Z4738 u26 26) u90 90),Z1032,Z1032⟩,⟨Z1731,(R (R Z5633 u26 26) u90 90),Z1731,Z1731⟩,⟨(R u49 Z2526 49),(R (R Z7340 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z305,Z3739,Z305,Z305⟩,⟨(R u87 Z1188 87),Z4930,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1949,(R Z5854 u124 124),Z1949,Z1949⟩,⟨(R u113 Z2718 113),Z7412,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4056,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1382,(R (R Z5238 u26 26) u90 90),Z1382,Z1382⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6786,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2884,Z7576,Z2884,Z2884⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4434 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u62 Z1528 62),(R Z5412 u124 124),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u45 Z2311 45),(R (R Z7175 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u127 Z3239 127),Z7734,(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩⟩,⟨⟨⟨Z158,Z3572,Z158,Z158⟩,⟨(R Z1068 u23 23),Z4804,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u43 Z1801 43),Z5689,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2558 113),(R (R Z7357 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z353,Z3810,Z353,Z353⟩,⟨Z1214,(R (R Z4982 u26 26) u90 90),Z1214,Z1214⟩,⟨Z2029,(R (R Z6278 u16 16) u80 80),Z2029,Z2029⟩,⟨(R Z2782 u126 126),Z7430,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z593,Z4194,Z593,Z593⟩,⟨Z1408,Z5268,Z1408,Z1408⟩,⟨Z2204,Z6822,Z2204,Z2204⟩,⟨Z2946,Z7625,Z2946,Z2946⟩⟩,⟨⟨(R Z959 u23 23),(R (R (R Z4459 u26 26) u90 90) u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u87 Z1603 87),Z5450,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7279,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7765 u64 64),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3392,Z7791,(R u65 Z26 65)⟩,⟨Z997,(R Z4544 u124 124),Z997,Z997⟩,⟨Z1636,(R (R (R Z5595 u26 26) u90 90) u124 124),Z1636,Z1636⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z7312 u16 16) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z185,Z3652,Z185,Z185⟩,⟨Z1126,Z4850,Z1126,Z1126⟩,⟨Z1866,(R Z5744 u124 124),Z1866,Z1866⟩,⟨Z2647,(R (R Z7378 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z414 1),Z3863,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u87 Z1236 87),(R Z5026 u124 124),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2061,Z6674,Z2061,Z2061⟩,⟨Z2843,Z7479,Z2843,Z2843⟩⟩,⟨⟨(R u109 Z659 109),Z4280,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5346 u26 26) u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2238 107),Z6874,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3041 107),(R Z7659 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3460,(R Z7816 u64 64),(R u65 Z63 65)⟩,⟨Z1020,(R Z4626 u102 102),Z1020,Z1020⟩,⟨(R Z1672 u80 80),(R (R (R Z5617 u26 26) u90 90) u102 102),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2514 113),(R (R Z7328 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3691,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1176 87),(R Z4879 u102 102),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1886,Z5803,Z1886,Z1886⟩,⟨Z2677,(R (R Z7395 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z3998 u26 26) u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1293,Z5204,Z1293,Z1293⟩,⟨Z2092,(R (R Z6772 u16 16) u80 80),Z2092,Z2092⟩,⟨Z2871,Z7536,Z2871,Z2871⟩⟩,⟨⟨Z750,(R Z4358 u124 124),Z750,Z750⟩,⟨Z1497,Z5378,Z1497,Z1497⟩,⟨(R u107 Z2270 107),(R (R Z7063 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7683,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3506,(R Z7842 u64 64),(R u65 Z116 65)⟩,⟨Z1036,(R (R Z4771 u26 26) u90 90),Z1036,Z1036⟩,⟨Z1754,(R (R Z5639 u26 26) u90 90),Z1754,Z1754⟩,⟨(R u49 Z2530 49),(R (R Z7344 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3760,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1192 87),Z4941,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z1966 u6 6),(R (R Z6234 u16 16) u80 80),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2734,Z7417,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4071 u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1387,(R (R Z5242 u26 26) u90 90),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6793,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2889,Z7593,Z2889,Z2889⟩⟩,⟨⟨Z906,(R (R Z4444 u26 26) u90 90),Z906,Z906⟩,⟨(R u78 Z1553 78),(R (R Z5434 u26 26) u90 90),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2316 109),(R (R Z7180 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u127 Z3246 127),Z7738,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨Z162,Z3613,Z162,Z162⟩,⟨(R u87 Z1082 87),(R (R Z4826 u26 26) u90 90),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u107 Z1819 107),Z5708,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z372,Z3823,Z372,Z372⟩,⟨Z1218,(R (R Z4986 u26 26) u90 90),Z1218,Z1218⟩,⟨(R Z2044 u111 111),Z6466,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R (R Z2786 u102 102) u126 126),Z7440,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z607,Z4206,Z607,Z607⟩,⟨Z1413,(R Z5274 u124 124),Z1413,Z1413⟩,⟨(R u43 Z2213 43),Z6834,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u62 Z2958 62),(R Z7631 u64 64),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u87 Z968 87),Z4477,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u127 (R u87 Z1607 87) 127),(R Z5478 u124 124),(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,⟨(R u109 Z2356 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3322,Z7772,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3399,(R Z7796 u64 64),(R u65 Z30 65)⟩,⟨Z1001,Z4572,Z1001,Z1001⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5601 u26 26) u90 90),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2492 49),(R (R Z7316 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z189,Z3658,Z189,Z189⟩,⟨(R u70 Z1131 70),Z4855,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1873,(R Z5763 u102 102),Z1873,Z1873⟩,⟨Z2651,(R (R Z7383 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z449 65),Z3873,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1241,Z5038,Z1241,Z1241⟩,⟨Z2065,Z6694,Z2065,Z2065⟩,⟨Z2850,(R Z7485 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4300,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5352,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨Z2242,(R Z6880 u64 64),Z2242,Z2242⟩,⟨Z3061,Z7665,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3465,(R Z7822 u64 64),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1024,(R (R Z4640 u102 102) u124 124),Z1024,Z1024⟩,⟨(R Z1676 u80 80),(R (R Z5621 u26 26) u90 90),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2518 113),(R (R Z7332 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u70 Z276 70),Z3712,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u87 Z1180 87),Z4894,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1890,(R Z5819 u102 102),Z1890,Z1890⟩,⟨(R u49 Z2682 49),Z7399,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u43 Z519 43),Z4012,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1304 u90 90),Z5211,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2096 u102 102),(R (R Z6777 u16 16) u80 80),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2876,(R Z7563 u64 64),Z2876,Z2876⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z4423 u26 26) u90 90),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1514,(R Z5392 u102 102),Z1514,Z1514⟩,⟨(R u107 Z2277 107),Z7070,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u62 Z3175 62),Z7701,(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3524,(R Z7847 u64 64),(R u65 Z126 65)⟩,⟨Z1041,Z4780,Z1041,Z1041⟩,⟨Z1772,(R (R (R Z5647 u26 26) u90 90) u124 124),Z1772,Z1772⟩,⟨(R u113 Z2550 113),(R (R Z7349 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z335,Z3764,Z335,Z335⟩,⟨(R u87 Z1196 87),(R (R Z4953 u26 26) u90 90),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2006,(R (R Z6246 u16 16) u80 80),Z2006,Z2006⟩,⟨(R u62 Z2749 62),(R Z7422 u64 64),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z573,Z4082,Z573,Z573⟩,⟨Z1391,Z5252,Z1391,Z1391⟩,⟨Z2177,Z6801,Z2177,Z2177⟩,⟨Z2893,Z7601,Z2893,Z2893⟩⟩,⟨⟨Z922,(R (R Z4448 u26 26) u90 90),Z922,Z922⟩,⟨Z1573,(R (R Z5438 u26 26) u90 90),Z1573,Z1573⟩,⟨(R u109 Z2324 109),(R (R Z7184 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u127 (R Z3260 u111 111) 127),Z7744,(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z172,Z3617,Z172,Z172⟩,⟨Z1096,(R (R (R Z4830 u26 26) u90 90) u102 102),Z1096,Z1096⟩,⟨Z1837,(R Z5714 u124 124),Z1837,Z1837⟩,⟨(R u113 Z2603 113),(R (R Z7365 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z3828,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R Z1222 u23 23),(R Z4994 u102 102),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2049,Z6482,Z2049,Z2049⟩,⟨(R u127 Z2815 127),Z7451,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4224 u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1421,(R Z5285 u102 102),Z1421,Z1421⟩,⟨(R u43 Z2218 43),Z6844,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7643,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u87 Z980 87),Z4492,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u127 Z1611 127),Z5494,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7300 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3327,Z7777,Z3327,Z3327⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35804 ok35804)
