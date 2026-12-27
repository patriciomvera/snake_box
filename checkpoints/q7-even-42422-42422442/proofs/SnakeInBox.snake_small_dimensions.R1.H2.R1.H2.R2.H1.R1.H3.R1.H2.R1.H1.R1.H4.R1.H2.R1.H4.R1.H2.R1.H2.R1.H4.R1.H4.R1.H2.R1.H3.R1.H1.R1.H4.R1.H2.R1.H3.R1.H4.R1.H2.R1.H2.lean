import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s14208 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 828755800662409258) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 69823350956063) (lf 1657386792662171696) (lf 1008922875703066708)) (node (node (lf 10671546515) (lf 1153025969217847332) (lf 10671546515) (lf 10671546515)) (lf 8560226109437932765320) (lf 2105599) (lf 1144006672784916520)) (node (lf 11342766215) (lf 6510288921) (lf 3309929) (lf 122606553661476)) (node (lf 16174817457) (lf 15906676901) (lf 900827139132686376) (lf 1062937482117349384))) (node (node (node (lf 13490004103) (lf 1098976176351641650) (lf 13490004103) (lf 13490004103)) (lf 17114325151) (lf 9445818463007429755056) (lf 900803493190008856)) (node (node (lf 7969822190145161576584) (lf 936856486041649194) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 131405666967755) (lf 3211529) (lf 1144019866924613676)) (node (lf 57727649128457) (lf 104576584825608356753915930) (lf 3506559) (lf 116012436717604)) (node (lf 4094107669) (lf 132506789404841) (lf 113262784528428) (lf 936853185225015304))) (node (node (node (lf 13892837519) (lf 1062957274937262148) (lf 13892837519) (lf 13892837519)) (lf 869299194036617376) (lf 16443449529) (lf 8855364980474223640600)) (node (node (lf 10551960982613777399822) (lf 828760191998033970) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1744981) (lf 3178801) (lf 8855392020763685584954)) (node (lf 26941055131685) (lf 1843297) (lf 89620398833688) (lf 122609506533418)) (node (lf 104465954029718) (lf 15906726091) (lf 1008908582051905594) (lf 738671706776043540))) (node (node (node (lf 10403094675) (lf 1153018272636338212) (lf 10403094675) (lf 10403094675)) (lf 125358554259650) (lf 17248985325) (lf 7379562407478526738462)) (node (node (lf 319523) (lf 17181573180) (lf 319523) (lf 319523)) (lf 974919) (lf 3375445) (lf 9371900862525073948744)) (node (lf 855780697633505422) (lf 1892515) (lf 864780749256523806) (lf 122609506648120)) (node (lf 94905178124558541550665754) (lf 13503521126143666995278) (lf 1080971125838446656) (lf 1153025968144105492)))) (node (node (node (node (lf 106663500726406) (lf 1098971778305130538) (lf 106663500726406) (lf 106663500726406)) (lf 140200686117051) (lf 141303419363561) (lf 1080987066810892384)) (node (node (lf 1237127) (lf 1153051257985663012) (lf 1237127) (lf 1237127)) (lf 5302231115) (lf 17249067201) (lf 8855446054063609479208)) (node (lf 1892519) (lf 14564368537) (lf 3375473) (lf 14161281084)) (node (lf 1089973376418857106) (lf 7449944167) (lf 1080971124227833896) (lf 936838891573641224))) (node (node (node (lf 13490135177) (lf 140749837697080) (lf 13490135177) (lf 13490135177)) (lf 35738356228145) (lf 2007157) (lf 1008889885857513496)) (node (node (lf 1302683) (lf 828759092486406192) (lf 1302683) (lf 1302683)) (lf 8781650092566125265038) (lf 3375385) (lf 1008922871206674476)) (node (lf 128104447402149) (lf 1126021966727823514) (lf 734173610880778264) (lf 1062972118612672548)) (node (lf 7852204053) (lf 132506789388457) (lf 123158389325868) (lf 1062963870396416008))) (node (node (node (lf 1712271) (lf 1062977066146562152) (lf 1712271) (lf 1712271)) (lf 1597507) (lf 134155989614776) (lf 756691601769955358)) (node (node (lf 8191210140627843104910) (lf 1098976173398392882) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 102762974726248130400632852) (lf 3195197) (lf 7822320312737077985344)) (node (lf 59926403964965) (lf 193520556818524) (lf 954870333587488792) (lf 140751649718314)) (node (lf 4362543129) (lf 16040943787) (lf 1144016570873266234) (lf 765693304540315668))) (node (node (node (lf 46730922074131) (lf 1153019372147982372) (lf 46730922074131) (lf 46730922074131)) (lf 15503794375) (lf 16779215084) (lf 8855337962174994251806)) (node (node (lf 1466531) (lf 1044949475510779966) (lf 1466531) (lf 1466531)) (lf 1827033) (lf 3375457) (lf 1144030862041055308)) (node (lf 1450033) (lf 1990851) (lf 927848736225869854) (lf 14161674300)) (node (lf 1126004372998078618) (lf 17114734831) (lf 954873085252239432) (lf 828752502127525924)))) (node (node (node (node (lf 2617319431) (lf 114361021759536) (lf 2617319431) (lf 2617319431)) (lf 17114341567) (lf 132507057856721) (lf 711652306961285144)) (node (node (lf 10330428896601853558792) (lf 936845490925207594) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1495254456089550922) (lf 17248952513) (lf 1080966172666970156)) (node (lf 57727112241161) (lf 14564270233) (lf 3252619) (lf 17181696160)) (node (lf 7852204083) (lf 16040911015) (lf 102259078152236) (lf 792708305234821128))) (node (node (node (lf 43432789794827) (lf 127554087092284) (lf 43432789794827) (lf 43432789794827)) (lf 1441187619047702584) (lf 16443662549) (lf 8855274908481676066840)) (node (node (lf 12550627475) (lf 1098975073886765104) (lf 12550627475) (lf 12550627475)) (lf 16174948553) (lf 3359007) (lf 1144037459110920236)) (node (lf 128105521160357) (lf 794719) (lf 89620398571544) (lf 950356289807319082)) (node (lf 7852040213) (lf 16175145129) (lf 864793393975787578) (lf 1062937482520002574))) (node (node (node (lf 1712265) (lf 6494019616045590200356) (lf 1712265) (lf 1712265)) (lf 1663171) (lf 2089211) (lf 86866519228446)) (node (node (lf 12953329823) (lf 140749836877880) (lf 12953329823) (lf 12953329823)) (lf 1098997070630109332) (lf 3506497) (lf 954868679756578880)) (node (lf 59927477755949) (lf 106994141370981130044981282) (lf 1080971123154092056) (lf 1004407182319927344)) (node (lf 1581241) (lf 13429734148749317144620) (lf 105564055633984) (lf 6789203541226405904404))) (node (node (node (lf 14295441557) (lf 855774093315112996) (lf 14295441557) (lf 14295441557)) (lf 15503777927) (lf 14093884496544902398014) (lf 9372026940224896368670)) (node (node (lf 125355601207458) (lf 140753461969006) (lf 125355601207458) (lf 125355601207458)) (lf 1728663) (lf 3490145) (lf 9372026976508780085344)) (node (lf 11216124835161333661736) (lf 7047258181) (lf 1080971123556745246) (lf 17181597756)) (node (lf 4362575931) (lf 16040911055) (lf 116559171977292) (lf 114360216453156)))) (node (node (node (node (lf 40134926082057) (lf 1098975076840013872) (lf 40134926082057) (lf 40134926082057)) (lf 12819325087) (lf 9445818464107210014896) (lf 7379454317788934766616)) (node (node (lf 10330573028832560971784) (lf 1153022671085568042) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 12322920488879339946054) (lf 3227907) (lf 927847081589604396)) (node (lf 31338833158153) (lf 761883) (lf 3416479) (lf 1004399484933111844)) (node (lf 3422855189) (lf 13282160193960349040680) (lf 105557613084716) (lf 936849886690082824))) (node (node (node (lf 1171591) (lf 17181179964) (lf 1171591) (lf 1171591)) (lf 106115691389105) (lf 16443547861) (lf 8265042148516679974936)) (node (node (lf 10738679956) (lf 936856486444302384) (lf 10738679956) (lf 10738679956)) (lf 1745107) (lf 3522847) (lf 8265042167208377647162)) (node (lf 8560118009301034123400) (lf 1843423) (lf 878304192119652376) (lf 116009885728810)) (node (lf 12819259559) (lf 7449976939) (lf 927843788759089210) (lf 114359947919380))) (node (node (node (lf 14027071625) (lf 1153014974101405732) (lf 14027071625) (lf 14027071625)) (lf 97926681079912863791333380) (lf 17114816699) (lf 1080950779504066590)) (node (node (lf 15100813465) (lf 140750642249788) (lf 15100813465) (lf 15100813465)) (lf 729111) (lf 3424585) (lf 9372026958916594040896)) (node (lf 11879669903) (lf 1876163) (lf 89620801224734) (lf 140751649767472)) (node (lf 12953526425) (lf 1957999) (lf 954870336271843392) (lf 828743699323617300))) (node (node (node (lf 10268893331) (lf 140748494700580) (lf 10268893331) (lf 10268893331)) (lf 12101460469257547055112) (lf 1153061709118554334) (lf 92364077367336)) (node (lf 1324114368224616482) (lf 999917878626533526) (lf 3195235) (lf 1004403881100640264)) (node (lf 1581233) (lf 15638241477) (lf 107213658357800) (lf 738678308946083848)) (node (lf 1423172670715281452) (lf 62129856946281) (lf 139651063988300) (lf 792724804620124198))))) (node (node (node (node (node (lf 1597575) (lf 93469226270762) (lf 1597575) (lf 1597575)) (lf 69823216705567) (lf 1657386792527921200) (lf 1008922877850550356)) (node (node (lf 1237139) (lf 936856485638996004) (lf 1237139) (lf 1237139)) (lf 8560262138234951729288) (lf 17249067249) (lf 7379535391378320605224)) (node (lf 15503532199) (lf 15101272277) (lf 3342697) (lf 116010289201200)) (node (lf 7718002739) (lf 16443547845) (lf 107213658619944) (lf 6493992579054663139336))) (node (node (node (lf 92919001325703) (lf 101165807665208) (lf 92919001325703) (lf 92919001325703)) (lf 1581121) (lf 16443662515) (lf 83567984345112)) (node (node (lf 2080595987) (lf 1044949474168602666) (lf 2080595987) (lf 2080595987)) (lf 131405666967695) (lf 3293449) (lf 116553870311468)) (node (lf 57728185999369) (lf 2056403) (lf 107212987195422) (lf 122609506484260)) (node (lf 7852236857) (lf 15638257865) (lf 116559171977260) (lf 8560145008904202862600))) (node (node (node (lf 1171593) (lf 140750643003460) (lf 1171593) (lf 1171593)) (lf 1153027620231119024) (lf 140753864818904) (lf 8855392002071987912728)) (node (node (lf 10551960982613777367054) (lf 9002839868166017318962) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 64327135043605) (lf 3211569) (lf 8855446063959214129210)) (node (lf 33538393350187) (lf 1585320401457348696) (lf 107212584878104) (lf 1044951123436044330)) (node (lf 104465551376534) (lf 15906726059) (lf 1008913531397734458) (lf 9002749779680795328532))) (node (node (node (lf 12013707411) (lf 6789203550022498926628) (lf 12013707411) (lf 12013707411)) (lf 1630279) (lf 140754267570412) (lf 8855301933377975222302)) (node (node (lf 1351843) (lf 140753058463804) (lf 1351843) (lf 1351843)) (lf 581655) (lf 3391829) (lf 9371954905720602493000)) (node (lf 1071961176731369638) (lf 1990891) (lf 878307491057238046) (lf 1044957721445335096)) (node (lf 138001260109995) (lf 16175194347) (lf 1144019869408149568) (lf 765702107344224292)))) (node (node (node (node (lf 1409359877) (lf 801737501433020464) (lf 1409359877) (lf 1409359877)) (lf 1581247) (lf 132507192074449) (lf 1144037461594194016)) (node (node (lf 1253401) (lf 1153055656032239652) (lf 1253401) (lf 1253401)) (lf 128656686538946) (lf 2105585) (lf 864793387331960876)) (node (lf 1384489) (lf 1843417) (lf 3457393) (lf 14966587452)) (node (lf 4094107699) (lf 7047274535) (lf 1144021519011135528) (lf 936839991085285384))) (node (node (node (lf 13490266249) (lf 104464342564924) (lf 13490266249) (lf 13490266249)) (lf 35738222010417) (lf 7852679253) (lf 1080947480969183256)) (node (node (lf 1269907) (lf 855780690384879664) (lf 1269907) (lf 1269907)) (lf 8781650092016033906830) (lf 3408153) (lf 1080980466318344236)) (node (lf 101716705222821) (lf 6510321749) (lf 878288798956634136) (lf 140751649669156)) (node (lf 4093943829) (lf 15638241481) (lf 131954482479148) (lf 1098992667415445512))) (node (node (node (lf 14026924169) (lf 1071986464424575084) (lf 14026924169) (lf 14026924169)) (lf 565315) (lf 140753059381432) (lf 837756396002181150)) (node (node (lf 8191210140077751713934) (lf 140749434224690) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 134704470204565) (lf 3350935) (lf 8265042170506912530496)) (node (lf 59927477723179) (lf 193520556818520) (lf 1008895936929988632) (lf 1004403883784994864)) (node (lf 3825541145) (lf 15772246187) (lf 1144021520219095098) (lf 8707628896098669903892))) (node (node (node (lf 5704458261) (lf 828752495416639524) (lf 5704458261) (lf 5704458261)) (lf 13490512007) (lf 17181868268) (lf 9371846796239801221150)) (node (node (lf 1351717) (lf 1062963874422947908) (lf 1351717) (lf 1351717)) (lf 1777863) (lf 3408225) (lf 1144046255204073548)) (node (lf 35737416605737) (lf 8929278100447367282850) (lf 954870333990141982) (lf 14966980668)) (node (lf 1126004372998013082) (lf 16175194319) (lf 1008916278633300040) (lf 90170691387428)))) (node (node (node (node (lf 7305658333200028598407) (lf 1044931881311469616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1564859) (lf 132507057856689) (lf 7379409281792660979736)) (node (node (lf 10330573011789929414664) (lf 8707655929791062081578) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1695823) (lf 17248821441) (lf 1144016568389681196)) (node (lf 31339370061861) (lf 1777817) (lf 3449251) (lf 950352990869733412)) (node (lf 4094058533) (lf 1071984270166769830) (lf 107214866432044) (lf 7231916385199915925512))) (node (node (node (lf 43432789794823) (lf 129753110380604) (lf 43432789794823) (lf 43432789794823)) (lf 1441187619047702576) (lf 2007269) (lf 7379562404179991855128)) (node (node (lf 1319067) (lf 140749300006960) (lf 1319067) (lf 1319067)) (lf 16175079633) (lf 3408159) (lf 7379562422871689527354)) (node (lf 128104447385737) (lf 778319) (lf 83567380365336) (lf 1004399485335765034)) (node (lf 12819308723) (lf 132506789159081) (lf 878307492936286266) (lf 738678309751390228))) (node (node (node (lf 1450145) (lf 765702100633337892) (lf 1450145) (lf 1450145)) (lf 1613893) (lf 2056435) (lf 927828389891768350)) (node (node (lf 15100813471) (lf 1153025970560024632) (lf 15100813471) (lf 15100813471)) (lf 1098995421161226388) (lf 3522881) (lf 1080969471202000960)) (node (lf 59927477723173) (lf 1892581) (lf 1144003925751349272) (lf 1044957720908464176)) (node (lf 12416524441) (lf 16175177963) (lf 107215269232704) (lf 801722101559345172))) (node (node (node (lf 116558434312338) (lf 114360215633956) (lf 116558434312338) (lf 116558434312338)) (lf 1646665) (lf 14093884496544365527102) (lf 837761893560320040)) (node (lf 125355601207458) (lf 1827015) (lf 3514795) (lf 1004392885984198664)) (node (lf 12953460905) (lf 7315693637) (lf 1144003926154002462) (lf 17181696060)) (node (lf 35738222026797) (lf 17114718415) (lf 116561319460940) (lf 1044925284241702948)))) (node (node (node (node (lf 9740205152082650513412) (lf 828760198708920370) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 17114325179) (lf 8892402629997261095088) (lf 8855193843688383250456)) (node (node (lf 7969714099905612644488) (lf 114360618287146) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12322848423038629232654) (lf 3293443) (lf 954868679756480556)) (node (lf 57728185999397) (lf 1007691) (lf 3359103) (lf 1004403882979688484)) (node (lf 7852154917) (lf 108807456308923179341512744) (lf 107215269134380) (lf 1153022668803866632))) (node (node (node (lf 1302671) (lf 1098982773421408318) (lf 1302671) (lf 1302671)) (lf 141300197744825) (lf 8523800691) (lf 9371846792941266337816)) (node (node (lf 1302559) (lf 1044949474571255856) (lf 1302559) (lf 1302559)) (lf 1728707) (lf 3162407) (lf 8855337977568157040698)) (node (lf 8560118009301034107016) (lf 1827023) (lf 864780748853870616) (lf 122606955495466)) (node (lf 104465954128038) (lf 7315742763) (lf 927848738104918074) (lf 1098966279941685268))) (node (node (node (lf 14027202721) (lf 792723698397610020) (lf 14027202721) (lf 14027202721)) (lf 125908377215173) (lf 16846315707) (lf 1144001175226777630)) (node (node (lf 1581217) (lf 127557308317756) (lf 1581217) (lf 1581217)) (lf 974931) (lf 3391821) (lf 1144024264971223112)) (node (lf 16040468651) (lf 1876131) (lf 107212987269150) (lf 140752455073840)) (node (lf 12416524441) (lf 69826572574799) (lf 1008911880586788928) (lf 1153022669609173012))) (node (node (node (lf 10671562903) (lf 936853187104063524) (lf 10671562903) (lf 10671562903)) (lf 12101532535098123534344) (lf 1153061709118423230) (lf 954855485616783400)) (node (lf 10847144904496058220550) (lf 6510288981) (lf 3309923) (lf 950352989795991572)) (node (lf 1974449) (lf 15638241445) (lf 878304193193394216) (lf 792721504474628104)) (node (lf 1564735) (lf 62129856913457) (lf 954876383787122766) (lf 91270203015206))))) (node (node (node (node (node (lf 1335443) (lf 114360619106346) (lf 1335443) (lf 1335443)) (lf 12953575611) (lf 141303419363565) (lf 1080980471888609364)) (node (node (lf 10671546503) (lf 1044949473765949476) (lf 10671546503) (lf 10671546503)) (lf 8560262142083443769480) (lf 17249067233) (lf 7379562412976084877352)) (node (lf 11342766215) (lf 14564368585) (lf 3178861) (lf 122607358967856)) (node (lf 12550824083) (lf 16443547813) (lf 1008898686447255592) (lf 7010501413119470108680))) (node (node (node (lf 110512261111943) (lf 114361558630456) (lf 110512261111943) (lf 110512261111943)) (lf 35738356260921) (lf 16846315699) (lf 927825091356885016)) (node (node (lf 2080595979) (lf 1062963872678117418) (lf 2080595979) (lf 2080595979)) (lf 8781650092566125297862) (lf 3326217) (lf 139646433067052)) (node (lf 97318121824421) (lf 1728667) (lf 107213658325027) (lf 1044957720103157796)) (node (lf 3825508373) (lf 15638257833) (lf 116561319460908) (lf 936856483759947784))) (node (node (node (lf 1319055) (lf 129756332032108) (lf 1319055) (lf 1319055)) (lf 1153027620231119008) (lf 140753864818872) (lf 8855446045267516456984)) (node (node (lf 8191075032088930599054) (lf 1153022671622438962) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 102762974726248130400632900) (lf 3391803) (lf 9372026955618059157562)) (node (lf 59926672416811) (lf 1585320401457348696) (lf 927848735823216664) (lf 1062965521945559082)) (node (lf 1515577) (lf 16846282987) (lf 1080966176089964602) (lf 1153011674492731412))) (node (node (node (lf 7748434236364146507923) (lf 801730897652367396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 5302198343) (lf 17181917428) (lf 7822320294045380313118)) (node (node (lf 1368227) (lf 140753863868476) (lf 1368227) (lf 1368227)) (lf 974871) (lf 3391835) (lf 1008922871206674508)) (node (lf 1071953479747289230) (lf 1925315) (lf 900827138461597726) (lf 140752455139384)) (node (lf 855786745484361882) (lf 132507192058063) (lf 1144021520621748288) (lf 792723705108496420)))) (node (node (node (node (lf 4630585349) (lf 96767761154096) (lf 4630585349) (lf 4630585349)) (lf 12953575583) (lf 141303419363537) (lf 1144037463741677664)) (node (node (lf 31337759301641) (lf 114360349851686) (lf 31337759301641) (lf 31337759301641)) (lf 12249124504285601153092) (lf 2105569) (lf 954865381221548076)) (node (lf 31339370061863) (lf 15101272217) (lf 3482023) (lf 116011228725310)) (node (lf 3825623077) (lf 7449927719) (lf 102258474057763) (lf 765686707470549000))) (node (node (node (lf 900812294652502150) (lf 107762877497404) (lf 900812294652502150) (lf 900812294652502150)) (lf 11806208975238779568176) (lf 2007283) (lf 1143997876691894296)) (node (node (lf 1532059) (lf 114361020940336) (lf 1532059) (lf 1532059)) (lf 14027448521) (lf 3424537) (lf 1144030862041055276)) (node (lf 97318121808009) (lf 6510321741) (lf 878294296514854936) (lf 140752454975524)) (node (lf 7852236837) (lf 15638241449) (lf 139648916504620) (lf 792721504877281294))) (node (node (node (lf 1319049) (lf 1099008062188847212) (lf 1319049) (lf 1319049)) (lf 1614019) (lf 2056315) (lf 864777994169057310)) (node (node (lf 10805829785) (lf 1153055656971763762) (lf 10805829785) (lf 10805829785)) (lf 1098997070630109380) (lf 3375425) (lf 8855337980866691924032)) (node (lf 33538393350181) (lf 1153045214564909264) (lf 1008913529116033048) (lf 116010288382000)) (node (lf 35737953443865) (lf 1941613) (lf 900825489529700416) (lf 792714902304587796))) (node (node (node (lf 10268876947) (lf 9002839860469435924516) (lf 10268876947) (lf 10268876947)) (lf 15503843527) (lf 2089087) (lf 954849988058906654)) (node (node (lf 3020234789) (lf 1062977069367787624) (lf 3020234789) (lf 3020234789)) (lf 1777815) (lf 3440993) (lf 8855446078252865290324)) (node (lf 62126769446957) (lf 7315726437) (lf 1008895937332641822) (lf 129756532932668)) (node (lf 1126002723126591642) (lf 17114718443) (lf 1144024267454660680) (lf 855774099891798052)))) (node (node (node (node (lf 1122313) (lf 1062946279820984368) (lf 1122313) (lf 1122313)) (lf 12819325087) (lf 141303419347153) (lf 8855148807692109463576)) (node (node (lf 10330573028832560988180) (lf 1153018273038991402) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 61028197556239) (lf 3195139) (lf 900825483422728236)) (node (lf 26940786647049) (lf 761931) (lf 3187075) (lf 1004396186398179364)) (node (lf 4094058517) (lf 1908841) (lf 105557411594275) (lf 936845488643506184))) (node (node (node (lf 1216014781350232070) (lf 130852622024764) (lf 1216014781350232070) (lf 1216014781350232070)) (lf 1441187619047669808) (lf 2007253) (lf 8855301930079440338968)) (node (node (lf 1269909) (lf 936853187909369904) (lf 1269909) (lf 1269909)) (lf 1080987069898670280) (lf 3440927) (lf 8855301948771138011194)) (node (lf 6789194545579406164104) (lf 1040479) (lf 107212584615960) (lf 950357389318963242)) (node (lf 12416606375) (lf 15638012073) (lf 900827140340645946) (lf 828750302298963988))) (node (node (node (lf 1712289) (lf 936842191987621924) (lf 1712289) (lf 1712289)) (lf 46734412161093) (lf 2056427) (lf 954849988058644510)) (node (node (lf 1319065) (lf 140750239547452) (lf 1319065) (lf 1319065)) (lf 729159) (lf 3547567) (lf 8855392024062220468288)) (node (lf 11879669927) (lf 1925349) (lf 1144021517937393688) (lf 1062965522348212272)) (node (lf 1515689) (lf 16175177957) (lf 927848738507571264) (lf 9002812830075578630164))) (node (node (node (lf 1237015) (lf 1062939679261163556) (lf 1237015) (lf 1237015)) (lf 57729259970569) (lf 14093884494345342271550) (lf 864783491727196200)) (node (lf 125355601207458) (lf 1826967) (lf 3539297) (lf 950352988990685192)) (node (lf 1450153) (lf 15906709733) (lf 1144021518340046878) (lf 122609506697278)) (node (lf 4094124077) (lf 9372026984762366017742) (lf 123158389325900) (lf 1062939682751217700)))) (node (node (node (node (lf 10268778631) (lf 97867272781874) (lf 10268778631) (lf 10268778631)) (lf 1564831) (lf 9445818464107209818288) (lf 837753097467297816)) (node (node (lf 7969822190145161576596) (lf 1062942977796046890) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12322920488879339945998) (lf 3547567) (lf 1008911876090232876)) (node (lf 31339370061833) (lf 614427) (lf 3383707) (lf 116009483075620)) (node (lf 7852154901) (lf 13282128667113555558440) (lf 109964249595948) (lf 114358336585736))) (node (node (node (lf 1695887) (lf 140750240350270) (lf 1695887) (lf 1695887)) (lf 106115691323553) (lf 17248985321) (lf 954846689524023320)) (node (node (lf 10551960965571011592206) (lf 1062963873080770608) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1990867) (lf 3211559) (lf 9371846811632964010042)) (node (lf 15772115115) (lf 2089183) (lf 878307490654584856) (lf 950367284923760682)) (node (lf 104465954128022) (lf 16040960235) (lf 954865386523361338) (lf 6567779561946705330196))) (node (node (node (lf 936845490254889096) (lf 936845490522554404) (lf 936845490254889096) (lf 936845490254889096)) (lf 116561655931074) (lf 16846250171) (lf 7379535385880762466334)) (node (node (lf 1843361) (lf 129756331606076) (lf 1843361) (lf 1843361)) (lf 679959) (lf 3359055) (lf 8265096218100487585864)) (node (lf 16040419495) (lf 1925351) (lf 837759151492251678) (lf 122607895019576)) (node (lf 1531963) (lf 69826438324303) (lf 1008913531800387648) (lf 1098959680723976212))) (node (node (node (lf 10268893319) (lf 8560145024297365651492) (lf 10268893319) (lf 10268893319)) (lf 8560262142083443769540) (lf 9445881521099197104318) (lf 1008898681950535720)) (node (lf 10847144904496058220550) (lf 5973385241) (lf 3178857) (lf 122605479100436)) (node (lf 12953460905) (lf 16443613413) (lf 864783498371137576) (lf 87970057519112)) (node (lf 35738356244511) (lf 62129722695729) (lf 1008919579315667022) (lf 1062940782262845478))))) (node (node (node (node (node (lf 1597587) (lf 1062942981286101034) (lf 1597587) (lf 1597587)) (lf 12953575611) (lf 132507192107217) (lf 1144030866671910996)) (node (node (lf 1302679) (lf 1062963872275464228) (lf 1302679) (lf 1302679)) (lf 8560262142083443753096) (lf 17249067249) (lf 8855301938875533361192)) (node (lf 1368199) (lf 1777877) (lf 3342703) (lf 122607895838776)) (node (lf 16308986035) (lf 15369543845) (lf 1008913530189774888) (lf 7231862342004387381256))) (node (node (node (lf 11342651529) (lf 1098979474886524984) (lf 11342651529) (lf 11342651529)) (lf 35738356260913) (lf 1126034063570387122) (lf 954846689523761176)) (node (node (lf 3959676955) (lf 801737494722134064) (lf 3959676955) (lf 3959676955)) (lf 8191291231262545068174) (lf 3244303) (lf 1144027563506122796)) (node (lf 101716168335525) (lf 2056347) (lf 107214866432035) (lf 1062965521542905892)) (node (lf 7852204069) (lf 132506789388489) (lf 123156241842220) (lf 1044949471886901256))) (node (node (node (lf 1450127) (lf 134154378543220) (lf 1450127) (lf 1450127)) (lf 1153027620231053472) (lf 140753864687800) (lf 9372026936926361485336)) (node (node (lf 8191210140627843104918) (lf 882803388063383602) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 102762089264516544363790356) (lf 3506491) (lf 900825483691229248)) (node (lf 33538124898341) (lf 1585320401457348696) (lf 954852741401444376) (lf 1098994318964588586)) (node (lf 4362543145) (lf 16040943819) (lf 1080971125435793466) (lf 6494019607249497178132))) (node (node (node (lf 1220629) (lf 9002812838871671652388) (lf 1220629) (lf 1220629)) (lf 13893181639) (lf 17181917420) (lf 8265042151815214858270)) (node (node (lf 1400995) (lf 1153029269497610302) (lf 1400995) (lf 1400995)) (lf 1777875) (lf 3318163) (lf 1080980466318344268)) (node (lf 1071961176731336846) (lf 1925283) (lf 107212987531294) (lf 122608297689148)) (node (lf 1126004372998078634) (lf 16175194343) (lf 109964249628744) (lf 801730904363253796)))) (node (node (node (node (lf 1006706695) (lf 882802294725836848) (lf 1006706695) (lf 1006706695)) (lf 12953575583) (lf 141303419347177) (lf 1144046259834699888)) (node (node (lf 31337759285257) (lf 792726996932493354) (lf 31337759285257) (lf 31337759285257)) (lf 1495245658989871172) (lf 2105537) (lf 1008908577555300396)) (node (lf 26940786663433) (lf 1777865) (lf 3506545) (lf 122608298491966)) (node (lf 3825623061) (lf 15638257831) (lf 102265520603180) (lf 936842190108573704))) (node (node (node (lf 1171471) (lf 13959954492) (lf 1171471) (lf 1171471)) (lf 11806208975238779568176) (lf 16443662549) (lf 7379535382582227583000)) (node (node (lf 12550660251) (lf 1062946276330930224) (lf 12550660251) (lf 12550660251)) (lf 16174948559) (lf 3522841) (lf 1080987063388209196)) (node (lf 128104984289445) (lf 6241820749) (lf 83565836787736) (lf 950352991003951142)) (node (lf 7852236821) (lf 16175145161) (lf 139651063988268) (lf 87970460172302))) (node (node (node (lf 1450121) (lf 140753461575790) (lf 1450121) (lf 1450121)) (lf 1630403) (lf 8523833403) (lf 900806791724892190)) (node (node (lf 1319071) (lf 1098979471933276216) (lf 1319071) (lf 1319071)) (lf 972894631594852500) (lf 3440961) (lf 9371846814931498893376)) (node (lf 59926672416805) (lf 1153045214564909216) (lf 1080953530968047640) (lf 122607358148656)) (node (lf 12953526441) (lf 62129722466349) (lf 900827140743299136) (lf 8707655917696434176020))) (node (node (node (lf 14295408787) (lf 1153022670682914852) (lf 14295408787) (lf 14295408787)) (lf 13893165191) (lf 14093884496544902529118) (lf 8855446048566051340318)) (node (node (lf 11275640994) (lf 1071986467645800556) (lf 11275640994) (lf 11275640994)) (lf 1728711) (lf 3473761) (lf 9372026969911710318676)) (node (lf 62126769446953) (lf 7852597349) (lf 1008913529518686238) (lf 129757338239036)) (node (lf 9224227823600260169882) (lf 17114718439) (lf 1144024269602144328) (lf 882795697656070180)))) (node (node (node (node (lf 40133852209157) (lf 1071953479075741744) (lf 40133852209157) (lf 40133852209157)) (lf 17114325179) (lf 141303419314385) (lf 756688303235072024)) (node (node (lf 10330573028832560988168) (lf 828755793951522858) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 61028197523471) (lf 3219847) (lf 105558217064492)) (node (lf 57727649128485) (lf 1007709) (lf 3219847) (lf 950356289404665892)) (node (lf 7852236851) (lf 62129453998121) (lf 105564055535660) (lf 936846588155150344))) (node (node (node (lf 10671480967) (lf 134151156957244) (lf 10671480967) (lf 10671480967)) (lf 1441187618913452080) (lf 16443547861) (lf 7822320290746845429784)) (node (node (lf 1319061) (lf 1153025970023153712) (lf 1319061) (lf 1319061)) (lf 696403) (lf 3490079) (lf 7822320309438543102010)) (node (lf 8560081976655523119240) (lf 778271) (lf 837759151089598488) (lf 950360687853895722)) (node (lf 12819308695) (lf 8855486620552901755048) (lf 107214866579514) (lf 87970862825492))) (node (node (node (lf 1712305) (lf 8707628904894762926116) (lf 1712305) (lf 1712305)) (lf 55530505183301) (lf 2056379) (lf 1008893184392396830)) (node (node (lf 12953329817) (lf 114362363183164) (lf 12953329817) (lf 12953329817)) (lf 974937) (lf 3195205) (lf 8855446067257749012544)) (node (lf 12819243179) (lf 1990885) (lf 878294296917508126) (lf 1062972119417978928)) (node (lf 1515673) (lf 131957302051044) (lf 954868685058244672) (lf 1153019371074240532))) (node (node (node (lf 2080579607) (lf 1098968476816998436) (lf 2080579607) (lf 2080579607)) (lf 12101532535098123534404) (lf 141304358985967) (lf 900812289283031080)) (node (lf 15302172834) (lf 1630359) (lf 3162467) (lf 1004399483054063624)) (node (lf 16174686377) (lf 16443580645) (lf 92369915838504) (lf 936830095480487944)) (node (lf 4362575917) (lf 1974385) (lf 131954482479180) (lf 1098968479770247204)))) (node (node (node (node (lf 11342520455) (lf 1062947379332612146) (lf 11342520455) (lf 11342520455)) (lf 2089151) (lf 9445818464106941382832) (lf 864774695634173976)) (node (node (lf 7969822186296669536392) (lf 140748897353770) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12322920488879339913230) (lf 3178761) (lf 1080969471201902636)) (node (lf 57728186064937) (lf 1007643) (lf 3408255) (lf 122606552842276)) (node (lf 4094107685) (lf 16175145191) (lf 13086851116) (lf 140746615652360))) (node (node (node (lf 10671480967) (lf 114362363936836) (lf 10671480967) (lf 10671480967)) (lf 141300197744817) (lf 17248985273) (lf 1080947480969445400)) (node (node (lf 10551960982613777399830) (lf 1153051258790969392) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1728659) (lf 3326247) (lf 954865381221695546)) (node (lf 128655344099490) (lf 1826975) (lf 900827138058944536) (lf 116012436766762)) (node (lf 101167016493206) (lf 16846266603) (lf 954870335869190202) (lf 6789140490831622602772))) (node (node (node (lf 10134659219) (lf 8707655926492527198244) (lf 10134659219) (lf 10134659219)) (lf 125357748953282) (lf 16846332141) (lf 8855274911780210950174)) (node (node (lf 15101075617) (lf 130855843250236) (lf 15101075617) (lf 15101075617)) (lf 778263) (lf 3457359) (lf 8855392028460266979400)) (node (lf 16040419471) (lf 1892547) (lf 878304192522305566) (lf 1004407182856798264)) (node (lf 34638710399019) (lf 69826438291535) (lf 1080969474624847936) (lf 140747420958740))) (node (node (node (lf 1253527) (lf 9002866882067200196644) (lf 1253527) (lf 1253527)) (lf 7969930299079227113608) (lf 1148555359906676926) (lf 1080956277062205480)) (node (lf 1384615) (lf 6510288969) (lf 3211625) (lf 116009483894820)) (node (lf 16174686377) (lf 15906676933) (lf 878307491728326696) (lf 114359947821064)) (node (lf 69823350956091) (lf 1657386792662171752) (lf 1144027568137027662) (lf 792727003643379754))))))
set_option maxRecDepth 524288 in
private def p14208 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x185c4ad80ef03921c1a4adc955091603bc06f84490c2e0c044a18681066a25b43398505889e029c282851d12b525b60568457017211a41ba83d707820ca415f82b900e525ae07785770af225a603f8327013a259e00e87a492cb021c10e88fa92ab255406d895501de2586105824492ab03bc06f89550cfa0c2c22349558cea037c4b0895492c70abc154496181de250c34080df089e07fc4b08649014e141428e844709d20c1c47e867a92c3033c06f80ef12861a044b08617088e0c1c33d88fd09d2147425889510c92080403b8795107a084c339496181de037c1898446907f095441f434585fe0d1248bc4cd09a2147427984b109e2245c05f44b9868601dc27a80bf09aa12e24afc823106e069c3f540ef83a203ba4aec1ad10d1255e27681b58a2612b2077c0ef0c92071433a895703ae185c03b89430d02080419a848d0cfa0c044a98235046205a40f88673042602b422b81e9036a257428e84b10a36030c0178167017e0f6418f847292bb0c044adc4e90695255e33a80ef0c9207144a186810402037c3cc89570ce608c422780a7099a256628e850481df033c077495783e2255623284570ce51e6622b846481df19d44a886490f32250c3408201038a0cd406f857703ae185c03b830112a608c40f8867301de084c41d81ad0fd9254e26684d10a3a13cc25884f1017e0c641a34951843a138e19f808711f512261808331014e0d7405f421189120cf410884e2929f0ae4168494d810e251a4a5c2b90599252627984f08f430cf422887a086bb0d7404a4947819e23ea4a2c08504d60be24a1c0df1283114449fc48108c9245e16c8346922b01ac16447a187d211e2271c45108f5037e06f8681067a15dc2bc84510902119c23c83bd07de132206fc42909c619cc22784350cf6037c3d089150c92080c0538797127e19f248ac4350cf610a4271867301be1e8419f80a9122d037e06f864901a6245433e40df889e0cd410180a701be19f4195893f85f6145619a851481bf037c27b86750956185a282c3350a09247e19f820d010e031a28ac34709d21474282c4b10a36141204ec313013900de042803689c702b421a867b0a2a185c271842909ee19f43c5806701aa02e2255c1c90955145628a8675039210d433d85150cea247c3248201066a10a4255493d91fa08c449dc4f1127313cc26844f78672036427b44e386561e8406c867c89570adc17e807700d6025425484ab0a3a146425884e3017e0c6416445158a2a035c30b84350cf6124c33e84290eed24de18783af0895145621a867b0f42124c33e82fb123e192415b8429126a07140ec861700ee1452249c3390616124a49ac48f1267081c12249318a3a146a48fc91f1262034c33e4931923e10d433d8429122b0cac48a80cd0c2d247e057833f086a19ec21487a1122f13dc33e878b00ce02e248ac06b0f15244e27488fc921f01c405c48ff812e068404947ab827a0daa10ac215010e23fa249c0df09251e9e238851b0a3a133411847a580da00223d0c32b0f310d3e19c834e8f3319f43cbc33909ed145603585148eef0bf415b832b0eed1e5619b81fd014e02fa3bbc06b0eed124e249834e8f170adc17d87778592242447e45158592025427185190955141605f82e508e1082622c833d0912082423d44f7861612ba04ec07f01391326216843306d5130e27984b6895f12341a7449d89621474266449788b211ea24ac37507ad108e1e1813e87a303a421143bb861e0ed4224438781ee247c487418387f2060a1c2c26b0011098618282f883f3125400041df893a12ba0c1c3b907120f441a885050a2a13da093c38101e103e6126826081e3038c07840f7923607e40ee80e301ee1e6424b879712521eac0d484c281ef038c48b81f90f5603dc3cb879d03be13243c740f782621e9c1b781270f160e2c085838503f2038c0c180f707020e1c3d487a5049613243c783bb01f20d4425e851709f1132647981f903ba038c09f44c38eee018c07b83570311077e0ef87a08847018c21144bb8a2a12ea1c2c0e10f16246c093879901c6244a0fcc1f9123503d6071838501e907e60fc879701c603dc1c287ab032e1e7224bc0e30322245c3d541f9922a1e5407180f706f60e043d387a907fa24c40fc81510f3907e608581710986125c26481f90f3924c607180f7070a1eac48a87950f3a068c11387990f4306cc3d0492f877e0f041944425884a11a2260c4bb0a2a1302496c089038124ae05681e892530e14493c0e301ed2496126838704bd248e07080f89243038c1bd80f0923f02dc3bf491581c62452489c0f7070a244a48ec30505a1108e2118188825704ac48dc0e301dd03ce071838701e524661e5813e922f0e1407b491581de03dc09583850f32244e3d581a30f39244628e84b0921f1e243ce81ab0eed03ee008838b01f50f961b583e507ad00de01b80c581520312481c33b12050a1e22e845b06d50a0614382eb05012436071838701ed0f161e383c50651242e0558008921313ac483c51909c52416144828e85bf0b9416f84709207099c154490188ae11a21aec4b10a3a12a2193c1d7062602820f3c471096e13cc29041e583ce0c9c0f2435386ba0d4c1eb48ff815e031a47ec33105f60cac1a348fb8152031a47cc33106020d2a47bc32d11eb0cc41a1c301068523ce1b3835501ed) (q (ReplayFast.packedGroup 6 0x37434e8301019e193403b869b065623d427681b5075501a630f80dd0d3a0c04067864d03be005413183b102fe01a434d83070d2e0cb447a84e909d613b404c84db036a139c1f2894b059e10dc4b28927038a04ea1f2c697060e077c0bf83b10c3e165c2cd8253124a241409d8699038a25944a78383085e10fc21083e5083d139e18384e680d3187c180806884c7005430f80dd0d3a0c04067864d00ee1a7c27c830704c6096427584ed120e06d4281851d1295140e30f830109f70c1c0ef861f086a19fc04a81c504be0eb42244263860e077c30f83b5128a0a04142869904a6098c34b832d051223d427484eb0132136c14c828d07b60f34350843508a2120423144f98c3e0c0434d8069865623d427484eb1222026448380690d2a1a5c12a806b058d09ce035861e80d3005430f807703be042c2cc859504e60c3c1da8945050a0a0434c826304a602f416380310066002c034801b03f21282273c2850502251413182530d321a5c144828d05320f341ec817b083502f619980bc84b70ae412d43e5877a0f92255c33112a511c6198891686970cac3c54337866e12aa164c33b12c503ee08880fa81830cdc060425986620d2a125c24b04b10a6e199829a856f0adc16442c5856e0b121a4c33106910cd619a847081870cdc0614473866a11ca237c33508dd0a7e199829e85330ccc14c429d86660a72000c5110001126628b849883f3145c0fc44d78a2e135a190c5190641136e28c84da8997132c28344e58996140a251c4e709450d4627d8350893313e41a8432189ca0c82000c499000115e622780a70af103f607080fc868b0cc41a240bf866e02fa03dc0a9019a01ec0634475866a11d228dc3130d0102760eb809c8a2707541dd4037867e00da062c33f0189109e15e842680cb0afc032434d86720d32169c2b905a50b3e15c82ce85170944145425d849a097212fc24d04bd0a9e19d82a6827f039c09f42a586760a92154c33b05510aae19d82aa88ff0cf423f4479867a11e207bc0f70f1106260748188864f01fc19344d9867e23ea063c33f018d11ee19e847a81df034407744af88a2185a211c0e7084512b60738918872f03541a3c0090f4a01e404d41df83be09ee18580dd095d077e1a381df0c3d032e19f80ca83bf1a7406f81df0d2a006413d869f0396122c414804d0f350b8e19f8087043a251a13dc01906020cc41cb834b09da144c26c84ad04f60b8c0e5809685a301dc4b541df8d3a037c28d869b03960c3c18088f905a213d40ef89648a371a7406f81cb0a3525ae0358094868f0d1c34e49658b2e166c033806f012a01dc326833f019e00dc00440bd817a0c7414d494584ce0ab4142434386020cc404b895706850d1e4a2861f01be0d1c34a8019038a19fc1808331012212b428984ed06952516183869b0c3e071428d448980ee122233fc06700d619fa48ac30f09160ebc221451d860210a421a869b056e0cac48a4347861e071430f83010662165c2cd851b0d360ae4168806700de1a5c196834709da144c256809500ee193419f89450011146e180833111fa01ac27484ed0a3a144c28d84ad012a0b9403b864d019e253410a89650d41032601d80af04320cfc06780c8929b0cf4110894c92cb1a2c166c44f08e2021c166495b81722556037800892870cc41a34939866e01dc05f44af867212ba48fc4cd0465247622a845306d51eae28984d8896f255c04843d587aa1eaa116c4b7127208b23d5c3d306d51e8624587a08a2b14543d3c2d905ae079a340c1d7089519fe168869a858f0adc16342cd867e07ec47d425b859a096c1eb467d84ca09ea33dc0670cf30c1c16846778902111a24bc33d0902125a24dc00109ce126a23ec45708f912e619b84b88ceb01dc04a447d843611f226ec33d092d026628e84dc8123026416c809088fb0cf423e450d812a06d426742d185720b42241c4f509a608da23ec48307d211f2285c50d0a1519ce17684468c930e7c2214617867a120423d42d1886a0b4224ec1fd00ee08c424e87948af3080c0f3c33503cd15de19a87a683cf079c05f4215867e0852282c03900b9125e10b849689e3007400444df85722472262c519098913560c987e889a7135426944b18a1a137a1dbc33901a6259206fc0df0cfa12344aa40df92aa123c06f43ab80d6024a1d1c205048103be054891e81bf256c07783070cf623f4275851909b613a428e84b106560c3c33b83130c2e19d44a18681066a037c0678649040201dc3ca80bf0ce60c7422b8469079a19e412a828c81df13c430b83010cea250c340896b0c920804282867301de037c22483b70cee0e8c1d585770af202b4201c457080513ce15e83288807084c0f481eb030e1eaa1dbc955091603bc06f844912d61924278861700ee0c0433a89430d02080419a827308060d2c0b484e90a3a12c428d8795017e030c339831f005e115c109847308d20f641ba8167071e0eda278c0d512b5100e4aa848b0cfe19d44a1868101de037c224896b0c9208041ca8335069613c4279850f08060f3423484570a0a19ca4b5c0cf12b719d44a18681066a2544324820112d6185c03b895b060e19ec19588fd09d213ac28e85190962136c3ca80bf0ce60c7406f845708d20f3414886788107020c04480088a0b250c34083350a09256e33a89430d022544324820112d6) (ReplayFast.packedGroup 6 0xe8a414c95711e9209617687148fa305bc0b680de893b07c424e47bf80e602e23d1c85f098e224a3c2c8f3027d1dce12782bb05f11a2e15f868a856b0f3c200426f84de0ad230bc039020e185a03cc15702aa0702032c07900c91d8e07480e5037d185e135801286f30a1413f837901f102160e980a080bf021402f800886c30d8407280e706ce0fd40b1434781aa0d1a270c3c307ad131e0a08616861b0cf43b942b780d60c0419582b709c2244449c40d981b20c320f0c1e1098e1314261851f0ec50aa6154826f0011098615c82608eff0a2412e47738576093c18982f889c7033c271476f81b6123c4b045a18b4216bc1ed85aa8ecf0d941ac83d68ec7029c3aec2030eb70cd405fc2e5017d04e61d88138848f082c123475788ae119a399c33d0e651d4e12882bb0ea302b422b832886130c243bf474f88a20cf412882bb01520ca23a5c24d049e00a4188827e89ff093412784fe8e8304bc49042cf860e0b3a39dc3130e670aec127872980fe0be2161c1a303220b0a38cc5f90bde0954303471581fe084c0e043ad886a1e621d2c3a5075912e618b831f09711bce38c86f30e76053438a46f382861bca38cc74f0e32051c399448389061ca40a681530ead1ca638c81510e511cb61bf80f88e3f1cb43b9814d0eb51c6e1f383e306d51c1607f81be8e031d040a3876a826704cc38546f981d2039c0f640fb8e0a1c2c0a6870081c3038407d46f781ce04fc1b280088de7050438f44838ede1d3c0a7871e844b0cb423f41338ea61c3a08cc2250231047624188fc82331d9c3a8822b0ebd04561bd813301e1044e08a81130e32046437b4113823a044c37941158e961c6c08a86f8844f0bcc17a81070072004a112c2270e9e08943a54753844a1c1a1fdc32b08fd08a60088752844f089c114875c87370fec1c4c38907351d4e1c680fc8e4b0e6c27284be869f1c943b1874b022e1c6a186c30d069d1c96392875302361c62392c113023e1c92091c123023604643d1412390fa048c3c247b98f721f440d588628f7306540c987be8f370c1c21a894a8f170dd41be84428f130bfc12c418386da060a1a3c07106120b3c4a7838304be00a404dc34701351dfe03882ce8d2f060434b46a186fe0e0c2354047808e015c153469f825a246a181c303069d1a7619689428207040c1c9469b87820a2a34cc30505091936485895a8c9300e4004402b8056192228cc32b0a310346068864c8d2f036c123450181b61472251c4a30a01012e042804a8d2b0954421436386c60f5a345c0ab0d030a2c194467f815602e2326c0a9017119261d982b10501187e0a0814f029a227230bc147029222ba1aec07706ba24e22cdc3171285165e19582b68a2f051c0a688948a0f141c28b895d1195145e0cb819b10f1141e445850711c914562cb8515032e145a2ccc381124d165e41b882103261fda28bc1ad0fcd145640e819b0fd5141e0c988cc85871f4c16188c689ff0c3c1d7827c89f700bc28b444783a2111a258c09311fe025c0c781e0893709441944499840e090a0ddc0ff0a0e06ec0c28008890b072c06f447f814e080c227851488f7036c01b446f827a07aa21bc20b0485109e1d8844487db0dfc12f403787da1e5c01b44219292250a1d5c0710cf109ce22c847e806f00dc13980710cf209ca1a6c26507c90d16189834480c30cac17d825500c100fe065803f00110d161d881db08950b261f582c884e70fb434e834d0d2a0eac033869b05f60cac1a284eb120e09cc16343ef8902108203dc21d00f5061e0c3842687db035401b43ad875a0daa1ddc4b109dd0eae04e8036868f01f41a3439987de0fb4264434d806e0354014832686630fac152431b872a0a0a166c31b08dd0b1618f833485371214228821f08f5098e324891d08c90976132829a84430e6424c84fe83bf0c2c246834c811b00f402e408192120b12034c02b061e0ed44a24061858e241c2758942806f00dc03487968097020400440378d3a098c30f806111f213b40da830100d200dc00a804b0442024a01bc25d0c3e0c0403485970b360b3434d806f11f213b40da83ab006e193404680770125023630f830100c223e427681b512ca077c183808d066210d427d894a86630ed42898437124e015c09d4037806e002212ec25d059b0eac30f830103be0cac4a184eb120e0adc163842907761a54139c2550d2d098e033827304bb19e434d422180ea01dc062864c80c301a43cb806900c21a6c24d8221086e249c3f8819f105d088618381c5108e252c22481a706f2249c3f840c78706097a030c69d04c60974195861f06020cc403481df0b2e166c3bf89430f72007c27484ed126206d4049807505ca01dc32682150d16002403082cd018e088435042638d3a0cac30f83011286077c00a826304bb0b0424d806903be187c047877f00561a5434b825d107d1656144829a8a3b02b405c45199286242415b426389d6241c16382630d2d126e03483ab10490d4624d83508a2f0f64288c0ff02cd141e082892c8a0703fc09c44f9879204fa273c911085f13a412c442188a211e21f2c28905310eae0ea81de84c7094c12a8695076a0a02034c05500d105fe0fd84ae80d3187c06e869d0602033c326807703be01a40bf83070d2e0cb447a834309da06d40498067034a253c16780f7086e00ac12f417f8c3e))) (q (ReplayFast.packedGroup 6 0x464099805b0ee90b0e3cd85fa837b0cfc057849a81af1c942fd81d1091e08442ff80ef0ad2035c03f86730a8a10a40de85bb014e080c15b8492837b035c17a875281af123c0e880d70b7605e424c40d7891e0b0c174844708521c942fd820d0bfa03bc2b481bd042217fc0538203056e035c2a242c38e4a17ec10685fd05f603bc2b48801042217fc1268369000e1cec2a2806b0ea616ec0c480a704060d7416182b6841b0ce41858772837b123c0e88369000e24cc0c488030ad2083404381bc90071c942fd87970bfa0cac24781d1126616ec108847f0bfd2006247872512aa1cec388c0d70e21124e24985fc8edf0cfc043877283b307643b747ff85fe19f2362c1fd0d891f8e24788388e7f019c39f412b82561c96126879a8b370c0411884cd099e134449881b51292166c04a46a1891604aa26ac4af0cb5125637c800886e70b6c48942d18eba247a131c1d10edd092e0e482d0825b206c26a882282570c1c3cd84350d42098a088c49502220f344034111825a04ac0a5890d1059038608880e0825b04ac0a2814b092a0f34403880d0fc6042c096812f024a1df441887fb01c30e2c13a800d06e6092c07083cf0e491f8e1e684951236201a095c4950fc62024400880302a204ac3ff4809892a1f8c4948803034620221bdc37b124d201e3f187f502961faa24ac1531211104e2098494893f127c25d80e08fbf201c284c86d0fbe050c284486d900e1ffc3f1814d1005201e2cc8085810a21b44038143106521b60a88145100502163ff881502962032013c02701090b7603f891685b7080405f41e785ba0b6c0f3451f8a3e12cc22782df0f290216189808487df240c11a439987320fba3cfc8fb03e21e7a433c06b06b9218e0e38234878f0f1c145485383b625a23c7c8a104ea1e3a3efc7ff101a051c3f24729861a179225bc4b7128507be07480e703dd11de19e872882cb0394073816487e70cf423b83f28fbb10a419b44c78fba187c263888e8fbb216c43a814510a51f5e0d688628fab065c26c41a78faa06440d388648fab21ac0cd88c0837b07440de41e983d214723e1c8d311aa067c078888088f3076449a41e1889e029c10181e0888b120422284788f7723fc119442185ae10823cfc1ff04611c3e10988d488e313344ab847112620b1616b82c481a7021c0694041843a01022cbc5970eba13a2386c1c9060224641184445873211920d8c375088906760ce87b7106e06a4411419d833a1ed40d187ba833b06840d7882683331c3c38682f8832706740cc81b1035a064c3ea419d8f3e1f0c43b819d10c91f0e0ca81af10cd1e7e3de87c1032e1f0a0d8c1990fa6066c3ee4199836206ac0cc88c88083021c02080cb8152032a38ac715034a066446247158fb606343eb450f8a1e1c543e2819510d11c560d581930fad143e43c87df0332232a26bc79f04ea236225ec0f301e20dec141428f84aa0a3a02fc0b700bd092e1b880e10496135c25e45098fd6050440144d989b2219c464819f1185136626c8877031a233a26cc18b10d90c560ea8714853b0264498829c85ab0f0c1df81ea859b0cb41a4429f8a12143c04c89490692096418a82d505310a7614f829d05c20b32069c0d309b1116622c847892c30804060495d80fe075c3b147a7843e12ba2cbc0a7089e1e9c12c40c19262244406041cf81b6073a24ec1c9093902c617d859680cb02c403241bb842606ea4acc30712b1256e3ae84e911f125662478435088d112e175844a8ebb029c4988911089e1d7228cc20107b602fa23ac2fb0342068c28c431f84022562060c0c101860c7c16f40bf922224c42398475063e02fa4abc201099a134425589311292166e2cd82de92ab001c039495392521664234494788520d2a281c3b10a05251625481b5122213b44a244c39292130c4a2c8f5063224e249dc3af05011cfe17d873e925b01dc061491992760962201c1f70d45042610981090805126e15d849a8e7f10a42cb47058ed2051c39f41d380fe074c382491783a61c52032c18500c90426084816689e70dac14384f28593099c164450582ea141209ac17501fe04d237cc0ad0df124260a488028fb303fc3ec41f383e605b4119490389a225243c444cb86ba19d418c8828897f132c25f43e584ca1e24274809907c923fe21084d08f7300bc3dc48fb927623f230bc0e901ca070a114c1f11071043e087822889bf255426f40218042022430b48f381d2039c0f242c9807a0b22472c37f06fa252a466c7d10c55231e033851c84e7084c07f817702cd085e10b8272868f0c241268346845f05ac11742b582da0ad21e5c3cb05150e161278384846f05b40fb8236827b115c0f5813d07ad22be0a08878913b05ac11b4039807204040ba842302c91f6610981668f730ab448146978f7221ac46081990fb107a622b80ad040a07a43df408d855a0232169c0630311097e16984df0d2e097a44ac455027d224e05a832884c309ac130436386ae0d8a444c14d1111041600f8105026921b60c9886c91170bb40df41e980c607a20e0c107038121f61c180f88d2f0df41bf82d2892309ac14242078922081c34b4859913e22540a68858908f0cec13382608303060406d8491048d017e02f84d881030954040894287e70ca41e283f305150de6135837884b70c1412d483f89720cd20e7c1cf02fa) (q (ReplayFast.packedGroup 6 0xb4257860c805b005c01685dd002e046416080750b861d4c01889550a0100c62478710805b005c016856f00ea170c100811900621d4c160854d12aa01ac37e81f70b5100c6109873b05ba075c106875e805b0edc00b8075037a170a00bc017005a032403a894d0b9500b606b8017005a01d4126803100660f6c2e381b70b6a033c3cd848b0d2a16fa019c76f061e0cba018c0c9002d00b603a80c90b6d005e06b8017005a00c42fb80330bf2016413185d280b30f6c12683730f3617ca019c075092e16da018c0170f4e00b403a836506be0fd401885c70c1e00cc13185e080670cb4100834908e213a44b0802f0066154402c858902ea1f6202cc1cd046a05ac2d5403384261cec0eb82dd0ebe071c2c4403186ca0d7c1fa80d7005a00c402c8767065a0d2414f84e90066146415a85ae80670f94126824f0b9e0c3c01983cf006d00c6018805980b20f3c2d0405981ae0cb41a484eb09b60a24148403186ca0d7c1fa8030806723bc14f884b07fe016418d4031891e213c02a88f0805b0d941af857101ae159c03a855f005a158c018849707e900c610b857507b605dc47e84ef0a160ad42ad402d86ca0d7c2b880d700ea157c0e8820504120fd42ba83db091e090c1858244802f035c0db80170ace159414482ff0d3a13ac26d81b70aca0cb41478176802f035c03a8133040e060409c8321036e0fdc02d830100ee00b400b803304b213a40188960806717e42f7869d04ca13a44888099017a00c60178272802f01dc00b85f90bde162c1968019039a0d0a00bc077060209241ef83dd040212e412c84ab0986251427484eb09da14844b0831f09b61eac41f803300620a5c14a8319014610ec06085830b0214941108279002e0d4412b82768183073404b8235003205ac2ce402d80ee0c0404583590006173c2e98265065a1a7427484ed122202643d5817b017a00bc139857f005a03c400c867d0686047c08d878280b706dc1ac805b0b9e174c29e82ff0e7601fc0eb869d062a13b40bd857f0f5603c4089834f002a0e5433e405b864206dc1ac800300b614fc2aa8789040213a4060817b042600bc3ec852d005a14d4078816b07de22dc45a84170245016e19081b706b21cec0eb81990bf217bc3c484e901321dfc01782730b1603c40e3805a8333080403f8313049e084c06a819880b71c1c3b0805900b6044a09cc1b706d2001c2db85b50b660bfc34e84e909da24c43d581b502f61e842e583df07ba04e429c873b03ae06240e9857b038e0354383413984020bfc29383f7049201dc41f843b04f2005400c857b01fe075409c4207836e0ccc190833d040e0c342f385ef0b9e0cb416d8348861b0f9418683390ba50cf60db833c826706dc03a80d707b20ccc099833d8ace0f942b24133836e04cc2f383d900ea0c3419c82070ba50ce63c482db85b613a2099c0d7040e1c941ec81b707ee0ce419e809909d21a7447e82ff02650cf61ec81b707ee0d3409983e906e617ba19cc5cf0bb20d341dd88fc866716dc197c3e50b690c862438458861b16dc23e85f8844308841b8836d05190c2e02d88f08613231c33a42e9913622440a6885485bf07fc2cd408185f60202099c605036e17a203ac263026601d43d385e4826701d4131813305c6158a099c13300ea098c29e827b12b617720f9c0a70602139c49c41e789b207743eb81a683bb13640d181a6826709ec03a81d9026505de126879b0ad504ce2ee824d0f36176419581330ac611fc03f872880eb09ec0f981dd00ea05dc06b854d05be079c306824f05760c4c23b41e78232113c14480a706660cbc0f342df80ea17d2106c1c70b0d07ce03a817702660edc2a641dd80ea15bc0bb830b0a5501d606b81f3041a0c4c12682bb049e01d43cd856b11fa13a449881dd0ae20b7c23b857485bf07fc17441dd89160d1439d81d70aae071c3b24075841a0b0c0ee830d00ea1e5448884e911fa0d24126832d061217ca161c1fd0b2d07760fe81dd06d2001c161818903a607c42c581c7127908360bb81f30a5607f42cb87a70aa907ce4a6817701ae09343cd81330aaa15240ff88fd09d224c43b782e9061e154429f848b043a239c12a854283cf07fc28f81e7064106de15884fe82ef07cc0ff844f093a035c12682490f360b8c291856b05fa06dc2b788fd09d213b449887ab036a11cc19a82e905be0f7c1ee843b0ae20ce42b28279002a00642ab81d502ee140a0dbc1ff091a09343cd856b0116001c1068073039201ac3f081b70fb509e613287ff012e09e41b881cd04410ce6187824d049e122c1d78259050613a400a893105be025c0e2893683e712743d3824d0aea0b0c3cd83b70c1a23f427a84d303e6183c2458339061e1dba19cc24d019e1c6442141f383e607ec27141f38f4e07cc2d742e9889e0f6c23942c3849a1e6c3034119849a1e6c30140d785860ce417481190a8a035c2ea833d093a15a219ec3b7058506f622b81bc85870cf42ff81190a8a035c2ea85fd058616ec39285fb06bb07243cf42c3867a17fc08c854501ae17542fe8301049a115c0de856904020724265806b05850cf619e82e906ba1d3c2b4435d8232151406b849d0ba9046608c85fd06170ce439d42e98ea616ea08cc1190ad204ce19f873a82330c4c12683090bf623f427487330bfe035c2ea875d040216ec0eb873b0426) (ReplayFast.packedGroup 6 0x123c12340bf8a0e1cfc287406d84f601b41718657017e026e0b9803680db026c03680d50b4e16a42788326813703542d385a90626026c2d385a901aa19fc278413d8cf2017a05fc629017e12740d5868e817f1ac409e86290402072424e824b066e1a3c25481b50852115c48880bf099e119449683d9046a122c01781690d5e1f643e841ab890212bc3cc83ad03f610a419b805e827b04f402f4173844611ec0e881ab041609040b980f08357088c0f6413d8c5204f44ac8036827b0c1c2d385a9093a1a3c05686a1086a240447282130279069612581ef0cf6017a05ec301053a10ba02fc05f04f61aa202fc05f05c6195202fc7a70d5a16942d181a503b2189c15380d7040212e44a284c3015a148423983d900be23dc2748961005e07bc0e48231046a06bc0d5816901060c5410980bd123610cc43f42a7806e07b623d80d083b307b40ec803683db1e9c35680d7040207b424586ab054e037c3e88862854f0b740d241ed834a1e9c356820103ae1e6428d837705ba084c3e141a58f4e1ab434682a708fd068610988f2826704cc0a68153102904ce3f281510fe9028609980a1025d00f601e81ec80fb1a5c0d281a103161ef2012c0250921008e011807c854f0cb4195805e854b20a402d424984922342092c253002a0492147c43f0a1d08b615f828e834b067c0d24121824208b213fc36d04fd02f603c80bc80531d2c01441eb83ee07aa14fc3a508910a6622e846e8467080411940d78402035a14bc391083d04d600a8134846708cc06bc4cd01ae24444988319062e1d6a117c3f10205087e10f822e85231dec407827510250a3e05583288517236c3ce827511ad08261278251041101ce0028072830f061c1c941b186fa06c20c7c1a510ca063c3e041a5831a06943e9414991ba226c0a48872818b02cc1e2828a8097012c062428b85160982116c27504590a261e58260850f039c1438894850b0154419422d801a0dc408f84a30735043e08784bf045909e613c88e084ff0fe41c4427980aa20e2125c2fd049509be26b88e284c302cc194425d84c2097436286d884c3198c33881ff0cbd097610082030d6909664808469112a0662088c1111065095e1bf824d925e0f5a124c23b047e22a2122c083108d090e15c826104de0be2117c26504ba13ec14c422d871a0f820cec19d055107760e281dc84570bf4433422181aa25a210dc38505090866017859481ff03fc0ba8136842f13741f9821680f3093c1288078837b10d42458457037a118a0f7c1c900b502be49c81c9045900fe057821903de00fa107c57704620b9416b850c841b073444e4209854e005a103c39f083d07b600b864883d7071c11741df84020b42050c067128d01f603e80a081a3074449a40cd8eba13a412c82d905ae15e203cc2ab002d017e02f86d1019a01e202fc1df0cda17cc2f880d1041e017a0f3c967064d077e06d87a70dd2033435f8203091e082c41e40cd819a077c36840cd819a11e40f480cd83be036c36840798d7e07c406686e900f2253433640cd819a1afc0efc079019219b2066c0790cda07fc13d86e503be0334386863c83bf01e44a8866c80f309ec37287a70dd2079c13d86e50f4e1ba40ef86e7080608040568457042607ac351816d046622ac03c81ed09a101e603f81d700f107b6261863c83bf09ec37287a70dd2077c0f3c2c30d7d077e3d386e90402122c35181f70e1d076e07480e30325074e264846a836f0c0425b41a785d2069c0db8872805300a41888397068e0de20dec79b122a0fb20d3c147034d06e622b81ec836f0ba40a1885c834f226c0a088ac834721640d188af1165068e28b814310c106761278251054a005a0ccc4c7033206740a1815110ad067642f814b10a10666263861f02a61e8a0cac24f04a2005c15783308313108c44a8466830f0bac221417788a610c4232417187d6005c38d4163921a24a44a5411b8e2a046c3e24139873e1322096c0ad03d5036618180d900e503c609680f1025e0f4409940f181e204b60968139103a067c0d187e701ea208209cc18d0322062c41b80f50fd504b6411881b025a065c07a8826826704cc41187eb034a1eda099c1330fd206ac3da4133833e06843d9412f92be04bc0d681a30fd104be413819f0fed03c607880f5033903c6169835701e104ae043821d007d0496187827e824703940738162823721bc0c78868821b10fc41c40fd8fd6063440e409f889e07fc118857708421342018c739064a0c8c09181eb03da06e40d9872f01fa1cc439b822b021a046c38985990e8a054404f81150e860ff41c58030813f1cdc15c82bf013e01cc0d086fa813f0bc4173809f016e0282091c2bd057e062439a87390572062c0ca81230e6e1bec0ed80728247046c389819701ea1d1a07ec11b0e2624a4091811b0e261d1c095810b024a04bc397874306de24343a1838b0dea004439e8275073a13f425d80fc8257046c48d87128247046c34f87128237046c0d6873882371d1c08d8737087e1d2208fc00f0035046e0cf8738823304640d384d882331f540f3411384ea1ea2084c0ed0d11035e10084708183122c0954081865a020205ec165021101d618084ca80b70c0433a401f803e141202cc45b030d00ce396869907d900c60b884c1124500b615981de802f09ec00b80750b8600b4306821b002e)))) (q (q (ReplayFast.packedGroup 6 0x1824202840f02ca010c09b408581ce038c0d1800080db038c0738065010202dc05a806d0109024607180e9114e216c0cd88b0810b038c07485148103038c0738065010211840ed408181c603a4287407d81c603a403e818e80ff0724038c95d0a9501b600280b908c20362032c1990001001e03680e701c603a40328169047e08e40388007033e062c43440658002039c07181990346038c074823b00c901c600080e701c603a443c88cb113e068c0c6814104720922036c18101ce12bc00080e301ca05e41b0816102460a8c0d3406588c2046202fc4cf036a1334498891112720b1433a405981aa011e0018852808b0f4421282d2802f000c1104007800221bc12481471131000e128824f002e011c00181950ecd000e00b833b04a20aec0038003008a1d4437b40458002021402a8045041100de0a98860806b062c0c88836802b075402c4001802a000401b8035092e18b201ac035006e035422b851d015a243c02f807100d900de03f8037006b00542d785ad01aa079c01a403780fe084401b859300fe114401b858f088900de01b80d503e2019203fc01500021e9c316407180ce0d2c214893e80cb120441c405b80ca125201ac01500020274316400180020054036805b0d4a23dc27681b500e2017c00a80c90cb6092c01a803680e3005400080c90cb601b435288f709da06d427584db065a16b42d78307006a00dc0f78067059e253c12980c7048a24143534035839e121401a405b892e000201ac0db01de01b418080150cb61a9447b84ed036a0c22000c09b0392000403881f1046213444a488f900d90006038806d06020054349805b00ee12ac00080df039a08d43e887a10d210006036805b002a1a4c0388001122213a447e805f001710d44a04001821601b403b8301095625142c8858d002a1a4c49c80c306320c7405280a3128613a404c81c9012a025c11a800b001e05a400081f9094e128408f821f006901c603881fd002a05fc349407183f6138c00a84d480b7192c00a894d0d2500f633d80748033080400c402781ae08041184015802a009c09e402188ae10d43cd84690a260fb200cc1c900e9005605b802700be0b8c00a80210ab6156400c4021804e017c00a82ed02c6008401e801900da164c112859e807b009c02f80e90a2a0b2c3cd4021815a008407480e70371008600a806d00420cb42cf80828043009c02f8071002a008417b806700da23d427681b500b607140418251002e011c0f783a3006d0086013805f0a6a14c400cc0890c9900560108019004e017c0388015007a0714013805f00da07440ea803701ae08d411881f1119a06f430e403d804e017c183816301010056010801900ce01b4180807700ea25140498015038a009c02f81c9039600dc06f817d086e00f41838162807b04bc21e813a8043006403f802700be01c4171806d0c22156c180864d0042250c27484ed126206d401e844d12a60244097851503661fb441581ad10750246013843500bd020621a812e807b01b4171802700be01c4308830100ce0cd41728307012a058c0e281c9039600dc06f817d02090086171806d065a194200cc2e30102024401b802700be01c430881c90ab607ec03f803d00ce01b41a0864d020e0084328864f065a06dc00a8019044e004c06f82eb02ea007c28881630486102c09b409185c6009c02f8071010218442ad807f00ce0244326806d05c6194419681cf01be072c0db80190042193a048c02700be0b8c040855b03f601fc01e81790c9a041c0b084f902cd02061008173006d01fe17180e901ce156403f820303f6024201ec2e3007a07ec04080e901ce1564101809183ca163a01ec02700be01bc03f803c8103009c02f806f007901fe013805f00e2019c171806d0a6215644a2805b038a1d8a03cc4350f3602a419f82b9075a24042458256804f01b403c8027015a0204160851d00ce0d2c21489010b321efc031851480f3009c040806d08ae254c0eb80a0804f02c403c8263006e01b4040807f0f3e071c01380de80f302c403c8263006e01b4048808112a102c603c808112a2192a03cc06d04c600dc195847f0162163c17d837307b2250c2748961005e01e427681b5034a18740eb8220816302c4214811680b30164412829e822f02b403680810582115c4a980a10a2a075c0c287be816301b417d832b128613ac4838081118e02c2040c0d500da0cac1318037019e020423f809186ba1842040c06d04c6033c04082fb0656250c27681b5006e192c125861c8103033c03682fb0656250c2748263006e0244040812504020dcc4b083d9005e082c31285190c56084c158817b075e09cc20d88b511d2037c093811710f5049603682fb0656250c277850b04c600dc308865300d60d2c2148901122a144c1e6865907b61f442004081812201b4092806d05f60cac4a184ed0f5613ac26d84e904c600dc1b989610416188429785330c4a188c132829504aa020413b828d0856060a048c06d04c600dc04881d90402082c310862300c202040d781a91279082e0368263006e07b617d832b128613b40da824a83b301b4092c64f0c2201ac0308650812301b417d832b128613b40da84eb120e13a41318037055a099c0ec861100d607241638125012107661b9896107b21ee20d5c32b11ea13b40da806b00b611d43f1417382f2) (q (ReplayFast.packedGroup 6 0x11201fc0e301ce0192005c09500de05440a688868007115c0eb803f0016000a05ac457112902c61e483bd00c902a648682ef05ce02a414183b5097902a617782e7022a014413e407785021cb4019826b00ed029e395814d0eb1008e00583130045028e402882f028e1fc204fc7f1108a054c417408585e20bbc15f8084812f052404b814b02a6215204bc8a5028e221a03dc09701060e7c1f3807b030d025e2168433010e05c4103408388ca020c235404b87961a6c032403b8076012a01ec451090200f2044c6790db900fe0448096803b035400e803f001602e2041c453010502660ff844f039201ac0f8820e810f020c021846680c301843c940858026002203dc38f052d01c603887170e4e054438e407180e205340a9875480e31db40a7874c80df22f40a9885c80c305343c34047829a220a020c2a1078d00860108647090211442a7803d80e21192010c047007a010430a8061004218d2023c061014a18d201ec631008218543ae84e9007a23f403d404180820324318404180c218d422781ff0c7e011c16684e9013224c4043833505c2010410e86410432032a023c3b7008d0186030848f013e18c2030c0ad091e1e643ab843307ae081416a4021840211b40108047091a1c3a01ec0170c8601842368017007a008430a40618142011a01ec0170152153c33c806f010900860538021007a028c36a832b00d61b4c1a582a500c210a40e586cd0a261a1a051c1c903da02bc377403d804200f40538005002e18d432380d7040200040fb81eb0146186c0e28072804300f40538017016218d432380d70402008430d81eb000102c601e80a701621b4c33c832d00ce0a9401081cb0d0d02c60e480b10dd619e41968067054902c60e480af81ae08040528230807b029c05d801704ba02bc05886b50c62072401e40b1814e02c424e83010db21d7421740b1802e029c31a82c30c8d02be05780b10c8e0fec32140b1893a1b641fd86d4815f1ad436081ed0c61029e00b80a712b2036c05786c1035618c2057c00103ea036c3f140a7802e256406d81e8814b07dc00040a3846224f406b86ee8143123421a879b08ca11ac22a825b07d901ee13d80478c12011c03d80a30002028422b875701a204b42cc823d0345028603d80a0814706243ab879906a60d8c1e1837d005d0286361809f800207d413c407b891e011e00082e30cde1b5c30480470c8a1274361809f00f60c5204fc2e30cde1b5c0fb80470c8a12743618213015a1a24084820d099e06d412586ed0572246c4388201042e1bc2023c6d703ee182406a804703ae1a24084891b038e21aa04dc03b019e012a00bc1d712ba005a04bc213038100c601880970286050438e40978e9a051c38b409591ba21cc0a788ac80b704cc41987eb029e2032001c00300b5005600180148127000c143404b8006012a048c00303a5022e0018138810b000c095408380060f5203fc00309bd01f600184f280f7000c041407780061932039c003037501c600183988087000c48e403f8006242a017c00306d5002600180088017000c3d240078e421c8c1944005800e002c00281a10b610016005800701ca03a40028561010e00ba002c0050016001c4ae853b060203940748077014e010c49c84b3096a13140da803f038a072c445857d00e219dc2148435056e175a038c0e30bc6113c09a84b0807f010c05384890456019c01f404383f6080c25785e2805f08740e1400b8086022c00580e301d2122c017807e8087010c171895d0a51010e0178043000a002c24581a101c603a42de88fd09d6241c05f4043801607c40fe848b005e001402180e301d2046c0e2895d127a151a021c95d00e500be005848b01c603a421a85068017002c0f8802f01c603a40218515021a208a021c0e301d201c405b850f087e010a038c0b703b500be0e28043016e038c07480fc801700bc3d38005001606842e4855d01ae01b40e4895d0a6d01b611b8000805f01b43d381a10b92002c002802f00f614da017c087043a010406585b9005e0f6c05e406d80da071407280e9010e06fa036c7a7000a01b403d81ff089e07c404f893d046215dc19684cf09a20b9416b81b5129201c433c8067012a1502038c8f90a8d01b603681f1010e185c0fd870c801706842e2400580fa01c4002848101c603a4045800b00ff01cc287407d85360012021c0e301d201f2002c007000a010c0d0807e80fb01f434b407f8b620d9c071835b02f605d42e8800107ae177c2be81f501da0f3c43a403f8cf2175a002c005076e00fc03f84f70a5101fe07180e9011612342878507086a01ca01fc07f007e010c0b480850392038c074823500be019c0c9828f0d2d0216021800500fe13dc0b481a10a6e02060f881de80ff001c01f800500860edc2b9807f0342172203fc5e302d207c405380af00db25742a9403f800a001c07380e903f6079401f85e30b9207f40698572807f039c074800503f60794003803f0b62080c1db8560807f039c07481fb03ca08040ff83b70ab900160018007000a176c305806d040207fc2b685c1010e115c01f406d800e176c305806d03e206842e0406d80da113422786f90b8101b603f895d0a96083c033806b0cf21802021c06d01ce038c0408065000e176c07380e301ca03a405a81b90b8207c40428461012200040b5816d0b0a) (ReplayFast.packedGroup 6 0xd401f80b1027e057c02e82c907ce0f2c0178019074e024c062402f815a00bc1c1807c8057009c01a890d005500e63c881450f1900ae00c802b1241009e01a800b124a009c470403580aa0032018c37b0015009e1fb801b003e00fc013841708120ea41d088ad0086051444d801f0ed61da40058129012a0a4c1e58261105d009e00c804900aa1034037401b80360134028882e8037008c0138001003600d428480650de600c4059892f000a00e201ac12701e6044402a80188037008c013801b123600d200dc0e70786108c01c87090e1600ec20a804906a61d4400d804100dd00ee00c807707d900e605b8055003200cc1f6872d04d2030c12f40358002016c05b8055003219e443e8258804f00044908027005b0004490802d087a0962016c40f06ea1382013c50900ca1bcc01880b3081e0dd4126402380a6015c417400786fe001c1eb40158106005200ec00d00010066140828b0005005e207808a801b003402d401584de1054145400384f600543d380170d7a032433585ed0006017c36d832d012218ec0f680450dc1005e3d38015002e0b8c3354017800609ec02f81fd0f4e00542f6809103e618ea00ac02d002a1e5c02f4015802a23e400b8003002a13d42698086802f000c00a8019002e1aec04c81c903e21b7c33d82de802f000c016848b014a20e200ac003003200b400a80170c5e00842458228802b00540168005003a00ec309401d805a007200ac00300320054002802701b207c40b7862f00b21a0a00ac003003200540f884750c5e0eac35b4015800a006401681c501e2008c31783fb03c2005401a40238046027200cc003000a01ec01c805f007a01ac00c861300ce07140e380730c31019e06b806d0041006600181c9003200e402f80890001006601e80030072017c016851d00ce01ec00c8668807b00b410a40398f2e00b6001802d007a01ec03c80cf0cd100b603a80030072072401680af00bd00b604d8039000608040168457091a028423287dd0dbd01d60018039093a072410080dd00be01d40f680670cf21ada01cc003007a01e4002803900be020400b862f00420fec06086368137000c01e807982da000201ec0dd000600f402f8233014a000a01ec27b007a01ac03c805f0136033c309409b8002000c0e48089800608dc268894911f101e606e8003007a017c04081c901b201ec334800100f207dc08e86de810301ac03d8020807b033c01e83ab000600f427b805f0102036411984f700be022406686b6811313dc23a805e8103000c01e84f700be19740ff83ab0cca0bec19581f10f7500f601e865d0c26000c0ff844f03e2072404c820f0cf6199201ec003007a18bc06e805f0392036201ec081000500e60168038802b10d431b400385c6098c330803d0d9e0224131827b00be1b24195847f0d66098c10980ad053209ec02f86c906561734001863301721ddc152842903960054342408984c609ec02f85cd068e18cc363832d008b10d433c879b00ce24941f682a5008a077201ec2630b9a00f200ec005003901ae0d0800280bf098c365806b0d72029c02f80c90ccd01ae2f5806b0136199a035c2630d9601ac2f5809080d7127431c405f80d6017c31c406b8bd6000a02fc6e3000208040e481f70462017c033806b0111029e2f5803c8123035400ec01d064d021e0e4806c8107103c20888e080f7122c03d891b000205ec069407b810e0014041840702f601ea043c08307c60f9c002809081070ec40bd80050832020c225842703620ec41e9842d01a1020e1d8808708820bac08180050105021e0bd83b108321e2c221800501b60f4c216808701a2029c13882f30d16002206dc17b0762106422f844281b3080406b823481a7028c01bc0d9006e034c43c4037806e222206cc8b3006e22fa069c14f003d032e03280710906034a05ec0bd003e1f240a287cc817f225c0a288a8817b02fc05e403782a200da055c8db1146051c44240a784da08ba051c08b0346108c38f80a30156107c1f580a6805f02dc01781928157028c0d184230e3e0abc053c3cb0ea1022e0d184230786039c04587988147029c3b8409591be0ee43ce88df111a043c456403989ee0082017c26103c6025200fc28511b9006e1bf802f07ae03e420a817680230f5c007c3c30002003c00380570a120d9c00880ab001202b41de8039024d0046003800107860d5402b8011125e249c3794011800e0d9c024805100ae00041e182bf010a00c40048101024d003e02a800780020f0c1aa8927014602cc1e083c3077e001c3828701125d003648d810b121a0dec3ef800d105e20b4418804900a201bc3be815d00221fea006c7df0f0a166449480d91236042c486837b01c6032c4078813102a007c02480510f5a1dec148800f001a038400d87f9094a0574272827f102d007e00f8009032e061440540cb8fbe1e142cc892901b2246c085890d06f6038c0a888411092032c00f8009032e061440f40cb82a2012402887b10f02004409080cb02ba212a06cc837109a054440c40d3812a016a068c171020600ba065c7fd02a21fe2063c0fb11261bfc381814d0e11030e2188439005d02fe0a8814b0f8d02f63e581430f9d02ee46d83fd115902e6364806b0c6500460088275001a127c00d4095895a2254130406f905a20d43be8831101a04843d740459202))) (q (ReplayFast.packedGroup 4 0x7c00a800f00f60f5c1bf83750b32001c00480030522008c0a680248013007c0038013084602d428e8599011a0022012c77904ea1fba00fc599000e014400f882e80471fcc0a68812804322140a688ba803f1fc40a6881080271664003850880130f2c063400780ae001c05a800908d2008c029809e8013013c02b8007084602d40ab892b02aa0f0c0ac815b01ce02b402980850a3a018c004819d0d020bd41798012800f015c0bd804f003e003c2098011000e0e04010401f809e015c04b8025003e009a010c01501560a04014401f8042000c492801e80530e1c00182750f1e051c441401f803e0052013c8a311da052c46d40258e82025a011c17501e900863a0890d0501007600e88ec803f1e3c0a5801d822623aa00dc4351201006645c8275117500560118019002a0dfc00883ed0e5a0c1400285990146103c00d841508c2009403f40158032005413c801b00220dd41c080fe802b006400a8003056224ea00cc01d006a002c492837b0031007601a827900361dac034803f006a009c13c80290056008400d802f0152007405b803b003e02d4144401f803e00e405e808f017d00ee4868131003100be0388065009602d4130805a805700d400f827900360ed405d4027806a009c015841d08360ecc00d402b805601942418071004e) (q (ReplayFast.packedGroup 2 0x2402680550016001c2cc801500420a040018015001a003c0238018801f018400a400d84ea0e1a005c00f001a000c004800700aa013400a800b01d6243407b801902a20072007c009000e0154018400d801a001c1bd8065006e0ed4016400d8012001c02a804d0502243412c80cb003621f2004c007001a) (ReplayFast.packedGroup 1 0x2002c2cc80030016001c1ba80170021000e005800900aa013400183ed0e5a0dfc01982f304ce09a400283050086086c34d822c8007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14208 : (runProg 6 (evenMask 217) (s14208,get4 s14208 0) p14208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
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
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h40 h64 h70 h72 h78 h87 h90 h91 h94 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u8 := (R u72 Z353 72)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s14208 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z7322 u16 16),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1582,(R (R Z2864 u40 40) u64 64),Z4674⟩,⟨⟨(R u107 Z551 107),(R Z7467 u64 64),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1886,(R u126 (R u124 Z3291 124) 126),(R Z5326 u86 86)⟩,⟨(R u87 Z968 87),(R u43 Z2249 43),Z3799,(R Z6236 u16 16)⟩,⟨(R u72 Z1247 72),(R u113 Z2555 113),Z4280,(R Z6775 u16 16)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z7351 u16 16),(R u72 Z174 72),(R u72 Z174 72)⟩,(R u91 Z1617 91),Z2892,(R Z4957 u86 86)⟩,⟨⟨Z616,(R Z7612 u40 40),Z616,Z616⟩,Z2025,Z3352,(R Z5472 u86 86)⟩,⟨Z1008,(R u45 Z2312 45),Z3885,(R Z6326 u40 40)⟩,⟨(R u26 Z1319 26),Z2661,(R Z4344 u86 86),(R Z6857 u40 40)⟩⟩,⟨⟨⟨(R u87 Z346 87),(R Z7379 u16 16),(R u87 Z346 87),(R u87 Z346 87)⟩,(R Z1672 u94 94),(R u124 Z3094 124),Z5038⟩,⟨⟨(R Z748 u16 16),(R Z7688 u94 94),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2155,Z3545,Z5739⟩,⟨Z1096,Z2435,(R Z4090 u102 102),(R Z6428 u40 40)⟩,⟨(R (R u91 Z1411 91) u123 123),(R u113 Z2713 113),Z4534,(R Z7193 u94 94)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z7433 u64 64),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1782 u66 66) u102 102),(R u126 Z3195 126),Z5268⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z7786 u40 40) u64 64) u94 94),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u43 Z2222 43),Z3707,Z5806⟩,⟨(R u87 Z1195 87),(R u113 Z2514 113),Z4214,(R Z6548 u40 40)⟩,⟨Z1489,(R Z2810 u23 23),Z4576,(R Z7271 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z7330 u16 16),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1602,Z2871,Z4694⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z7485 u64 64),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,(R u45 Z1892 45),(R u124 Z3297 124),Z5408⟩,⟨(R u91 (R u87 Z980 87) 91),(R u107 Z2272 107),Z3826,(R (R Z6258 u16 16) u94 94)⟩,⟨(R Z1305 u90 90),(R u49 Z2576 49),Z4300,(R Z6787 u40 40)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z7361 u16 16) u64 64),(R u72 Z185 72),(R u72 Z185 72)⟩,Z1630,Z2946,(R Z4961 u86 86)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z7643 u94 94),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,Z2047,Z3432,(R Z5494 u86 86)⟩,⟨Z1019,(R (R u109 Z2328 109) u110 110),Z4054,Z6336⟩,⟨(R u26 Z1323 26),Z2667,(R Z4352 u86 86),(R Z6870 u40 40)⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),(R Z7388 u16 16),(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,Z1678,(R u124 (R Z3102 u123 123) 124),(R Z5193 u86 86)⟩,⟨⟨Z774,(R Z7703 u94 94),Z774,Z774⟩,Z2178,Z3599,Z5755⟩,⟨Z1102,(R (R (R Z2459 u16 16) u40 40) u64 64),Z4100,(R Z6446 u64 64)⟩,⟨(R u26 Z1425 26),(R u113 Z2720 113),Z4550,(R Z7218 u94 94)⟩⟩,⟨⟨⟨Z463,(R Z7443 u64 64),Z463,Z463⟩,(R u107 Z1818 107),(R u126 (R (R Z3209 u94 94) u110 110) 126),Z5281⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7803 u40 40),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u107 Z2227 107),Z3758,(R Z5827 u102 102)⟩,⟨Z1201,(R u113 Z2518 113),Z4228,(R (R Z6578 u40 40) u94 94)⟩,⟨(R Z1515 u94 94),(R u87 Z2822 87),Z4600,(R Z7297 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z7337 u16 16) u40 40),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u87 Z1607 87),Z2878,(R Z4922 u86 86)⟩,⟨⟨(R Z586 u16 16),(R Z7572 u40 40),(R Z586 u16 16),(R Z586 u16 16)⟩,(R (R Z1967 u6 6) u40 40),(R u126 Z3305 126),(R Z5460 u86 86)⟩,⟨Z999,(R u107 Z2277 107),Z3854,(R (R Z6292 u16 16) u64 64)⟩,⟨(R u26 Z1311 26),(R u113 Z2614 113),(R Z4327 u86 86),(R Z6820 u94 94)⟩⟩,⟨⟨⟨Z315,(R (R Z7365 u16 16) u94 94),Z315,Z315⟩,(R (R Z1648 u16 16) u64 64),(R u126 Z2978 126),Z5008⟩,⟨⟨(R u109 Z663 109),(R Z7658 u94 94),(R u109 Z663 109),(R u109 Z663 109)⟩,(R u72 Z2094 72),Z3460,(R Z5502 u86 86)⟩,⟨Z1030,(R u45 (R u43 Z2383 43) 45),(R Z4062 u86 86),Z6402⟩,⟨(R u26 Z1327 26),(R u124 Z2672 124),Z4514,(R Z7064 u16 16)⟩⟩,⟨⟨⟨(R u72 (R u70 Z392 70) 72),Z7411,(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,(R u113 (R u65 Z1723 65) 113),(R u126 (R u109 Z3134 109) 126),(R (R Z5214 u86 86) u102 102)⟩,⟨⟨(R u78 Z806 78),(R (R Z7740 u64 64) u94 94),(R u78 Z806 78),(R u78 Z806 78)⟩,(R Z2204 u110 110),Z3618,(R Z5762 u102 102)⟩,⟨Z1110,(R u49 Z2505 49),Z4108,Z6464⟩,⟨(R u124 (R u91 Z1446 91) 124),(R Z2756 u62 62),(R Z4558 u102 102),Z7238⟩⟩,⟨⟨⟨(R u78 Z498 78),(R Z7453 u94 94),(R u78 Z498 78),(R u78 Z498 78)⟩,(R u107 Z1830 107),(R Z3234 u64 64),Z5309⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R (R Z7841 u40 40) u64 64),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,(R u107 Z2234 107),Z3762,Z5865⟩,⟨(R Z1223 u23 23),(R u49 Z2525 49),Z4240,(R (R Z6598 u64 64) u94 94)⟩,⟨(R u26 Z1520 26),(R u87 Z2832 87),(R Z4626 u102 102),(R (R Z7301 u16 16) u40 40)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z7341 u16 16),Z161,Z161⟩,(R u87 Z1612 87),Z2888,Z4943⟩,⟨⟨(R Z591 u16 16),(R Z7596 u64 64),(R Z591 u16 16),(R Z591 u16 16)⟩,(R Z2017 u40 40),Z3321,(R Z5466 u86 86)⟩,⟨Z1003,(R u45 Z2301 45),Z3875,Z6304⟩,⟨(R u26 Z1315 26),(R Z2650 u60 60),(R Z4331 u86 86),(R Z6842 u40 40)⟩⟩,⟨⟨⟨(R u87 (R u72 Z332 72) 87),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,Z1656,(R u126 Z2989 126),Z5024⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R Z7667 u40 40),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,(R u109 (R u107 Z2129 107) 109),Z3467,Z5720⟩,⟨Z1040,(R u109 (R u107 Z2409 107) 109),Z4080,(R Z6414 u94 94)⟩,⟨(R u91 Z1397 91),(R u49 Z2682 49),Z4526,(R (R Z7182 u16 16) u40 40)⟩⟩,⟨⟨⟨(R u72 Z397 72),(R Z7422 u64 64),(R u72 Z397 72),(R u72 Z397 72)⟩,Z1754,(R u109 Z3147 109),(R Z5218 u86 86)⟩,⟨⟨(R u78 Z816 78),(R (R Z7781 u64 64) u94 94),(R u78 Z816 78),(R u78 Z816 78)⟩,(R u43 Z2214 43),Z3654,Z5785⟩,⟨(R u87 Z1177 87),(R u113 Z2509 113),(R Z4194 u86 86),(R Z6490 u64 64)⟩,⟨(R u124 Z1458 124),Z2787,Z4568,(R Z7248 u94 94)⟩⟩,⟨⟨⟨(R u107 Z542 107),(R (R Z7460 u64 64) u94 94),(R u107 Z542 107),(R u107 Z542 107)⟩,(R Z1859 u40 40),(R Z3258 u123 123),(R (R Z5319 u86 86) u102 102)⟩,⟨(R (R Z958 u23 23) u27 27),(R (R u107 Z2241 107) u123 123),Z3767,Z5992⟩,⟨(R u87 (R u72 Z1235 72) 87),(R u113 Z2551 113),(R Z4256 u86 86),(R Z6764 u16 16)⟩,⟨(R (R Z1543 u14 14) u62 62),Z2841,(R Z4648 u102 102),(R Z7308 u16 16)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7323 u16 16) u94 94),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1588,(R (R Z2866 u40 40) u64 64),Z4676⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z7468 u40 40),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,Z1887,(R u126 Z3292 126),Z5364⟩,⟨(R u87 Z969 87),(R u107 Z2269 107),Z3800,(R Z6246 u16 16)⟩,⟨(R u26 Z1261 26),(R u113 Z2556 113),(R Z4284 u102 102),Z6781⟩⟩,⟨⟨⟨Z175,(R (R Z7353 u16 16) u94 94),Z175,Z175⟩,Z1625,(R u113 Z2928 113),(R (R Z4958 u86 86) u102 102)⟩,⟨⟨(R u45 Z631 45),(R Z7618 u40 40),(R u45 Z631 45),(R u45 Z631 45)⟩,Z2032,Z3357,(R (R Z5482 u86 86) u102 102)⟩,⟨Z1009,(R u109 Z2323 109),Z3906,(R Z6328 u40 40)⟩,⟨(R u26 Z1320 26),(R u124 Z2662 124),(R Z4346 u86 86),Z6858⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),(R (R Z7382 u16 16) u64 64),(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,(R Z1673 u94 94),(R u124 (R Z3099 u123 123) 124),Z5043⟩,⟨⟨(R Z749 u16 16),Z7695,(R Z749 u16 16),(R Z749 u16 16)⟩,Z2175,Z3546,Z5743⟩,⟨Z1097,(R (R Z2456 u40 40) u64 64),(R Z4092 u102 102),Z6430⟩,⟨(R (R u91 Z1412 91) u123 123),(R u113 Z2714 113),Z4536,Z7200⟩⟩,⟨⟨⟨(R u65 Z440 65),Z7434,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1784,(R u126 (R Z3205 u110 110) 126),Z5273⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7790 u64 64) u94 94),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u43 Z2223 43),Z3708,Z5810⟩,⟨(R u87 Z1196 87),(R u113 Z2515 113),Z4216,Z6552⟩,⟨Z1510,(R u87 Z2817 87),Z4586,(R Z7294 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7332 u16 16),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u91 (R u87 Z1603 87) 91),Z2872,Z4706⟩,⟨⟨Z565,(R Z7488 u64 64),Z565,Z565⟩,(R (R Z1939 u69 69) u102 102),(R u126 (R u124 Z3301 124) 126),(R Z5454 u86 86)⟩,⟨Z989,(R u124 (R u107 Z2274 107) 124),Z3829,(R (R Z6260 u16 16) u94 94)⟩,⟨(R u26 Z1308 26),(R u49 Z2579 49),Z4312,(R Z6800 u40 40)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z7362 u16 16) u94 94),(R u72 Z186 72),(R u72 Z186 72)⟩,Z1636,(R u26 Z2956 26),(R Z4962 u86 86)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z7652 u94 94),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,Z2048,Z3433,(R Z5495 u86 86)⟩,⟨Z1026,(R u45 Z2330 45),Z4056,(R Z6346 u64 64)⟩,⟨(R u26 Z1324 26),(R u124 Z2668 124),(R Z4356 u86 86),(R Z6872 u40 40)⟩⟩,⟨⟨⟨(R u72 Z386 72),(R Z7392 u16 16),(R u72 Z386 72),(R u72 Z386 72)⟩,(R u49 (R u1 Z1688 1) 49),(R u124 (R Z3103 u123 123) 124),(R Z5211 u86 86)⟩,⟨⟨Z776,(R (R Z7704 u64 64) u94 94),Z776,Z776⟩,Z2201,Z3613,Z5756⟩,⟨Z1104,(R (R (R Z2460 u16 16) u40 40) u64 64),Z4102,Z6456⟩,⟨(R u26 Z1427 26),(R u113 Z2726 113),Z4552,Z7223⟩⟩,⟨⟨⟨(R u26 Z475 26),(R Z7444 u94 94),(R u26 Z475 26),(R u26 Z475 26)⟩,(R u107 Z1819 107),(R u126 (R (R Z3210 u94 94) u110 110) 126),Z5284⟩,⟨⟨Z883,(R Z7819 u40 40),Z883,Z883⟩,(R u107 Z2228 107),Z3759,(R Z5834 u102 102)⟩,⟨Z1212,(R u113 Z2521 113),Z4232,(R (R Z6580 u40 40) u94 94)⟩,⟨(R Z1516 u94 94),(R u87 Z2823 87),Z4602,(R (R Z7298 u16 16) u94 94)⟩⟩⟩,⟨⟨⟨⟨Z139,(R Z7338 u16 16),Z139,Z139⟩,(R u91 (R u87 Z1609 87) 91),Z2879,Z4928⟩,⟨⟨(R Z587 u16 16),Z7574,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1996,(R u124 Z3309 124),(R Z5463 u86 86)⟩,⟨Z1000,(R u124 (R u107 Z2278 107) 124),Z3861,Z6298⟩,⟨(R u26 Z1312 26),(R Z2626 u123 123),(R Z4328 u86 86),Z6822⟩⟩,⟨⟨⟨Z318,(R (R Z7366 u16 16) u94 94),Z318,Z318⟩,(R (R Z1649 u16 16) u64 64),(R u126 (R u124 Z2983 124) 126),Z5012⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R (R Z7659 u64 64) u94 94),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,(R u72 Z2095 72),Z3462,Z5708⟩,⟨Z1031,(R u45 (R u43 Z2393 43) 45),(R Z4063 u86 86),Z6404⟩,⟨(R u91 Z1387 91),Z2673,Z4516,(R Z7173 u16 16)⟩⟩,⟨⟨⟨(R u72 (R u70 Z393 70) 72),(R Z7414 u94 94),(R u72 (R u70 Z393 70) 72),(R u72 (R u70 Z393 70) 72)⟩,Z1731,(R u126 (R u109 Z3137 109) 126),(R Z5215 u86 86)⟩,⟨⟨(R u78 Z807 78),(R Z7747 u64 64),(R u78 Z807 78),(R u78 Z807 78)⟩,(R Z2206 u110 110),Z3619,(R Z5764 u102 102)⟩,⟨Z1113,(R u113 Z2506 113),Z4118,Z6476⟩,⟨(R u91 Z1447 91),(R u126 Z2762 126),(R Z4560 u102 102),(R Z7239 u94 94)⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u90 90),(R (R Z7455 u40 40) u94 94),(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,Z1837,(R Z3235 u64 64),(R Z5316 u86 86)⟩,⟨(R (R Z932 u66 66) u86 86),(R u107 Z2235 107),Z3763,Z5972⟩,⟨(R u87 Z1232 87),(R u49 Z2528 49),Z4250,(R (R Z6600 u64 64) u94 94)⟩,⟨Z1521,(R u87 Z2833 87),(R Z4628 u102 102),(R Z7302 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u8 8),(R Z7343 u16 16),(R Z164 u8 8),(R Z164 u8 8)⟩,(R u87 Z1613 87),Z2889,Z4948⟩,⟨⟨Z613,(R (R Z7599 u40 40) u94 94),Z613,Z613⟩,(R Z2018 u40 40),Z3325,(R Z5467 u86 86)⟩,⟨Z1004,(R u45 Z2309 45),Z3880,Z6312⟩,⟨(R u26 Z1316 26),Z2651,(R Z4332 u86 86),(R Z6847 u64 64)⟩⟩,⟨⟨⟨(R u87 (R u72 Z334 72) 87),(R Z7375 u16 16),(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,Z1658,(R u43 Z3011 43),Z5028⟩,⟨⟨Z724,(R Z7673 u40 40),Z724,Z724⟩,(R u109 (R u107 Z2139 107) 109),Z3498,Z5721⟩,⟨Z1041,(R u109 (R u107 Z2419 107) 109),Z4082,(R Z6416 u94 94)⟩,⟨(R (R u91 Z1408 91) u123 123),(R u49 Z2688 49),Z4528,(R Z7186 u16 16)⟩⟩,⟨⟨⟨(R u72 Z399 72),(R Z7425 u94 94),(R u72 Z399 72),(R u72 Z399 72)⟩,Z1771,(R u109 Z3150 109),(R Z5221 u86 86)⟩,⟨⟨(R u78 (R u72 Z817 72) 78),(R (R Z7782 u40 40) u94 94),(R u78 (R u72 Z817 72) 78),(R u78 (R u72 Z817 72) 78)⟩,(R u43 Z2217 43),Z3672,(R Z5795 u102 102)⟩,⟨(R u87 Z1178 87),(R u113 Z2510 113),(R Z4196 u86 86),(R Z6492 u64 64)⟩,⟨(R u124 Z1459 124),Z2795,Z4570,(R Z7256 u64 64)⟩⟩,⟨⟨⟨(R u107 Z545 107),(R Z7462 u40 40),(R u107 Z545 107),(R u107 Z545 107)⟩,(R Z1862 u40 40),(R Z3260 u123 123),(R Z5321 u86 86)⟩,⟨(R Z959 u23 23),(R u43 Z2243 43),Z3773,Z6182⟩,⟨(R u87 (R u72 Z1237 72) 87),(R u113 Z2552 113),Z4272,(R Z6767 u16 16)⟩,⟨Z1572,Z2847,Z4652,(R (R Z7311 u16 16) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7326 u16 16) u40 40),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z1599 91),Z2868,Z4680⟩,⟨⟨(R u107 Z556 107),(R Z7474 u40 40),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1888,(R u126 Z3293 126),Z5373⟩,⟨(R u91 Z970 91),(R u107 Z2270 107),Z3810,(R Z6248 u16 16)⟩,⟨(R u91 Z1292 91),(R u113 Z2557 113),Z4294,Z6785⟩⟩,⟨⟨⟨Z177,(R (R Z7356 u16 16) u40 40),Z177,Z177⟩,Z1626,(R u113 Z2937 113),(R Z4959 u86 86)⟩,⟨⟨(R u45 Z633 45),(R Z7619 u40 40),(R u45 Z633 45),(R u45 Z633 45)⟩,Z2043,Z3359,(R (R Z5487 u86 86) u102 102)⟩,⟨Z1016,(R u109 Z2324 109),Z3910,Z6332⟩,⟨(R u26 Z1321 26),(R u124 Z2663 124),(R Z4348 u86 86),(R Z6863 u40 40)⟩⟩,⟨⟨⟨(R u72 (R u70 Z381 70) 72),(R (R Z7384 u16 16) u40 40),(R u72 (R u70 Z381 70) 72),(R u72 (R u70 Z381 70) 72)⟩,(R Z1674 u94 94),(R u124 (R Z3100 u123 123) 124),Z5047⟩,⟨⟨Z772,(R Z7696 u64 64),Z772,Z772⟩,Z2176,Z3591,Z5749⟩,⟨Z1099,(R (R Z2457 u16 16) u40 40),Z4096,Z6434⟩,⟨Z1413,(R u113 Z2718 113),Z4538,(R Z7201 u64 64)⟩⟩,⟨⟨⟨Z455,(R Z7435 u94 94),Z455,Z455⟩,(R u43 Z1789 43),(R u126 (R (R Z3207 u94 94) u110 110) 126),Z5279⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7796 u64 64) u94 94),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u43 Z2224 43),Z3735,(R Z5823 u102 102)⟩,⟨(R u87 Z1197 87),(R u113 Z2516 113),Z4220,(R Z6568 u64 64)⟩,⟨(R Z1513 u94 94),Z2819,Z4588,(R Z7295 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z7334 u16 16) u94 94),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u91 Z1604 91),Z2874,Z4708⟩,⟨⟨Z573,(R (R Z7533 u40 40) u94 94),Z573,Z573⟩,(R Z1964 u40 40),(R u126 (R u124 Z3302 124) 126),(R Z5458 u86 86)⟩,⟨Z994,(R u107 Z2275 107),Z3830,(R Z6262 u16 16)⟩,⟨(R u26 Z1309 26),(R u49 Z2588 49),(R Z4325 u86 86),(R Z6809 u94 94)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z7363 u16 16) u94 94),(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1646 u16 16),(R u126 (R u124 Z2973 124) 126),(R Z4965 u86 86)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z7654 u40 40) u94 94),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,(R u72 Z2082 72),Z3434,(R Z5498 u86 86)⟩,⟨Z1027,(R u45 Z2331 45),Z4060,(R Z6348 u64 64)⟩,⟨(R u26 Z1325 26),(R u124 Z2669 124),(R Z4366 u86 86),(R Z7056 u16 16)⟩⟩,⟨⟨⟨(R u72 (R u70 Z390 70) 72),(R Z7393 u16 16),(R u72 (R u70 Z390 70) 72),(R u72 (R u70 Z390 70) 72)⟩,(R u113 (R u65 Z1714 65) 113),Z3105,(R Z5212 u86 86)⟩,⟨⟨(R u78 Z804 78),(R Z7732 u64 64),(R u78 Z804 78),(R u78 Z804 78)⟩,(R Z2202 u110 110),Z3614,Z5757⟩,⟨Z1106,(R Z2482 u110 110),Z4104,(R Z6458 u94 94)⟩,⟨Z1430,Z2734,Z4554,(R Z7229 u94 94)⟩⟩,⟨⟨⟨(R u78 Z486 78),Z7451,(R u78 Z486 78),(R u78 Z486 78)⟩,(R u107 Z1827 107),Z3211,(R Z5286 u102 102)⟩,⟨⟨(R u26 Z894 26),(R Z7833 u40 40),(R u26 Z894 26),(R u26 Z894 26)⟩,(R u107 Z2230 107),Z3760,Z5853⟩,⟨Z1216,(R u49 Z2523 49),Z4234,(R Z6586 u94 94)⟩,⟨(R Z1517 u94 94),(R u87 Z2828 87),Z4618,(R Z7299 u16 16)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z7339 u16 16),Z141,Z141⟩,(R u91 Z1610 91),Z2880,Z4933⟩,⟨⟨(R Z588 u16 16),(R Z7577 u64 64),(R Z588 u16 16),(R Z588 u16 16)⟩,Z2012,Z3319,(R Z5464 u86 86)⟩,⟨Z1001,(R u45 Z2299 45),Z3866,Z6300⟩,⟨(R u26 Z1313 26),Z2628,(R Z4329 u86 86),(R Z6823 u40 40)⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u23 23),(R (R Z7367 u16 16) u94 94),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,(R (R Z1650 u16 16) u64 64),(R u126 (R u124 Z2984 124) 126),Z5017⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z7661 u40 40),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,(R Z2096 u102 102),Z3463,Z5713⟩,⟨Z1036,(R u45 (R u43 Z2394 43) 45),(R Z4064 u86 86),Z6406⟩,⟨(R u91 Z1388 91),(R u124 Z2674 124),Z4520,(R Z7178 u16 16)⟩⟩,⟨⟨⟨(R u72 (R u70 Z394 70) 72),(R Z7417 u40 40),(R u72 (R u70 Z394 70) 72),(R u72 (R u70 Z394 70) 72)⟩,Z1742,(R u126 (R u109 Z3139 109) 126),(R Z5216 u86 86)⟩,⟨⟨(R u78 (R u72 Z814 72) 78),(R (R Z7775 u64 64) u94 94),(R u78 (R u72 Z814 72) 78),(R u78 (R u72 Z814 72) 78)⟩,(R u43 Z2212 43),Z3620,Z5775⟩,⟨(R u87 Z1175 87),(R u113 Z2507 113),Z4120,Z6478⟩,⟨(R u124 (R u91 Z1448 91) 124),(R u126 Z2771 126),Z4564,Z7246⟩⟩,⟨⟨⟨Z512,(R Z7457 u94 94),Z512,Z512⟩,Z1853,(R Z3236 u64 64),(R Z5317 u86 86)⟩,⟨(R (R Z933 u66 66) u90 90),(R u107 Z2237 107),Z3764,Z5978⟩,⟨(R u87 (R u72 Z1233 72) 87),(R u113 Z2549 113),Z4252,(R Z6608 u40 40)⟩,⟨(R u26 Z1524 26),Z2834,(R Z4632 u102 102),(R Z7303 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u72 Z172 72),(R (R Z7344 u16 16) u94 94),(R u72 Z172 72),(R u72 Z172 72)⟩,(R u91 (R u87 Z1615 87) 91),Z2890,(R Z4955 u86 86)⟩,⟨⟨Z614,(R Z7601 u94 94),Z614,Z614⟩,(R Z2020 u40 40),Z3339,(R Z5468 u86 86)⟩,⟨Z1006,(R u45 Z2310 45),Z3881,(R Z6314 u94 94)⟩,⟨(R u26 Z1317 26),(R Z2652 u60 60),(R Z4336 u86 86),(R (R Z6850 u40 40) u94 94)⟩⟩,⟨⟨⟨(R u87 (R u72 Z336 72) 87),(R (R Z7376 u16 16) u64 64),(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,Z1659,(R u124 Z3089 124),(R Z5030 u102 102)⟩,⟨⟨(R Z746 u16 16),(R Z7674 u40 40),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u109 (R u107 Z2140 107) 109),Z3500,Z5724⟩,⟨(R u87 Z1083 87),(R u109 (R u107 Z2420 107) 109),Z4084,Z6422⟩,⟨(R (R u91 Z1409 91) u123 123),(R u113 Z2708 113),Z4530,Z7191⟩⟩,⟨⟨⟨(R u72 Z404 72),(R Z7428 u40 40),(R u72 Z404 72),(R u72 Z404 72)⟩,(R (R Z1779 u66 66) u102 102),(R u109 Z3151 109),Z5259⟩,⟨⟨(R u78 (R u72 Z818 72) 78),(R (R Z7783 u40 40) u94 94),(R u78 (R u72 Z818 72) 78),(R u78 (R u72 Z818 72) 78)⟩,(R u43 Z2218 43),Z3680,Z5802⟩,⟨(R u87 Z1187 87),(R u113 Z2511 113),Z4210,(R Z6536 u94 94)⟩,⟨Z1466,Z2801,Z4572,(R Z7263 u94 94)⟩⟩,⟨⟨⟨(R u107 Z547 107),Z7463,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1884,Z3261,(R Z5322 u86 86)⟩,⟨(R Z960 u27 27),(R u43 Z2246 43),Z3793,(R Z6200 u94 94)⟩,⟨(R u72 Z1244 72),(R u113 Z2553 113),Z4274,(R (R Z6770 u16 16) u94 94)⟩,⟨Z1575,Z2853,Z4656,(R Z7316 u16 16)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R Z7328 u16 16),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u87 Z1600 87),Z2869,Z4692⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z7475 u40 40),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,Z1889,(R u124 Z3295 124),Z5378⟩,⟨(R u91 (R u87 Z979 87) 91),(R u124 (R u107 Z2271 107) 124),Z3825,(R Z6256 u16 16)⟩,⟨(R u91 Z1293 91),(R u113 Z2558 113),Z4296,Z6786⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z7360 u16 16),(R u72 Z184 72),(R u72 Z184 72)⟩,Z1627,(R Z2942 u123 123),(R Z4960 u86 86)⟩,⟨⟨(R u45 Z634 45),(R Z7634 u94 94),(R u45 Z634 45),(R u45 Z634 45)⟩,Z2044,Z3385,(R Z5493 u86 86)⟩,⟨Z1017,(R u109 Z2327 109),Z3930,Z6334⟩,⟨(R u26 Z1322 26),Z2666,(R Z4350 u86 86),(R Z6869 u40 40)⟩⟩,⟨⟨⟨(R u72 (R u70 Z382 70) 72),(R (R Z7386 u16 16) u40 40),(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,(R Z1675 u94 94),(R u124 (R Z3101 u123 123) 124),Z5053⟩,⟨⟨Z773,(R Z7698 u94 94),Z773,Z773⟩,Z2177,Z3595,(R Z5753 u102 102)⟩,⟨Z1100,(R (R Z2458 u16 16) u64 64),Z4098,Z6442⟩,⟨(R u26 Z1424 26),(R u113 Z2719 113),Z4540,Z7215⟩⟩,⟨⟨⟨Z459,Z7442,Z459,Z459⟩,(R u107 Z1815 107),(R u126 (R (R Z3208 u94 94) u110 110) 126),Z5280⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7802 u64 64),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u107 Z2226 107),Z3756,(R Z5824 u102 102)⟩,⟨(R u87 Z1199 87),(R u113 Z2517 113),(R Z4224 u102 102),(R Z6572 u94 94)⟩,⟨(R Z1514 u94 94),(R u87 Z2820 87),(R Z4592 u102 102),(R Z7296 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z7336 u16 16),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u87 Z1606 87),Z2877,Z4720⟩,⟨⟨Z579,(R Z7569 u94 94),Z579,Z579⟩,(R (R Z1965 u6 6) u40 40),(R u126 (R u124 Z3303 124) 126),(R Z5459 u86 86)⟩,⟨Z995,(R u124 (R u107 Z2276 107) 124),Z3831,(R Z6264 u16 16)⟩,⟨(R u26 Z1310 26),(R u113 Z2605 113),(R Z4326 u86 86),(R Z6812 u40 40)⟩⟩,⟨⟨⟨Z300,(R (R (R Z7364 u16 16) u40 40) u94 94),Z300,Z300⟩,(R Z1647 u64 64),(R u124 Z2975 124),Z5003⟩,⟨⟨(R u109 Z660 109),(R Z7656 u94 94),(R u109 Z660 109),(R u109 Z660 109)⟩,(R u72 Z2085 72),Z3439,(R Z5499 u86 86)⟩,⟨Z1028,(R u45 Z2334 45),(R Z4061 u86 86),Z6350⟩,⟨(R u26 Z1326 26),(R u124 Z2671 124),(R Z4368 u86 86),(R (R Z7059 u16 16) u94 94)⟩⟩,⟨⟨⟨(R u72 (R u70 Z391 70) 72),(R (R Z7396 u16 16) u64 64),(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,(R u113 (R u65 Z1720 65) 113),(R u45 Z3121 45),(R Z5213 u86 86)⟩,⟨⟨(R u78 (R u72 Z805 72) 78),(R Z7739 u94 94),(R u78 (R u72 Z805 72) 78),(R u78 (R u72 Z805 72) 78)⟩,(R Z2203 u110 110),Z3616,Z5760⟩,⟨Z1108,(R Z2484 u110 110),Z4106,(R Z6460 u94 94)⟩,⟨(R u91 Z1444 91),Z2750,Z4556,Z7234⟩⟩,⟨⟨⟨(R u78 Z492 78),(R Z7452 u64 64),(R u78 Z492 78),(R u78 Z492 78)⟩,(R u107 Z1828 107),(R Z3232 u64 64),Z5303⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),(R Z7837 u40 40),(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,(R u107 Z2232 107),Z3761,Z5859⟩,⟨Z1219,(R u49 Z2524 49),Z4236,(R Z6588 u94 94)⟩,⟨Z1518,(R u87 Z2831 87),Z4620,(R Z7300 u16 16)⟩⟩⟩,⟨⟨⟨⟨Z156,(R Z7340 u16 16),Z156,Z156⟩,(R u91 Z1611 91),Z2883,(R Z4937 u86 86)⟩,⟨⟨(R Z590 u16 16),(R Z7588 u94 94),(R Z590 u16 16),(R Z590 u16 16)⟩,Z2015,Z3320,(R (R Z5465 u86 86) u102 102)⟩,⟨Z1002,(R u45 Z2300 45),Z3868,Z6302⟩,⟨(R u26 Z1314 26),Z2647,(R Z4330 u86 86),(R Z6833 u40 40)⟩⟩,⟨⟨⟨(R u72 Z331 72),(R (R Z7368 u16 16) u94 94),(R u72 Z331 72),(R u72 Z331 72)⟩,(R (R Z1651 u16 16) u64 64),(R u124 Z2986 124),Z5023⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R Z7666 u64 64),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,(R u45 (R u43 Z2103 43) 45),Z3465,Z5719⟩,⟨Z1038,(R u45 (R u43 Z2395 43) 45),Z4078,Z6410⟩,⟨(R u91 Z1392 91),Z2677,(R Z4524 u102 102),(R (R Z7179 u16 16) u94 94)⟩⟩,⟨⟨⟨(R u72 (R u70 Z395 70) 72),Z7419,(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,Z1743,(R u126 (R u109 Z3141 109) 126),(R Z5217 u86 86)⟩,⟨⟨(R u78 Z815 78),(R (R Z7776 u40 40) u94 94),(R u78 Z815 78),(R u78 Z815 78)⟩,(R u43 Z2213 43),Z3633,Z5779⟩,⟨(R u87 Z1176 87),(R u113 Z2508 113),Z4192,Z6480⟩,⟨(R u124 (R u91 Z1449 91) 124),(R (R Z2783 u86 86) u102 102),Z4566,(R Z7247 u64 64)⟩⟩,⟨⟨⟨(R u43 Z519 43),(R Z7459 u94 94),(R u43 Z519 43),(R u43 Z519 43)⟩,(R Z1858 u40 40),Z3239,(R Z5318 u86 86)⟩,⟨(R (R (R Z934 u66 66) u86 86) u90 90),(R u107 Z2239 107),Z3765,Z5984⟩,⟨(R u87 Z1234 87),(R u113 Z2550 113),(R Z4254 u86 86),(R Z6758 u40 40)⟩,⟨(R u26 Z1530 26),Z2840,(R Z4636 u102 102),(R Z7305 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u72 Z173 72),(R Z7349 u16 16),(R u72 Z173 72),(R u72 Z173 72)⟩,(R u91 (R u87 Z1616 87) 91),Z2891,(R Z4956 u86 86)⟩,⟨⟨Z615,(R (R Z7604 u64 64) u94 94),Z615,Z615⟩,(R Z2021 u40 40),Z3351,(R Z5469 u86 86)⟩,⟨Z1007,(R u45 Z2311 45),Z3882,(R Z6316 u94 94)⟩,⟨(R u26 Z1318 26),(R u124 Z2659 124),(R (R Z4340 u86 86) u102 102),(R (R Z6855 u64 64) u94 94)⟩⟩,⟨⟨⟨(R u87 Z343 87),(R (R Z7377 u16 16) u40 40),(R u87 Z343 87),(R u87 Z343 87)⟩,Z1660,(R u124 Z3091 124),(R Z5032 u102 102)⟩,⟨⟨(R Z747 u16 16),(R Z7684 u64 64),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u109 (R u107 Z2141 107) 109),Z3506,(R Z5726 u102 102)⟩,⟨(R (R Z1093 u69 69) u86 86),(R u109 (R u107 Z2421 107) 109),Z4088,(R Z6426 u40 40)⟩,⟨(R (R u91 Z1410 91) u123 123),(R u113 Z2712 113),Z4532,Z7192⟩⟩,⟨⟨⟨(R u65 Z434 65),Z7430,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1780 u66 66) u102 102),(R u126 Z3189 126),Z5264⟩,⟨⟨(R u78 Z819 78),(R (R Z7784 u40 40) u94 94),(R u78 Z819 78),(R u78 Z819 78)⟩,(R u43 Z2221 43),Z3684,Z5803⟩,⟨(R u87 Z1190 87),(R u113 Z2513 113),Z4212,Z6540⟩,⟨Z1468,Z2804,Z4574,(R (R Z7264 u64 64) u94 94)⟩⟩,⟨⟨⟨(R u107 (R u91 Z548 91) 107),Z7466,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,Z1885,(R Z3263 u123 123),(R Z5323 u86 86)⟩,⟨(R u91 (R u87 Z967 87) 91),(R u43 Z2247 43),Z3794,(R Z6234 u16 16)⟩,⟨(R u72 Z1246 72),(R u113 Z2554 113),Z4276,(R (R Z6773 u16 16) u40 40)⟩,⟨Z1576,(R (R Z2861 u40 40) u64 64),Z4672,(R Z7320 u16 16)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14208 ok14208)
