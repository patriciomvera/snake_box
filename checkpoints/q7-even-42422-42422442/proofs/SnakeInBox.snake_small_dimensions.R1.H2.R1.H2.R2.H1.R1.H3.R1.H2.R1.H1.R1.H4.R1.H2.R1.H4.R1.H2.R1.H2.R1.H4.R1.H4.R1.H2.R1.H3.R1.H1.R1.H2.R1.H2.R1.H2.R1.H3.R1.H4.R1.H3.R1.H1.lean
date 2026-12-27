import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s41474 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424553) (lf 828759099599945766) (lf 57349)) (node (lf 8560081976655523119240) (lf 7600833264370896437278) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1581233) (lf 7379562422871689527354) (lf 1581233) (lf 1581233)) (node (lf 15638241445) (lf 936830095480487944) (lf 15638241445) (lf 15638241445))) (node (node (lf 109960357789828) (lf 3342697) (lf 855785096081817656) (lf 109960357789828)) (node (lf 34637770711055) (lf 1144001175227432990) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772262603) (lf 1080973869248675912) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930637) (lf 6789068428839538032652) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 116558232961156) (lf 878301994438541356) (lf 1044949475376562236) (lf 116558232961156)) (node (lf 105015777091735) (lf 94566321864748) (lf 105015777091735) (lf 105015777091735)) (node (lf 696403) (lf 950367282910494732) (lf 696403) (lf 696403)) (node (lf 132506789224625) (lf 7010510423617259749390) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 303139) (lf 954870336271843392) (lf 303139) (lf 303139)) (node (lf 68723570860077) (lf 927847081589604398) (lf 68723570860077) (lf 68723570860077)) (node (lf 2056415) (lf 116011631509572) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675216444) (lf 7231952420594004721684) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1597587) (lf 3359035) (lf 8781496947082539794470) (lf 1597587)) (node (lf 129204227498123) (lf 1144001175226794014) (lf 129204227498123) (lf 129204227498123)) (node (lf 125907571875973) (lf 9371864826031473524794) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577847527) (lf 792727002032717832) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476885643) (lf 3187075) (lf 1071961176730878014) (lf 11476885643)) (node (lf 3959873587) (lf 900812289283047464) (lf 3959873587) (lf 3959873587)) (node (lf 114912724082829) (lf 8855392031758801862734) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080994218402152620) (lf 936839991353720844) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10330573028832359645192) (lf 109964249595950) (lf 9003074065242245660740) (lf 10330573028832359645192)) (node (lf 1515577) (lf 7527136367765052981292) (lf 1515577) (lf 1515577)) (node (lf 8117540287063797563540) (lf 116010289102868) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389566549) (lf 936846588557803534) (lf 8389566549) (lf 8389566549))) (node (node (lf 1026915284114751620) (lf 112161125564492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356211743) (lf 1144026463994478638) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832804045) (lf 1062965522482430002) (lf 14832804045) (lf 14832804045)) (node (lf 140204578824383) (lf 6936723459416915230756) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13221568645) (lf 3375433) (lf 6936777505910978658346) (lf 13221568645)) (node (lf 59927477723149) (lf 8855274911780210950174) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893165191) (lf 900825485033406528) (lf 13893165191) (lf 13893165191)) (node (lf 15638257833) (lf 1098975075229401096) (lf 15638257833) (lf 15638257833))) (node (node (lf 1171471) (lf 10939531331) (lf 7010609522600271380530) (lf 1171471)) (node (lf 4094058517) (lf 7527136365566029725736) (lf 4094058517) (lf 4094058517)) (node (lf 8707800064226900869260) (lf 139646433460320) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192058063) (lf 882802293383659532) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12550627475) (lf 927848737836482614) (lf 12550627475) (lf 12550627475)) (node (lf 34638710399019) (lf 927836089560449068) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728711) (lf 950362886474530852) (lf 1728711) (lf 1728711)) (node (lf 17114783975) (lf 792723704303091732) (lf 17114783975) (lf 17114783975))) (node (node (lf 31338833174565) (lf 116561319788628) (lf 31338833174565) (lf 31338833174565)) (node (lf 140200686117051) (lf 7379535399074901999670) (lf 140200686117051) (lf 140200686117051)) (node (lf 876645) (lf 1062965523153518652) (lf 876645) (lf 876645)) (node (lf 3547567) (lf 1044931881579905060) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3359063) (lf 8781532978078582079530) (lf 10134610055)) (node (lf 130304007577741) (lf 8855355976573503766558) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455598217) (lf 954868682440998976) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960491) (lf 8707709954294892953608) (lf 7449960491) (lf 7449960491))) (node (node (lf 18253725708) (lf 1080953531370700830) (lf 8781496956978144444472) (lf 18253725708)) (node (lf 11363716799950966112276) (lf 954855486422417448) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 113813078204559) (lf 1044951121154342920) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194349) (lf 936852085981806604) (lf 16175194349) (lf 16175194349))) (node (node (lf 990895282450497676) (lf 102265520914490) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105015911211163) (lf 954863182198259758) (lf 105015911211163) (lf 105015911211163)) (node (lf 729161) (lf 950357389318963242) (lf 729161) (lf 729161)) (node (lf 1108019664322756792) (lf 846773496901500948) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 97318121824393) (lf 6346436652957855711262) (lf 97318121824393) (lf 97318121824393)) (node (lf 175926223028280) (lf 918834385984782390) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990819) (lf 1062977070374420584) (lf 1990819) (lf 1990819)) (node (lf 3522841) (lf 936852087592419364) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 1044931881714122790) (lf 1138821)) (node (lf 1400875) (lf 774706005648179230) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 864793389479493690) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 6789140484234552836104) (lf 16443547845) (lf 16443547845))) (node (node (lf 109962438189188) (lf 3309933) (lf 1071957878195994680) (lf 109962438189188)) (node (lf 11142328842320922066958) (lf 7084324435803647606824) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15772246155) (lf 9372026963314640552008) (lf 15772246155) (lf 15772246155)) (node (lf 68726792429613) (lf 6272631652368769122316) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3691241495) (lf 878307491996762156) (lf 8707908141265799938108) (lf 3691241495)) (node (lf 105015642841255) (lf 7527091331768779194412) (lf 105015642841255) (lf 105015642841255)) (node (lf 1990867) (lf 1062972117002059788) (lf 1990867) (lf 1990867)) (node (lf 111830139851395719213236274) (lf 936842190511226894) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1368227) (lf 105561438289955) (lf 1368227) (lf 1368227)) (node (lf 8389107757) (lf 105561438289966) (lf 8389107757) (lf 8389107757)) (node (lf 1728667) (lf 127558315540584) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902529118) (lf 7010609506107596963860) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 8707908129171172032550) (lf 1409359877)) (node (lf 8633913990596238000266) (lf 7527091324072197799966) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7822338331541218279556) (lf 954865382027067450) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266164902) (lf 8560054936911655288840) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5167489035) (lf 3416479) (lf 1098986073030033476) (lf 5167489035)) (node (lf 133603213631667) (lf 1080956277062221864) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510062301381) (lf 113258019946574) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080994217999302828) (lf 6789167508031340363788) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 2080595987) (lf 10939531310) (lf 1099008065410072684) (lf 2080595987)) (node (lf 4362543159) (lf 8855301941074556616748) (lf 4362543159) (lf 4362543159)) (node (lf 974937) (lf 950367283447365652) (lf 974937) (lf 974937)) (node (lf 2023543) (lf 8707709957593427836942) (lf 2023543) (lf 2023543))) (node (node (lf 88859811084653856798556166) (lf 112163273277516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823350956063) (lf 1144027563506122798) (lf 69823350956063) (lf 69823350956063)) (node (lf 778319) (lf 1004407182856798264) (lf 778319) (lf 778319)) (node (lf 1974465) (lf 792727003911766052) (lf 1974465) (lf 1974465)))) (node (node (node (lf 11074183301) (lf 3440973) (lf 7231952432688632627242) (lf 11074183301)) (node (lf 97318390292621) (lf 7527136360068471586846) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259970569) (lf 7600977398250670227520) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388457) (lf 9002812823478508863496) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 43433863667727) (lf 107212987285534) (lf 936853188043587634) (lf 43433863667727)) (node (lf 7852154901) (lf 8855301938875533361192) (lf 7852154901) (lf 7852154901)) (node (lf 1695823) (lf 950340894362599432) (lf 1695823) (lf 1695823)) (node (lf 9372026984762366017742) (lf 1098975075497836556) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1548443) (lf 107214598537270) (lf 1548443) (lf 1548443)) (node (lf 94905178124558541550665770) (lf 954857687324721196) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2023647) (lf 1062972118612672548) (lf 2023647) (lf 2023647)) (node (lf 16577896633) (lf 7010501419716539875348) (lf 16577896633) (lf 16577896633))) (node (node (lf 57728185999399) (lf 131948912312387) (lf 57728185999399) (lf 57728185999399)) (node (lf 140200551833759) (lf 7379562420672666271798) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925349) (lf 1099000917242314812) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 6936777502612443775012) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 8707908131370195288106) (lf 13356032135)) (node (lf 6936768500368374268044) (lf 8855364983772758523934) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107668971721) (lf 1144019866924875840) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726059) (lf 8560145008904202862600) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 107212987924510) (lf 8707746009480191049784) (lf 10134659219)) (node (lf 31339772796967) (lf 1144006672785342504) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191291231262545068174) (lf 950340894631034892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192074449) (lf 936853185493450764) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10551960982613777399822) (lf 102265521143866) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7010609527555859234970) (lf 1144014369366392878) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 761931) (lf 116012436766762) (lf 761931) (lf 761931)) (node (lf 8523833459) (lf 1044931880506163220) (lf 8523833459) (lf 8523833459))) (node (node (lf 128104447402121) (lf 7084306415907579953182) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953575601) (lf 927841585239539766) (lf 12953575601) (lf 12953575601)) (node (lf 7852597349) (lf 792710509358055432) (lf 7852597349) (lf 7852597349)) (node (lf 3473695) (lf 8560145024297365651492) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138823) (lf 3375413) (lf 6936804525309719674918) (lf 1138823)) (node (lf 58827831894059) (lf 864777994169073694) (lf 58827831894059) (lf 58827831894059)) (node (lf 97926681079912863791333380) (lf 7822320309438543102010) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 8560027915313891016712) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885804043) (lf 3408241) (lf 114361827196988) (lf 2885804043)) (node (lf 132503030833321) (lf 7822194198753371848744) (lf 132503030833321) (lf 132503030833321)) (node (lf 12249124504285601153092) (lf 954875279510765644) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 132507057873101) (lf 6936714439023520940044) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12282224791) (lf 94568939749420) (lf 9003074060844199149628) (lf 12282224791)) (node (lf 105015642742935) (lf 9371765739143089799212) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632900) (lf 122607358820366) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846348531) (lf 801737500225060878) (lf 16846348531) (lf 16846348531))) (node (node (lf 3020234789) (lf 1144019869408149568) (lf 3020234789) (lf 3020234789)) (node (lf 12953559213) (lf 109957605818414) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956932425629850) (lf 130856850423918) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457101795695841518534718) (lf 9002857866071852417044) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483134469) (lf 3506497) (lf 855780697632653354) (lf 2483134469)) (node (lf 24741897609229) (lf 819742001921966110) (lf 24741897609229) (lf 24741897609229)) (node (lf 1630279) (lf 102262903668794) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040680) (lf 828759097586679816) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11610988683) (lf 3539325) (lf 134154378674292) (lf 11610988683)) (node (lf 1089971177395601554) (lf 819747497601056808) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510062301325) (lf 1080980466318442580) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856700463) (lf 8560054939110678544396) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3959644171) (lf 13087244334) (lf 3959644171) (lf 3959644171)) (node (lf 466985) (lf 900814489917128748) (lf 466985) (lf 466985)) (node (lf 581655) (lf 950350791846445092) (lf 581655) (lf 581655)) (node (lf 8523800631) (lf 8707718964792682594318) (lf 8523800631) (lf 8523800631))) (node (node (lf 127005875314855) (lf 113262784905294) (lf 127005875314855) (lf 127005875314855)) (node (lf 34638576082975) (lf 1144030862041055278) (lf 34638576082975) (lf 34638576082975)) (node (lf 2089183) (lf 1071972722139840568) (lf 2089183) (lf 2089183)) (node (lf 3195139) (lf 936842191987621924) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3490127) (lf 9002839863767970807850) (lf 1105927)) (node (lf 130303739125925) (lf 864777998195752990) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614661) (lf 918839885421969472) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145161) (lf 936849886690082824) (lf 16175145161) (lf 16175145161))) (node (node (lf 927828394254614662) (lf 878307491057238046) (lf 8781532982476628590642) (lf 927828394254614662)) (node (lf 3825508373) (lf 900812290893873192) (lf 3825508373) (lf 3825508373)) (node (lf 12322920488879339913230) (lf 122607358771208) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1144046262788341966) (lf 8707664920497642422284) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1548437) (lf 864793393975787578) (lf 1548437) (lf 1548437)) (node (lf 105016045559979) (lf 1144008871808598060) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023575) (lf 116010289250342) (lf 2023575) (lf 2023575)) (node (lf 2007257) (lf 9002749779680795328532) (lf 2007257) (lf 2007257))) (node (node (lf 57727112224777) (lf 13087244384) (lf 57727112224777) (lf 57727112224777)) (node (lf 1144019871287656606) (lf 864791190456238134) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925351) (lf 116012436979780) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 9002812838871671652388) (lf 3457297) (lf 3457297)))) (node (node (node (lf 73733) (lf 3514795) (lf 855781797546934322) (lf 73733)) (node (lf 8707709974640019669132) (lf 8855392005370522796062) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7969930299079227113608) (lf 7822338331533634011208) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846250155) (lf 1044949471886901256) (lf 16846250155) (lf 16846250155))) (node (node (lf 7748434236364146507923) (lf 878296496611885096) (lf 9003074058645175894072) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 819749693805674540) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 114912858317001) (lf 116010289037324) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507191877809) (lf 1062963870664851468) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671546511) (lf 900825489529700416) (lf 10671546511) (lf 10671546511)) (node (lf 9224218816401005428890) (lf 927843783054671918) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 614427) (lf 1098994318964588586) (lf 614427) (lf 614427)) (node (lf 17114816699) (lf 6789203541226405904404) (lf 17114816699) (lf 17114816699))) (node (node (lf 101716168319113) (lf 756691607138664478) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953559225) (lf 8855392018564662329398) (lf 12953559225) (lf 12953559225)) (node (lf 7315693637) (lf 9002641686692668473352) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 1071971071530221604) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204363) (lf 3359031) (lf 7231970444888118886438) (lf 1204363)) (node (lf 90068884532266470469812234) (lf 954849988058660894) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 125907840344261) (lf 9371846811632964010042) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040927463) (lf 6936723444023752441864) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 3539313) (lf 1098981674983522364) (lf 13624254603)) (node (lf 131954281685164) (lf 9371720700947792756776) (lf 131954281685164) (lf 131954281685164)) (node (lf 100344827939107644646129676) (lf 1144026463994642508) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823917) (lf 9002749775282748817420) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3825377289) (lf 107214597963822) (lf 1071971073275052094) (lf 3825377289)) (node (lf 9076653869361651925142) (lf 837764095133827116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307415701) (lf 1071972719321268238) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007157) (lf 114361021612046) (lf 2007157) (lf 2007157))) (node (node (lf 774711505958748292) (lf 109962102308936) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738356244527) (lf 927853678659469358) (lf 35738356244527) (lf 35738356244527)) (node (lf 8389402717) (lf 950362887414054962) (lf 8389402717) (lf 8389402717)) (node (lf 17114783983) (lf 9003074038853966594068) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 1062946280492073002) (lf 4630814725)) (node (lf 59926403964941) (lf 7527109338470707314718) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893181639) (lf 1144016568390221882) (lf 13893181639) (lf 13893181639)) (node (lf 13282160193960214593576) (lf 114361021562888) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 13758472325) (lf 3441023) (lf 6936804531906789441586) (lf 13758472325)) (node (lf 3825623077) (lf 837761896110571560) (lf 3825623077) (lf 3825623077)) (node (lf 130305886822541) (lf 9372026969911710318676) (lf 130305886822541) (lf 130305886822541)) (node (lf 110620845065368920025317422) (lf 801737500090843148) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1532059) (lf 864791194952532022) (lf 1532059) (lf 1532059)) (node (lf 12953526441) (lf 918828890305691692) (lf 12953526441) (lf 12953526441)) (node (lf 1827033) (lf 950357388916310052) (lf 1827033) (lf 1827033)) (node (lf 2023655) (lf 1044949472289554446) (lf 2023655) (lf 2023655))) (node (node (lf 1035920284480454790) (lf 116554675683395) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 69823216672815) (lf 131949717749806) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401457348696) (lf 950367286131720252) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293443) (lf 828759099465728036) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3424597) (lf 936853187506716714) (lf 9597689991)) (node (lf 97318390243469) (lf 900806795214782494) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614601) (lf 927847084676726848) (lf 114912455614601) (lf 114912455614601)) (node (lf 8855486620552901755048) (lf 9002839845076273135624) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 927828394254614662) (lf 954870333990141982) (lf 7231970454783723536440) (lf 927828394254614662)) (node (lf 7852236837) (lf 918826691282436136) (lf 7852236837) (lf 7852236837)) (node (lf 114912858300559) (lf 950363984107126792) (lf 114912858300559) (lf 114912858300559)) (node (lf 202317723713644) (lf 7231952416195958210572) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 1810621) (lf 918841538850160698) (lf 1810621) (lf 1810621)) (node (lf 103916399583387) (lf 837769590141796398) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973385289) (lf 1062965521677123622) (lf 5973385289) (lf 5973385289)) (node (lf 1908953) (lf 6789167512429386874900) (lf 1908953) (lf 1908953))) (node (node (lf 101716168335525) (lf 131954482577520) (lf 101716168335525) (lf 101716168335525)) (node (lf 1441187619047702584) (lf 7527172402059630149686) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 127557510496360) (lf 1990891) (lf 1990891)) (node (lf 3408153) (lf 8560118002699601379364) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4899282953) (lf 3309923) (lf 1062947380406353970) (lf 4899282953)) (node (lf 61026049810471) (lf 86869740879902) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443753096) (lf 954873078608461896) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68727060930667) (lf 936826797213990924) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5704425477) (lf 878307491728326696) (lf 9002866895261339729980) (lf 5704425477)) (node (lf 101717107957927) (lf 927836086473179180) (lf 101717107957927) (lf 101717107957927)) (node (lf 114912791199944) (lf 950362884863918092) (lf 114912791199944) (lf 114912791199944)) (node (lf 16175177905) (lf 6936642382528994508814) (lf 16175177905) (lf 16175177905))) (node (node (lf 8191210140077751713934) (lf 918839882200670272) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738222026797) (lf 102262903357486) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810635) (lf 116011094638652) (lf 1810635) (lf 1810635)) (node (lf 68727732084845) (lf 8707664924895688933396) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 128105521225897) (lf 6862963501421172195358) (lf 128105521225897) (lf 128105521225897)) (node (lf 1581245) (lf 1144014369366736950) (lf 1581245) (lf 1581245)) (node (lf 6778560549) (lf 8781289765007005958152) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 792727004045983782) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90119) (lf 3162411) (lf 846773498109460518) (lf 90119)) (node (lf 8560118005452542083208) (lf 7822194193255813709854) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 565315) (lf 7527136375461634375738) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 6125057697579801018376) (lf 16443613413) (lf 16443613413))) (node (node (lf 900812293645844612) (lf 3178861) (lf 114361558761528) (lf 900812293645844612)) (node (lf 61027123585063) (lf 774711497971826728) (lf 61027123585063) (lf 61027123585063)) (node (lf 13758980235) (lf 109959485063240) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930605) (lf 6936642381429482881036) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1237015) (lf 864785690750451747) (lf 1062963873886076988) (lf 1237015)) (node (lf 135802505339063) (lf 1144008871808188460) (lf 135802505339063) (lf 135802505339063)) (node (lf 942163) (lf 116012436520972) (lf 942163) (lf 942163)) (node (lf 16174948529) (lf 936839991487938574) (lf 16174948529) (lf 16174948529))) (node (node (lf 319523) (lf 105564055797824) (lf 319523) (lf 319523)) (node (lf 4362575917) (lf 954868679756480558) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 14161674416) (lf 1826971) (lf 1826971)) (node (lf 14020088513050138345532) (lf 936849887495389204) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 8560145025396877279270) (lf 7158066364012550996100)) (node (lf 837764100167843978) (lf 6863008537417445982238) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 125908377247941) (lf 927843784262795322) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911047) (lf 6789167505832317108232) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 3219847) (lf 1098982774495150142) (lf 13624500363)) (node (lf 3691405331) (lf 918826688060964904) (lf 3691405331) (lf 3691405331)) (node (lf 130305886871749) (lf 954876379022393422) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855504637150434525356) (lf 8707610877302113878028) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1261056277933637640) (lf 112163272884270) (lf 1062977069367787624) (lf 1261056277933637640)) (node (lf 4362543159) (lf 7600923344060025405484) (lf 4362543159) (lf 4362543159)) (node (lf 9003002018649834406036) (lf 950357387842568212) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662549) (lf 6936804512115580141582) (lf 16443662549) (lf 16443662549))) (node (node (lf 1368103) (lf 112163273048140) (lf 1368103) (lf 1368103)) (node (lf 69823350956087) (lf 954876376337989678) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810645) (lf 1098994319501459506) (lf 1810645) (lf 1810645)) (node (lf 9408965512754617893054) (lf 7010510435711887654948) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000375941) (lf 3424585) (lf 8560090984400371990570) (lf 10000375941)) (node (lf 11068532865973856059404) (lf 837756400431480862) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15503777927) (lf 8855337980866691924032) (lf 15503777927) (lf 15503777927)) (node (lf 128108608430249) (lf 6789203534629336137736) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3154370575) (lf 756694358199435294) (lf 936852088531943474) (lf 3154370575)) (node (lf 7852236851) (lf 7600923341861002149928) (lf 7852236851) (lf 7852236851)) (node (lf 8707854109071898132620) (lf 1144046255204171888) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735759) (lf 114361021595660) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12550627467) (lf 100066497658934) (lf 12550627467) (lf 12550627467)) (node (lf 33539064487979) (lf 9371873825534146887724) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023635) (lf 1004406082002976804) (lf 2023635) (lf 2023635)) (node (lf 17114783927) (lf 6567779561946705330196) (lf 17114783927) (lf 17114783927))) (node (node (lf 22542605918217) (lf 1144030866671910996) (lf 22542605918217) (lf 22542605918217)) (node (lf 105015911309471) (lf 837769592691966006) (lf 105015911309471) (lf 105015911309471)) (node (lf 876647) (lf 1062972120223285308) (lf 876647) (lf 876647)) (node (lf 3178765) (lf 1062946280089419812) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 1044949474168602666) (lf 11208351879)) (node (lf 103915460010125) (lf 918821193724297246) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107668906181) (lf 9371900858127027437632) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 8781496930589865377800) (lf 16040960235) (lf 16040960235))) (node (node (lf 18253725704) (lf 1080950779504255006) (lf 9002857885863061717048) (lf 18253725704)) (node (lf 11363716799950965997588) (lf 954855488301465640) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 131405532717199) (lf 1062965519663857672) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192107217) (lf 8560136003903971360780) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1302559) (lf 102261024383034) (lf 1302559) (lf 1302559)) (node (lf 138001528610987) (lf 100062001020974) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368585) (lf 950360687853895722) (lf 14564368585) (lf 14564368585)) (node (lf 2056315) (lf 855780696156258324) (lf 2056315) (lf 2056315))) (node (node (lf 128104984289447) (lf 756691601904173086) (lf 128104984289447) (lf 128104984289447)) (node (lf 175926223011896) (lf 8855355989767643299894) (lf 175926223011896) (lf 175926223011896)) (node (lf 8929278100447367282850) (lf 1099005866588143720) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 8560136017098110894116) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 1062946280223637542) (lf 1204357)) (node (lf 32438747504683) (lf 9371720695450234617886) (lf 32438747504683) (lf 32438747504683)) (node (lf 1613893) (lf 8855301948771138011194) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 6936714436824497684488) (lf 16443547813) (lf 16443547813))) (node (node (lf 1138699) (lf 3342701) (lf 1098979475960266808) (lf 1138699)) (node (lf 11142328850567594852366) (lf 7379472340983537303592) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8634004080183119200394) (lf 1144024264971616328) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68726792233005) (lf 792723703766220812) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671546515) (lf 954857689941966892) (lf 8781695117560772362300) (lf 10671546515)) (node (lf 105015642841239) (lf 7822239236948668891180) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728659) (lf 1071972719187050508) (lf 1728659) (lf 1728659)) (node (lf 16577896691) (lf 8560054940210190172174) (lf 16577896691) (lf 16577896691))) (node (node (lf 1400995) (lf 105564056027200) (lf 1400995) (lf 1400995)) (node (lf 106115557187757) (lf 1144019866924613678) (lf 106115557187757) (lf 106115557187757)) (node (lf 2056395) (lf 129756533489772) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902398014) (lf 936852086518677524) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 801737502104109098) (lf 2483101701)) (node (lf 1053944578863022218) (lf 7600878300367170224158) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8412634141899923931268) (lf 954865383906115642) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 8707628889501600137224) (lf 1908841) (lf 1908841))) (node (node (lf 5167489029) (lf 3441021) (lf 127557308907624) (lf 5167489029)) (node (lf 133603213598867) (lf 92367298609192) (lf 133603213598867) (lf 133603213598867)) (node (lf 130306155323589) (lf 1144027563506270286) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 6936741460621285212172) (lf 1957999) (lf 1957999))) (node (node (lf 2080595979) (lf 13087014958) (lf 1099009164921700462) (lf 2080595979)) (node (lf 3825655849) (lf 864785694777147436) (lf 3825655849) (lf 3825655849)) (node (lf 729111) (lf 116012436586516) (lf 729111) (lf 729111)) (node (lf 8523800691) (lf 9002857862773317533710) (lf 8523800691) (lf 8523800691))) (node (node (lf 88859811120682653817520134) (lf 1144026468625399884) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 34638576148527) (lf 116554675683374) (lf 34638576148527) (lf 34638576148527)) (node (lf 1040479) (lf 950367285863284792) (lf 1040479) (lf 1040479)) (node (lf 17047617728) (lf 6567806592340562624548) (lf 17047617728) (lf 17047617728)))) (node (node (node (lf 13221666949) (lf 3490125) (lf 936849888971784234) (lf 13221666949)) (node (lf 130304007577771) (lf 7600923336363444011038) (lf 130304007577771) (lf 130304007577771)) (node (lf 12101460469257547055112) (lf 7822338327135587500096) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15638241481) (lf 6936804508817045258248) (lf 15638241481) (lf 15638241481))) (node (node (lf 113810124955787) (lf 819744752982736926) (lf 8707718984583891894322) (lf 113810124955787)) (node (lf 4094107685) (lf 864783495753891880) (lf 4094107685) (lf 4094107685)) (node (lf 12322920488879339946054) (lf 950349690455752712) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1144046262788374758) (lf 6789203536828359393292) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10403094669) (lf 1144014371850010678) (lf 10403094669) (lf 10403094669)) (node (lf 94905178124558541550665754) (lf 9371900847131911159852) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826967) (lf 1098994318561935396) (lf 1826967) (lf 1826967)) (node (lf 2023657) (lf 936838892378947604) (lf 2023657) (lf 2023657))) (node (node (lf 57727112241161) (lf 131954482479200) (lf 57727112241161) (lf 57727112241161)) (node (lf 864796144299327646) (lf 7527136373262611120182) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1990885) (lf 116012436930622) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 7010564478907416199204) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 9003074050948594499626) (lf 7305658333200028598407)) (node (lf 8707709976289488486564) (lf 927828392979054622) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311039013001) (lf 1080969472007602240) (lf 119311039013001) (lf 119311039013001)) (node (lf 16846282987) (lf 9002866866674037407752) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013707411) (lf 1144003926154002462) (lf 1062963873617641528) (lf 12013707411)) (node (lf 34638441930791) (lf 1080956277868068904) (lf 34638441930791) (lf 34638441930791)) (node (lf 8781650092566125297806) (lf 1004392886252634124) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192074417) (lf 8560145011103226118156) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10551960982613777367054) (lf 107214866972730) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9224227824150620029098) (lf 864793387331960878) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1007709) (lf 1044951123436044330) (lf 1007709) (lf 1007709)) (node (lf 8523833403) (lf 1062946279015677972) (lf 8523833403) (lf 8523833403))) (node (node (lf 101716705222821) (lf 7527028273677414498334) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953575601) (lf 927841587118587958) (lf 12953575601) (lf 12953575601)) (node (lf 7047258181) (lf 6789032397843495747592) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 9002866882067200196644) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 936849888703348774) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 900806791724908574) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 97926681115941660810297348) (lf 900822186498523194) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 9002749773083725561864) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 3457393) (lf 1044938479454978108) (lf 9597722763)) (node (lf 105564995944616) (lf 774711501327269928) (lf 105564995944616) (lf 105564995944616)) (node (lf 12249052438445024641036) (lf 9371900864724097204300) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 132507057873069) (lf 7010501415318493364236) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12282159239) (lf 1144008874291871788) (lf 936856487383826494) (lf 12282159239)) (node (lf 135802505322663) (lf 7084387488397454164012) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762089264516544363790356) (lf 122609506304014) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 846773496498847758) (lf 16577880243) (lf 16577880243))) (node (node (lf 88255274378863047984037892) (lf 1144021520621748288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105565801365676) (lf 1080973869248479278) (lf 105565801365676) (lf 105565801365676)) (node (lf 1810525) (lf 134154580000884) (lf 1810525) (lf 1810525)) (node (lf 17114816759) (lf 1044949472692207636) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 882802295396925482) (lf 4630618117)) (node (lf 59926403964965) (lf 9371765731446508404766) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302198343) (lf 1144016568389992506) (lf 5302198343) (lf 5302198343)) (node (lf 108807456308923179341512744) (lf 846773496096194568) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13758472331) (lf 3359103) (lf 1062977067220303976) (lf 13758472331)) (node (lf 1089973376418857106) (lf 819747499480105000) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 130306155323533) (lf 116556554829908) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438324271) (lf 8707628891700623392780) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1302683) (lf 139651063988270) (lf 1302683) (lf 1302683)) (node (lf 4362543145) (lf 900814491796176940) (lf 4362543145) (lf 4362543145)) (node (lf 974871) (lf 950352990869733412) (lf 974871) (lf 974871)) (node (lf 7986798647) (lf 8781505941087655018510) (lf 7986798647) (lf 7986798647))) (node (node (lf 127005875298439) (lf 1144027568137027662) (lf 127005875298439) (lf 127005875298439)) (node (lf 69823216705583) (lf 131948912312366) (lf 69823216705583) (lf 69823216705583)) (node (lf 1826975) (lf 1098994319904112696) (lf 1826975) (lf 1826975)) (node (lf 3219847) (lf 8707628904894762926116) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3539279) (lf 7010609518202224869418) (lf 1006706695)) (node (lf 130304812884139) (lf 9371810767442782191646) (lf 130304812884139) (lf 130304812884139)) (node (lf 128106595147973) (lf 9371864829330008408128) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145129) (lf 8560117987306438590472) (lf 16175145129) (lf 16175145129))) (node (node (lf 113259295359110) (lf 900827138461597726) (lf 1098992670234017842) (lf 113259295359110)) (node (lf 7852204069) (lf 900812292772921384) (lf 7852204069) (lf 7852204069)) (node (lf 100949364644899552838074382) (lf 950360685572194312) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1144045712696983758) (lf 8781451896792614846476) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1810581) (lf 864793387533336634) (lf 1810581) (lf 1810581)) (node (lf 103916399648939) (lf 1080958476891324460) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798002143725928598) (lf 122607359016998) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2007225) (lf 792724803814735892) (lf 2007225) (lf 2007225))) (node (node (lf 57728185999369) (lf 139648916504672) (lf 57728185999369) (lf 57728185999369)) (node (lf 1144019321196298398) (lf 8855301946572114755638) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1990887) (lf 1062965523690389572) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 6936804524210208047140) (lf 3490065) (lf 3490065)))) (node (node (node (lf 335881) (lf 3539297) (lf 882803395311206450) (lf 335881)) (node (lf 8707709976289488437388) (lf 954849990743326750) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8560226109437932765320) (lf 918844281589432392) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 1062963870396416008) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220629) (lf 107213658374184) (lf 7231979464182001549372) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 837764092583591980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178595533) (lf 122607358803980) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175177961) (lf 1071971069919608844) (lf 16175177961) (lf 16175177961))) (node (node (lf 12819095703) (lf 900827140743299136) (lf 12819095703) (lf 12819095703)) (node (lf 9224227823600260169882) (lf 954865381221548078) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007643) (lf 116010423550002) (lf 1007643) (lf 1007643)) (node (lf 16846315707) (lf 6936777493816350752788) (lf 16846315707) (lf 16846315707))) (node (node (lf 128105521160357) (lf 9371702681051725103134) (lf 128105521160357) (lf 128105521160357)) (node (lf 12953559225) (lf 954863184882860086) (lf 12953559225) (lf 12953559225)) (node (lf 7315693605) (lf 6789041405042750504968) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 1098992669294493732) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335435) (lf 3424567) (lf 936852087726637094) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 86867861422110) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713432342661) (lf 918836585008037946) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577798375) (lf 7010510420318724866056) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403045515) (lf 3424627) (lf 882809992380973118) (lf 10403045515)) (node (lf 131954281685160) (lf 819747494782418984) (lf 131954281685160) (lf 131954281685160)) (node (lf 12249124504285601103884) (lf 1080976069077368908) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 132507057627309) (lf 792724803277864972) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1261038683465875464) (lf 102265520603182) (lf 1044949475913433156) (lf 1261038683465875464)) (node (lf 9076626847213796245654) (lf 837764097012875308) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771093) (lf 950349691261059092) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566579) (lf 1062946278613024782) (lf 8389566579) (lf 8389566579))) (node (node (lf 1026915284316102818) (lf 109964249792584) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738356244511) (lf 954875276826345518) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820749) (lf 1004406082942500914) (lf 6241820749) (lf 6241820749)) (node (lf 17114783935) (lf 6272640672762163413028) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 1071953479746830378) (lf 9463472261)) (node (lf 33538124849165) (lf 7600896314765679738910) (lf 33538124849165) (lf 33538124849165)) (node (lf 15503794375) (lf 7527172407557188288576) (lf 15503794375) (lf 15503794375)) (node (lf 16175145191) (lf 1044931879700856840) (lf 16175145191) (lf 16175145191))) (node (node (lf 112711552835717) (lf 3473791) (lf 936849889508655154) (lf 112711552835717)) (node (lf 3825623061) (lf 837761897989619752) (lf 3825623061) (lf 3825623061)) (node (lf 130306960629901) (lf 1144030862041382996) (lf 130306960629901) (lf 130306960629901)) (node (lf 140203907735787) (lf 828759097855115276) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671579283) (lf 878307492667850806) (lf 10671579283) (lf 10671579283)) (node (lf 105565532897448) (lf 9371864818334892130348) (lf 105565532897448) (lf 105565532897448)) (node (lf 1777863) (lf 1004400584444756004) (lf 1777863) (lf 1777863)) (node (lf 2023607) (lf 1062963870799069198) (lf 2023607) (lf 2023607))) (node (node (lf 8486322021408760414342) (lf 116561319559252) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823216672799) (lf 1144046255204073518) (lf 69823216672799) (lf 69823216672799)) (node (lf 193520556818524) (lf 116012436914236) (lf 193520556818524) (lf 193520556818524)) (node (lf 3326211) (lf 846773497975242788) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3473749) (lf 8707718980185845383210) (lf 10134560903)) (node (lf 130304007577765) (lf 9371846796239801221150) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147913) (lf 9371873836529263165504) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 7010609499510527197192) (lf 1925227) (lf 1925227))) (node (node (lf 1006739465) (lf 89620801650718) (lf 936852088934596664) (lf 1006739465)) (node (lf 7852236821) (lf 9371864816135868874792) (lf 7852236821) (lf 7852236821)) (node (lf 114912858267791) (lf 950367282642059272) (lf 114912858267791) (lf 114912858267791)) (node (lf 202317723713640) (lf 936849886958518284) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 12684796045) (lf 927848738104918074) (lf 12684796045) (lf 12684796045)) (node (lf 138001394393259) (lf 864791188308672558) (lf 138001394393259) (lf 138001394393259)) (node (lf 729173) (lf 1098994318696153126) (lf 729173) (lf 729173)) (node (lf 1908921) (lf 8707628896098669903892) (lf 1908921) (lf 1908921))) (node (node (lf 92919941079177) (lf 1144046259834699888) (lf 92919941079177) (lf 92919941079177)) (node (lf 1441187619047702584) (lf 900819987475267638) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 129756533751916) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 8707691955289546227748) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110512261111943) (lf 3342691) (lf 1071954579661111346) (lf 110512261111943)) (node (lf 34637770743823) (lf 1144001175227203614) (lf 34637770743823) (lf 34637770743823)) (node (lf 1663051) (lf 8855392028460266979400) (lf 1663051) (lf 1663051)) (node (lf 62129722712141) (lf 8707502790911056789516) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 696341) (lf 918841537642201128) (lf 936856487249608764) (lf 696341)) (node (lf 101717107957911) (lf 954857684640055340) (lf 101717107957911) (lf 101717107957911)) (node (lf 131955422773452) (lf 1004406080392364044) (lf 131955422773452) (lf 131955422773452)) (node (lf 132507057660081) (lf 7010501416418004992014) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1581215) (lf 918841539252813888) (lf 1581215) (lf 1581215)) (node (lf 68723839311931) (lf 1144016568389681198) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056413) (lf 122608164405308) (lf 2056413) (lf 2056413)) (node (lf 68727329366077) (lf 9002812830075578630164) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 128104984289417) (lf 7084324430306089467934) (lf 128104984289417) (lf 128104984289417)) (node (lf 12953526449) (lf 1080963974449463350) (lf 12953526449) (lf 12953526449)) (node (lf 15906709733) (lf 792714907404632072) (lf 15906709733) (lf 15906709733)) (node (lf 3211559) (lf 6789167522324991524902) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 855780697364217894) (lf 77978150488493595035746308)) (node (lf 8560118009301034123400) (lf 774706003769131038) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1614019) (lf 7600923351756606799930) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 792723703497785352) (lf 15906676933) (lf 15906676933))) (node (node (lf 900812293645844612) (lf 3195245) (lf 1044936280431722552) (lf 900812293645844612)) (node (lf 61026049777679) (lf 6715389554328785485864) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772278987) (lf 1144024264971386952) (lf 15772278987) (lf 15772278987)) (node (lf 62129722466349) (lf 936830095748923404) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 253975) (lf 864785697394393132) (lf 1071971073140834364) (lf 253975)) (node (lf 101717107859607) (lf 6863008545114027376684) (lf 101717107859607) (lf 101717107859607)) (node (lf 1745107) (lf 1044951121422778380) (lf 1745107) (lf 1745107)) (node (lf 8892402629997261095088) (lf 792727002435371022) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 352291) (lf 107215269396544) (lf 352291) (lf 352291)) (node (lf 8389140541) (lf 105559559241774) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 14966980784) (lf 1728715) (lf 1728715)) (node (lf 14020088509751603462204) (lf 8707691946493453205524) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1089541) (lf 3506491) (lf 936856485773213734) (lf 1089541)) (node (lf 1053944578930204834) (lf 7084369466302363254814) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 117111747289221) (lf 927843786141843514) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 6936741458422261956616) (lf 16040911015) (lf 16040911015))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 114362364067908) (lf 7453250302387237781643)) (node (lf 7717969971) (lf 927833887449923624) (lf 7717969971) (lf 7717969971)) (node (lf 112713566560397) (lf 9371900865823608832078) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994218401956012) (lf 792727002301153292) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1261056277933621256) (lf 113262784528430) (lf 1071984268622545000) (lf 1261056277933621256)) (node (lf 466999) (lf 7822284272944942678060) (lf 466999) (lf 466999)) (node (lf 9003002017000365523092) (lf 950360686377500692) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547861) (lf 936849887092736014) (lf 16443547861) (lf 16443547861))) (node (node (lf 30239724216359) (lf 1080976073842098252) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356146207) (lf 113256140750894) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810637) (lf 1099000916571226162) (lf 1810637) (lf 1810637)) (node (lf 2089201) (lf 936839992964333604) (lf 2089201) (lf 2089201)))) (node (node (node (lf 11074117765) (lf 3457353) (lf 8707664936990316838954) (lf 11074117765)) (node (lf 97318390292645) (lf 9371783745845017919518) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486430125394151096454) (lf 900825486912454720) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175145189) (lf 6936777487219280986120) (lf 16175145189) (lf 16175145189))) (node (node (lf 5301854223) (lf 774708756708950046) (lf 8707709977384637136946) (lf 5301854223)) (node (lf 3422855189) (lf 7822284270745919422504) (lf 3422855189) (lf 3422855189)) (node (lf 8707854107422429315212) (lf 950336496316022792) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773485263) (lf 1044931879969292300) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1269909) (lf 107214598307894) (lf 1269909) (lf 1269909)) (node (lf 34638576115755) (lf 954857685445673004) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728663) (lf 1004407181514620964) (lf 1728663) (lf 1728663)) (node (lf 16577781943) (lf 6789140490831622602772) (lf 16577781943) (lf 16577781943))) (node (node (lf 57727112241189) (lf 131948912312355) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200551866551) (lf 837769594571014198) (lf 140200551866551) (lf 140200551866551)) (node (lf 106994141370981130044981282) (lf 1071972722408276028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 1098975077108449316) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 1062963872678117418) (lf 13355835527)) (node (lf 130304812884133) (lf 9371864810638310735902) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502109321) (lf 1080969471202164800) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846266603) (lf 9002857859474782650376) (lf 16846266603) (lf 16846266603))) (node (node (lf 18253709320) (lf 1080971123556745246) (lf 9002866893062316474424) (lf 18253709320)) (node (lf 1499191) (lf 1080956277062631464) (lf 1499191) (lf 1499191)) (node (lf 131405532684431) (lf 1071972718918615048) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192107185) (lf 8707709956493916209164) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10551960965571011592206) (lf 107214866743354) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 102816351084699) (lf 1080963973643681838) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777877) (lf 950362886877184042) (lf 1777877) (lf 1777877)) (node (lf 8523849851) (lf 882802293920530452) (lf 8523849851) (lf 8523849851))) (node (node (lf 101716168335497) (lf 6715371534432717832222) (lf 101716168335497) (lf 101716168335497)) (node (lf 12953575613) (lf 918834387863830582) (lf 12953575613) (lf 12953575613)) (node (lf 1876069) (lf 1099008065611399276) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 8707709969688055742500) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 1071953479478394918) (lf 1335429)) (node (lf 25841543503883) (lf 819741997224280094) (lf 25841543503883) (lf 25841543503883)) (node (lf 46734412161093) (lf 864793391358541882) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 7010501413119470108680) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 3342703) (lf 855787295105073212) (lf 1006739467)) (node (lf 11142328850567594819598) (lf 7527046293573482151976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1679437) (lf 927853679867445324) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 6567779557548658819084) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12282159251) (lf 94568939520044) (lf 9003056046445689634876) (lf 12282159251)) (node (lf 135802505322675) (lf 819749696624312364) (lf 135802505322675) (lf 135802505322675)) (node (lf 1744981) (lf 1098994316951322636) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 8707628892800135020558) (lf 16846332147) (lf 16846332147))) (node (node (lf 1466531) (lf 105561438314560) (lf 1466531) (lf 1466531)) (node (lf 12953559227) (lf 918844280247222318) (lf 12953559227) (lf 12953559227)) (node (lf 1663131) (lf 129757338796140) (lf 1663131) (lf 1663131)) (node (lf 14093884496544365527102) (lf 8560136008302017871892) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 828759099868381226) (lf 4630585349)) (node (lf 1417261) (lf 819742000042917918) (lf 1417261) (lf 1417261)) (node (lf 8412670170696942895236) (lf 9371900854828492554298) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129453998121) (lf 8781415865796572561416) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5167751181) (lf 3473789) (lf 129756332163180) (lf 5167751181)) (node (lf 837769598262853778) (lf 1144006672784932904) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912724033677) (lf 1080977168588996686) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574799) (lf 7231889365801174908940) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3959676955) (lf 131954482479150) (lf 8781713156148537688168) (lf 3959676955)) (node (lf 4362543145) (lf 9371810775139363586092) (lf 4362543145) (lf 4362543145)) (node (lf 778263) (lf 1044951121959649300) (lf 778263) (lf 778263)) (node (lf 7986896951) (lf 936853185627668494) (lf 7986896951) (lf 7986896951))) (node (node (lf 88859811120685952352403462) (lf 954876383787122766) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638576148511) (lf 1080980466318344238) (lf 34638576148511) (lf 34638576148511)) (node (lf 778271) (lf 1044951124375568440) (lf 778271) (lf 778271)) (node (lf 3162371) (lf 6789167521225479897124) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3359055) (lf 8560118005998136262698) (lf 13221798021)) (node (lf 103915460059301) (lf 7822284265248361283614) (lf 103915460059301) (lf 103915460059301)) (node (lf 12101532535098123534344) (lf 918839883542921280) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15638241449) (lf 7010591485112017682440) (lf 15638241449) (lf 15638241449))) (node (node (lf 113810124955783) (lf 878304192522305566) (lf 9002866889763781591090) (lf 113810124955783)) (node (lf 4094107669) (lf 9371810772940340330536) (lf 4094107669) (lf 4094107669)) (node (lf 12322848423038629232654) (lf 950352988990685192) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1080995317913796814) (lf 936846588423585804) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12684845205) (lf 1144021519950659638) (lf 12684845205) (lf 12684845205)) (node (lf 94905178124558541550600218) (lf 1080958476085887020) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023623) (lf 1099000915631702052) (lf 2023623) (lf 2023623)) (node (lf 2023609) (lf 8560027921910960783380) (lf 2023609) (lf 2023609))) (node (node (lf 31338833158153) (lf 10939760736) (lf 31338833158153) (lf 31338833158153)) (node (lf 1144019871287689398) (lf 7600923349557583544374) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1876163) (lf 1062965523287736382) (lf 1876163) (lf 1876163)) (node (lf 3408145) (lf 936846590034198564) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1122313) (lf 3473761) (lf 828760199782662194) (lf 1122313)) (node (lf 8707655931444491223180) (lf 9371873817837565493278) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035209) (lf 9372026958916594040896) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 936856483759947784) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 1144021518340046878) (lf 1098992670636671032) (lf 12013723795)) (node (lf 34638307680295) (lf 9372026945722454507560) (lf 34638307680295) (lf 34638307680295)) (node (lf 8781650092566125265038) (lf 950350790235832332) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194321) (lf 936856484028383244) (lf 16175194321) (lf 16175194321))) (node (node (lf 10671579279) (lf 1144016570873266234) (lf 10671579279) (lf 10671579279)) (node (lf 9224227824150620029082) (lf 900822184887795758) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761883) (lf 1062965521945559082) (lf 761883) (lf 761883)) (node (lf 17114816755) (lf 1071953478270435348) (lf 17114816755) (lf 17114816755))) (node (node (lf 97318121808009) (lf 756691605259616286) (lf 97318121808009) (lf 97318121808009)) (node (lf 1581247) (lf 9371873831031705026614) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 6936606350433440595976) (lf 7047258149) (lf 7047258149)) (node (lf 3522847) (lf 1044949473765949476) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 8560118003799113007142) (lf 1335431)) (node (lf 90068884532267570048622626) (lf 918821190502826014) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 97926681115943859833552900) (lf 8855337977568157040698) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986864231) (lf 792724803009429512) (lf 7986864231) (lf 7986864231))) (node (node (lf 10403029131) (lf 3482023) (lf 1062952877964492860) (lf 10403029131)) (node (lf 1080969475564863656) (lf 8855211866882985787432) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 12249124496039062568972) (lf 1080976068271931468) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 130307900154029) (lf 936838891842076684) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 819742003734659206) (lf 1144021519279570988) (lf 1044949475510779966) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 7527109346167288709164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632852) (lf 1044951121556996110) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315699) (lf 855780695753605134) (lf 16846315699) (lf 16846315699))) (node (node (lf 95119098552453) (lf 918844288233209928) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564735) (lf 109959484866606) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 950360688390766642) (lf 6510321749) (lf 6510321749)) (node (lf 17114816751) (lf 1098992668220751892) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 114361021841450) (lf 2483200005)) (node (lf 33538124898317) (lf 7084387480700872769566) (lf 33538124898317) (lf 33538124898317)) (node (lf 6912811079) (lf 1080966173472718906) (lf 6912811079) (lf 6912811079)) (node (lf 13282128667113555558440) (lf 855780695350951944) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112711552835723) (lf 3383707) (lf 1071986465498316908) (lf 112711552835723)) (node (lf 8929061901273685835922) (lf 9371765736944066543656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 130306960629957) (lf 1144030862041153620) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438291503) (lf 8781415867995595816972) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1269907) (lf 837769597188259894) (lf 1269907) (lf 1269907)) (node (lf 12953526455) (lf 9371846803936382615596) (lf 12953526455) (lf 12953526455)) (node (lf 103367511432038938879508502) (lf 116010289233956) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023667) (lf 936856484162600974) (lf 2023667) (lf 2023667))) (node (node (lf 819747502366670982) (lf 116554675683363) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 69823216705567) (lf 8322285614) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401457348696) (lf 1099000916973879352) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227907) (lf 9002776810074652622884) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617319431) (lf 3375445) (lf 936852087995072554) (lf 2617319431)) (node (lf 130303739125901) (lf 900806793335734302) (lf 130303739125901) (lf 130303739125901)) (node (lf 110514274869385) (lf 7822347334334842257472) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789159081) (lf 8707691939896383438856) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113260302033034) (lf 918841536971112478) (lf 9003074055346641010738) (lf 113260302033034)) (node (lf 7852204053) (lf 9371846801737359360040) (lf 7852204053) (lf 7852204053)) (node (lf 114912858300615) (lf 1004403881100640264) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974385) (lf 6936804511016068513804) (lf 1974385) (lf 1974385))) (node (node (lf 1548429) (lf 878307492936286266) (lf 1548429) (lf 1548429)) (node (lf 103916399648923) (lf 9372026947921477763116) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777753) (lf 950362886608748582) (lf 1777753) (lf 1777753)) (node (lf 16443580601) (lf 936839991890591764) (lf 16443580601) (lf 16443580601))) (node (node (lf 10920724715757726105608) (lf 139651063988320) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1581121) (lf 864791192335286326) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 1071972722945146948) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 7010591500505180471332) (lf 3522833) (lf 3522833)))) (node (node (node (lf 598025) (lf 3162467) (lf 114361156108338) (lf 598025)) (node (lf 34637770743847) (lf 9371900839435329765406) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560262138234951729288) (lf 927851480844189768) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 1071971069651173384) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5704425491) (lf 878304193193394216) (lf 936853188714676284) (lf 5704425491)) (node (lf 93696104730989123407757334) (lf 864785690750468140) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178595529) (lf 950357387305697292) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057856689) (lf 1098992667683880972) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12819095695) (lf 918839882200645667) (lf 12819095695) (lf 12819095695)) (node (lf 1548349) (lf 102261024309294) (lf 1548349) (lf 1548349)) (node (lf 1827037) (lf 116010826203192) (lf 1827037) (lf 1827037)) (node (lf 16846250171) (lf 7010564470111323176980) (lf 16846250171) (lf 16846250171))) (node (node (lf 128104447385737) (lf 774706000413687838) (lf 128104447385737) (lf 128104447385737)) (node (lf 12953559217) (lf 1080963973644025910) (lf 12953559217) (lf 12953559217)) (node (lf 7852564549) (lf 6936615357632695353352) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 9003056033251550101540) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597579) (lf 3506487) (lf 8560136018197622521894) (lf 1597579)) (node (lf 102815948431499) (lf 1080950779504082974) (lf 102815948431499) (lf 102815948431499)) (node (lf 125908377215173) (lf 8855355991966666555450) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 936839991085285384) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 3252619) (lf 114361961414718) (lf 11476787339)) (node (lf 1080969475564863656) (lf 837761893560336424) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 114912724082885) (lf 1144026463994871884) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307497500845) (lf 6789149493632830849036) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1261056275651919880) (lf 107214866432046) (lf 1062963874422947908) (lf 1261056275651919880)) (node (lf 9076653869361651826838) (lf 9371783753541599313964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 950350790772703252) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329300565) (lf 1071953477867782158) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 8412490009117514285188) (lf 109964250021960) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823350956091) (lf 112156629106734) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389369941) (lf 950367285460631602) (lf 8389369941) (lf 8389369941)) (node (lf 17114718399) (lf 792724804888477732) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 1098975077511102506) (lf 10000343173)) (node (lf 59927477723173) (lf 7822257243650597011486) (lf 59927477723173) (lf 59927477723173)) (node (lf 13490512007) (lf 7600959383852160712768) (lf 13490512007) (lf 13490512007)) (node (lf 132506789404873) (lf 1062946278210371592) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13758734477) (lf 3506559) (lf 8707691962986127622194) (lf 13758734477)) (node (lf 7852204083) (lf 9371783751342576058408) (lf 7852204083) (lf 7852204083)) (node (lf 8707854109071898132676) (lf 131949717749856) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192090831) (lf 846773496364630028) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10671579275) (lf 900827140072210486) (lf 10671579275) (lf 10671579275)) (node (lf 1531963) (lf 927836087681400876) (lf 1531963) (lf 1531963)) (node (lf 2023641) (lf 950360687451242532) (lf 2023641) (lf 2023641)) (node (lf 17114783987) (lf 1071971070053826574) (lf 17114783987) (lf 17114783987))) (node (node (lf 1035927981061849222) (lf 1080980471888609364) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 69823216607263) (lf 139646433460270) (lf 69823216607263) (lf 69823216607263)) (node (lf 193520556818520) (lf 122609506680892) (lf 193520556818520) (lf 193520556818520)) (node (lf 3350935) (lf 855780697230000164) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3490133) (lf 936856486041649194) (lf 11208302727)) (node (lf 103915728511117) (lf 7822338308443889827870) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311039013061) (lf 954868680561950784) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449976939) (lf 936852085713371144) (lf 7449976939) (lf 7449976939))) (node (node (lf 149534520999944) (lf 107212987695134) (lf 8560136028093227171896) (lf 149534520999944)) (node (lf 7852040213) (lf 927833888658145320) (lf 7852040213) (lf 7852040213)) (node (lf 131405666967695) (lf 116012436488200) (lf 131405666967695) (lf 131405666967695)) (node (lf 202317723697256) (lf 8560117989505461846028) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 14832279693) (lf 954870335869190202) (lf 14832279693) (lf 14832279693)) (node (lf 105015911276715) (lf 918834384642424878) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288969) (lf 116010289283114) (lf 6510288969) (lf 6510288969)) (node (lf 1777849) (lf 801737500627714068) (lf 1777849) (lf 1777849))) (node (node (lf 128104447402149) (lf 139648916504700) (lf 128104447402149) (lf 128104447402149)) (node (lf 1441187619047702584) (lf 900819989354315830) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 134154580263028) (lf 1925283) (lf 1925283)) (node (lf 3473689) (lf 9002839860469435924516) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110512261111941) (lf 3178857) (lf 1098976177425383474) (lf 110512261111941)) (node (lf 61027123585067) (lf 1080950780309930014) (lf 61027123585067) (lf 61027123585067)) (node (lf 5302231115) (lf 954873080487510088) (lf 5302231115) (lf 5302231115)) (node (lf 68726792478797) (lf 6051198665889813790732) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14295408787) (lf 107213659013160) (lf 8707746011679214305340) (lf 14295408787)) (node (lf 135802102669491) (lf 94564442816556) (lf 135802102669491) (lf 135802102669491)) (node (lf 131955422773448) (lf 950363984375562252) (lf 131955422773448) (lf 131955422773448)) (node (lf 16175145169) (lf 936838891976294414) (lf 16175145169) (lf 16175145169))) (node (node (lf 1573022) (lf 927848738507571264) (lf 1573022) (lf 1573022)) (node (lf 4094124077) (lf 900825483422728238) (lf 4094124077) (lf 4094124077)) (node (lf 1810587) (lf 116011228856382) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675347548) (lf 6936804515414115024916) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6789194545579406164104) (lf 7379472335485979164702) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12953526449) (lf 9372026953419035902006) (lf 12953526449) (lf 12953526449)) (node (lf 16443580645) (lf 6789068426640514777096) (lf 16443580645) (lf 16443580645)) (node (lf 3227943) (lf 8707628905994274553894) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 1106053) (lf 3244331) (lf 114361021808678) (lf 1106053)) (node (lf 8560118009301034107016) (lf 8855211861385427648542) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1630403) (lf 7822284280641524072506) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 6567779555349635563528) (lf 15906676901) (lf 15906676901))) (node (node (lf 109962438189190) (lf 3244397) (lf 1062950678941237304) (lf 109962438189190)) (node (lf 61027123585039) (lf 6862963506918730334248) (lf 61027123585039) (lf 61027123585039)) (node (lf 13893197963) (lf 1080973870054113352) (lf 13893197963) (lf 13893197963)) (node (lf 68726792429645) (lf 9002677717688710758412) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 450583) (lf 864785690951942188) (lf 1098992670905106492) (lf 450583)) (node (lf 135802102669479) (lf 7084369473998944649260) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728707) (lf 1062965519932293132) (lf 1728707) (lf 1728707)) (node (lf 1990771) (lf 6789167509130851991566) (lf 1990771) (lf 1990771))) (node (node (lf 1351843) (lf 1080971125838446656) (lf 1351843) (lf 1351843)) (node (lf 68723839311917) (lf 1080969471201902638) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056403) (lf 127557510234216) (lf 2056403) (lf 2056403)) (node (lf 2089087) (lf 9002839851673342902292) (lf 2089087) (lf 2089087)))) (node (node (node (lf 872488965) (lf 3350935) (lf 1098992669428711462) (lf 872488965)) (node (lf 1053936882281627786) (lf 7379517371482252951582) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8412670172896167502018) (lf 9371873833230728282170) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15503777959) (lf 936842190108573704) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 3391869) (lf 1062957276011003972) (lf 1155085)) (node (lf 102816619585683) (lf 92365419561000) (lf 102816619585683) (lf 102816619585683)) (node (lf 130305886871693) (lf 1080977167783559246) (lf 130305886871693) (lf 130305886871693)) (node (lf 1067481769849749676) (lf 6567806579146423091212) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1269787) (lf 116561319460910) (lf 1099005866386817128) (lf 1269787)) (node (lf 35737953558569) (lf 864785692898099244) (lf 35737953558569) (lf 35737953558569)) (node (lf 729159) (lf 950362885400789012) (lf 729159) (lf 729159)) (node (lf 134706416615636) (lf 936852086116024334) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 88859811120685952419553314) (lf 112161125793868) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823350956079) (lf 113258019799086) (lf 69823350956079) (lf 69823350956079)) (node (lf 794719) (lf 950362887816708152) (lf 794719) (lf 794719)) (node (lf 2089153) (lf 8560036937906308562980) (lf 2089153) (lf 2089153)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 6936804527508742930474) (lf 13221601413)) (node (lf 103915728511147) (lf 7379562407478526738462) (lf 103915728511147) (lf 103915728511147)) (node (lf 1646665) (lf 9371846814931498893376) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 936846588155150344) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5301985295) (lf 878296495940796446) (lf 9002857882564526833714) (lf 5301985295)) (node (lf 7852154917) (lf 864783493874843688) (lf 7852154917) (lf 7852154917)) (node (lf 8707854109071898083468) (lf 1004379691844468744) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773452495) (lf 1062946278478807052) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1269901) (lf 100066497888310) (lf 1269901) (lf 1269901)) (node (lf 94902964506261946789871642) (lf 8855392013067104190508) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827015) (lf 1062965521542905892) (lf 1827015) (lf 1827015)) (node (lf 2023669) (lf 6936714443421567451156) (lf 2023669) (lf 2023669))) (node (node (lf 31338833174537) (lf 131952334995552) (lf 31338833174537) (lf 31338833174537)) (node (lf 140200551866527) (lf 9371783759039157452854) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892581) (lf 1098994320172548156) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 6789203550022498926628) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 1071971071932874794) (lf 11208417415)) (node (lf 130303739076749) (lf 927828391100006430) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595131529) (lf 105561438552128) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 936853185225015304) (lf 15906726091) (lf 15906726091))) (node (node (lf 3422724115) (lf 89620801880094) (lf 936856486981173304) (lf 3422724115)) (node (lf 34638441930803) (lf 92367299018792) (lf 34638441930803) (lf 34638441930803)) (node (lf 8781650092566125297862) (lf 1098994316682887176) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194345) (lf 8781496932788888633356) (lf 16175194345) (lf 16175194345))) (node (node (lf 10551960982613777399830) (lf 1080971125435793466) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 138001260109995) (lf 100063880069166) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777865) (lf 950367284923760682) (lf 1777865) (lf 1777865)) (node (lf 8389615675) (lf 114361021661204) (lf 8389615675) (lf 8389615675))) (node (node (lf 128105521160359) (lf 6862945487022662680606) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115691389105) (lf 9371864823832450269238) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315726437) (lf 5460866824533992112136) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 9002857874867945439268) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 6936777503711955402790) (lf 1597573)) (node (lf 58827026571307) (lf 837756396002197534) (lf 58827026571307) (lf 58827026571307)) (node (lf 55531042054213) (lf 9371810782835944980538) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 936838891573641224) (lf 1892455) (lf 1892455))) (node (node (lf 2885787659) (lf 3375473) (lf 882808892869345340) (lf 2885787659)) (node (lf 106114751766697) (lf 7600833269868454576168) (lf 106114751766697) (lf 106114751766697)) (node (lf 59928551661581) (lf 954875277631717452) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824868412175078228012) (lf 6789140486433576091660) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10671546503) (lf 107213927219244) (lf 8781713131959281877052) (lf 10671546503)) (node (lf 135801968418983) (lf 819749698503360556) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135043605) (lf 950352989393338382) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 8781415869095107444750) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351717) (lf 107215269625920) (lf 1351717) (lf 1351717)) (node (lf 12685107373) (lf 954873077803057198) (lf 12685107373) (lf 12685107373)) (node (lf 2056347) (lf 130856045117550) (lf 2056347) (lf 2056347)) (node (lf 14093884494345342271550) (lf 8707709960891962720276) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1409392645) (lf 3473729) (lf 846773498377895978) (lf 1409392645)) (node (lf 33538124898341) (lf 8855256897381701435422) (lf 33538124898341) (lf 33538124898341)) (node (lf 8412670172895966150788) (lf 1080966172667281466) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282160193960349040712) (lf 801737499822407688) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9887797121270128132100) (lf 3506557) (lf 130855843790958) (lf 9887797121270128132100)) (node (lf 1089973376620322978) (lf 7084369471799921393704) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 130306960662733) (lf 1144027563506499662) (lf 130306960662733) (lf 130306960662733)) (node (lf 69826572574767) (lf 936842190377009164) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3959644179) (lf 10939760686) (lf 3959644179) (lf 3959644179)) (node (lf 532537) (lf 7822320301741961707564) (lf 532537) (lf 532537)) (node (lf 974919) (lf 1062965520469164052) (lf 974919) (lf 974919)) (node (lf 8523800679) (lf 8560145012202737745934) (lf 8523800679) (lf 8523800679))) (node (node (lf 100616656707719) (lf 113262784675918) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823216705591) (lf 116556554731566) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827023) (lf 1062965522885083192) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 6936741473815424745508) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7231862348606289805445) (lf 3457359) (lf 8707691958588081111082) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 864777996316704798) (lf 95119232770189) (lf 95119232770189)) (node (lf 12101532535098123517960) (lf 8855355995265201438784) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 128108474212521) (lf 7231952413996934955016) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 86871016292486) (lf 864780749256523806) (lf 8707746006181656166450) (lf 86871016292486)) (node (lf 7852236857) (lf 7822320299542938452008) (lf 7852236857) (lf 7852236857)) (node (lf 12322920488879339945998) (lf 116010289004552) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1144046262788374734) (lf 8560090967907697573900) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1220749) (lf 864793387331960867) (lf 1220749) (lf 1220749)) (node (lf 105016045559987) (lf 94566322274348) (lf 105016045559987) (lf 105016045559987)) (node (lf 1630359) (lf 950352991003951142) (lf 1630359) (lf 1630359)) (node (lf 2007273) (lf 8707601874500905631764) (lf 2007273) (lf 2007273))) (node (node (lf 57728185999397) (lf 8322285635) (lf 57728185999397) (lf 57728185999397)) (node (lf 1144019871287689374) (lf 7822284278442500816950) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1876131) (lf 1099000917376532542) (lf 1876131) (lf 1876131)) (node (lf 3440913) (lf 8707664933691781955620) (lf 3440913) (lf 3440913)))) (node (node (node (lf 73735) (lf 3490145) (lf 846774598292176946) (lf 73735)) (node (lf 8707709976289488486540) (lf 954849988864278558) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8560262142083443769540) (lf 1144019866925105216) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943787) (lf 8560172030501967134728) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013756563) (lf 774711505823563816) (lf 8707908139066776682552) (lf 12013756563)) (node (lf 93694038668630720082395158) (lf 1144006672785571880) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8781650092016033906830) (lf 950352989259120652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194289) (lf 1044949472155336716) (lf 16175194289) (lf 16175194289))) (node (node (lf 12819095707) (lf 1144021520219095098) (lf 12819095707) (lf 12819095707)) (node (lf 9224227824150619963546) (lf 918836583665713198) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1007691) (lf 1071972721200316458) (lf 1007691) (lf 1007691)) (node (lf 17114816747) (lf 1098975076034707476) (lf 17114816747) (lf 17114816747))) (node (node (lf 128104984289445) (lf 8855193846986918133790) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115557171377) (lf 954863183003811894) (lf 106115557171377) (lf 106115557171377)) (node (lf 7852630117) (lf 936825697433911304) (lf 7852630117) (lf 7852630117)) (node (lf 3178789) (lf 1062963872275464228) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597575) (lf 3506485) (lf 8707691956389057855526) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 927828389891784734) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117111747322053) (lf 900822188377571386) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 6789149491433807593480) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476770955) (lf 3506545) (lf 1071960077219250236) (lf 11476770955)) (node (lf 131953275011240) (lf 774711503206318120) (lf 131953275011240) (lf 131953275011240)) (node (lf 12249124504285601153036) (lf 112158508318796) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057823949) (lf 8707601870102859120652) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3825393673) (lf 100066497314862) (lf 1062963874020294718) (lf 3825393673)) (node (lf 9076653869361651925158) (lf 7822257251347178405932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771141) (lf 1062965520066510862) (lf 134704738771141) (lf 134704738771141)) (node (lf 9224480056519836713138) (lf 882802293517877262) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 125905692598437) (lf 954873085252239432) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356244535) (lf 1144024264971190318) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321741) (lf 1004403883919212594) (lf 6510321741) (lf 6510321741)) (node (lf 17114816703) (lf 9003056024455457079316) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 1044931881982558250) (lf 4630683653)) (node (lf 59927477723179) (lf 7379535385880762466334) (lf 59927477723179) (lf 59927477723179)) (node (lf 4899528711) (lf 9372026955618059157562) (lf 4899528711) (lf 4899528711)) (node (lf 13282160193960348811304) (lf 882802293115224072) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 11610988677) (lf 3408255) (lf 1099008063262589036) (lf 11610988677)) (node (lf 4094107699) (lf 7084387486198430908456) (lf 4094107699) (lf 4094107699)) (node (lf 121509793800333) (lf 1080980467123880020) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438094895) (lf 9002776796880513089548) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1269899) (lf 878304194132918326) (lf 1269899) (lf 1269899)) (node (lf 12416639145) (lf 918828888426643500) (lf 12416639145) (lf 12416639145)) (node (lf 1777875) (lf 122607359000612) (lf 1777875) (lf 1777875)) (node (lf 2089207) (lf 8560172033800502018062) (lf 2089207) (lf 2089207))) (node (node (lf 1035927981128999074) (lf 116559172075604) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 34638307647519) (lf 139646433230894) (lf 34638307647519) (lf 34638307647519)) (node (lf 1585320401457348696) (lf 950363987596787772) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3252619) (lf 801737501701455908) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617368583) (lf 3391829) (lf 8707709972986590625834) (lf 2617368583)) (node (lf 103915728511141) (lf 8855337962174994251806) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035271) (lf 927847082797678656) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638012073) (lf 8781478916191355863048) (lf 15638012073) (lf 15638012073))) (node (node (lf 113260302033030) (lf 927848736225869854) (lf 7010609525898806263864) (lf 113260302033030)) (node (lf 4093943829) (lf 918826689403387944) (lf 4093943829) (lf 4093943829)) (node (lf 131405666967755) (lf 950362884595482632) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856946281) (lf 7010591487311040937996) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1810573) (lf 900827140340645946) (lf 1810573) (lf 1810573)) (node (lf 138001394393267) (lf 1144008871808827436) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510288981) (lf 950367284655325222) (lf 6510288981) (lf 6510288981)) (node (lf 16443449529) (lf 792727002838024212) (lf 16443449529) (lf 16443449529))) (node (node (lf 97318121824421) (lf 131952335093872) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356260921) (lf 9371810780636921724982) (lf 35738356260921) (lf 35738356260921)) (node (lf 1892515) (lf 1098994320709419076) (lf 1892515) (lf 1892515)) (node (lf 3375385) (lf 936849888569131044) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4899282953) (lf 3195235) (lf 1044932981896839218) (lf 4899282953)) (node (lf 25841409253391) (lf 1080950779504492574) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443769480) (lf 927851482723237960) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 1098992667415445512) (lf 1941613) (lf 1941613))) (node (node (lf 5704425491) (lf 864783498371137576) (lf 8707718990081450033212) (lf 5704425491)) (node (lf 105015777091763) (lf 918828887084220460) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178579145) (lf 950360685840629772) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175177937) (lf 9003074034455920082956) (lf 16175177937) (lf 16175177937))) (node (node (lf 105014031999119) (lf 918839888039215168) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362575931) (lf 1080966172666970158) (lf 4362575931) (lf 4362575931)) (node (lf 1810643) (lf 122607895969848) (lf 1810643) (lf 1810643)) (node (lf 1144052310303654074) (lf 936846588960456724) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 101716705222793) (lf 6715389548831227346974) (lf 101716705222793) (lf 101716705222793)) (node (lf 12953559217) (lf 100063880413238) (lf 12953559217) (lf 12953559217)) (node (lf 7852564517) (lf 936826796945555464) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 9003074047650059616292) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335443) (lf 3522871) (lf 8707709970787567370278) (lf 1335443)) (node (lf 129205167038635) (lf 86869740470302) (lf 129205167038635) (lf 129205167038635)) (node (lf 117111478853765) (lf 918836586887086138) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 8560036922513145774088) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 3449251) (lf 1062953977476120638) (lf 13624270987)) (node (lf 1466419) (lf 864783491727212584) (lf 1466419) (lf 1466419)) (node (lf 130306155323595) (lf 954876377143345230) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080994218402152652) (lf 7010510422517748121612) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1261056277933637652) (lf 107215269134382) (lf 1098992671441977412) (lf 1261056277933637652)) (node (lf 9076653868811560468630) (lf 7379562415175108132908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406084) (lf 950352989795991572) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389566565) (lf 1098975075632054286) (lf 8389566565) (lf 8389566565))) (node (node (lf 1026913085091496068) (lf 1144024269602144328) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356211759) (lf 112158508154926) (lf 35738356211759) (lf 35738356211759)) (node (lf 8389369933) (lf 116012436832306) (lf 8389369933) (lf 8389369933)) (node (lf 140204578889919) (lf 6789149506826970382372) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 6789203553321033809962) (lf 11074084997)) (node (lf 59926403915789) (lf 837756398552432670) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503843527) (lf 7822320312737077985344) (lf 15503843527) (lf 15503843527)) (node (lf 15638257865) (lf 1071953477465128968) (lf 15638257865) (lf 15638257865))) (node (node (lf 918828891447050372) (lf 3539327) (lf 9002839868166017318962) (lf 918828891447050372)) (node (lf 4094058533) (lf 7379562412976084877352) (lf 4094058533) (lf 4094058533)) (node (lf 8117504253868195217548) (lf 1144046255204073568) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203907735783) (lf 855780695619387404) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12550660251) (lf 918841538581725238) (lf 12550660251) (lf 12550660251)) (node (lf 34638710399027) (lf 8855364991469339918380) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777815) (lf 1004403882979688484) (lf 1777815) (lf 1777815)) (node (lf 16577880247) (lf 6272631656766815633428) (lf 16577880247) (lf 16577880247))) (node (node (lf 1384489) (lf 116559172304980) (lf 1384489) (lf 1384489)) (node (lf 106115691405495) (lf 7084387493895012302902) (lf 106115691405495) (lf 106115691405495)) (node (lf 843877) (lf 1044951124644003900) (lf 843877) (lf 843877)) (node (lf 3514795) (lf 114361021792292) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 3539285) (lf 8707746001783609655338) (lf 13355786375)) (node (lf 130304812916909) (lf 918821191845249054) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107132035269) (lf 8855392024062220468288) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742763) (lf 8560136001704948105224) (lf 7315742763) (lf 7315742763))) (node (node (lf 149534520999944) (lf 1080950779503992862) (lf 8707709980683172020280) (lf 149534520999944)) (node (lf 11363464596172407341076) (lf 9371873823335123632168) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 131405532717255) (lf 122609506254856) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192107241) (lf 8707691942095406694412) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14832607381) (lf 102261024309283) (lf 14832607381) (lf 14832607381)) (node (lf 138001528610995) (lf 927841584031383598) (lf 138001528610995) (lf 138001528610995)) (node (lf 794713) (lf 122607359049770) (lf 794713) (lf 794713)) (node (lf 15638143161) (lf 828759098391986196) (lf 15638143161) (lf 15638143161))) (node (node (lf 101716705222823) (lf 139651063988348) (lf 101716705222823) (lf 101716705222823)) (node (lf 175926223028284) (lf 9371846809433940754486) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990851) (lf 1062977069569114216) (lf 1990851) (lf 1990851)) (node (lf 3490073) (lf 7010609514903689986084) (lf 3490073) (lf 3490073)))) (node (node (node (lf 92368171745412) (lf 3211625) (lf 846777896827060280) (lf 92368171745412)) (node (lf 61026049810447) (lf 9372026940224896368670) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893214411) (lf 9371900862525073948744) (lf 13893214411) (lf 13893214411)) (node (lf 62129722662989) (lf 792714907673067532) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 14295408773) (lf 1144021519011135528) (lf 8781532987974186729532) (lf 14295408773)) (node (lf 105015777091751) (lf 1080958476085477420) (lf 105015777091751) (lf 105015777091751)) (node (lf 131955422757064) (lf 1004407179904008204) (lf 131955422757064) (lf 131955422757064)) (node (lf 16175145137) (lf 792724803412082702) (lf 16175145137) (lf 16175145137))) (node (node (lf 1335331) (lf 954868685058244672) (lf 1335331) (lf 1335331)) (node (lf 8389107771) (lf 918839882200645678) (lf 8389107771) (lf 8389107771)) (node (lf 1827019) (lf 122608298623038) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675347516) (lf 7010591491709087449108) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8560118009301034123428) (lf 7527046288075924013086) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1581241) (lf 1144014369366966326) (lf 1581241) (lf 1581241)) (node (lf 15638241477) (lf 7010429355525432049672) (lf 15638241477) (lf 15638241477)) (node (lf 3326247) (lf 801737501835673638) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p41474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x383c15c82c71ca248363aa8e76a40b220c3f780251c1e00c42f6912f037e073c71c8e512406097c1f78e73240a482e36a829aa40b197c3469187091a39b49028e4705f20cea904c2f903121c3c3a482b1002603b40dd92078c4e154a902c0251c1e0b141638e011cee45c60259170a40706240128e0f1cba3f8c15f82d91c8e39dc17c870f2261480633186a0a3ff050c0a08022a3fb201c3db91848f5b1eb400251fb80c6089c2e881bc8f631ec400251f98e1e39da8fbc6070d4105de0bb80cea3eb19c42c851f3880a12e42175135830e44d23f0c4b5094616423e0c7c10fc147c62c584c2833f061c300819ea3df181c8f6c187033d47ae0328552a3d3101421751e780d2154a8f2c6190cb1478e260848f15ed461e32f8185011e123c8c351e180c606e28efc09d0da147760da81b70022174411551db8c16066e0c3819aa30f461c10b488b81d646923dec7bd1115476645087f8a3af1d5473851d5830e0134306819ea3a717bc2018033091e1054390868e8ffb220c346419983321fe23dbc7b70ff921ee2e287bd10f500960128e38a3a3138c2c851cf880e019427286230889465e8cb8e26a39b197c10a51cb8d3e467e33286670b211ebe0af85908367178c01181b30f5d464e6f78e73080a39b4260848f12451ebe2f180230e8a131e089831c8437006410e82b28343061c305870f0342002c15841998f5e21f43184025830e00948cf8e51098e380415d9193059a0b540cc8e471c4e397473b81bf03ae07bc38781850c16387473881a10c26002c02291a5056237bc19e834f05ca399c8c681a7043646b63fd88a31009468e0eb8187234606742e385c92359468e0038009037217441134199804a466c73681870336468c0cc51c99ce6389c8e3c669044d086e047821b0cb6198432f8e751ce61b94350518d84ea463471351c58df21a828e1c187001206828e0c13906d946361418281231946fe0c381a0a37b46d43e146a9830e1aa28ddc405009a183421551b9880a0134306842ca36f061c300819aa36b228440151b3829e37ba8d6c1b90e0f004411344c7809200948cf8e51030e06840cc85cb0c02182c0eb8e77059e397415e8e4701d644c4159873b069e1d8429f831c8983131c2bc84c0804b061c12d825704b209147398e5d1bde389c01287071cda18340cf81eb1ca246b470091b3236a46bc8d851b58a3a0b3c73b51b1880a46c421751b381d60adc72351b18046169424184c2a35f004c08051ad9ca20b3472e51aba2d605828d4c68f015e22243e3c8650f8d469e2b191918b46148a8c7c7c51077227441d470784b237bc019825b1ce6123c2f8840304ae39741228e27004a023c32f8185045a061c383819f0b96182c73b877b0d1e220c44387af0f6e200c41d8219082a0cf41a1850f1c8e4644700470784b237bc019825b1ce6123c12b82451c4e023c1168187037e075c0f78e1d1ce2184c38387af231d1c1e7398def0be2100c047865f030a39743fc880310ea461410b82190b8a37dc13a833d06861c1c7338e470566004c00c8175019d0096047865f030a08b40c3800b004a01340248e6d1c02100c2f8848f015e1f0c3e287af0f6e200c41d8219082a0cf41a1850f1c8e39dc8d2c70f0565467e0f58187233639b48cf819b2347012470080451bde00940048403030e17242f286070c1639cc73b848f0a1e105441d87b70f8a089c71391a1811e08e4057519f83d646760c38198a337061c026860d0339466644e87f2a32b19cc0518228a327464c70091951ca207ac0cd81990b92182c0048e7704520b2416d8e47232f0d4c72e5195859a0aec16a8e5d1c8e39dc1a9860b0e1e0acc00581a0a32701240cc81a103d6172c3058e511cee0b3c15e8e5d1c8e0d4c8c8c0eb0565463e3e180aea31b37dc73a918b813a46263378226a30f1a3440188a111051aa61a782ad055e002c2e581a08d4b1a942e486a8a30b061402b82770351460e3e580d7916a1f8a06ac0d50022035a7f1ce0f1cba0b5c7004f8d831a04d409c82b29e9b3e347a682db1fc53e3616c82dd1f19460602a8613035138fe7108e3504fa38fa8bfc13722fb028c2c8409b8a7214dc04d917b813e16428bcc09d0cd208aa422c8951089456e381829a9f3716bc8ad4463830606040c28f9a88a7118c229855299ff19bc3664cfd99fa33fc2a951778ce2089a8bac37122e71dd43b985e2827b452c0bc813d004511e630981aa88e711e429d8472a2e3101428e8609085d45be0c3860d034119ae336866b0b2145b624285910cd613ba8b5c135026e008a8b4c8690c7322a442b46378c7216fc31b5167827a02928b2c8a910d1458e23e8492a2c3121c277515f830e062410148518b62154c3c985908f3f16c42a9879f0b211efe3df88508a5b14cc296878aa2bb16bc21c847f09e213a28adc43909d9456623f84bca2af1dc438a82b28da319bc11546cf8da2174436751558fc622d43eb51538f1645463f588711179453e3a285e2a29b088c11381390ce20dae339859086d30dac2c78368a297042c09d8178a2930c8c1cb82a105e5451e08380fb02414516150837705c1450e2d385570b2a16e28a0c10902cd44fe2cb8492a27b169c2af85bca277165c89cc5a7226f157c2da4095812a02642c8513580920682899c18504fa0d0410a513181d60ac2897c1810325) (q (ReplayFast.packedGroup 6 0x200e06787f980c2154a3f9c6190d951ece0488277042d1d7e18492048eaf05d41e546a38e7616fe2b386570ec111e603481b8850306040e08283034d085604e8226835b38e41fe8757035a00947f141ad8eae397435182f91c3a0bdc73382e51c7200947078181035a0a04116824b04c2389c6f78275042a22842df42158ff2200c10a4281831a1a8c17c8e1d05ee1d5c8ef8281245646ca140ce67231a397457a8385160106b63ab8e5d0d460be470e82f71cce477c153818d004a383c739823d029e37bc0d6918d0502478c73642818096040472e802508f2383a0d6c0251c1e06348ef86a305f60bdc15382f91c3a1d5c739875f0fde22843fc814f1bde00c40c082e51cba08f44018e67042a389c3fa8865107a17cc17e8cdd19be08740d682811bee1ecc28684151cda1014025851923d6008a3d9c0251c1e060435182e50eae397411e875f0fde228440182f91c3a0bdc73387f9042a389c8ef821d031a38e4153814f1bde1fcc44e87c5110e1ecc2478e6d080a012c8d780228f6700947078031030202bc00187b3035606fc0e2829b0dfe39c23d9c0251c1e17cc2e186130d1a39c436a842f83f20a6a0d6c0251c1e060435182e50eae3974739823d0ebe1fbc450880305f2387417b8e670ff2085471391df043a063417d82a7029e37bc01887f510ca20f43f9889d0f8a221c2f982fd23261ecc2178e6d0982123c5bf80af070a000c34785c3035910be0128e0f0302012c0118051085e06b42ff86131ce11ece0128e0f006239cc2f98e5d0a1a105473684798a3a11e23afc0251c1e1ecc3ab8e5d004a383c11e91c905b2483473844158806123c20a47578d460be470e82f71cce477c154833d1c7206340128e0f030220141a9835706aa389c13a87570ebe39cc8e68807113a1fcc8cb8def02b6009470781811c0200d416e81931cee07148eb5197804a383c0c08e671c3a09d48e68807113a1fcc40188a107de00c42df8193038a39c437f82988ebf0fbc0128e0f0302097c3af815b1bde00c490f8213100e22743f98193038a39c437a82988ebf00947078cdd19be3804911875e8eaf477c915921c8d47477c0128e0f0d4639cc3ab823d0466465a3abc6a31ce600947078757246239dc2fb91df067a38e40c0922f1bde00c48fc8e5d06a60fbc713865f011e0864403889d0fe6064c0df833aa3f31d5c8fc522f8eae48c473b80251c1e47e416e8e5d02b63802351d1df245e04e43515231831a1c3c158522f8eae48960c6871505611a8e3ab91df1c7206340128e0f19ba337c351848d0fc248247368def0bf200e490f922b244948b6432883ca457009470782310476465a912c33d031a00947078181015e1f143e1889d11421fcc4018193037e47e41588e5d0ba60d4c1a78e271cce084c13a81b71c39487e045808f1c4e092c8e346a38eae38e4351825f1cba47e60c680251c1e0b648fc82b0a43747643f751c9804a383c2f681812391480e0c685cb056147260c9920324491a8e3ab8e39031a0ac42e585d90df21a8a3abd1df004a383c00c8757239239741a9921f1c4d4726116818d004a383c117823d2391482625384bb0b211d5e01280eb1fc6009470780eb1c0200d48ef82ab01de004c19e8e39031a060466e8cdf100a0d4c1a783571c4e399c90d82dd1cee488c73991cd100e22743f98193037e1d543ab8e71241248960e28e1ca447097c30187270eae168c29085910fc2199c353521b84ea38740ef81b4a3bf486c0c680251c1e060491182e505ee0be47338e1d244a1d6c73885ed0c2607140c987ef11421fe40d581a700ae09d41418df71c4e477c73a522985b20b7472e922782a23802912c18d004a383c01a80311c0237bc075815b234a397423cc2d91ced10be0128e0f0302337466f842f085a12342298e710c26071423c81a70006463405780bd1bdd488e0c680251c1e0abc156870f01d639dc16e8e00a443184c31a521b804a383c0c68e392436389c1178e5d243f08c490ec1551bdd486e116921b1cba0fbc1c9521b804a383c11d823d1bde39cc04b8669242d085613a8341042a084c2e180030359486632f868e87cf0f9c14d5217849208a290ac43d0045484e04780aea423100c2878412a41f063400982b0a40b06342e885d9037a004c15a51338cc244ca8c3c18d002200640de85d3056920160128e0f0bee39dc0128e0f0bda475a3d9c03123651d7e16e8e768bcb1b5434f45bf811e00947078e67030216fc10b82130cbe0d043af8e728b7f179470e88050f661fec3f780251c1e00c473385bf1ce617cc89781c1038a39443ad8e708b7f00947078181230e39dc902912f0b7e17b40d38e7105d6484a902c0251c1e07040e291d71ca1474e2b18552a30f009470782d90ebf397412f8e388bcb20dc3f780251c1e00c466e8cdf03124814738861f241e391c2f2912f037e484473691871ce6474c73b82d305ba394470082f9037644c403380690e261d7c2a951d39cda06fc38791d30dea38e2909c7551ca1474e2fd84030cb2111c209850d0e4d461e20180251c1e1fbc018912f037e220c41b865f230e123c8e986d5082239dc22385fd0cb1484630f8189004a383c9088e7705a6394417c81b6a42317fc01292111c1d17960128e0f0bca17dc2fc8e771cda484638787270eaa147472882d11c01483e9028e71004a) (ReplayFast.packedGroup 6 0x49662d59258a56b16cc088813f02f14ace2a7854d06314ac623f8590950702e40b043178b4e16643b28a82862b0c542a88316a2a7454c0b352af8af615f41b652a186f60f7293bc16724d348341f051a789ba03528c8d20707bd462e28291a6904722a44114a99807602fa40cc8b51031218645a88610a692a5e39e87410bc52a5693583e0952714148c84a918ae623c2419c835106521be437837b24d12a3e45d884f912a213a545c07502452a1623f84e695071e2c93285b893c3462c1b745bb8b762a4a453c0fb023916ee2dd8a99114e1ea454a8a970eca166489c8867116a22cc54289e115062a262d583bd24ed2a1e16a811c950b05ec45345b58aba16d2453c17d151e1594548914310e620d43ea8567151614fc29c813300ea229c1ca817911df030407148a7951e159c5458075010e16ec54c8a970eca1594548914310d6227c3ed884310d222a44538867116a22cc2ca855525422a1454485ab11de14b43c5811d0a5e112c28792791cd60f0c54352ad865e0f82925c5090b212a3e54788ef25422a1439d87610c56492c54a86fd0ca21bfc545808700ea38e2925c5bb1532492c89e52a1a5422a22955c50b0a0a0402943c07502391f8e4148831116a21c43f1886f250e059a925c86f10e2225c92586daa4c744dc082887302ce1fb641a87ec951f16ec54c85ab24c60cd4542873115262a5c3b285992272219c45a88b3151e1e2a40dc89f10354aa608f92a790d64a9644f87daa5471ce439a85e2a4c72a241908a93152e16ec54c8599070a44e443788711062498a950ca970b762a643b285992472499489c521da43a059a934d26907b94a7e45488a70f054a764148831116a21c43f1886f02ce15b42dc52718746495c91c5207a40e22ca2ddc5bb0f4e2a222dbc5a7025a16dc43388b5020a0ec49385273a4e61f8a94dc4dd0d994a663b7876d0bc54a5e284876d0e2d1fae3f5926907bd4a562d88771078e1e8a949c5050b42148a948c72124794a3e28285228a3f105c28f528d88fe12fa945c831244605a2942c5fb0d4149fe282851ea4f721c443751e381d60ab28aad155023d16ee8f189e10e6e16c447787a5152e2a5454985990b4e16ec437887310e220d441888970faa4a1493f87a30d561b6c315928b0ec20c8493d528b8a7e159c54580752513038c060813302f149fe54b8a930b4e16642dd886f10e220c43b88a8706f649fc1ef5285872a0f1c9424089821e10f42a94087810e001c04452838ee20e4a8f1c105152644f443388b50fc6478c2d6928302d54a1e29585b8a50b2a1c1bd83dea507030c541528190fe18d2477c8ef152549fe1cc8a8291df23bc2cc8a9691df157c2d385b910de21c441888ef152d49f628080fb0a2923be4778a89065e49ee1c283e291df23bc3d38a9890af1654280855f0b5a215a93cc76706f61e02922c385248923be4778a96a4ef1abc3c65275864a0bca919c5ab246549ce45a8866a4e31f8c0b3525386fe1e02919c5b910ce22d43f188b3246523be4778a8706fe1dac2d5871924a62a4a91bc55b0a0248da40fc835103d49be8a1926d87ba49ae437926990e220c2933c38523f14996433925f916a22ca477ca9311de2a4492dc719247948e62d5873107461e2a547c3b9150523be2d1813924722a5c54985990eca1c9439185ab24be1c64929817b13c2157c08285b910ce21a443588b51152227c3f1884d1166229c3ed877d11e22a1454680751516499c2b888ee951b048c166811c91e316ac39883bb0f1523be2d588ef0b5e2a3c062925b099d23be1df850511de23c4932873b0aca141431f843b0aa61ea40898a950d022a348eb841701fe01fc23a52678b56059c1de8a82a4a716643c088a7115221a489b5239952e2a4c2cc87250e46159428285ab24be1c6447788f115120e148fc92532472229c54289e111521cec2d983c3022221a42a985b90aba2a2c21d9265a2e6178c2c8867306dd498e1ee83a71505497e92f8a92a4c315b43c0525f8abe2a5c2cc85a706ea1c642dc886910de22a443888a710621e043b38a87071a2a2492ec32f07c5496e35b8a82a4b31e2c92bc8b3116a20a41ee524b8d5e2a0a91cc3a90b5a16648fc9239114e14a49255255825a1d9c2d6810905420eb41a5882311521f940b352538e620e8c91c5251a2ca1e02927c8a9114d48f62ad85010b2a48f2926c5ad073604b40b348578a2a215c925c8a910d216da91ec0fb2479492615082e0a48f217443888af0f0149163c09243a2ca450a920c2a10695216644f8858a47f14042ab923d8a2a48ee8b49142a47316ac3b291f90f16229c45488b6a46f145408f923590ae22a43ec523382ce14cc3c55165a2ca229a917c5050e4a19ac2f1522b86460f72913c7190f01488e43887eaa43f01b4071521d87ba48363f19207916a20a28fcc7650f01478e1d28a82832700e40c951df8ac6168c29051d78b42105c29051cd812e46228e4c66f0d9511e60c491c9060e154c3138478a39306240db91b38e72481a8cbc5d90bba03bc15947df90e21f7a140c2eb0c2e0a02050c0a10b21464e2b38552835b06b48c6ce511fc7009470782cb1cba009470782d1244d1c1e312866f0e0e06f2738c6652411387633482249c0317643504cdf831a0c2430f81e3036d222e0c6888a907b198413f8091042d201630f81e323c1))) (q (ReplayFast.packedGroup 6 0x15c4266534f8bda44ba9a6d2eb22d214529a5c1fb03ee1d829a4c10b01e14d1e33586cca68b157c2ca80fb25d64a9c97748638f72218a9a1c5ff08554d0691a811c898f06bc263533fa67a048a8b7c04d22dd4cf6952933b90d616f299cc8670b794b6696c84caa66f11f426553358c56081a999c54d0ec14bbe2918321066e4bba998c56f0f054cbe025842aa65b46fc103532b8d5e0ee43c75329882e4c8a993c40b081a4c8c58f5325893e1642991c65708e54c863b28a88a63f165c89c886b254a21a492788470abe1a04248856f0efa1e0c16d82cf023d4c762059314a63712fc07e848300454c6639d8760a62b03ec28952fb887211ba95dc32b261d4a76218852f08661e2459186ab09d9491601e80410a4148fe089922f80be154a90bc42324fd47ee48289090f1a1e241ca8731027a044458351dd8e3219dc3be51b18996460635b8af4a2db0434011514d8b42105c28f84c1097e180c24086a0a28f012c8d851458e4648ba70ec5a9262922d62cc92449153169c94e47e38b4e1f8a09ec5b30279228e0c5914c91431cc495d489f8abe16da44ec595247d226e2d7916c912b0c8c8a2488d8ab6451a442c2db25f5064e2fc8192811316cc04448818316477243cc18b23f521c60c58e1c8f67062c90b478b83061eca20ac5f108291c1e0c587068437006c10d45ad839646020b4c5ad02d116f62d385bc8353060c0d441a78306069a10bc185042d084e0c282128433061410c441188061042209c403082513362d484cc8a2b140428a45118a0214422d5c5ab0f1505962d6816482d716b40b5478d8b561e323c4c5ab0f111e462d5879089a716a426944d18b521342265c5a90995133e2d484ce8fa721c43e947b5913a1ed23ddc8a30f751ec645187b09073228c41c47f191461fc243bc8a311091f4644a87d08e13227c3844535913e14d2400c89f1001205644f8814908f22a442348139152204a405c8a91015208645a8820901b22d44064827904e223243ac827110120fe413883e8b8b22842e247ad91421eb2384c89b0e11171643a85c490c721e42e247bb90ee171229ac8630a6900163dd80048f6b1ed400253178c2606ae0c181aa8b6b169c2da52d18212059e2d68166a58f0d7411285d904464ad600c82b2a52f1c3c07682fb0561147e2b185a10a3d1e3e2d5878ea3c706348f151df8a0a477a41ec185107908560c582148d470cdc35151e1831247828e6c18b239945e60c59178a34b06348d252898c4a33fa8bbc18b22ed45862d79160a2af06348ab46d183161b42213c405084d10b6202842c8e2f142438b40f18a1603c20cec187033906ee0c481ba837b06240de42238316088a0dcc189037106de0c481b6836b06240da45258a0a1492290c5050a41122e204848a88531014214442b880a10aa274c5af09d1111620384448457062c115422583160892114c18b0451089e0c5822689d716bc27544e78b5e139a276c5af09d913be2d784ee8f4716c43d14e0f804a383a723c1ad1c8d0ace0c682b2856b063415a42b1831a0ac2156c18d05590abe0c682aea263063489851c787864ad28d1c73d252d20160c48804a32b062c8ca514b848a468a4fdc5b3229520d634090ac8b73159c32887608a47148c2dd83310b7105e62d981788fb719dc20580a7091e4b1c59047d5818216c496889fb02660f2408881788b732c9c8e385bb00e6157c2d387a516562cb42cc85b910d621cc44f88350fb61f5409181030a66041418b89fb072a16cc94441d585ae07528e3c5bb00e6157c14e913d10d635dc8e390831c6235d444f856708b21f6c0918103020e154c39d8b06a5df4bbc08f53098876154a983c40d0895148e59383210b764c1c59285a30a0a2c9c2af8b2b0b32169c2dc886b113e1f6c98483210b7601cc08d80f30ea6148a98ac1650ae21332989c47d09214c46583930f820e4c362af91378b4e048c9539136a61711fc26153098aca2c942dd8321260f450c07d886b113e1f6c982c07302354c0e01d807ea60316bc21c8552a5ff1e1c3b287ab0f02194497ec7190ec14bee16a82dd1fa5489e9138760a5f3208c3f252f788b6154a97ac3c302220c62979c47b014e130a978c50f1b254bbe0838b06909721c442552ed90ba22ba542c559089a113c218852f086610343c48b2316421aac2798a84a5d7169c2dc52e98b5a04140b352e7a54a048a972d20707c14b8e41483de9087227c42152e1a54e046a96fc7db113e20b41ee48b3916a16ac459878aa5bb1dac2d583af0e621e2a919d2330a5614a48a952db8a16154a96cc6b115e9144e2808512a5af4b141f152778b5a49da432c84d0f950c9e19383e08f73001443287b8a4c716b493151898316462296ac105023d4b4e16c8fd6a28316b41dd9140a5a3030c57a485d90e22172967c0e5259b20d43ea484d916a21328e3c5bb010e01cc71841258316471a08dc1250a56046a95dc3b925754b2e92f888ea593206441452c789ee1302962c11f25874a9441652c18a5614a417a451f8a0a147a8ebc50523ad4afe439900d90660f8a449c89511253bfe7fc8eff04fe40324f0c74313c24a5295ec3a707c14aee0d282f49f3713d47cd480f912a203a90ec5ad24394ae61cd8105249b0f74906924ca51716b4061928b07bd4ade927882a93c31dc41e2813f13c24ad28a9c5ab22a5) (q (ReplayFast.packedGroup 6 0x113c9be8b070e76154c3b084310e321c94226844b0efa102c2f8852115ea03fc9bf932ca5df4dcc5928563081e168c2828b270abe16f443592a502fa16cc21a87030dfa148c9bb80f301fe4bbc9bc91bf040e01b422c846126fa49fc3a38552a6f3158c392841d24fd4dde2b185a323be4a3c304841f08c21d4c996537396564a4459353718b7a21a431c935581f61c8428a53458e860f243d153298cae19342155327825a4d52594c05901012c860828b13818a3872482c84f0fd11c1e07d9236886b2cac594843516421a0420784ff09f610e4593855f0b324bac436889310d2493c423817d0266148c48287ab0ace195c39b9327253a1d8438c877d0f0a1d8c3b38375162627841e3929506da0dbc0d08707053207fa993c7370a46195c2b3868100da11d420584910ade1b643c186ab252a0dfc589531f8d5e1e32484c7650f1110d6207817d164e157c595859925d621cc966843509fa2c7c03a88ef08fe169443592a5026616cc3d5931f164a242429b853f0b221e5c0bc531f826616cc28285910f2e4df40bc49098e6e2c9c2cc8b1f00ea4a742af92eb10d64a9442188690c7203ec28a811d0e3214c43b0862b089910d62d29373164a147c20b85630a0a2c9c2af8b2b0b324bac43592a510ce21340be81330b662ca429187ab0e8e195c39284350aa611d4036937c886b2414484843b253210d298ed23502354c6e2b78788a62b15cc2d55311812a02fa97ec0d724be2a465489140a5b3178c93ec4850d7a139a43bc65d0bce18cc346887710fd46c642784cea3030d9c2c8514d81860ef40b591510b552c8e09f8178950b00f404045a78166169a483c09d2311240e2ad88a68fab14c4225471d8cee1b6229ac66b09c6122a21bc6b1018e3cf221ac5b30862150421c8591164611ec96c440f964e2cac2cc855f0a6a2c84975886b254a1f540be81330a4606fc2078b250a0a168c2b28a850a46194c2cc855f25d621ac9528869108e219c42685b3086a4df421b81790182113c583873b264d113e0838325024510de2cc92eb10ce21342d98395086e4c042a98b2308621e948d844378e521cdc97e44358a4601b49918477081610c421c8b2308fa458c06d84cc881f148c2cc855f16424bac43992cd10d6210c43486390daa06fc4838903229a2c7c03a840d0a261444227844b01ea03e438e8437086a18c4207887d01821eb405480dea29b4d1428685230ca616642af92eb10e64b344348639229a01b403e918126f6159c2cc855f25d621a431c839524fa4c428d8cb2d08fa46c2988c7610f4a1ca497ec317165946062b3854f0aa211bc3b0860923d1169e24184be8a6b05f43ea8535164a2c9c59585990abe4bac43592a50b4a148c0df89051212169c542cb1f00ea2a149bf817523014a762918321066e4c428c0cb2b0b324bac435884310ce497c36a87a5165a1d9494e844d089617ac57a4a859c8e383c7f182c50235169e2b285a5082e4ca48eb807d00f6053c98d4535964e2cac2cc855f25d621cc96681330a6a03042d38b1f0fb701d407145a7a68a148c32985990abe4bac43992cd10d2493c31c856726e24534596806d0eca037c2d3840b0fb611bc3be854d25f9169e4348639262914d69a285230b32157c97581bf23022c7c03a840f8a021664975886b1086219c92f86d50b66169c3d28b2d0eca2a1494e844b081e2bd40bc8103022214d43988b0695eb1d944838903072a0c5c3c68af50e5e1cac35991fb8c621eec43f51818a46194c434863910ce497c2cc855f22ba4dc45918b2d0eca453403e807b230247ea8a6c567264611dc205854d25fa14423eacb27165616640be85b30abe2ca49758867109a453459086a50d02376c3d58737263a2c942b2931f0faa3cec0b893278aa64c04218935316454c7e2d18b27165616642af92eb10e64b3443592a502662c7c03a937926ed1f562cc855f25d621ac95287d5160e041c192931f023e102c07991dea63b1cdc5938b2916421a046ed85990abe4bac434924f0c72219c426817d0b66148c9a293270cae159c98e8761018205c438c855326021df42188b230ade1332993c50d16422c7c03a840d26ee44740208428a63b1cdc48289090cae159c3b080890e3214443be840b264e1d9c237807d1626153c1e3813ca29b2c9c59585990abe4bac43992cd10d64a940be81330b4a453458f807526ee4c74592850526f34de49bfcb1f00ea04cc2b2937d02f201649228080a6f34de43d5537d820604440918325160d4c76593914d163e01d42d28b2b0b32157c9758873259a05f409987ab263a14dc29f937926f723bc0bc53798b661e5c1e3879d15ea0a642c89195206a038c13f90aea63b1cdc5939345229a2c7c03a85a5165616642af92eb10e64b3443486390a464c749bc80a701c94de625f84c109021a8432686030ec14dde14c8e38a29b4dcc5928417229a053c8ef53758c061a829b9cb27165616642af92eb10d218e42918657268a1eac9b8c5670e6e1d8493ec71924f94dbe2408590a2db044c8b6536d917a4dae911816aa6d3035c43392eaa2d345a42885367a4ca4baa9b2c4d1151e1e329b1c5130c7221a497547bf8f7e225a9b0c10b00454d7e3b285aaa6bb1a0436c53338ace195c9998474a6b718ac3b053598c1210aa9abc47f09cd4d563b583ad22a54d4e23e84cca6a3) (ReplayFast.packedGroup 6 0x72c7ce4ea783da4672746cea71d1a08cc1188ed09d1b3f3c11c8e8c9d4f41147d5823f1d4d52a6815907904663edaa53c60722695296a5294a71fa20b547a154a785a60b447bd54a5a17e3dc416e8fc6a947007c0108a96a943181c0cd549f899e52762b492eaa9371954a0954998b2e4baaa4bc0cd0196008aa4ac049009a1482a49c5d50bb61b32a48c5c90d99523e0de87410c4a1e8aa46c5a324fd5076a0e93f1a7e24baaa45c59925d5522632a8476a90f46cc0de548589fa475c27d548393f6520c0bc813d0b1a110427454838a9e043c27484870045475e2b191d6a903199c245547f8ac611daa3ec043008e14829bdc36f26f60da2a16c045285951ee3b38780a8f3024c06954778efa02b49d654758b960abaa39c63328e321d43fb546f8b1612f2a36c53f0a9e11d290dc5ed225e486c0d4546b80ea06b2a34c731062d49561bf9254a8cf1c8444e534d8b2a4d32a32c73105e5518e16182f2a69320fc208413b82764d22a30c4dd09f5517e23e84cea46f03ec91b5361821e4d82a2ec07502353dd615f8f74a8b732943588bb09083210422554598d021e0aa2bc6810ece1e0a6e4c0fb1b914b4609a848b0b212076911881ca46f167491b5155821245549685247a48e145242ec76f0f450b8628a885d05c151561119448a8a746643e254518ab616743908b25289f21644559252a89b1a2c3c1517984d245e4139544b90ba4922a24d449289640bc11d8ea4a89708bc1188ebca8933eec74582351f51511e1178233212951160748114a88742647648235207946be00391aea8830124a1fc60b237d50f600480190201502ea05811ea87704148aa92e8a873012c8f4543780ea4c32a1ac56b25d550ce2cd85148c3b11a422b85528c37187430d8552a863165428a542f89e212faa07d40f25d550b63038267237d50ae2d985b107a550a6954913aa84f041c08f5425881a144a976d2ed23f1508e3899130a8431c3c89853fd86da45dc1b44dc98b3a4ff26cdd4211b92350c1638d9aa84350846d282d91a75508616182bf1a99507e12a8124a83b15b42b59152a8370a3c1395419843e178aa0bc0430201207e40f88be90bb217440b524986fe4922a0ac7df023d504e21c84f508ed504609c93cca3bf107c07f91dea81f22cc433540d80e616eaa05d2a510d6450aa04c5670ca211ba9fec1070e424ff2a03c2a90e4d5016357878ea8071abc36d4879813a008a037c09d10f1001643d806f000919e633c8862a8031a0424b53ff89ba13f28fbc66923ed4ff61929236a7f71dac1d985aaa7f30474546812305760d2a9fbc0fb27eb0c9408f53f3812e089a9f8d2fd10cd4fbe27984eaa7db44c415881610032002c05f53eb8b2e227a9f4c4090b214f9e43993d9a59a038a593d3d9081e05ec59387a9168e2d3450381050f52450c5aa886701ae2bfc9edc3bd27a94efe3d48b4ca65b1b0c27348a780ea229a593d3db081e4efc5a28b4f164e2cc403a817b265a28129f2c0c301c54f8e3909252a7c34e4457953df8aa205e29edcb27277e103c0bd93d927b62d245018b2f1696166489e810500ea21a4435930d249e4a9408e82d5151a47e29edc40f02f6450c434863927b62c9450453dd87664c7a9edd14310d218e443592a5020a03ec592811d00ea2cca9ecc7a7081d4f5e1db93d5818605aa9e9c3ad025a219c06b92d0a7a316441b793cf8ce6028c1135141820a03ec192811f246e1f5c2b680d722812a4640e881b244622e45485233825a0ed43b59232a79701148df53c38c86193c2f14b27881e2c9c5a2817b14062d2489e886724be1e9c5a5932115f52c9e20793bf07fe2c9c5a78595228605ec434886b141218e4952810501f6145408f811d0e320cc49e185ba964f4efc59352538ece494a593c40f164e05ec5928a0510aa497c3d393cb16a14f2600493c8a79b1dc41b653cba6422bf29e4c5a5016646aa9e3c08d015d4e2e062938b099d049e06f8165014e049c0b053c5818a05929e1c06d02324e1c99953c18b4a16429bfc12d26fd39c624085a5097e12f40a38e70a77f156c2af8b44964f2c9c8a152bb80e64aea41fc83f0fed1b1636386c50bc54ef6302842aa77711142a9532782124c9a9dcc6b10db14e569ca8164a76f120c26253b5a4f64baa9d9c7710f454ec62a68476a75f10e427353ad8ade125a595c681165612429d5c04708514ea62c684c2a74f011c304842ca74b03140b453a388664cda8acc5950aae10349b14b1388662c4a3fec4f322b117162e287fc82df16cc2a6854102dd4e86154871682df1e8c0b78590a73f1cc49af539d8c9a178a9cdc47f09dd4e6630691e8a72f213c43653958a6213329c9c421009d4e461d6812d25a14e3e356938d89a2133c298938b8ae205929c4c43909f54e1e2058512a70b01740ff5383872a131a9c0c40b09254dfe1da92e8a6fb011c215537b8e2a44c29bbd2ed0ef946c68d888baa6e749141035355812602fa9a0d3410a294cb608292ef81f64d04592529d9086112a596c497165715bc3be4b2790d218e4592c59d26a92c7e088874307920c62583c40b01e6148257ac5310245148e2c584c4886b127427c440fa5de2c7c03a840f164e2cac2cc9373164a168c282855f0b7a21ac952884310d2493c433925f02fa16cc21a87030dfa1b5429181bf0f4a159494e8b2d0eca)))) (q (q (ReplayFast.packedGroup 6 0x573e07992d4ab9b01740de5477a49e211c2cf868b28ed572e8dd8524824f04140798119024d0d36105834cab934b54ae3d2a7227157162b98168ab87224c417550787420e6c5e35503aa0e540c52255c1825a0dec94555bf87b64adc3bf47bf8d6256ec3df86d8ab7b1ac4add87bf26b956ee358945eab734adc1ef55b7800e0024067526981860e94934816aa5730ddc95c55b587060f8aad9c3a9243a15cc92c5155820e047c8aa87d70ae6497c47853ad8ad64eb23ddc0fd01fe008a33fc6810efd19ee33f867b0f7556c6342868b186956be24790a4a1973f0ca239038a0b756bc82d90cb068643daad7d5af20ae0cfc82255af868a0d0486255ad880e141c2a952d18032142c96855ab9f8a42dc119903cab533b242878e7eab4f429c11c9032ab4b04dc24380a4ab4706340c4831aab430acc18d559fa11e42642878f60ab3b10f403555038736540a547c78f151e517aacdc8e711d2008aaccc7430e7a0ac2acbc6810d16281aa12c59b2849540e1cb839d146548de3909236a8af167ca2b52ef8ab64bba29ac5790a6922d639088b4a5170e9494554e18746540aa6fc1cf29bd4cae398932aa9b719a4a6d53d785aa5382384c10927ad140e2818708911b0c9444643498c120d22acac7652471532624394c89d4f00fc7535593813a088a2d3c5a50b4d2c962ad8b24832706040c9441580661052abcc7130bb2174c36687150f454d8e2ab859526c520961a588251046488c45b9578ab2316d4ac7c86d11261b728e9c50523a5563628285a32b17164429ac09f0a69562639b8552ab0f0deca2b5585ab0a247c1d5893aab0b0e641cb8918a89f157c2ad89baa223513c88882cf05b23f6a888d0df22220b4c7f2544fa1e23fdc1659110a48f1c8492345158b2a155c390944f0a29560e2b2948cab0352947c382b91ea155fe36584eeaafb003c2e6957b83da0672a56d4ad13b61adc49654ad8d621ab44994eaba95a3aaaabcc12d2aef0ed4abac5ab2ae714cc0b3557180e64c32ab7c18f1d2208f474b436186c21642ab6c233210d4e961da93a4aad71024203932c9c2b385471d8fc103864022a04c405080e5022ab4c1ef2a79559e2b295658b461482ab1c5650a415586088831caabf26ac4cf840d13851ece04b87b2a6ef16749bb8514a73b13d497d43498a3a10b21a3c3490ae60d1a3c2c64127391dfe3bf856b0f09557634186d8aab716bc2d995591402031c4fa5559818a030c57c55578ad615cc93155559af634dc1178d5eaaa735ec69b823d1b195546a99951ca3e7011c30291f2aa9f01b4072492f925e24c42f1554d818a2e92aa0c3b114153526111822500125502684cb570d6e2d0267dc0c714d533ae6a48cfb19d608f4684554b831a062c1b8541f812e507aaa4c6750bc516b60c185acaa8f017403f55358b0616042d885b32a6a0db2aa2d4710c61550e1f092070f1d52c602294b0aa8317240ce553f812e088aa9ec6012a7701140ce5539a57e450aa9bc06b004554d617f83d0aa67187c0db553199e634dc11d8d7aaa5f187c17f81b6aa5b16cc0be552b825a4ba2a94c6530f55549e30081f5007e06726a4cd49047e08ec6e14d499a8609046a455258a9216c429c95238f561bfc3b055218b621be43d554b988fa1d94a5c551f88da020aa8ecd3719a207446c44d539aa6294aa8dc3b5177d546632f8216aa2f2e24a8acc6f0d6e3162a89c625036d544603181b4aa1f0ef4607550d8cba1a32a85c05d0369542630f81b8956b1abc3568aa493cb27944f983b7156927961de83b913c94c9e39893269a2336446888d7eaa0f0ea41d1839d144554162d887aaaa070eec1d78a34aa030154a7a4d53875a303a688c2870506344406c8d52a9ff078402e8625037109ee13d8091042d53f602a81aaa9f716bc2d886cea9f3184431954f780ae0a14a7ac617035153ce2d785b10b6628840628ba8a9e31b54a6654ef8d2a178aa76c09301a1539e33794e6a9d7027436854e9a27216f42b485270999539e31286d2a9cb18cc43a87fea9c718948f040d98b5e16cc04e806301b1538616682d11fcd0bc61d983bd13f10bbe178853305dd537e0e88e30a9bb00ac89754db8c0e094435354d98cd2092c10a529b8cc61894371929aa9af00c489754d588c246ea7b8d4d51ee20b5c7e354d585820afc7a254d38d6e1e32a67c6b1099d42eea678f831fae0b1485d54d185a20aec7db54cfa99e3ddc1688fcca99f0ae415d8f4aa99b198c34f46c18d8210fc27354cb8b4211fc2798697084612f2a64c0cb22cd531e35584eea98b119c2ff80410859530e2ae948aa98315742de53dd8ed64f72a5fc063291d52f6293853125d649cc0b354bb8b4a02f40b054b98d5a40543c485290a5e4bac9cb84caa02b22ec45e884f24f6132c29392ea9f4f3af47dd823f2129387e112822b012e09ca708ce1f1fb23e9c0e38e109c3f40540e081cd1c3d405672981c3202952de449886c9da309d448d4e159da207440e28e149da33b4470254ada95a3f841188ee0a95b08d41178e949d574154757823b1f613a46a5b94ad1d5608cc74854ad847252b2a5bcee51fca08c482b4e979d2e08d411d8fb29d2f3acc1178e96a96b08e488154b39f7a427c11e908ca963181c0ce54afa59a21caa56c23f1f5d52ae022919c9f9f143c8244faba0da42041a2902c9da3) (q (ReplayFast.packedGroup 6 0x32eaaa7c0a72a9d5db631186ccaed71314260847f09f95da61be8c0caecf16648fc57658c121312b60c13902aa02f4b6044eb88fe13aab63c1392d8d5d8e1c086832ec31d9cbafc5992ebb522c8b28782aeb7165428856f187365bc2b6ec47f2dba13bab7ac7670d065bd2bacc38707c54fbe23f93eea99714142d7847f09e61b04a6552b18b5e4ac29cac0c5109a035c2b9856f27295d5e2128520aeab1c245e357538d5610c49cd572d88fe13c4b96575180ea4cfaba7c0c5271d0a2e06183bd0d5e0a2aba6c3ff21b55d16ba28c38ae971c245de5749974257cc61057438b4a5d0aba3c6ab0db15d169bf95f317795d0e2c6814709895d062a6806aae7f20e443f573d818a4e32b9dc66909891c7623f84f12e5e130c355871cae73030c358938c824f049c08e573781861f6ab9ac5a5017a1a74139860d09895cce1d89262ae6301dc226572f88fe13c49d74c8980ea3222a4ec7e901ae213c433949d09995ae62d786c12495571e2c7858b2b8e0582a65d4cb2d71492e2f1917324955cb62d2841723ae053c25f572b909a5ca64339138ae4f04b4b6957258fd2035c4278867293d5a5e07d8c2aa65b11fc279932ca53b5a5c25f40f1854e03c22dad29d0b695c8e21f8552ae4308748f68268ac37165cb0d571fa54a4b52b8ec60523d15c6e09c954aae3301b410255c7898a0d260258348a87750ec96a856d2b8d209e41387feae2f14849ac928eae2b4ed4418571380924672b88d26b22855c3e0c68189063d5bc61d096f0aa0f0ea4a83570da96e1b6ab85c18d03160da2b84c0492c095c1e1d283e0ae0b10cc22557038c0a180c93f570190a61fb40b256ff988e0ef45be538188fa4e02b7ec3ad24c55bee2e886a0adf31774350407980f22cc2b7bcebb047240b2b71c3892dc55bd61c08782a48f167492347f980ca1fe2931c59924c557262cc95c8ade701640114b2b8b3e2caab53cc172d4e307a9d5c4ad275549de1d0810924ed460e8c180e2974f03145d356f1874a2d62b77c4230a495aceb598868ac771a04b1d56ed90660f7ab75c38707bd5ba696183e2adcf1aacb6256e5812a122ab71c6830efd5b8603180ce8fd7040c18e41678fd6059ab6fc37718615b762a08590adb70dec3b395b90f015b66935948aa53b4a744355659a3be59643dd56d78d3602f426156d587c620cc42f56d3820a0592b68c59f0f0615bc24856cfa39e154ab66c6c32d89546e1dd951aad7b5af42c856cb8e8a4c22b64c24f2c215b1e1c78160ad8b1d0c1e293b2ad87181421356c1a39a0dbaa26c59f070e5132b5fc59f24f15af63b895d706de5aee339848aad7345cc2c856b78d564eca90fc0c1243d5ad617d8552a66f14bc99b5215880e4852b59d24f0efd5ac603a8b96965b211c9278b2cad5f102c24a56ad843a09bab55c15115255aa60798a92ad4f103461556a5905a0f82b51c0b122d95a86340877cad3f0ec45c5569d8f2a1642923c0fb248d5a6e3b28767181d45f68be88a2ad1f15ecb47529f87ba48744158573253d5a66482945ead2f16340b05695888618a2b49c84d09a556ee06495baad231b44b2d9415826e164240bd415102d5a3e2c78160ad1b0114b025659a2da5962b45cf711fa642e41628f7cad13161427741bba36606eab20c5c72c8155fe2ea84070bb61024abf568789de1bb42745601ac022fe2b42c24b0d495a0e12c8ea6ad030c7418a873f056559fe230845f040e4e660269398acfb10a421391bb008217fc103567b809247b2b3cc6850db959de54883bb05e559d61f69080ace7131c040567184161a1481c566f81860592b36c093019d59ae2e485cb0eed59a607582b2a70b4e1403d8206accf04148a65665836a06dcb31c067236559860dc80670631597e0a58590acbb1a140568ec6acb7028c1155659887a474ab2bc669045159560c3818b04d1594e15f8fdc8937063415381b2892b12542b4849aaca341fc160906cac9f030c78a564dac8a18142c887750d3d4d0e22f9342ac97183489a564981d60c62b23c1390ee20dbab22c6050cce1a7ab21c6690d3d59062e8869eac7f19a4115563d80920402b1dc68b16a958e629e96378a7e0c62b1ac70d0eed58ce21e807b08e958c606284ccac5f016403f562da1c60b5c7ee562b862a0c7408682b2ab9b07fcae68206ac53182402391e8ac4f0c341858552ac4b1d9c3b28c32ac47098435256218a721642b0fc5cb0bb21a7ab0ec3812129586e23e86b7202a1e3ab0cc6b7018e517ab0bc43d08ed58562b1949aac27181c8df515587764552b08c097017d583607e80ff04e609bc0cb821f043a58343dd560f843a0dbab06c1b30e7e131ab05c0d727a9582634583890efd581e0d88204ac0b182c8f655f9abf20ed41de8b74abf357e461956038b46572e8c595caac030edc5db55ff888213baafec5a30b2157ee2d7843923a557e61d88bb6abef168c2925385a70a081aafac3b1177957ce1d8952aabe301d45ee4bdf80ea2f7a5e0c075178157be8b29252abdb1a4c2f15385a70a0202af5c0c301c157a6036930cabcf1a2c0568496abcb04149ea55e3820e50a29c4c475271211caaf0c6052871577e0f0805d01054b3e9678872a2d310348b492eaabbb13ac277843909fd576e30195d9a99a217434f55d78b621dc48be836eabab102c29255d380fa013aae8c3bd1759) (ReplayFast.packedGroup 6 0x366b8580fd01fe14140798105027216941b6836f17be147cac18423237e2fc439d82a91686152c2d79531063a2d0427e80d9018a344a5f8c55f2be216f45f6d2a702392f7e282851d0e4a1c8c9188b430afe131433486a096874fa42c88483090206ca57cc51d2f252b7e56f89db020a04e42d2816302fa0e340b080b915f22d0a5afc0fb19752d0e2d28139071a05842af80a72ede21cc96695eb17792be62af91d72ac6322c2569751191601d4190832506622ffc57783bf0e7659cc7f14adf93b6157c082816302fa2be456f8b4301f616f443380d727b62eba5a1c55f267a4b5256fc5a502720e340b080b929762b7c166811905aa0b445a184011f752d0ea1f8e651d4e426256fc38d16862b7a5aac6030e4d2d0e2d28139071a058405c94bb287e503416784011edd2be62d2813902c605f41c68161017252ec5528af92ac612b4ba683ff1fae0b5c7c14af98b4a04e40b1817d071a52ec0b080b9154a475c190929315be0b3408c82d11c16020404384010e9e4e1256fd40d059610047a04aa5a87e5bbc8df49db8abe522c4348639164a21b4449886b254a493c433925f109a035cbd381050b4a058c0be838d1b7a03cc0a795c9023a0c944ed8aa5176232e403a857118fe1c746524aa5864216643b28bf1077e1cecb858aa5194a11fcbd78ab5a87a5ec4262804b020245b41538318954b5e8c062938f1759276e2af80f32b920cc4192816302fa2be455a8719059e0b4cac18aa507da14142af80f32b920c84082948b10d64a9408e838d10d2493c43385990272276c33b87830ec60dbc3f082511a852a962af948b10d2493c2cc8765154a1e0a55ac1050abe522c43592a501e6047443380d7156a2b7c1ca83bf02d62da40648b5e95bf03f407f855f01e657241908105291621ac952811d071a21a4927886701ae166409c970b13b619dc34e86950efa15cc3b1816506de0db4060821d272a2d7c15497910365276e0a781050b4a2d544ed857116be5ec45a18adf2e5a01d456a4b43871a5c2c5a14b5f97da5cb45ef4571909a035c06481650ae2533a4edc38d2e162bb45fe89db16852d561c6970b155a24cc5a18b68956b157ca458869249e16643b2877d154b19dc1f6855f01e657241908105291621ac952811d029e219c42680d7156a4f6c5524b43851e5832552c10516862a9403a972d15412d0e1c6970b0aca14140a781390b4a0a3ca0d8197168616bc23f972d0b221314ae38405167d2d0eb8589252c1a2d7a55ac4c92f462d0c5548ab527152d0e1c6828f16861ab49c54b43ae1624b4b068b6495f303fc2af80f32b920cc4082948b10d64a9408e814f02c605f41c68869249e219c06b859915f22d0c2dd8b5523f21e0458185732cdd2d562b2850506420e3409c85a50e320af41699583080a108c8df8fc91a860fb40c68b3f27a12d0e0b1817d071a053c2af80f32b920414a45886b254a047407f8af910d2493c43380d70b3204e45a18c890ae61d8caab8165072a0dbcb9d85af29e61b3c2008d10968703fc09c876523f21e0c38c82bd05a619dcac18423237e33ac7488fc906ce5cea57cc3310642157ca458869249e219c92f884d01ae0e2416782b7059616ec57c8b0316aa01d4b9c8b352e5a2d0a57cc5650a0a166409c85a50eca55643be867715f216bc23f972d0b221314ae38405084646fc59f818d1fa12cfe3b987750f0a45cc39c876095f32be49908b3e9b7b058c0be838d0abe522c4348639164a21cc966924f0b325e9c09c85a502c252ec0538dbd164e0e24bc797b32ba257ac5d855d18abe522c434924f10ce497c2cc941d0eca2fc43c183bf066a1a0cae890d6af670e2416a940caf1f0e24b7191f9197150362008f609b7b169409c816302fa0e340b080b92976157ca458869249e16642829563252612b42528719281a1e043b18dbd0b215036a1f816302fa157ca45886b254a04141c48a8d00da503419c84012f1d5566264859923f25e8c1c49559271e2bfa644c7810f061c64341851f19115ec6204840509895ebe33b97ad8efa0b3c3c157ab8552126abd4c7650f052a1e5438122994b2e8c9ed8ca4af470ef4bd157a782c61ea40be4b5f96be4f6c5f657a58a1614241584bf196c24c845f8578181925e02bd1c76529a64dac45e852b2f4349eca45536ba9a622f4064936aaf3f1d943c6579d8eba154a974c7d7254a035c43592e8af371adca4f48a186562282affc47f2bfd5c96b92816aae7716948be850b0a0a1614a1e8101044e012cb9d578d80e65e32bccc3bd0d5e555c3c688bd2f2f49ec91192e9a27215b4974541d8abe04141dd873128394bfe2b392fea527159494957958abe5722bc9d37509895e46abf89b2af1f1d3c103578d8656048a093c10510e64b3443592a510ce035c0938122af17031443380d7020a5e242b68164af13157c0828873259a21ac952886701ae01cc0939570af0f005c00e8407019e13a29a8c84d01ae03140b581690a624d42bc2c10502d55e0e2af948aa4d749ac2de45398a6e14e48be577b8a9e0c72323c6472ef55b2602296c8af030e940b5577f87622efabbec771027216c41b7917d239a150c9d945b78b2e16dabbdc63d0bc55de624180a4aeef1a6c26184c10902596c138826f05224752bbac37907bd4fa628393e8aee7030c5b957718b321e0abb7d48b2286))) (q (ReplayFast.packedGroup 6 0x1adc1d395428f634e9443395c7274102a620187fb10721ec40548410aa0f002c0048353049a08a42ec82b2aa0711242084f8784a2584a7becf7d1f0e0b647a252a1872e4a82a5ed2bf227152761c283a9065e0f72a12c66904294fb618a85d30e7e59829e8c3a924be035c9e853a5909a035cb9e53a1a27216f42b4957282d34d444338168a3bb477409352178e4a159490b52b9865e4ae29c1d5072a0514d62c68534a683155cbad52058e7e4e828c3c4a32c8945062ac94248ce719ccb2d4f8d86120d748c392050455309e7c693ec9833156c8a04bc18ab64d025d4c59f2b0d2dc6198957096270ed409680c5274a52f4a4e4127824e2c4c55e812d020a44f443380d702ca0314060915d2be62ea2590c5992bde522a589c127157a2c84082855f0b7a219c06b886b254a2c4c08e8b5f024e04142af85bd10d64a94434924f2ba12c862af85bd10ce035c43592a510d2493c06c855f020a2c4c08e80f325265d1438c859924a52c4eaf996b0957b55dc453c8672279049ebd380d9114e049c89e88690c722af46168b2518712af643592a510ce213406b855f020a159c06c85a52e5a105c8eb8c2701e60544590978b023a10c455e806d12df195c23a496d8e1e1c9a093c55f02c605f406c85bd10ce24144b683f910ce035c082915d018205942b684f10872157c2b385a5024e5e2403684770cae2a724b6c0d90abe16f443380d7109a24145bb974f16e1229e06c913d10d64a944b6896f185a3064082855f114d24161de890492df157c082896d01b244f443592a510d218e4b068075023a5a5c06c896d227a21a431c960d00ea157c082886b254a493c2cc896f06ea2a1c8fc496f820a157c06c913d10d64a944b688690c72583403a811d0b4a049c07d977292db0364bd3913d10d64a94434924f02c605f42d28b1312de25b461b8c19020a157c03a9751023a113c5438a8d06420cc461c80f3178e5b8c55e85992ac61cec58e8781084a0e4405e9557270646aa589c0d9227a219c97e80d702c605f40828b1327b62f0439d833508fe16bc2af810510d64a9442185650a0a03642d283ed07f22db403a811d024e03cc06092932ac61c8c202840b084a58ac2258189086213a42a984ad022646aa60ac5990abe21ac9528869249e1df43c197ad05b64b525e0c55f10d64a94434924f17822a1c546976717892c4e06b810527b62dc442680d72e9e2c4c60a560d98222c9460b55d18b322a1c92955c58ada47e2abbc12d24be035c3b59576a71f0314b935119a232445c36b9114a3930384053871c93b718948e4490581ae57144ed4169818a4e3c2de856d0ad2149c0b489052c6155ce2959572ab8b030cae255c78ada44e2ab9c0c52e02133a9c6c0c5271e44e41ca88670f46035c42686ab27194d362ab82cd059e4d32aacd139070a53ceb768872a86b1a6c262543196221c24581541b8c8a1d82a06d4c5008210b43048760a7a305a40b585730a594e5619683e2a71f44e49a88866a7171bf437984c0a70f04e41c794baa54f157c08283bd254d4e16197832517a94cf603a918ca54f1adc06497249c3b219ca4e884d1c3949ce8eb844481b303648eec1630f4e05f206cc16301b23f8e1ea817c916722cc4144dbd81ae497c3c6878f0ae655ca6a1c60b0e4d344e1d48829106222a492f927b286a14b2688c765070a3296191927096870cdc3b04b3f8c5a564256fc26f23de09a255ad1dd167d276e92f80d7077a14b49ed4571a4f644e224dc70924e644e2211c0eb2c79036656f80f313b65e9c06c855f020a330c89e886710d221ac31c92a525aa0474192833100ea2ffc5778c8b0d461c64a188bbd197615c4b968cae81b32b7c4ed97a701b2108c082855f01e616f443592a5023a01b496a8331064221a431c886701ae50f4a0e816302fa05440a781390b4a0fb4200970b09362d0c39d8ca50b161dd43b99735156a34441348367062a0c6429f810d0ec2040430f800f0bc53446024825102020a9c1b44ca58e765c2c1b6836f274203ac10f8101001e012464493db155532263c28206893703cc38c8747093650c40249605032e27045f9916d280e0c62211c423164d2fc603a8ace884750740b1817d01e6157c08285bd10d64a9421192d497bf180489a44238abe03cc2de886b254a04740368331064221a431c8151029e16941f684012e16108c2c5877517be2d0c39d8ab5294e1a84a2485fb06ce58dc3b04b438abe16f443592a5023a01b4434863917e62d0c2ca938697bf03cca20849a884704e41b6836f01d60404024842296872acc9998bf089371c643a79431040e2b8a211d5312e7503660b1817d01e6157c08280d915f20c84198856501fa03fc282941d02a2053c0798105027216941f684012e162d0c28f9583080a108c5f8873b09361dd43b98b3f2e4206ca24dd3a109352d0e282941d01e6157c082851d0e4a1c8c3a7849b0ec6162c3ba84c50b7a219c43580d724be4a9408e806d16862f7c5448aab040a06c44974bdfa7b62ee25a1cab326f60944103449bae160db41b79131043a087c5a1849b0b5e24c4a498d1081b350740b1817d01e6157c08280d915f34cf408f40d986620c842b280ff02a2053c0798105027216941f684012e1603642c0858b0eea2be428f958317e21014211873b249646fc59f87610c3e16ec18a83672891) (q (ReplayFast.packedGroup 6 0xc94a2544d180ea10cc06380e310ca1342c23c32f2e9961160de820484ef400c7898277205d610e7fc900306863ffac20c03d020160fe0838a8aa28303ec8a0583d8abe5e36083978ca9971684a65481d820e228440e93dab07713d49d7583981aa3c4aa4fc55f00e6031c07187cb0fa22134436949eb06f2d5c1e48a08ae7f03cca13462fae7e18ba9a1c4ad268506ee2a98307037560d6308863310fa476413c85ac8f5b061404880530f5960ae116982ab0670cf415a54e58396184c224802d0be259bc2d6868529c960c6022919d845a4672908c037242160be116916eb05b015430981cb035560ae30093cab05308b401f919cb04f08b4753582580b601fa0ccc613033155ee01f957ab047176430183930e4e168c09c919eb0431764393581f8c1608b42b291bf0b465252c0ed73f0c6d44d62ec86a68a2f44d4a1f87272ba2145ca4a581b888e0202c0cc357302f1c54159581583ee021ac09c55b248d0d361bc834c9b7b0ea46de531b8fda22fc3f4884f018a1ab498d483f8bf2104c41f819280e3018c069400580e20012c08d3610aa5603e48287cb27c96036056868b09294d9635b9364b0171dac3c655e788fa579ab6cc37b2db20f7a981c059260546061b29180b0134b0c08d58078cae540ac02c7370b7d600e355878cb00314cc9af57ff885a5daabd9d4af22715c162069704ae230e9cb0d4bfb80ea03925fad71117a70ddcbd94a2f97f62fd45178bd32d4b0cbc1c292bf2f0519b6336848aa5f34a94b524bfd8fa620c25f1d2f92f712d960969262945f28bc3d38bfc945f05ec5178bf523ba2f8c89d8867120a2d92bfec56726015ede2cb97b6aa07159c23b518589ba1b3a18ac18d03120c5279ac5eb2a051e2e09f8771078e0dba001c6170cc209e400145c3a3b246d48c285c30f1506660cc81a89bef3ce46fb84491e695fee82e84491c4d5ebe35797af2e0d5fe62fd869eab1f563c89c57f78b42105c25e56dd8b5e1694b6e57f5aa521d82bf9d7a522621c542c8577587325dd2970d2e125d55fc600a801b01a55fbe1bb838514855fb628482b2afd7027c06957e98b3e579ab78d6f12fc2288c1cc8a0cafc30e5c1cf8a0e812b16c43ca80952fc216428c7d18f015d234609988d1119e45aa7a9cf571ec63d74bf18f52afcf08e47d456fb8b8e5beabf2cb6b14220eb45ad57e3868a09d41768b58aedb154c335976cafc319ac26b848aafbf1c0c14c51938ac2509a32cc6590e76464ab16d10522021b5c88154479f76511c8174f7d80e60482442cf7d110a58b27e3c2d91f8d5f7616190be9fa73f4c15e82d31f913f4e7e982c721715f6e0f791b6afb3008c8ff960e8d7b1af49d757d78b0a4c02beac17501a95f4e01485e90892143c20997d1ae7e18d2be7c13906b645f2863c1eb218d5f3612b8ea6af9700f40fb962e88f311e4b3257c986a60acabe3c5f3047e535a8d8c6b7018e46c43c457c58d5a1d949ae888f266f213492f9336af870cd439d8318968f1a2c3408b46af83157c18b57bf8b8e187cbdec7270ec15e86bd088ae904b1dac09683b510495eee0969732af731d9c1c0834ca63f1d9498f57b78d6e11f480a94d2a76b14a49da57b58abe53cea7992eaaf670e741ee57af9b7a20a2bd3d36f0bc55e8e03481b8aedf0e7c1ec920d2edd5dce2cc855f2e2a5dca98ac39907bd49361bb924c9a270e1491547e39052344c3f1925f0a524c52bc9c32f0abe49ac1ee579181d204029efd3df0f454b8e1d48dbd25c516d634b85e28177157421985b4816b02d405d8022a3fb47f43c5578f8f3a1b3a244c4890cea163c05255498a0e14242c285872a912fc60398bf0af1717fc216427b8cbe09ea23cc30508f1431e12b819a9fcf023c7e8c65f04313dee00391ec9d2f3f4474b90c705b20afc7bd4fd1af163f447f382c91f913f4616082db1fa15e2e7a18f4705863d42863ce971ee60b1c7c84e9785ba0b5c16290c69d230044004807e9d133a4474b8241046e3a22001c1a90006085abc4c1112a86163c0bc577386524a82a13c329284d5dbe064810902d52a2e2b08a8aaeb7219c92f93dca8f30164a3c531d826605e28a0d31d22815d3607d931d164959de3989676ae8b5c949c484feae7b10ec23a573b803a003c05f57278c124df2b92c56709fd5c8624284eeae03004c00c80d2addf1ab4b185551aaa25992b76d1d523da180423a56d7815a5af689d94afa95e0382109c771256211fc2a184c309ba4eca0d3c213235a069ab58d1ef04de4672b4bc70f055d59ce2d2847f09e65b5ab37c5eb0b5a104441c87faacc307dc03f5587813a08aa7d3cfa72b0d596e1e3813f0ee216c4b5e56538a5614c422654bf827e1dc494a890706dd523ea4794bf021e05e208bc5610a62045c22650e38ce208a285fd0e31fa2431c16590bea1c7594c7f382b921c5594e15b9652ac8b16cc09993e8ac6f14cc4595631909a497c98d560d865e48daaf7d25f109a1adc99bd3370f115746ab18726ab8f00fc0cf4f459e8a0b247ee4fa7ab8e3b1c11d8fa6ab8f08f411f8ebcab0f3f0c74582411f4d4eee8d993ba85eb1cc417a52fb8ce208928e4c4f125f5149e8ae80c12391132e4478897109a49ec89c85bd0ad2149c26555778a0a14243935405874e5012ab9c39f07c14da69b48708aa871d0c3d1531b89a2133c297931aa743) (ReplayFast.packedGroup 6 0x4f02931c07301c5498600e80172493034c8e35247818e23228b4d3a112553f1ea4c939727453a26088931c869b0e641a648f987925e2205dc5a5080a102405e94348043215c05d8e890042263c2cc913910e64b3447c891f018e038c03a8fc70ace25ca7eed13910d64a942af844e9f8f1014203806d00ea25bc4b948f990ae44e443992cd11f201cc48f8f45818e038a010c7a700413a2601080bb0f4e2612589d5ef123d270e2ab916891b301d44ce402190ae02ec4e1833d0bb6177c010877711b202ec4c2817b0ed6215c46e83b5020a4dac49548d9880a1664919913910d2493c589924324a6236438c9582962759142d1924302f62602010c9d1067a177c42b80bb1386176c4c787770042164c2cb96451352049c44a40218abe003c010801d002e2c4c0bd959a938727544ef833d0bb6177c2cc87772272219c43480d70c722c944e185a32c8a4e3c47649b39fba529415e82c71e8926c62cf89d0935b55bc74447afa17e1ebc7e38fd28f5f42fc1678fd2829b1024283814d0f5d22560078021003a005cacd48178e32494a408c39d102d02ee4088857135a02ec44a839d0ece26c4082812d26d6498c49549b18ece0e7446e855f1362522a44ad2b911d902ee2ef8811067a176c4d6877706f6215cb2285930b4616944d989d5138626acbb9894d30b6159c44a899f2abe49bc8ac8119017526ce40889ad136624ac42b86b730a526ce1ce85df067a176c3bb96450b46513cb6c49ad90ae204419e85db0bbe4ae44d6876b073a23a43bb96450b4a27444d497b7126126c6433925f29a623224d6c81113bd22561cc8932902f1dac356878c90234ae4408881711ba1d9c20285990abe522c434924f24f21c64ac1895b11b1205e40892b911d1204640b8811135a2522408c895102126be20284090b4a12f24d6c3c9003a005c0889836902f204440b88958ece256a40bc397065220444e8837724dd204640889c11376513c1bd948b10e620cc98a8926902316c439b85652b5a040cc2c89ad01e610141ea84090a0e04ccac185a30b221c643b18811270a27444a488950abe205a408c811128a157c1978815a552522a408c37b06520e5c92482a11022205441088ab24c20d2a4d6c4052ac925f605e97b092b7156c4a0c385248d235e2b2873b2b59215e4ad89b31362215c4be89af0abe522c433925f2b2a2504439883310d218e4592949d135a235c2b2985a92b726bcc2f89b111ae0414ae3895b0ee216c442b897d02724fa42d1960d1359617e4d795c712b6617639b92950f4a524aae3c85712fa007400b95c711ae26c4bb9894102220f24c1bc0d32639571e42b92b912f956063b288b49fbb5294ac082bb058a3f72492c1f52b8d215e49289af135a26c439080fb02f6215c46b55c98aae502e07d8107064a502aa34c3b928d124964928941135e10144d883250abe168cab180f32b9260da492c5650e76616446b89af13621e9c4d98599020a44e443380d727b62492c2dc73b30b316cc08895acb06f05ec46b561b8b0e16042a94e8f9d1e3aa41198edeabdb2edc1cc8c32ab870e341b4557384ae476aa3ac6992bd950ee8cf9284a42317a42249210a827182c4b6514f8e1e5a5c8d2962b0042453a921c59924864f8a9fec0f327eb041c9fa53d986fe515a550c07300ea2a8297cd27b2f054ba6a45852926bd4b0e8f19697152548fea3a91eca2834ff411385d9056135f6abc82b097eb0ca4ab94b538772586a5a7d2dd1172206c1d7873124e92cce0838b329693570c36c4b4187c22ce69618a8a966701d42b0832916374be40914b0f820a49a2580c1052875282691f924500fd244603a91408383070484248a98b22128498848a7969e229c20788a90b760ccc4888a0916720e9458049119152229c2079413161e16ec1998b490abe044409983c90b7a05e4439807301824f62454c8a7081e157ca098b0f115228242de887310662ccc58d8911065e2d22599c55f114e103c5fa8b53115228242de8873259a219c92f880d0266504c587811116020cdc39d839927ba60dc0bc831d053203040d187db1afa0a3459986b10ace4c045a048a9914e103c580855f020a0e944548b57865e5c1a453c17b14121e9c5ab92e9114d504ea098a09169e05f4a0e87a716ad504e5a79413064a2c04ab9979b906249ec89e571180da4e2293ac107054249d2b05c73f05520c62a09c17b081d342639897109523042454882f497eb1e945808b57065e2d2458783a30e62041c5a7855f2ea24e841f08b33168220b42b3865128264a945e9c06d089d2d265808b57169e0e9c5a48b3914112d265ab83a70e762d3c2af811117a62c6c8e380c107c220a44178831109a1f4493d979b0fb6450c5a08b332bf62d225e9cb57074e157c5fa83770ed62f4c5a49259105214cc92f878d1a1257ecba88b32a8770cbc93452e9920a2c0259cc55f287603ec5a4810525d203cc5458b3323ae2ce489d88672c162c02c2bc56515252446207891113c20dd492e58558d5a4cdc45258538eca0dec1ce984eb0a3562c9d9584fa3221e328a0c32f22814a1e2b09286b09b5254a1f576f86465dbac25c54d0e6a4b629ddd1e72775612639d855286d70dac1b948a1820e2282a25c5d30e8a0acc18c53698b2e4da239ec73d055d3cd60168f34822b005c01081152b59219639080fb164a))))) (q (q (q (ReplayFast.packedGroup 6 0x23ce495892d0ace23cc49391430b2a21cc43692cd112624ac0108931271a248c2d28526a71b00842028409080e1a049ae958f0d5618ac277921f08e923ce193891d1256247c49680210b5e24c42cc978310d221cc436924f259a224c2d181390a4e4fa449183850ec65162193c92b271a44f42b3891f080a101c00e801710e620cc96693a30182033c071985b00da2464ac28475064e195c47953a390d2493c49680210bb6177c2ea85cd22ba248c5d4892ea71b24ac2ea85cd0bb6177c49094c110e620cc966938d125d4e8606087daa71b247c1bd83df072a56141cd88c902221f6c9b6c0c126394d26355892b0b324d2443688930db14dae0bd8b12a69344e449552ff8892104a038c09309ba01c2953c6f128c11f8e1d487e2a4ef5bc4bf25261878e52fa924c02d2cdd491e2b09750928300e44a04d49849a352290bc59f2bcd20fe01c883ea40b0e84bf049c38b2e270a5e9c01d17a547de12891f69363165c4d846bd890a1af20f3c1e72a5d2c4e2048b12a3cf55fc01045358b0a14d28b4c2592ad142d613394b0a02b028cb5d50098b42485a800d56b004108568f085d104293f663d492fe83670c540d94fc78cde5a427cfc55f28513e762af95e29e67031cade4aa58b422a9273ac1092ced1efe06387be9a1359fcb3e4be38286575a5e9c01b27912c4ebc38020935716749f149a58abe4b524c9c3a92a3525cea1581bd00ce479a4b3c12d2be60ec45f1495da4ee0f842b68571106125663b9920492af16942d191e8929b023c8c749418bf24d240c943d3879a05ec1e9493f808e47cc25c947f27790d562f9912e81df0d5407791a4927b3f640e58f9e926f1684bab41c1926e07047dc81c91f8124de7ce9001039e40220e0c1c5038123fe2e4982091eb03ec65b48ed8be65372472c5450b21235680590b5050a3c6a466c2c505ba0b44836969721152186088968090af111c2224791874e4c7a265c3bd26d502ee35b83a70f1d008626580bb0042215c4b2879113aa21841e2892b11ba251408487a7130a4aa44d197810fd2213cadd87a51395218605d802112ca1e444ea87370bb617549d987a50d991e4646a80bb10c226140108965119a1d9426588dd10ae23941ca83bf1256251406481090e624db43c848e5817623543c384cb11ba215c2ed801d0baa005c06880c512561b4c1de8f3291ab02ec42b86b71255233605d89d090c302ec26588dd10ae27441d48405070a21844dd85a32ac603cc082832f293a56cc41685292e3d21863b2859d0e42499c452925f29a624aa265c4cb0176215c4e888610f4a27543b288cd128a1cc41949168919b16ccc2d811111ae15544a089ba90c3132c1ea87ab01760084c2e89648b5302b477844cb817605ec4c24437ac625ca20b4c1cf1c0902ee05d8857086e132c2ed85df0baa17340b488e90f4a277c953892e82d316a40b487a511d905a63d289330f52264c1d281688b5316a40b492a707521ec63d4891e8b531d9446a85010d6e2322280c59708fa405499b878910ce14a497544cb8b5213ec00b801d01a2215c01085db0b9a1a7c26587ab0e6e1dc42808f3b0f6223944d2859727191ec643081690f620e54b5b486191aa1a0447445a989f6005c00e80d110ae176c2ea87a70d92218406288d511ca23b42d488e890c352b479e44cb8b9a176c34f895912d623344b380c50d023cea21bc17b017610dc4c780bb0996218421b88570bb6177c2ea85cd13be26a493089491a1224ba469c5eb23f5132e430843710ae101420387370f4a4a5427d89d913521aac2af8fc709961b6c4ce862b0ace11ba430c437004225aa21bc021080a003c203801710c213ec469843712ae159c238846f0cae01fa469c17b11a6218442b897b130e16a4c2e899291a721841ea985d0f5521860bd88570f4a166489c886710c225ec4c987651625218642b802102f621842cc87a52272219c930886b254a497c202840711a6157c47a894d020e0ca495d8a8b024623fc4cf806d0ca624062b3847491eb166489c886724be1d94af795951231234e4d59595127d21864ac8955278221ac4398843254a20cc430895d0aae234c49b985b0ace255c03a970491a72fd448e4861880a15942d1985b2ac624dc2af973e8b53165ca5c4501818a491a05dc8f5080a157c4698e750b4a4aa4b2287630176159493f938f30b603cc0bd85bd10ce140492f899f127a48e44b94501880e21ac952928702061d1cb0d40bb91a623d400b801d2742492442b843311ea234c2d4850101765302280c8d317a623d205dc87310664aa42af80bb02f614044a4894d120224ecb7583a71231140643592a510ce041c5458861065214044c04861820e0ca4430873113254e864cb9397a522267273ac8f511a64e845e9d2a902f61eaa469cbd3001e005c04088f5255203640be88d300ea1ea447688570bb6175436484fd11ca1ab473a4bd391ea4aa42af88572742036447688e50b7a1ab443392472c6123d601088572746259c21b8957278221ac95288f5119a4e5c3d848f58abe159c202840730b624dcc1e88f50cae2f4c23a54358d5a1cc43c44437888e13f4010896710ae007400b891d01a6524c21b53a38042215c9d0895727464f06bc1896aa74721cc96687db018e24729d0c4f728114e5e358891ca71f1684ab152a98ee216c420485070272) (q (ReplayFast.packedGroup 6 0x40e41188ec6aad70f7cab4c8291062497c93d92e8a4ef089c9e78225028616421dbd6f124ee55a41d583b7146955a6bbf8a24aabf3a3c11c823f1f5955061128be3044d54deac58178aa5f54bca9b907d05723f12a9bc2d3057a3edaa97d08b1f720b1c8364af58ac2210c9528af508951ec61e387b0aa1b1b5ca86551b8be200cc20848778dae21daa63c09d01a52e5e5cb83a70752284a5cbcb97074a296aa5fc6ef0f4552e62f681d1225d52c63308279042d52b611882351a8152ae640840d196151ce2b2842ca8b3168495853b58aca154a180c3010aa505de0308176a757419477882311fdd35a6b848d68a3371a046324ea783620c72699c3251a65378e09696fc9ba345943be4d718016020a6b7d5b90f0525ce8d989729adb0cbc07d855b05c135ae03194869ad3475430595d09acf400c14290969acb181c30188849ac70e7c5bc4d61904220a26aec50b2fd9353e9dd831c9a670a8485c4d1f8ed60e741ee9259276a20c2677cdd11bb50bc617895411639333655683bb13c531c66978de50a1e374a3abc77b1bc51b8e37194cc87cb0f943ab4b2f838e24623aac77b19ad17de29b85430ec10f9e28485051a850bfe01f81f100fd06ae6ae82ff1a66142428581ab04ae35942fb81eb1ac60f9c15982b71ac10f9e1f38ccd05fe34cc0d5825919de095c2c4858728b20dba2fbc2ff1a6606ac12b85890b0e142428585f70eaa0acc15882f706dd1d5617f8d330356095c6b28d6105fe34cc16082c31a3e5c246b845f785fe34cc0d582571aca358c2fb82cf1ae117de17f8d330356096412b85890aee5c240b041ab85fe34cc0d591db07ce333417f8d330356510468f81eb0232358a0d5c3e705fe34cc6b885f70eaa06fc0eb81eb03de353c6b18d6b0bd2592c6b58613199a01546b384490c6a21f48ec832503551d5617f97131a6517de17f8d330b1215dc2fb8d6303d61d546b586012a7a431c0b047559a3e0bfc69985f71ac607ac8cd8d670a1e0f9c66685410a6e18ac224847507f61d54a558cee8eab141459785850aee029c0568c71097e131437d829c8bef0f9c66681191a3d0f9e17f8d331d4e0bfc69983e70b1215dc12c825702c10f9e01f92aa85ff141428583e705fe610468f42ff9ad200d43aa8d6b0bda0f9ca398d631aba07dc1fd8087088e0bfc6a781c50c2617dc3fb8875241618ca17fc3e728e6358c0fb83fb0b121514a85817d05fe05e26b4cd691aba51cc6b183e700b21d5429b81f707f63a4404380d3273a0a6a6b4d4731ac60f9c02c80412cc23572687c0412e391d56a398d631a1e347c3aa82dd1ae1343ea5883e687df111c04343e79ad23574a398d6307f60f9c6ae870128e610bc6b143e79aba333401594731ac635ac2f681d10bee1fdc43a83e7088e4eac6b48cef01b652e46878d6d1ade18c4307861307de353a6b7c6d50dae13f426e8d6e87cf35ac666802b03a217dc3fb88750bda35a41f38d6f0c2218d21f7c1df23c10f9e6b58ccd03a23574a5694731ac6162428385050a1615042a285370de20fbc68780db19de52fc1fd817d09fe05e405b80b108ea0f9c8f481df0b9e54da1f7cd5d0de235ac666802b03a217dc3fb88750bda52b4a398d63031e150429b84dd28c213f4a5f8475095609c41f7829b03be48846a754bfa95a08b424684ad1282359aa5cc505088e11246b384ab2d8517dea56822d28e6358c89785f70bda35c43aa8d6aa75714149d554b18a0a142cc2054ad9ad252b4bef8d5ca493112492454ad9aba51cc1fd8d62a94b16242bb8160a927198c36653ab888e11246b393ab1ad151ce16582d128e63592a3fc5090a160d3c159547382a2347aa2cc0db1a1e0fa46ae54298076141c28580932de5351ea148d47046e34caa14c23d045e35b2a04cd270232335a9f1c5372c41209e2d084c28d73209c35c53d7a7ae4f8c75282371d794f8e1208239205d4f5e7639039046a42529e6d6f7210d4f26a39912ea7831abc9ae53778ab64dda9d1c70309fd37462478dd0a71b180cabb536b80ea00929a4c5c70b921b2a6eccdd108923762903c5052bf946b600b801d019d42fe9e88866a00305642c84fd38c265f4a270c5af0a8213842c84f91813a033a7a8c3e1240e1e325d3c5a5098524ae0a78885910a24ac9eb8f4705a63e423d7c7af1fa642fa499c0130032033a3d7d7dd0f5d24c6bb584fe925722149eb82cb059e3d42493c0110036007404991aa9247111c9de49218572431248cc66104f224621f4c3e9123f05d40be4919aa0246b410b436186c60d8246bd5a91d81232675d8fb9046240b23d8c13f2799177e0618ba68bab0ea4bd74327864e17543d289328bab24c419387b112560c9c01085d509ea24842ae84f312465264433925f0b5e101400780172b2a246404080750bbe232408888d7124e10343818e368bbf00842048407003a005c0b18dbd019e531a2eac5db0bbe17542e6892f064e4004499892b26d6247c0108407081213a406085af0eca502449094c310ce497c9e895951192246408888d712b6249a954c4491ce524b62b9891d8d023052193c32702f6247458984ff12564774464491d925a00842048407003a005c48e80cf09de457449189310d024d2248ec17b064d23ce0bd80ce864f24ac4798921298221cc9668327123a4e840108409080e13a48f392a909fd) (ReplayFast.packedGroup 6 0x1dc49285343805652e25e9c48f2a351b0e0088bd28d7f011c9a146bd89ea1af229ac57f0a691aee35f86bb0d8600842f140a9804e02a2644c5d32f7d07f60fe8c88b06b072cc1a584b8e72612abe7c38f2f9d57b6c2995ec8a2f182c28b48778c2221dac4ac74525b15fd6bfa8bbd073230e296cc54d0e7e4b62c27c1430906492ab49c13f0ee2471cac596c48177031c35b83a7232202ecc2788290a5e15bcb495893865e046ab91c5af0e8a5c8ac48c4db0aa5623ea3e949504d9171638d85c4a5f34be4418588d8c2247eab82c40708125c12c45d2b1268d2dce5b998508227044c0d7831aa657497c9958a1e92bb0ca41d0895ca8371594392941a82cf04140b3578797ee4c9c6184b47af0e2d1c4535889874648e2504c5051411621eb8089faaeff04fc2d9977eb10b0e9cab5588380e60ccc0915881a3ae3272936d26d22755dfe39d977eb0ff019427294c6b0fb46ccc3dc50520121684bd3d1732f4d4dbe39c92a322e64dbab95d72b28bd6166958877522e64a8cb9144798e761594282847906315fd61d398589a9f1cec2b283372fe930b639d85650a0a0cdc3518d4e96e730b41ce8b72b0f30cbc962d25907ba14cc29492c4b0ef1414b8191ca88f30c7c19b8478a5934b24960587589d20082c39d19f0d4161c61d3839d141d61be4828b66b0db0d441a98318b0d71ce439a9474b0a361445e3839916d161461cf9850b0d30e8c1ce8bc2b0cf16240bc5191874e0f7a05dd1910175619619992bcb0c719442b3939cb0a70e9cc295861874e2d9ac2fc6b30b895dfebbf91c6b0bb4fc45ac4b9b86522e6abd1c55323665e8a9add35b0db961661ce8b78b0a70e745ba5851872e2deac26d4230aa507f60c4818703f960860d881feafdb1abc1d38765309d5fae35783a7309d5f9e35b83a71ea153be34e94eeadd30ca4b749426afcb27ec15841e383f2078cab0c74307925582bf0d7e12529359e6b38f12afc30f1c2a88b22a4a30f1c09f8372a17312842588590a0234944a4546cd8ba61b32176d0b920220bb486b57dda36647826b0c3231ac15f5e08b9286a99f031ca6746cd8bb21b32be9c39f17655ede31186250aa61d7418e57af873e0f7a96fc32925be509a6b7c6811add30b61cc83a718595e261d18b32a5e71dacc2752e78a664b9a267c6b1018e1b6426780e10cee4bcabbfd6b70aa5516e242867491e31a044784ca18d0a229a5d1d45b2efe32843578ba2af0f2d1c3428cb6a8b7516c65c577f8d6e1ab45d6575d8bae1774366530586624c125a9c73116a55d6e2c5858d06d95ca61f69728aeaf16643b3837f2eb935861cb8377054235841ed53d3a7a616f26b0cd6106955d462bd858b097d5cfe3b5876719755ca6200908cae3f4994bc145b58d2216d25b0c3a316c15c56300860b0ec15c1627780209b7b4be44574c938e6e1e8a648c0c127cd323ea348b82989712b41394b61874e2d825cdc3a30abe0f74b7b8ca494bb5d6c89e412b9b7a324c6478c91189605ec52e81050abe2e6c09593daadef15acb8a4dbdadee29746de87a718955bde0bd970499235bdc648570599225bdc62556fd878e1dc409f854f0a9a1504c288b22adef0e146478c912ab3157c974d48b25cb21cc419925ca5c7159cbeb52d58d5e4b8a6decc91191e16645cd83a52ab104ae06b886729163242094c10507521d94a4e871b0e3e0cbc414882b105a496490e80d71b7a493c95285290e5e04a409597852f522a1c96a865d00a600a4431452b920a219c974948b117a14ac91193daa47348e419492e4ade70ccc03983df24b220b4299852925cd5bc606384ccadb3071470b56c384e609a4b819642a8c740541b053bbaa7e3e9a188c31106264eea9b9d49526e523c63b2873102120eec47888b71172493c40d877d0f065eb4a3156b780ca15042c884e12fd55a4611c8e54aabf0cbc1928aaea5c30b248364fdb8abe4b82747d55f209e3a3c1188fdaa7d300842d793e8acff3d0416d8fc4acfb40d47df822f212159de16e907cacdf346c69c82c91a95594611c9079059242dab25d5b91ead511e29d853d0c51432e2bc857d01493f0e203840909ce00827d4d44721963f0c11b8fa8a197511c11e90caac8b41fc75d8241210d588633786d2abfb025c11455f989ce241c9e784e8abaf575cafc8a1b076629eaaf7cde91d36072c76255e7abde579c7af55efaca2579eaf382cd057641baaf3cf61056e3d72af1cd7b19e608d46af55d7abf228fa816d02d1f71571e23f86c0ab7b3d747b782bd1ebd56e673f82391ed5470e16a90a2844b089411185c92385541e8729507237d55bec26927e8fe7198c36f87f29d1755bc745823f2fcd3a2e74582331d4956ce39d831ca9a35344ad98f5f058a41b2ad9c2d105723d72a68cfb929a23d02ad4c2bd1a714ad66ae95a8a1cb17242e592b504513f568728f7f05ba3f52ad6c60b279555b61198f6aa05b55b481655a981de1642acdc13906dd4f9e9f3913cab1f52bc89e522588be0d228a8d15127b51c2e3b6870b0f452a6e3578a9a95db0da4912836e95b72b6c576868115dd4b2e02496690b9647b2666d0d71fbe333416982d121f2222c7c44ccda1ae3f7c15c90c095374b2c9ae49e593ca333454d4fc18b42159493f41cda10a07347e05365818e4d922e2c5ef0b895616433913aaaff1dc41b9556f9f86))) (q (ReplayFast.packedGroup 6 0x5e8418e5141a2822bb2aeac0f32ba9644e94c95430cde198c1354631838a18c2041c1e50105520ec3a9482b0b3070cc894f7385963dcaa7cc5e729f14df625c937cb09f16bcc2c577f82225dfa9b7c54326dd35be2cf8d6eaf6f006cc27542b8e725eda4b9d42b12e50dae3ba836a929b08e44a65823a71a608a644c73919115a4e2d99692ae57165cb9556b78a8e5adaaa3c1e12a8d652636d86d90c5619dc103954f04e555d657a886aa6cf0ea4aba434d8ed64dfc09687e510460d323f1c3a90fc54b769b392dc960701cc56542f185e22c0a1dac39d076955d61ef87e390521f8c06b925f0ada15acaba496792ce2ecaca3c39707322d8aca2cf6b214e143c85b588b82aa3a2abf2c18d031649444a857b9831621e409e50118b324042a3dc59928f55e8628285652f450ec609683b0addf1694c45547baf4251ea744c3c91d110ec61d897b8a41b4834384531ba38e5f922acc59f0ab14bb63b592c4914b4c6c06296ef1149156620685590e424bb4288594388161f52a26d44d2eb14836906922aa70721545924993a706264a268c6b109a14bce1ce92f2b26b1674c9a4a618d061a2c5304d739a4235cc1648d92b28333c41188d34a89b51344155871875261c2195cbcb06562b02993cc6f181a29449938bd4b27f0c945e5593d864a2f5a8a8d151264164ee6a98c6eb2735c549e54d53981a2d3c5ea4a11969e2f3a4c9c9931aa62f5a1dac3b5142162c628298b0a9c35a6cc0949939326538451258558836013abc0d85531695c1eb83920d2f013b6e06d8edab26f0e64510583f865e60fab68c847249e5b4295bd5b5256e5b8a094c3a9025162d634098b482cf17442e98776825304a42b68166ab8b08b41c9430186060c028b1c59b22c516a634285a89ac70e5c6b152d9883a4b62508c3b31421229645295c4a89b493ca2659358b3e04aab48cdeb2d22388ac99c90510524642c98cf3d01b63bca182ceaf01b63c220ddc305037564be07d9362a5ff00b497f592d85a2436ac95d7910aa564a607682acb24f440472e844921f5649601f91eca53b169494e5875880e1024c3a592380160ab254cc097153164860398e32a95b06aca568cf8aa670584099817c8cb3077430086592a653dee0db81b50b8e3deac8fc3b318d1196630f950900d21962c8ec22d044d644e1199912ae831544ba0581d8892607479a591b84b24f2aa5ad055296a3b82c8cc2753229645e22384feb22b0fa487b59138b861fbc476522f80b648ba0d4c001035164462b28567237147c62bd91f08a4715ec29153a98afa4ea232cc0670cb1479630091e4b21f35546d382e91b315026a048da690076044401590d85a6441ac85c60d009a47b414891beb20b001cc684f479ee63f2415d8f469ee70ae41688f72a29f06348a754d7b20a440a318c6130bda18c4a3894d6b213177c50f55458bda0744aa29342a76b14149da5907a2063f8411f8ee0b20b41541198fe0b207051c33596e4b2032d1c09558ff891e1042c4bd8971d7963f61d783bb148163ee6338bd11b923172c08c5b3302163e69b08178adcb055cb7298e6b1ef07fc31295ccb1eb0d9c38a82b486c71c341b198b8b1df01d464051eb81a263bc8f558f398be37246354177813a05dac78c53b09dd63be03080d0b1db01d456958eb9b8e36e42878d26800746d4001408380ba00ec04158e98c22185c80e442b888e10aa35cc6170d725402c73c157028e1642909c2312425639633186e5049621c493b877126921a82c71c65f047247f2c70c1f907f60a6ac6fc66f27e5514e909945329ad63762d292b0a42700c490953f384924fcac6dc46d010d63662d288a2b1af00fc02e81db00fd07a602e81e92a3d635605e91ccb1a7018ca634307a96e52620ddc3070aa5020ec12808308b211ac0dd551f8076547ac68c5c7037153e636b94f8b19f091404e88a2a31f091448344118066463c2085613845a584ac66c22d0d494df6302937cb1970bac98b56ffadfe291ac64cbd1170a0694563549d888e13e2094c12923f24adca4e58c789ba33fac62c22d017d2b460398ad0b187159c04458c18ce2561ac34d86918660e5c5fc58adb1821abcc5658c199561ac45db58bf98662fe41d58bb69673041c1948b3907b92b4603a8ad0b17b03ec2ad9432b17719a433980a10455465e8cb859096931aac5a458b58b3e5ea28fac67323e93286c5a8cbd1942325a8cdd19b189962d6c5a8b4d0d022cda700c5cb1c0162e63388776aadb3d04ab68f568fab01d42b08843254a1f52c5bc22d053162d6341868b192962ce37c8125289162c6b819872b15f1d94c0958ad8d5a2e9289ac5cb226962ae1dc939e924324847f258a9b1521a0c3428c50b15331ac3458c4eb14f063c16f58a5a4aa30ca9e2c3ff2789512eb40944b0371628e13a902eac1f47fc01191732c1d4f161f690d6a6374c6c35693c52e9e14cc42788bb121148a603a8073157d39de70792291ced5fde23f97f6adfb45ccb7e47d58faa4a1ac3ec50530f9628606393528cf31c7c33c589f8e7e0aa497a52d989ea4b64afd4a8f8d6e031c5474ea78e8a3a9aa9bc5b32a6d62760cb8272b137087410f81b2b13345745c858979c66036c78957bf872e0e7c5ba56fda8320dbaa8dc385114d2a461dd8a90aa1b16c4b7e54b98bce5432493c009124d4bfe2f592fea4a3) (q (ReplayFast.packedGroup 6 0xefc06c87a9062a46b450b8765120a24745928c15175a19dc5b889e5155124762cc913910ce24143b280d9252224742cc83ff077e0c5406c9139020a1cec1c88c1516e219dc34089e5154524762cc9139123a04aa50bc3bf07fe1ea406c8599227221a431c8847020a1cec1c88a1717422eec592868117622dc460a8709155a1d8c07f80fd32c9279614789e4942f166489c886701ae041406181650ae60efc1ff87a901b221cc96688690c7205ec1c899512bd6029c5928cb90b465b1c07f80fd141a0a3c56d4a0d8aca0c5439d96c32e2a47b426380232c1e0874b20826e93cb131c478814f2d5a1eea478c5650b460c5409c95632d8e2a4cb93841d016e02c4391996891a7176cc37481d993a2ef42db8c3887170ee454740f982f60e2c07c87a717ee28c40938be5331a2ffa07cc38b0f4e03e440e48bb8e4203ec9bb481d97f228b45b183bd01865e143f688bf26422072384c5a32d8e029cb57956281f30e2c38480f9103b1ea4517481580ea1ed622688d3089503e62cc855f25d61d9440a8a0d24662d6406c891d16b903d607c80f50f6920562cc855f25d621b4449886b254a219c92f8a5d0d5e205421b935d1212288c5158a290a66169405e93870e3a03cc9438a26902b1d94b8f8a888e130e2c3d38a3316d21ea451781050186166489e889f10ce2f1c06b80d902ca24b45f3438b82f620541c58a7907220c9440a87a7071633041dd93c502121cc41ff8bb5103a1c2457387e7051e4a9440d8a8b05e60bd464182c10346195cb8c811a916f2b949e08ad6871705ec1c5484fa50e62621c5c7a90f4e20541c5884f2c0227943b28731020e599c8a98bb3173a15b4478484f8716041c40a87a714f632fc64c88b70d020c942cf81390e0e168c5db8505193232fc08383ff0e121f9c3f492a5109e1f4454595bb27ca3214655807326f216bc57491cb051e421a45bd8a514f50e2e40a87a72c020e2c083939f116e22e445d88bd0c724a944279223142e286cac28bb32e9e0c945d28a8b2e5a2e4250bc7650e620ffc40f966713da0a3c19296748717123408383ff14f62edc19292550e1230cc3f39387254a206c079838b02362a2c98292c100da321457481a30cae0a3c10249e58eca286c53b8a5f1536658240ac17b102a3c743d387a9150229f489e932b10cd205678e881513ca1ea40bd87650e62041c2af85992f824b74a4598fd10d221ac1928dc9249e4a94a1b811f147a28dc07985a30aca475c9478a390e325a824f2c8151e3a1e9c1c883ff02f629146e4837f14ea34cc2b292c2902b1ea49d68f1d0f4e0e4439897c10abe522c43592a5307a05ec3b2886724be51a4083813907fe28744f283251b9250d41478815023e286450b8a1501e614142d195630b5e1a04b269086a75b1ea43d38f1d020e157c09c839107fe522c43592a5307a05ec53f89f3064a37241478d77102a29d453285a30aca61dccc14cb98b3244e4095891d19713c763d38f1d275a157c0b193d332454eb62cc855f1bc65d5278ec7a701b23c743d480d90abe5074a45886710d2035c423870917422eec1928dc90d025e545d88c1501e6168c9d680a72d8d54ae05e998f297505aea95997b02d5663e34d93a8b31b22845b34dd18d023744a4c598b877a593abdec5d30c821ce4bde598983fe3224ae651f5a3ea08aacc3c7af23c62212cc2d75b32260da2b0bc07b2c2d0aae0a1917323fe008c1b682ab2df9521ea438204b2cb131cbec589db13a6592b07d70b032e0654b07597db2fa153c220813cb2fb4584277858d31f148d691a9286a613159c984578799825e1c53c58bfb2fa55821d7d8bf075e0ecc5b159838d02421acc0c4011c6107560398331260a075483f597f86fe0cc483f597dad8a538c8e35511b17e54441d78b74ac0358041dc83bb14355806b008a7ab2f72dd40618a3eb2f3165c2ca812ab2ef03ec7ed597598622fdc5a78cc0b2e751445f75971a83a2f12cb7c6812ead648e5218c31283a30e299fc55f00e64cfaa89c719165548fec91923eaa230ee4c5f50a1a00a2204a8995112062428413f8f14b2db16342be84bf04ce12f2625c0ed05612bb62558c4a8287050c00c8aecab0b2c945d54707996a1c84383520f836e06d42e9920e903b2ed45fb881d19812b7eb638adf009209a256dc9f315b63052aa8c0731fb53c762af8f1d283a165c64e48158abe04e4a5d80f3102922864829584903f22841dc881f273d542ea859550b2d70074008800900325f62ae7cfdf058a43021c5c13907163264ae794baa35b46b48f35969a2da3a9cb7e53ed85524fb2cb3c2b10f5d6596b85826f04e6087410f81950bc645b47535963af565f0aca5c73b32955f66b8597d8a26f157c082913697db157c0828bed2271644e25e941f097d61be2e485d13225617660b972f18495d2e38c90109ae3004c6b8570dae1a4baa78ed2eb10ce035c78e93f12e953c76c378bfe94db035453686cf0d62031c2008f1caeab4bac43380d730ba2414baa585db0ba2deacb0c78d273e1abc506595f8d5e2422caec3c32e15656e03b8f44886f031c21b59598eb6385297bc74b25ed42be36b90aeb2af19cc2c853098e724c22caac33100e637f2ca9c9fb0565654603993e6b29f01b49f3594dae1604fc085936115db087457654598a0a51626bed8871af910de35b8436b297) (ReplayFast.packedGroup 6 0x65c38497c31d4e0aa4b7e470989965ab48b643b382720e443d380bd0fce4e1a145c7a902d603e414583b302f629dc52f86810f4e29ec3b288bb14de167c46e8a1b123a1abc36c8a3f111e224444b88f124be493c3ef80f3141a2424bd6828f0a6614a47be89ec876710040b580f902f60a2c1c883b3072a0efc4278a3e876703e40bd816b051629dc1c887a714f6286c35780bd11ba1cec1ff83b313da1c7409c938701e61f9c447889724be1f7c4848533250e29542df86570e111c7651f95d706fe4232384c567072205ec53b87a714f61abc05e88dd11b604e49c380f30fce223c448889724be18e43ef8909164a14cc2948a6f023a402420b872300da5cf4b7e43b391ba236c0df807332fe0cc451f974d1aee38c49c38a6f010e3a44b2c41d583aa2dc40d187ea85171e9c07c816b02f646b4145870914fe05ec50e855f0b324bac43592a510d218e41c88b2514e21c7452083b3109d1c760bd88f101e62834982828f13dd1c2607c817b235a157c2cc92eb10d64a94434924f0c72211c0bd873b07fe1c743b287e5142a1a04c5a8b252eae1df450c8a0f0e320b6c2b287092b064c143b080ff2652278a3f2c7650abe1664975886d112621a431c886724be05ec1c883ff14ba1abc9e089090f1a28e42998395164a2dc409589eb11e20a3c499471d8abe1664975886b254a21a431c884702f629943408b252eae29d4522870901e62834982828f13e50a2e3d3816b0abe1664975886b254a21a4927863910ce497c246817b235a08b41458a1d14fe237c4718765086e2c945348a710e3a29041d993fb06fe2c843c6872f0e56617cbd4471da012159428288e10b4a04e49c3984f01e65cb4081928714ad0a2e2af859925d6219c92f80f902f646b41c8828b0fd21f941ca84010e391f96b94837f263e291238ec17b0fd202f42d2839107fe1f9438e47e98abe166497588690c722c944358a0f14322c842b2871915263f0428f80f308161f5450947e5817a59542af859925d621a431c8b2510da224c433925f0b4a1cec52e86af086e500c51e89090db228ec31585050aca14cc33b876116e209bc139872313ce62e4a4a84c722d64ac238ec55f0b324bac436889310d628845228a6d06fe2c84bab847f0e3a41fc16a8677098a650c52d428b8abe1664975886d112621ac9528869249e18e407c817b235a10049c380f307fe0efc18a8139017a1cec0bd83910fca1d943f38b25260a28644f18565201203fc07e84c705162ad4bec47e787fe0efc18a873b0d5e1b6433b826f04e6087c10e804922da0c74be189db01d60aa4bd58d910202171cc3d47e5a70e03cc09c80bd0b4a0e445108a6d164a11fc38e8a752e6a296c2828565250e040cc27428b817a2794263989d0ee65f620b5c16b103a2ed41c880f90f4e33041de80c30f5232f4bc287ed117e1fa440793dd15120a2c618876304120efcacd47078b4602dc0a79716899702dcb51416b8f520e443d38105103a05ec38395d702d61f943f387ed1046493c95288bf116e24b499084cb185e32541bf8902925b213c5ba44cb8eca1e34355935f0a5204142659321185e329c09693f92e5e63ba45bcc33109f0dfcb94470781f21e9c0bd91ad0e7620741ff81390e0e213c49685a30aca23c40798a0d051e22dc5ce8bb3154e1a04be2807306622e942d798771412395245bc765020a453448285290fae223c08f8331116d28361df839107fe24ca478c5650b460ffc1df831502720e44478956315265b1c9f68609016e02c4b7e916d0ba2658a499c5a3142d24b63b2892d173a2ecc5d58681117524b608293db120a1fb442a88bf26422c94658484f8e0e0ffc07c83bf07221e9c0bd91ad103a10049c380bd062a04e439d8a2301e646bca1e80cf109e2ecc65889052705213e082998b2b0a215442f80d7109a1f04ba7884f17491c1e07c87a702f646b439d8105103a0ffc5db8cbf018628ac64c859f1e6632ac2d7892d051e2ba403983310e0e168c2b28a09330124b62d7839101f21e9c65f8c990d020ffc1df8315027205ec8d6873b125a14142d1856530ee3c6c85689332b6e136c50680b1100524b665a892d0e4203ec7b795e71ed63594a034a2b88024e1c05e83ff01f20efc18a813907221e9c39d817b125a288e80480fd01fe279426387bb2fb2087424180a50eea1dcc8b980d50f0a06c4b968a850409279605e85a527da626c56f492d996a46bca1e872125de48dc067806d00e63c4c78f8ae9056e1d3c10394131e21247654d93dc920720949e2859f057a494a40ec91d103a240c8ee8abd1259240e3c380f9077e0ffc3d480d90e7604140bd8391235a27942cb913b114221ac9528b7115560a3c4818baf0b4623c450bc14f01fa03fc5064903920648f403a87190b7e2e524f2cc9b2f322e7a40ec91d0f4e27942af91dd103927964ef80f90e7604141c883ff077e03643d48c9d1986165c89d8b7110ce21cc57780d7109a4b341478bbd2e724f94b9b8caf00da322c2b385bf0872195cc03938922e223c4684492d983e22845bc491d8f4e166489c8867123a049c4968765246624145b78c150d021ea45bb492d8b3244e443380d72e921ea42cc913910d2493c4968b7b27b22eea496c5992272219c06b8105018657cc0b2892d186d24762cc913910d218e4433810501f21cec0bd839107fe)))) (q (q (ReplayFast.packedGroup 6 0x3cc0a8840b260a1ebc3ea85bb13fa147c35185bf0e6a309a19ac089024e01e42af876520221fb44208a0713ea01e404481270abe522c43592a510ce497c2cc843311be10dccaf8a010a665cb4546807513f90a2e044812700f2157ca45886b254a05f419a8339051627da420c43311be022409380790abe1fb459089f90272166446288c72996280421b89f48fdb01e404481270abe1d94a458869249e16643be817d13fe1ea4acb4127914e01e43c387ed081e049c03c87650b3244e460a8867120a1ea4420868115fd21064828af68fdb3f8c044c17b01110cb6a4588a68113229c20780790abe1664a458869249e022403c85990866237c2b2840f0b461e1c94780f30fda353c2dd832d2aa11fb603c855f2916219c92f959510e620cc1c2919115e110ce219840f00f2560445347d7a69a0f82363c32f01f65172219c50d08651ab62ab85951ba10a762ca913910d218e459288a685175e342dd40798d5a0a74207807916320e5c1458b0c8d5b0a74207807916320ddc145832f161a0f7408382a1105220b440c92a524ea0bbc545852903462cc496f844f2f1a159c07980fb00da16ec46f86570b4620048c5859d8ea6080a145c28b053a103c03c8b19140a0ddc03c8b19053a103c096928b15f90f56191924c87771dac1bb8ca4853b01e458c817b140a1e9c3f68b5081131c64933407980f202243d38b5081130e340bd8a05020a1ab458683bb064a4bf473a8a91278a1f5c0d182c105862a2c8aa811b260a3064598855500da16ec46f83390cae168c400820280f32434487840f00f228141458b0d065e041c14e8b510f4a1cdc1e38b4d252a229c3558dc9070a237c1f185050aca20b441792a511262a2c9ae8b31166e475c04489e2853b103c03c8a0505162384586428b914e0a2c8e3829d07aa237a145c17b081e0a2c58c43d581f605ec207832f0ab60e142ce98470e4262bc03982e116a216ec14f8337163d0a7608881330b66243448785050b460f5458c873b0aca4ed403288a7053a2cf4065972309c21eec8b9872515250f560bd840f05170cbc145429d82f6103c14e8b1907260dec58c817b081e2bf41cc80bb16a20f2484687a505310a762d18505018205ec207890d15fa0cbc1c280bb07c62d4441789e12d261f440a891d70fb62cc2145c8a706f61d9c1ea833d07260a2c5a8839d24b20f74299882b105a493c95289ab11be159496280f315261c64b5f8a8b10822cda145c37b28a2237c3d285650b461cec2d983d505160cdc2dd829d14126482145c29920fd01e6145807925722c62145c3d502c62c3445288a680f304e414585b1020a058c486890f2d8a0cbc45386c72c1a0e144f288df0b7614142d18565228a4e54335928f12b249fc41680f30bc64a9408d841d00f10a2e1ea816316a20a2c45349e5940a4ae458c8139020a0cbc1ea890d121e0a2c452960d16a22c3446f85b10e6e0cdc1e296c50b46159426389e315264514363c6c715fa5c1c59e49e38b4614143dd815117c522961458b51140a04142078329074248dc1c288df07ba48742b2882b105a15b42b9924f254a4a7c3c087190f4a2a4c65080f30a3e464c598428b881e0a2c6888b0c85171d94502840f12b60a2c46f4841a3ae2cc2356c28b08670f54593428b8516546c20788a7020a1ea45a6915115f90a2e2b281050516103c1d4832f243a0f742b6857310564b1492780f315261c6493388a68517278c21995830e321ab43d48139071a0a2c2d795830e4a559c07f85650b461414486890f31622104c27976b016645b2420c38d194213fc881428b8b5e0cd42b285a31002143422387a931620a2c6508fe521be43f4198883e8d5b229c59e87a9114a2d32219c40b13ca2cf44f38b31277e10cc2b086ad00ea4e9442049e7914e1d943d48417169a5e0459b49e593c60e3409c83350aca168c40085af13ca1ea420b98b1194244447f290df0a3a0b447c749e5966201d4c078afc93c72c643f6c8a70eca4dfc3f688bf0f522d345448afc93b715b42b5834a92171c643bd935a9207157cb1893388ad30e9c21b856b0ad24d9429791b091e301d4aba94c091d3477c90a91d291bf2d1448588df140623a4478840f0abe240c58589db169627841ba92e9114d276e478840f15f60e9c499c32f125b5e6c1f0491d874662242b58a9525d5240e453855f291621cc41988f1081e2fd457d48f191be05ec50148e9962e2c9c474839915f523a62af926b06ee0f7a471c8291062213493d94e891c3344445348df964e229c2cc838515f60e94bda455d886615740828e1d2981237622a84650aa522ee0c59418916f42ac85790ac911f1744b91848a909f08d47ab850f2065208e24084c2903b08d4818453986ca14e2407d3bb1f5120068b7956e8fd71a0c59f47e99b7a5d9a3f3c55f0b322fb489b82cd05aa40423f2ca3f28a229ba3efc6412c0d1c76b458f73059a0adc7a14709818655321d9c5f131fd0e4672182bf1c110a3e0cb81952f550a2e27897f683ab0b0c836416ba3065e1207cc7a901f205ec145816b14f205ec53e913d10d64a943d38a8111d2287c52e8a4303aa0a3c4f8930501e603ec9c388f114e507560bd8a7d227a21b444983910f4e2a0435786d90cee29745218139077e21cc966886b254a200439d88e911ce0ffc1d98a630b2e07544f89949032a) (q (ReplayFast.packedGroup 6 0x61d427f84470bb61044c9745db891e64ba113c115029a156c2ca85cd0d565c3431585bf044e1014036807527122654340899c8b9b16fc08a8227080a3f0cb8284ff01824f9cca8806d2712195c47d868111f916fe08a814d0ab616f44368893080a1b7436c862b0d563f0cb8297450182653a08ac01d080a16fc2e68393022a22bc45687d311261b7436c862b0d563f0cb82921f2e89173605f89850b9a176c00e87ed128a21044b2813913a21a7c33f85a527d121062ed85cd072e2ccc4cd840f0d3d1fb605f82270fd904562df80bf130a089c00e8393134627445d48965022a1fb6c2d817c822b251408a8d1113a9045601085af0e6e0454193929516922fd233fc0bf130a05343b1895a8b7f007433b839313461a044e84393817a0e4a0a6c01d017e10140a6898513762744ac185a30e320cbc1c283e31056493c3bf867f0cee25f44d1414d803a157c2de886910d6493c95287ed017a0e4c2078677029a02fc202938f01e616fc4c788d9312516fe2cc85be8fdb02fc3f6897b2d4a26a23f6c55f0b7a21ac9528227017e10143f6898f1382559c19780f3134a3e7444a985b12911fb64d8855f0b7a21b44498873259a21a49278227017e101434085bf0dba1b6431586ab2e0a03040719711029916fe01085af080a1024ac187190efa1dfc3b18767240e04e44378954881f008420284090b4a02f4a1742278aca02fc113840f0aca26f44e58595227221a431c8b2513b1141e1bd9314881f159c2b2814d081e4e5c4cd440f8aca159c0a6800f002e020400e8075081e5c943ae918c881f01d405e83930cee103cc2389d0881f01d40108409080e450c9f3886d0182224cba384ee829b00842048407132e26ec03a913d27ce21cc43680c1259a224c277987517f61aac27f80a70db219dc1c9401d829a02fc00e82279302261407d9467131d007600e8375029a00842d78507080e089c4dd944f01f60cbcb7483e325ae251441681030e764a942a9811b0ace01d44cd4227803a0dd4972913c833b0cbc95f92ea803b176c2e686a1044e0e4c05f840f2e4a003c2e68841033a10142ed801d09fe195c9c4957d0fd9103ec3a8fc30532241c13743938b4a5ec2113d73b0042169405385af080a10242ed8507003a5d0cc738227017e05f403c84090a0e101c1c9878b053216fc3ca9705018205c44288555295e16f21c9c0bf0f55053605f8405001e176c2e686a12ace46fc0a6814f1081053601085af072605341cdc7710f5502fe20080f9001e176c00e840f073602fc11380f900f2003c2e691bf1d150e6e3d3839a881f03e401085db080e00742e680170d4e1a8499688f3081d0e6e0bd839a914b0e14c42486f86ee0e144b548418bb6007411382708fdb089c137d3d704de01e22dfc9cb12ca2744341961c8b773edc7e282c91e8110cecbc9138881f00848f384f330e90e6e01091ad09e62c4a138c271135a01e219cc481233e12f2196c32d141e2dec1d48b6a865b0cb41d2950e865b29141d38a3485e30e6cc9b4089872e0a841ee88291062208493d89db25d501e617880790112229c1c6840f053b0dd4aac416581e6615a044c32d10d64a94196816502fa0ce417891c7018210cc0b2829d11be168c0448873259a16ec0799533014e16fc59a807501bd16fe8ef91d726a916ee19c82f102ca103c1978433053a237c2d180891226245409c811b00ea2cd42b185b302221414b6591c70e764ed49bc91732d6d0a76207808900f216548a1886b254a0cbc07d8fdb113a4c1403a87190b761a8c59a416580f20a742d18505011210cc19c817b1416041417883bf027201e48ee8b3b114e44ec43380d70f5258ec60a85730ec605941b7955b22f910ce1788339078a5b14b23866f0b7e141421945bf80f20a7614e88de8867168caa042f18866103c3d380890866103c0bd8a0b163a01e445382f116c916de437948a88670cbc19688731066546c1f1432d80f2157c1964339867210cc0be44938b4645145494433867216dc21988a7081e01e42af948b2ee621cc579883317e910ce09985b7092616c403c855f0ee21e2c9e79207086516de4538339081e01e42af948b10ce035c2db89f7020a2bc41d293d48b6f01e42af948b10da224c24985b7160a1dc409c85b1078e1e2c39b87a524c24a54517931d0d5615149ae8b090b4a45f22dbc339081e01e42af88a729160dec4398833262a2bc228fc3772629124e19c8089162202242078329020e01e42af9247166a159c2db8b3b0b2e44ec7cf886901e6211c28f80a701f6237c2d18a932ac61c64453840b070a124c2b790108a3f0224207832900f2041c2db8b3b1f3e03cca9985a30a3d16de044840f065201e40839247166a157c453948b10d64a94a1380f323ae372446f451f80f2157c219d40b11bd0f0608393f686730ce403c855f078210cc58291dd161216dc578443380f2477403c855f086644ec9b4886701ae4f82219c079162a378c45343c182f602241e0433981120ce40bd83c18f4e282a19cc8a700f2157ca4588690c722c9446f85a302720ce4192979501e6058421983c12ef910ce45380790abe522c43380d7011250c219cc0890f4e2c4219ac0452b5a2a94b01428b8fc60ea41ee4127864a3e72044c8a700f20224093855f0866237c2d1948b10d64a942b2880105160cd438c928f24fe) (ReplayFast.packedGroup 6 0x4b8243ccd5d232d21be5cb96fe87e70fcc19d48419fde08ec77842ed94c20bb2145c841207a0a2c2878f56908308e446b47ed8fda40ac15d8f568fdb56e411c82bb1d711c762ec95670e4d1b1e363871d217a0b24878471d8d8e0b5415d90d48e3756e47ad46c79f323de415e8f848cff1594ab3971708aa4ed22f0c2d52b55176e2ed8f3e8b7f16fc7da45db9e9e08e473e45bf9fee08e474c43fdab6230743418c1e85db29f43428a628517569c756417fa016429c92490b282431cdc39d83cc803f007c0bf828b119e04842af898b0b32061c0c683fd29160bb443480fb249e25fc2b28a930e322c84bf2899123f20dd416683451ee10ff60bf801f0516233c090898b01e60bb62af948b10ce21ac92f92a505da4fd449c42ed8312063439d840f0222264418d970f06420e54c00811e851705fc00f8121131616640c38189051603cc89c979517da21ac190833100da210c95288f7040618ac32b97d712e10a2e4c582ed020a48dc4bf856515261c642af8599164225442df893927e226441458409072a0dd41fe45bf8e321d4c2af8187031a3dc42df42ed8abe262c0c3818d06420c9417689b312720dd438c85bf862a0e541fed557202105fe2ed817e87ab0dd40cec55f03390a2e0c5818d027255fa0bfc32f02420ff41ba83d502fe239c3d2828b13b905fe2df896907fa0dd40908189031a05fc5cd89470786044439d831e8b7f0ff41ba81210bc217742eb8015067a157c95c832f0112239c4a385b30266103c08897f50eee2774937876b258a347c92c89bf01e6165c3949207134e4ed423f927287fb0ff42ed89690b7e4ae447345bf87fa176c4b485bf01e60f541bb867f128e1cec20781112e1e2774197839525d919fe3d28b4f13b9176eb5281208b7f061c0c6834505d90ff609085db07fa5c2c1ca85bf11ce17842ee85d70b9e03644d388a1125d176e09083fd2e361d8cb85839532ba16fc91c89468b7f0e14ab543fd88125c2c1ca89dd07fa23accae894b06460e1497c83dc87fb0e1419783fc87ab0484b5283d48b6f0e9c92b879087fb0f74bcb883087ab0f54090801f12d20ff447389d70bc217742eb85cf125e16dc1ba84090f5516de09c818b031a4b544ee957f078a25744a343fd8316063492887aa87ab04842f085dd0bae173c1ea892f06ee0e64bc943d58b7e04841bd85990abe0cbc68f85b707fa103c1ea45bfa57216fa2e6c151136516fe19e812111ce5fbc197855f2ee6522c2db88cb10e60e5418a8833066e4e5446143fd86ee157c044894b02221cecb8783952f250fae95f85bc87ab0e5c1cc891685bf04241ea417f8316063492889dc824306340c583eb080a16fc46d925112c227342078943072e0a843b383fd065e23040bf8d6107b615b4414882b105a20644108813249e4a941778347135649e43c189b70e321c6c38f865f0b46159494787a501e6041c93a89c705be14a439996f5024221ec0e187f729b916fe197818b031a4ae44b081390ee20dcc1e2892912860424934440f8e8606240c683c902220c7a204c7712e350bb60c3818d05d9101e2288444880b007c4c142ed85da5a2a1f5c01f1306274c1f583a712510fae00f898307fa0fac4e943fd870a27321f5c32f07b220a4415925f249e27343b2935f0a66604c96289b701e60fac38c92670b3e26848eb8b4113310fde0a8814f04d50faec099857136d0d163a98e9685db061c0c682e78e3a3d1a135c18b030e5954a248078836709ac7d48078803f17742e780f90812007c1f983f701f201e40c58187031a40b4a548e8b02b60aecab6401f81f201e40c5818d07d60da42df85dd030e173c207801f080a0d147e48233238a416a00fc00f031606341b485e10bba061c00f800d003606242e7840707fa33340d9893505ce0bb22dfc38906fa25a2207c18b030e03e403c8fa90b9e177420443eb81f201e42ee818b030e173c1f58fa908131ea43504407831606341b4818921824104768900e868b101407c807906fa062c0c68369030e0d141fe8ccc880b03e403c837d0316061c0c690411f5e0ae41fe904687171cc41c543938abe2fd4b7b9888864f171ca4843078af651ba113c00f031621e205fc38f00f100861c0947a803b0c1c9ae40178ed6600a007c227003a003c3d289d4801f089c05f801d081e266c00780170102261403a83930042102420396870e060c9c1d3891f1c690e4e7e186ef1c71089e1c98227017e157ca4588690c7210142df832728d224ecc2d8565164a26022dfc0bf02f910161c98227114a0c9a1c9c2270726007420780210812101c4cf8075298621cc96688ef2d0d0e4e3d2801c844f089c00e87a513bd089e00e8021044e13cc7e186e1135d089e11384050726159444a89a930b6559c4a480f3024d0e4e1c9855f32f24bac43592a5003a103c2df89950d8e04aa2dfc9c1001e005c00e840f010210142df8075081a39b49d18e368b7f00744ce840f80421014c314393817e263a113c0bf131e157c1d497972aae22f43c686ab2e0a030485f85bc829b03ecc49401d803a272c05f89872d4a276208ac3852019007600e814d0ab604542de886910da18e444983930cee089c36c840f0d565c1406093e7164a23621c9c01d0726089e08a814d0ab616f443992cd0b2a007411685bf0b9a1aacb8685e7044e039407180c1011a))) (q (q (ReplayFast.packedGroup 6 0x9a403c421d845a1a82108c22d1145042610e8078800b0424002817b14ee32f407c8079042232fc5d983bd07125ca2108c7a700090426002817b14ee32f407c8079071a259c617400598ca11e45178323076232fc65e838507b2137c002821100f20e3c38f8a77021249a45d9471f8e6e16c43c587b1078e4a54bd28b2321ae61fcbce400588f228bc0028cbc8d4b1eec54944df88f228bc65e84df000b30bc002925514ed137e1d88cbf02062ecc6328479145e0c8c26f83c724d229da26fc21100f20e3c1d88cbf0ee204e42a785450a7e1cdc23c8a2f07b231941918cbd070a16c44e3941132d64ecc86b80ed0eb61d4c15890f90b96174cabc87212dde32c4903800f2b06135c3dd833b265e01eca814479997a31941c283b1197e084403c8479185e04e43b883c5071e0db45d986a514ee0e9426f82fb065e435a26fc21100f211e4617838f076232fc1e28cbd18ca0e145d986a514ee0e946db81390ee20db415496472d8a1d0c2d8942b117633fcb778c950e3e481c26f93b48e3f36dc658872121f218243a890f3260252aa352c3b1197e084403c838f078a591cb6287430b62319408891c730fe26c49da8cb088f332f419e8c6517660014ae08a76800b001463243d9afa631921d8c7870f550a661d19464842308b41088ca10d4a32546328cbd070e0a64056909502aa3b1a1a5c39f241908461a5822d053216946328cbd070e08443d59283076214142c28cb10e42364cabb938d0c12055426243b18e6e16c42d2813918ca5f3c95883b1078e4a549288d7d2dde0444a1543b1994e2ecc53b80d5074a593cbb783c5145d0d2e11682990b4a319465e8387042204e45d98d7b1af21eac3b892b122fa329c3c580c7307108466178c6517665dd46328c2f197a2ecc4148821076229dc002cc2f06ee0cbc5d9839907b220ac31c8cbd164a32c42d185051052497c09985b3138e27144e48005145e044410885550a5215849af8c81197e5b2c9bc873b276a0f2448b96b7263908464e489c5176630bc65e8005145e04441bb832f07320f644158639164a32c42d18767105a4a94927882924be213441081330b6608449af8cbf0e7615949da83c9263a11e4b5b829f0e2a0d2cb34856d102e4a3a108c7290a6614bc5a0811f190203ccafd91d7194e628464a40058ece0ddc197839907b220b4952882b249e20a44108819054249d46b083470a521ccc396856d025e04c4108844f24a61c7c00249b1865e32f41c296d5164926be8588f6705ba3efa3ebc87329e620cc3eb49ad951e14bc9b249a992ca1d824d2c1ab1af208bc69a40438086052c9049310934703e403c8fa710e251224d0c2372061267e4cf90b291af235cacf484fa886213cacf48d7b28a090446b484f909e235a4cfc237206d267611b903a80074764001415d82ba597a4cdc66f0bc5124e3b2876b1861003e00784928997003c265428f801e0a3a45dc00f1175265e007997c816b003c05a4995801e525a4c8c00f2fb1263e00797b89317003c96c4803801e200a4c3c00f3021261600798f89307003cc3e4981801e5bf24bfc00f2f4d25f6007989492f7003cc35496b801e53ba4b4c00f26dd16d600785b492cb003c951495d801e51d24aac00f3095252e00793608c8f003c32341fd801e07f24a4c00f2495251e00796b8928b003ca6547bb801e1eea49dc00f22d91e1600787849273003c8ff4935801e4f0a362c00f0d8924be00791449253003c54b4917801e4a6248ac00f2355244e007916a921f003c8b9413d801e04f2486c00f22e9178e00785e28047003c01148fd87125d9a47dc5cf2df12106c838841047a090474a48f3a166424c1208ec491d71e749a448e7846e40ca470d67f1f75236646c88e111b215442a585450a7e0e3c09c86a50b4a50ec3b048e1b252173246cc55111c2661c46c9295110a1ebc898836511ce04fc3b985d32c3e152c2a296ee91b30d9446c87ab11cf154429f86f30ec1238644282ab000e511246cc8850556010c3d7913100120d9407c8079316638021b2d987110a0aac02182710f5e0d942a588d92fe6054c44248d98f5e661c44282ab008609c41ae91310ee6154446c807904e6239ca5f88e111be436c96990ec91cf2214155804311b201e413980f90a7e1544a9148e18f46135cabc48d9b30e221415587af000e010c138835d0012154411688e127663e9c2a8853f288a05eca9142ab91b2661c44287af22621dcc2a580eb020204e490382ab029e4f3c13848e1a31209c246fc8df321a3f8246fc2cb059e3fca46dd18d1db63c9246cc00f05561ebccc3892b04e20d74ca680f902f9232e5178bd50d022f2a36fc3312abd0aae007801f330e22143d780eb22621dcc08085a31196152c09c92070a7e52342ec85d30b96153c2a287e1277a1a9cb0f86f9125609a41ae901505563e6c27a805b0dbe11da467c00f0b4a5eda465c00f0a96151403091ff22f6008a463c3b52d3e294a462c00f0b465c0c28283f9003e559c8c387ab2a0a231c1c788c52d2e469495a810d0ede1e5c94c91b3229d23161fc85a32e06541446288c7b0461a82462c25f29a1230e8d9831a9183003c2a9981102e2459a45ec60312d9229e4538d3d1b660b1c6ca48a7914e56a46a548a785720b4c6d1487b90f656f2452cd8125e2348244ad03f1f5a0b147ac487b85aa) (ReplayFast.packedGroup 6 0x357412980f916a20ef41ec826504be007c1e683cf05ee0c3418583090b6604cc0e081ff16ee22f438791a52c6a1d44903895d0032223a5bbc25316a24c642dc8565010e094c56a86f726792b561ba8acf15a662bc56a4b5986ae1dda5a8c6f304a52c9e08883c3063d2c2648b87a294cb02fc1e54a3da39e261a4f6c01f12f50ed60a8825f076a09943f2c75329a10ed6132825f0b750bee19688c7076a0bc2129c26504be094c0a882fb0ea616ee2dd87e51eba0b1c7b747e5858a59da17dc0bf02a2094c132825f01f21d743a98a9305f61eac1908677029205645a882f9066e28f44f6995900da299458487e494cb319cba68c5c947b0dd45328a3d1612301c5938c60947b29cc5938a3c94cb0dd48a18a6510ce21cc06b883316b229445c495f318192d661ba83e296a30abc5ac961e85f7054412980f90eba1d4c3d585b10e9a02fc6ae826504be007c0998b5105f60bdc2a9931d02b25adc8ab8019001608b44d74b5181f2054405f87ab0266094c3a985b11aba099412f82af0e2a587c594cb49135d231617c920e84a7099412981510aca2314549425384ca05445a888bd16762da409980bf16a2357445e815101f21eac39b85b104a6099412f801f02b2467c5bb838f16921d8c3ca87970eda245c8ab82af001604344fd956126123a9c30f8b29174248a471f8b9706622a7a5d0c375065e3f545cb8bf115422d94c09839915752e5e7048dfd05ba39625bbd7252ff21d825b4c0f902f92d960e681d11f712d666ae83cb055e55e43b692b096a309940a8825f29a12d366ae88a68f8b1c4cb3445c18062023c90987c50f8646648da912f0b82085a5a5d1a312d52d262579324968f18a44b54b45a1765a5c59d4b418e1e574259dcb3b1e963fcc16a8fd696772cec7ca82d31f052cee16882dd21d91f963f28a788c632cec16e8f551d0a18c47c94b3d966e3fcc7e682c91e952cee77a91270c62409a59bcb3721a60b147ca486590ca319a59bc2c705ba3dda59ac5872f4a0dca598d973178521966048bd110ca3172593c55f2ec12c762828565126e261a4f6c9ed16122b1a58ccca91846514464f4b1784ea5392176d8a916120bb258ad04d21de08e476e4b138f765c5a588c6f30f552c3601f971508f12bee2d18afa96170dd49ca4b0982c63f8a582c5652d552bfe8cf860507612bf62af83ea95f715944978a9295ef1cdc9d948dd8c125034abb88dc95e7171cbde4af18e6e04441e483370d460c64b8091a495db60bc262493781fe24da572c3c70f2e655a319c5e70c26072c3194adf9e32036c7614adb8c0227844ee826e957b181c10e49a1a11a268484f4ab5845204fc4c24aad8c161d4c3a78205007e11e2554d09f201609d481c436b86d627e2552c60714812a8e2f892189537130425f86070902087254cc6dd296e16f254bd03d216e08e4764428b85166512547c96527692a263298704950b21c48b34a7f8c021c1253ec6290bc529de40b84c094eb60bc25e455986ea313462e8c6718d215646204a6f98b21c8462a4a6da4764d02534c56530ed23a64a588e894cb450c39096b2838f071c80144d58b0a1354b928552845b142cb8084db130d010e116804294c308b4afe4a5b845a541a522c22d320129061169200947708b489a48fb845a23ea19ac22d0669203e116880e899708b4a2a4079899601e229cc22d0a710a3e1478078917722ec03c47078e0e01e2400c22d100128e6cb68078946f54ac03c4a33a2f201e2469c8d300f102d605a8078945b2bb403c4143828601e2515d96b00f126464c8807881f303e403c4a23845a4d52510c22d228128761169938943308b4b7d4a17845a2a62509c22d2a75283e1168e00941b08b4c6c4981930201e2505d88f00f125ee4bd807892d725ac03c4a07845a61ca092c22d024928161168b46940708b4afc4a01845a43924ffc22d17bd27f611695ac844b08b411249f9845a49da4fbc22d2a8127d6116928493e708b4a9f4215845a08524f8c22d2cad27be116943a92bb257403c49eb845a5c4a4f3c22d236d279611694248a2f08b428b48a9845a22a24f1c22d2af5278611697da93bf08b48ed49dd845a4f2a4edc22d2fbd2766116926093af08b487149d5845a4bea4e9d67300f1274611693ce939708b4a1f49c9845a4dd24e3c22d2ef92716bbb807893834e1c03c49bfad8e01e24dec22d22f926ee11694a690e308b443849b7845a58424d8c22d2a4d259e116953c920f52ec03c48a3845a241a40bc22d29411c7e11695928d5308b4a2046a7845a309a350c22d258d1a7611689e080df08b4037469b845a473210dc21b00f11a6611691948d2b08b435441a1845a0682349c22d22ed137e34a807884cb099403c426784ce01e212dc25b00f106560ca807888f308b48df425f84be01e212bc25700f1098e1318078849f093c03c425984b201e212ec25d00f10986130807884ab095403c40bd817a01e205bc0b700f1094e129807884a3094403c424d849a01e2122c24500f1092e12580788493092403c421f843e01e2123c24700f108861108078816302c403c419b845a066a149c22d05250a561168294852f08b414b4223845a088a1ecc69300f10a461488078877b1a6c03c43b1845a1a9a114c22d045109ce139807884db09b403c438f8d3a01e20cbc19700f10e3634c807884d3)) (q (ReplayFast.packedGroup 6 0x8d46834de58066123c4a68bd29aeb02c40114d218cea123c533cdd70ef636e233accf90ef6343231eca671c3e18f401f8675139619b469046759c3e19d422385090a1615dc6ba83e701de09340d589bf05661ba46d083b312dd029605280229aeb387c33a94a48c7b14dc2a084750c7a195c4f34d219aea348416a8d929b4333a468682c919e925be6978de505923682374cdd71a520b246ce463d830e14dc2a0847508e218042bb86750b12387c0b080ef049a18f407c896f0a1213ec31f95490d8a1eaa31ec6e90c7a552270fc5050a1658f2533c5050a1658f42a0853714ce11d423887011c3727840f780f905350ece04783b294cf19d42c48577126b5f340b046758a8214dc0a7867522d20964c1384748ceb50b4022896f030e161c2c285090a8214dc533847508e25bb432a8601126a07744ee824f0cea51840588c2694cf25bc29b892514ce098c0c380450a1602c401196332d1a34846bc82db1b25299eb6481550d7925be0c3850b0a6e386c4b7804530622774300963314cd25be70d85850a8215dc29b84c52c26205c01f896e9c3b06ac67882351af1386e2c485850aee02f426280ef120e01242c492ab120d381637b9035046a424269fc3ff1d760b3c69bc2d51d0521ee43d95bd20fa0aec8454cf39abe34dc1188cf29a7b34fc69e85909c03424411d8fbe9bc700240924de1910a03ac3d74dbd85663a5a6d9c7452ef618a253ac0f90f52633225dd61314e905a60e9816880871ea46d983f91b7a100413480f9139219944d295550976010cc6684b9141e180cae84dd18976281a6dec40107f209a41ff892a897712ecc664db58172299a6d9c40107f206ca533c0b30045286eb6e95dc8e131c2450d80c714cd331686f82391da9307660e8e4a875f0ebc6628bc295db274469d8aec9b6317244ee4dada45e01fa6d2c9d70b21309e2a285410a16309a6cad4d71b2a08dc11e8fb09b2b41941178fee9b233bc411a90649b1336bc6d886d71b5935fe4e88361014135de11b8ede814327444ea80a10445353600c800b3189352e8ce819b0016480a6a3d8a3211934ee09280091f0d240e35b89029a6724ec96d80229a130f5c84e4cfb812e647254ad015290206ca4c5c32915291cfe355801c8d7b2694a168c9a8c8f1af428285632bf65c8c39f898b0c8e4e72668d80907c1333608883c3238e0dbc1b68059054e263a2e0c2310b812c363368b0c998f08c4a294707817a1c1a176c3f905d926a600f89a88e3b172438e453986ce14e21d7c33d075d3316172951099875ac41344cbf9c3e06ca5b4c64116d11a760e498ca8783156c1e0440f881e1a7260ac71518291fb60c487ec911f062c4474a5b94b6093265ece8b04d932e64e480ee84d351241344cb1831a1c3c2f149838312260a657c01f228d32ae0ab990293035c2c4c049698a9225a2653c39d0ed60cbc07d8377258909ce7d3827298cb31941344ca58b9e061c2ee83b11f5104a61c2812899432dac0638c04993706ac6bc82371b1532560e28e1a99035124632c6f904e1177e2ef9908986f02cc0524c2f84de26eca2445df8bbe33ea613c06b004529de8ea983114ed308e05e83bd0981307672a82371c4530667ac8fcf20a130561b398b897db34d46bc823d1b152f9e6a381ab1b8208cc6a04ba59ab2356c3bd8d548eaf161c2c28ba50eae36fa5efc059044d2f1e56f802494072744108854114052d6605b819504e528ee51d81f307621c124a3c947215929fe71e8a7f1c09251e11e8fbe8d2f11fc34b894694ff08f47194a3b8c0e29fa3f6c09300c6008a1b9c6a91396277cc17803f0fda607c6a18373037e3dac5ac8a3b0daa194c2468bc686e71aa44ef982f0fda607ca098d4306e60aec5ef81bf20f241cc5ac8a3b0daa194c246981d20ed2f7ec0f9413139600fc7174bc79ed237ecc0e8f64955b0c9451747ed8fda272c0048aac97770c941979385327a62bc5e747ed8cee0dcc4fe86a90fda1aa4387982f17650dce3a983729767559c6a1417f815a05fa5d6ccc5198e16425d2cde11bbe16425d0ccd1199e16425a0cd871b1216421b9c9cb001227f41b993cd155b60bc354860b0e3a64721b9d38d0292056428b870d14764ac42e9860b0d5260bc5a08b59139600fc00489fd13be1ea4ae28ba1097e4c8c2bf812506e6272c00389df0ea22ab418881bc974354b45a44b59b19a266e507938f16a9223e30c899a8cdb07c4c14408986ee02221b5c4d70cd90d661ac836a876b0ed416982b91b490ed66a682bd1a7509962e687ae84bf36d41638d3e83830704843907905763daa0e0c1c104a60aec7b686d71ed1094e84286d72111070683d86d720ed03be077825307b20ed4132870f003e07043d28b5912ba22f42b2938d077a097c07c80bf0b465a5c8d282fb003204344478d7f256903be12983d9076a0994387801f0f4a2d644ae88bd0aca03bc9c683bd0b6602fc2d1920716ee5a5c8d292d1090e223a5b4c337304109961328b6892f7470c7b142658b6607041da8253071a0f6400f80bf02662ddc0a8931d02b2099449486f70dc21e8c2c59157122e1b04b804265876a357412983bd07b2099400f8b512d6e164404f948109b225ec2a9875d16752dde088992896a31c543bb4b3196622fda28acab7159614545624085888e02120e0c1c10f4a094a0e0c3b5069e) (ReplayFast.packedGroup 6 0xaf483741d583aa41fa41cc187031606ca3f4c8390fd133de25998cc928f251c8484cf59c023b0a677c37f0abe51eca45871910d6615c95293fc99db0cdc98c4a838b4a2a0a674c0a72701214e1ba8853109a20cc43383e310ca5e0c8a18c6099cf0dd45fc98af17dd33266f58de705aa37c2662c75b0eba5b3c3824c95ad1e566a511c04514452f660ab919f24125b925d2c7030df22102597d68f23812c5e6f09966962b055c45449e38706278a567cdeb046a388a431c863159e413c1208ea8959f08d46bb4863998a411a41cc8392046070c734483983a232523f4cfe91f46072c70646c78e063f8234ac0e50fa221b489d42a5958e2b2c15287190e42615c56246338b2a65da152cacd0fd22b2a151c0fb260908360aa802c83a70c8436f81112b6507260e481d31c0506e67d882391d29060e0bc931b16ed02a619e91e2805b3a3c58a93cd015200b4b4897cd03063aa411b8ed4830708e41209046805b02a49e68e8f005a060c11c8ffb03ae066c2e391e101b63c1a0c1ce9d03ae066cc82919c805b02a40dc802d0806179c74781830c260154a7281a1305a0b941528ea9046e197c13a820d1daa3b5c34a82a31d950a9605493cd0472412c107c40113b506e69e68e8f037208e4120904919ce411a0dcd3cd1d1e3b647548ce7046e33120d0c7ff10ea1fec41c84491e6a1a1431940a9a79a3a3c8278edf030a08d404790df2f9a339cb4890e90892009c20185eb037243c4ab986a903ae3e1480b805503421fec054883901ee4bfa0d0c0550c260614c1685ad05ca083c0d090bd05470a8c1528862837308d486f8ce721d217ac38c8acf13d6066c8ce8f850d8e171c00392111a9620dc17291d9305a06e480b4acf889206fc0eb90171547184c31a887f107202b479a45e98bd617a42f3912094cf301c6068dc9177d278e1c4976885cf0b9cb4547578eae278c69182d71a71278e16082bf1a35071e71981c720fd277e1c28377182d24d66788d79047634d23e4ccbf0cde198c0d947b3817a13123d6d035068641d23abcd991a820b14693475580b2008a1f3c37530f10ece20083b304b2609c1d981550a0a0ecc12c83e70c7a46e42c28577029e1d543ab823703565b244ed84bc8eaf0ecc0a783e70f5a36bc67181191a5d1d563d694088ceb07b414d45f783ae0a6a1d9c63d0a0a46e41f383b30b0a15dc262812b0bee13fc28285850aee131409587030bef33bc68143b387660f9e12d85430a6e1eb44f0938d0ec10ece282850b2c7a0ecc2fb85050c7a46e433a825907ce2774c7585c9046e4fcc0d54675a94a0ece2fb83b30f5a141431e91b90a12142c2a1854504ae0554be4947f056206ac18e823903ae340467489df0a1e34322fbc3b30a0a18f48dc8e1f282631c21f3c9fd04b10ece1d987b30a0a18f48dc85850aee13149d18dda876716142bb85050c7a46e43d984c50f5a16242c383b303ae452c0d583e706e2375c2fb97090cea1d546dc8d9d056e36aa3aac1d72e12452c0d587ad0066123c3e48da717b2366233ac5050c7a46e433a45f7a29606ac0eb94a507cf095c4f59573047236821d9c93502a217dc2c285770a0a18f48dc87b3098a16242c389e3048a06ac1b883e7076619d66808cf919ea19d41a196a68767161c2c4824506e206ac2a185450f5a0c6c2c285770a0a18f48dc84c507661d546dc8d571b551d562a18545063600cc24787c9321e2f921d9c5870b1209141b885050c7a46e43d681ab0766023c6908ba50eaa009c53387c90eae2cbc6d34757804e15dc2c48245035618f422487c90eae36ec6e281ef0e0247924f1c9350a8615143d6831b0b0a15dc282863d23721ecc26289e3159e2c5c35482e9154609045ecc2bd1b8d2a8e282863d2372340433a8be5081a2f722fbc9350f5a07b42fb47c9811e46843e187c9236a1ef47e88aa306861dec6d145f7ae1224942fb49358aee1ecc2c489350f6616142bb85050c7a46e42628bd904ae52925ecc7ad0a86151418d89e117b203ec6924bd9864a33b407d85050c7a46e46948d2d1992123c2248bd899db03ec6744b1799ee09046d34acf9b32090467a49e39aaa090467647b3830e16242c380450f665a0c0aa837106da452c04b83e9184d1ece0a787b30356096402285050c7a46e44f189cb18e1278e12c8155046e2b3a3d9c259008a061c8a580970f661c7c2e489e3184d2b3e12c80450a0a18f48dc89cb31d51eb6567825903d60fee1fd8292806f100c01b92ff0f5a20da567c1eb0a0a18f48dc8de51c6e095cab997cd13d6279c6a48acf1cda16242c385850a12142c2a085430a8a15dc29b8d011b422eb468297c9069e0ac417c81ab19fa2c5c6764acf8a0a18f48dc85090a16374c4b78ce318e2377c15882f9089235640e58ace9cdb38dc0f58257233a002486385c9047264740d54d4993d6142428582b31a9225bc6d08239035538de282850b2c7a52926f2c81704b5375e71b8dc1047233e2673d82f04ad18f631e850519ce60bc12b91d5009a1834284850b0e4e1a8cbd281011ae5339e31e982f0c7a013428293990b12142c08089068eab1d5467343b39bae36e41d98cf89baf150c2a2831b1cda375c3bd8d571bca33d473a8cec9aaf36746ab8e7586860ba45e24dd79bae37946864e6d99ee37946d54e3f99e235e41208d8a83bb07744b34e37846e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26d43b3839705424a84414882b105a2064410924f254a0bbc179815f0a521cb4399856d025e04c422792df0f021e0c01480550cf1067648f815502b21eac14595c501de06742fa930b32f20f522fac73706ea137426d87a32c36155414ed2e50b790676145829d0339176ea9b8d2b1b3e0b246ee419d923e0554ae280ef0f561cdc1ba85db0ace17d43d1858b2c3618748f899790339187627d84510ee917d62b380c10e6e05241ba86cd064e1c9c3b0832107c654e44718ca28bb70cbca9c8baf194632dc2688c7c8b7f162459a4525aeb202fa145c28b017d114e72994df1c1102262af8088876b3a9c2f14373a1460b2483841a185ca60bc33682f705f205fc1b982392b4e3fe481b8e21039606821b9ce9b2bde3b147608de9034301540d0931682ff60bc0bf425f8bea592c1b9823904bd0dce81e82c920550b4e85482d51ec905fe7638e3d155205fa12fceb91d920b2473f419f833e097c74682c90bb50af6af68b85323e302214acc071422318a0dcc9db0371097e0c78e8d058e067a11fc1f7052508ce7f786d71fe108c61ba922a82bf0ddc92041498e9e1d6c0a8815f029214944d9415f82aa05240af8aa313c20dcc4ff887a82bf0fe40a4801f02be2c442fd86f3141e28642d8875b2b8a63343a788a703f304e42d2897e82bf1d3c0fc815f029226cc11985ba83f30fe40a48e8d197a1bfc3a7819f057a07e4747415f82be0fe40a482310dfe08cc3a788a704be57143d5877106b108ce37f83f903f307e414a42318eb605243a7952e82930fe40a4419f8b7e08cc118823f20d5066e936926f025505260cd85b10eb21d2c0cf80bf01de0ed43ce814904ba1e5416943b58292067c05f875b033605f422991e30769114eab0880511f10ed63ad874f30ae066c0cf80bf0292097412b80ef0f4a0ab4005829b0cae5e2c59d93a30b4a24c20a4c19b033e02fc1da861d1aba03bc3d285b10e9e05540a881590292615c2298837055e1c5439e859114ca05d4339826d05f648fc32b976b09fe2f1a41bc19b033e02fc3ad874b003e20dc3b687970ede455cb1587850026542241bc19b076a4d140be46459812319ca288c5c8c3b03b4c94830b22ae550a229c75902a2615ca62892502b20554077875b25ee5dac27f8b3a876b067c05f8d5d01de066c2d88795076a05540ac8fc719790ed60cf826303361e543ce80ef017e1d2c3ac85b105a70b4c0be42fb906e4752169cd5d02662ddc2a9931d02b2473cac5861d08a613020cfc19b0f4a0a2a0cdc8a516221d3c0cf8353017e1eac3ad86450ca6066c1da419f8eb60b4c588874f033e03ac8f1815b197a01249658d4f0201067e0cf82fb079e25ec84042d3833e1d3c3ad8149182a296c6ae82d31199067e452819f06a6357460a85b3026623363399000914b1bfc3d5419f9622067c0aa8cbc833f1d6c49288a5017e098c5bb87ab0dfa194c0cf923f000e002ca258175178d2296300952903350ed665e815b0769218e7dc88cd1ebd0ed61da902c85a70f3c17d8d451b520b4c6e7430b861664a239ec7a32a861cf218dc73b063520de32b91b88bc300cc2f8848f2351149612b85e11ebe095c29245e184ae149412b908b04ae4b821adc37306b64f321dac5e12ad9097e1da825e8fcb471cca9425f84be365a3d9d1cf26391dd62d287b28e370f14b628959111e591a364d18d2096404c7eb8f2530b243aa1fac15704210fc604b869913ae639a145c3f50eea0a2c36483f105160fd40a887e487e30a2c3ba83f507e2571465c988a87e30a2c3ba83f507e254bc364d88b06a60fe4ae245258a4a0b5415d907c8a4b3dbc15e8f5c86b72a5c16a964a85db1b2445b428b87f257141fa877502aa05441b98159305e1494145835b02721c6c1b9982f0a4a2bb41768a450b6622944de471bab8a0fd43ba815502a20dcc0ac982f0a4a0a2c1a985f5a16e3dac164907885175714c178373031e2a5c50281f30e36218cb2882d5069e421c33682f91c7a2aa4551817e83e760bcad38373152e0a2c11c84151eae20dc16482d523b240ac9e6866d05f238847fc81f313ce352c81b82e5305907ce3368e21305e569c2fa81bf03e627ac81b4a0586e62a5cc17828b1d8e3a9473f8ec1140a0b2416a8eb9279a0d3c33682f91d7e37a474d827524923b14551c1f313cd0be617c81d91a951dd61fa83f92b8a2a8c09c815102b22af4552961306e6205cc1787750cce00fc0df8b2910f607cca82919f0dd22d046c78ba1114a18446934b29ab8a0d3c57b87aa954763341fa95c5027205540a88159154654146798d210b760d5c5944cf387ea571409c815502b22a8c65cc15106a616ea551d8cd1a46180c65c8a070cd233ca0dcd3ab1a5208fc0dc43f587ea62da4f5c4491545218e8358fb31a5e3d6c69c89eb20ae34b416788629a7341ac69781511eb534bec17905f05aa0b2482790450cda38ac69689e71a9641a417282f924223ff441b861303964764a7e4d2d83d640e2119ceb704663bda694ce951de208cc7574d27889217acbe892fe9a471614abb938d2ec93486ca081aa9a37319cc578c5c86b30d441a983588eef19943bb4d0d803e1c8c3928a8f0886178a680cd011fd60b0c7e54d0185b20afc8664cfd99fa382c70982c31c0d33f667e8e4905b2391267ec2bf058e399235ec9b70d7a22a20eac1d5059e) (q (ReplayFast.packedGroup 6 0xfce61f8c0128a231121edd69b0ed630321dac0c712050c460a4802902620a2c1e182af0e760b4cae2825704c606540cb824d01de044409985b3003e1c643a8957705de154c1ad81512ace003c382845106220814917808086b7168c08889d30c8e53242208b1285ff571412b80ef0e76044409985b3003e31a45c284930c8a4ed421881512ace003c382845126ca46ec4e98c5685a75714126825701de0b4c19783310c8a2b1407d851485a715942d1941b141647b2157c28b07865714098802905a60a440a8833106ea0aba152c3750549072670881cf03910b4e14583c305a614145a6871902620bbe1ba832f0c8a0bbc91e973f180d0b4e14583c302620554ae280ef04da19cc09985b302b2164460a83630b990a2e39d8111026600a42d9814902a205640aa828b017e61b417982ff0e760444c368cbd0dee348418c835705a65dfa17fc0290df206e2179d60b0e7661b418e8517263214dc179835b03ae0a4a179c01f233e205c30383b485175714179825705150bce2d9813102661cec0888319063a4c740ac8d5d05765714077815502a200a413682910e065f74169c75116750aee60a9956851704c40a8802902920dd41458331055f0cbc152428b8e76044418c8d5d02b24c7409985b31d4e0a2c33586d316a24742145c1111d4e1cec18e95c501de0c646ae931d018205640318151026616cc1ba8a890382504c2dc93192372026c4e984d90b221d8c145843332f221a431c832f05de067416a97b305a6123c7b5428b865e156204dd88701a6606404d41c1a76a559c26d840682631e94014c7ab02623a240a881590516571407781330e6e16cc0a4837507e60bfc0bc83950f2e1e741798029116e0abc27e82bb0ea65a5c0e042bbb0ae0aec6ae863d0b750aee09985b30b2211ec1ed42afadba135450d402986ea1eac098828b1d1204cc17f8179072a0bcc3ce879707e605540a881592b8a1cdc12382570a4e35741579697055a172c2ec98570026002c2fa85db2ffa2d140408321035a00a44328075057630fa2fac1330b66164423d800b2b8a03bc96897ff07b70dd417987370b66159cc028553064210c442983db10ca299c89e85f510d2041c9278bcf13562f522fac3e501f63154b788b8287b70dd4014c3db105a20c4952927b00520dd4bc98b31078232ca014d78300522cc2293c15502a204cc00f813b0a4e1d4c0fb81df167a176c27d84fd2ef25674c2a80228a4f054409d815502b204cc85d89b30a4e176eb6e8a1b25c64e8a293c01f09f613f4bbc8d233186149c01142ff87e61eac098815502a2056414595c502661cdc2d9801f16ee05cc17f824704ae17d485d862709f613f4bbc85da8beb1cdc2d9801f02921d4c0fb8b3d0c4e13ec27e977928da106c4c242ff8f5604c41458b77021e0fcc0aa81512b8a04cc00f81490bea1d4c2dd819505fe09344a595a52ef219e627d8bc68c4f18742c584d70f4518762a785452d3a13ba2fac28b16ee153c29f8e8902aa0544ae280ef0bea63dc13690bb331219cc27794848beb0a2c74481552b8a03bc099801f032a09344a595a52ef213ec8418aad065e4e1441a993e8bb72614293c41b2ba50fce3d581311d120a6c3d5813102aa05440ac828b2b8a03bc09987370b66052436f83f30a4e4c7429f85450ec2420c2ed87951f8e164465e84d70d9a35a22edc29b0e1635a4431452787e61b7c14d87ab02aa05440ac828b2b8a03bc09985b302920dd41ca879d05e636240e08ae5247e32f2269cef11dde1b5c77943e58abe2be2179c005145e5e4cc798c0b19de31aa098c17102a204c215dd14310d218e459282ba82631eac145813107920f9215dd5c917a906760958b2518a104c63d582bb0b6604cc145819d026205640aa82f32b8a030400f86450abe16f443992cd0a4e1e5427184dd0b2234ac285850901f6360c4ca86c509a6095c14d807d2725149e07780c10e6e1e8c2c3858b2ffa139c498840b325e134e3ed8c3e857716cc09987ab05160674098815902aa0bccae280ef0e6e052415d87a32c361d443ae856709fa2cec12b88b707ab302c635945118bd0aee2d987ab02660a2cae280ef033a05640aa813105e60f543ca94eb0b2235740d582bb09f613f42468d230c7a36844b7966f04da0a6c2f981bf198d0aee2d987ab0f2a16442848d9f098634ac2ed82c505761d4c6a18d3c87ab1cdc2c2858b0aa61e8cac587510eba159cbb584fd23722cea179c0c10f561cdc218854105e61e8c2c884e10d5611ec322855f0b7a219c42684d3180a31649218c5485e714ecae280ef01821eac39b814906ea1d8c2c586450abe0bbc38c876105e6604cbaf8c5f0d0204ac8f884db0c3a13f2179cc612b9265445ea833715950bbe2af923d202231820cec7ab0516571407781330e6e16cc00f81490a0a168c2b293b5033a05440aa8a932ace003c3a987250f46162c48b843f0c4e4c24a428db3098646ec5a2419d8f2e5ada007c5650c46003a098c7ab05160dd40ce8131065e0f8c1978cb30ab603ec39b882d254a0534a138b3102a20a8c03a8ae719060cdc2b38af11a4a4c02098c00505160cbc1ba815907c600a459880c106ea20ac4178639249e1f444498b251852515c095926315c204c4071807518f104c62938af0825f01cc03a8ae10d4631e2014c32f06ea041c6e48c291372) (ReplayFast.packedGroup 6 0x1e943a6875d02625714190837502b6066c15e815f0c8a01cc66880fb196a32cc3b296f282b704442d9801f30ae03fc9da815b06b5066e014809b2b8a274c034800f025e1d4c3d2874d0eba04c4077811102660c8436a85b303360e5498e815102b20554b5b85530b0a35744b781ab1b420c7c32f8185011e4784a7185c70c1e1b04c1d8703084e364c3748403091e17142f0419b86ea066c0d0c299041a2c0c3194069801e04bc3ae874d00521e943a9809b2b8a03bc08883210b660dd42c3966b2f460684131825723aa47b4b3d95670a46002c01f9819063e0e540349301048e10cc439883307ba48a410a424795a238bc72082c91bf501a60d08029001e04bc3d2809b2cd647b4b3d91d52ace1d342d981110eba161cbd1800b30320c7c1ca876306ea091c58c815f0c8a01a4b7980c7176d091e0d08029001e04bc3d2809b2cd647b4ae282632cf64754ab3874d0b6604443ae85872f46002cc0c831f072a03bc291832106ea10cc439883307ba0a9403982158c660a620d0c00f025e1d343ae80290f4a026c0a48753026206840a898570222586c2d985872f46571407786d5042a4c0427284db010e1c1412e8175048e021c3188e0f1fe23e941418aa0848f1fa456a80751ccd085607781112e02055413683e9302e0c7a0d0c029001e026c09787530f4a1d3409895c501de0444099817905ee05440aa826d0e062cf2098d5c5048e09340988c15034104c6ae2824d048e0444099813102f20bdc0d0c1510b7504c633995870ba247840ba813082bf2b841578ae6826304442d9831f02b221e2097c337001d026e0078337238e02fc007814905261d4c3a6875d01360d4c10a8b26813705540a88159017e026c40b8d210b760d5cbbf409bb116068412f406996162ff4931402d8a82142453e400f826200a404d814902be00b4ae280ef0aca4c64391873b283616cc08893b50b460a2c099801f02a2559c007812f02f201a41488703048e095cbd08a090d91070624983752de62a9cbf38adc80d301a42d1850501de007c382845105760702034c01300d2568215dc5d111865c8c5a88435256907062d185050bc6111424289d30b225c5c1b18a0a825f1cec9da891f00ca652c753829103822a2204dc02d02be0a2c09880290136191415d8bab0c8a0aec65a95c506ea04bc4e980bb193d04be32282bb196a30a41ce8cb30eca0dd4c9a92592db614cc2948719025e2c6a15dc2af1982329c61842af86ea5894c09420d86ea538204dc02d2b8a03bc098815f0e76044414581330b6605240ac815102aa083415783191aba0aec13694132632644404d80fb1832519c7408f851f02023c32f85e0813700a4098815f0e7604441578319005a5714106815501de16cc099931d063a05646ae82bb04da504c2dc81492632635c031815105160dd404d89d332f204ac169807511e239542478cc885a731fc61f8d1f18210abe10681510262057c39d828b00520dd41ca97930abe0dd42de8869249e0abc6318c61062e16647ec8533248e30fa157c0fb1ebd08360a8802d2b8a0a2c098802906ea0a44106839504620a6407d86330a2a01b4caa42998abe318c6308ac529165f0403992e710d508c6bda926f0ad6166465d96f315c5083601695c504ae00a4148815102be1cec088828b0b660dd418c831d263a357403197dd28961d442b38d71172e48a4a9c8bf0805b057c39d8111051604cc01485b3029202fc1e1986d02b205440aa82f30059057e098815f041a31bc5eb82311b92318a118c13102be08345eb8c6918de00a4145829919de303a106c02902620a2c0af8375046208342af829907b60abc6a942998b46159428285b3029202fc40097cf02aa00b646486f900590836014828b02be052411885a30aca2f445a78c09017e20040838c670a0a16cc5c297cf077262ac40f88b9158e206c17a81a303fe1be4106423186ea346c1188bd52b923182118c375315e2f3c2af8c8e82bf0a2c098802902920a640af8cc117fe08c4ae48cba846333040448c39017e041c2af83752b6a491c41896e9191649ec079913b3101057e0a4837505a62fe408382ef30d25894619895b196a1594118882910562064410924f2292057c394856d244d0bbe1698bf9020e02fc1779759105620b492792a5151632140a8985723ae1c64b048c9885df2fe46e48cb485a70dd42cc97832f6a21cc419852530a10a661ba82990eca604c16985990abe5ed48088719160a2d82169c76506ea3444673856505a62f0cc3483dd24b20f9c415882d0e5214cc079924f254a1d8454595670e322f6cb5f841717c10b4e3b28133003e0dd405f944d17c225145f480bb16c50a662d9837505a665d45fb80bf020e0e8c3988b392b6a320c9388829105a159c3b1881924be4a9414c82f50f1e0f0414f8cb30a0a168c4008bb506b209e40a8889485a70dd45cd98612f250a2e098828b065e4e14c9e876506ea2eec1928bd10abe0abe808871916090a2e098802902920dd439d828b072a0f0c15782d3065e0bfc1778c6f2d36604c2af831118c50bbe098828b078605240148395055e1cec169832f07b60bfc1ba855f05de2e24c098b8306235d2c6a742ef829200a4098828b072a0f0c157873b05a6571419782ff0abe0f6c18885b91a9e0bbc16a83b514de274ccbc92eb10d64a94a078533250e))) (q (ReplayFast.packedGroup 6 0x1da0f4c00f2686064c88486bf21f9020e04190de8057003c1dd8f291fca37046e1802b1cc200ec1ed824920ae20f440391990f6e440c1b98407203e07a4aef80832212118486f85ed21fa073c01c912e86e7003c0df81e106e5101e00794f7038a636c88443db8802003c0158e61047e003c86f83bb03033f9407bc2d100ef053c7c7402b80da003c79483bb1fca398401580530302440c0a78f8f07b6092482b8091107a201c404919910764d0c88486bf21fa100c2fc81930f7201dc07b841287b7003c20089db22050eee0078f291dca0dd41dd800f04e60f6c38083fb83f60fe6200829a87b7003c13983db07eb06fc1f343db801e3b941dd800f04e60f6c0f083e78802456a1edc00f1fca4424772803104e6407ca7b87fb0fe2083c9a743bf88020a4a1ddc0db1cc10d26223834887730d247c74375801e440a1b9d4f7203d0d8e2fe8cb085df46ec9cc82ef23a50b7e007820b205e21c484a42c9801e426215dc00f078e15142a189d916450abe00783850e42441a0aec00f02ba1aa4134866913921bdc30183b1126a54c42d289d1014226f40dc870d0a3a2d520cfc00f19e90576007819f0d52507cc6689c92aaa2694253866502b9067e00786a90c061bdca0f9555134a0b241d882bb0972174c2eb87470ea2067c2d382ae833f175c2e99663033d0b26332866702b90aee00786a9283e2694aaa86030762129c0ae870d056b007c2f142af8f762d52016c543005906460078f1282b71bc414d41598f521e9499387a52f0e1ea43d2899302b22a0461c82df17fd05660ac8a43077628c20acd36706ee65c2098c00f101d01be007806f02b204c40d983590d361c120acc00f026224ac007813100de1ea4149833702fa053c0ab81470b663a5c6ca800f2f4a1a840a082ae8263003c0378840814315f42c48139014101be007806f174a09ca037c703001e06cc164806f2b061d744428de1282d01be0a7800f0366025c164958306b2554c0ac8e97110a0c841ad8d4d142e0ad453f94b30f4a30540ad87a90322080419b806f057605f4591810306c663ec03a813107c90d8e1b183a32be21c843b2944d02550d8e1c1800f00ea567c63f42bb801e06cc5f6955329360aea0c8c00f1d2e0d6c0d9955305921e9460a8a1714fe560c5f681590322618c15d435b801e0d6a1acc3590ca60fec1b142b585ee0d7415a85d90451056e00780970452176474b815b1b7a12c46a643638ca6259c0a8c00f0366025c0a84191801e2fc439098ed032223821adc1b3012e08d21acc00f0ca60d644b3892a86b3194c4f3800f0dfe09ca1a9c565020107260e4835286af2d9422943539c220d4cb6c8e0886a7074449e43519caa393c2478dea869f111c99740938076024c3aa431d83e2649214ac00905290c662d9813311ca05e218bc5a515d90c4635d86c525110bfe2a38623125d0bd62e785dd0d3e20e2179cb1b2c6e0f82177c53d27610b4e3ce87aa859312b402389b68577025c0a398e721725aea157c9f3012e2882152c3830712318214cc6030515050600c89d101421a4c0a08590852b23fcc8e428b8cd20872136c00f1109098ea5a8d91048208dc757425f9bfe383416e8e6a84bb1ecc2a942579cce444c2249114849b062c65242478d32369211ad55317da2832118c09711521bb40af87aa845b17245094215846e3d5a106d091046e40d20f9d099216e08dc81e41c1a06a08d476141b98b4a644a0d0d8d11425067e37986e12d2a16d20cdc155285a010a0bfd08d103a3afa0aac0f9008629d40aa89bb02fe283c69d840101f2003ca218e051a7d05fe02180f92c26002c4dd800f05660ac41df8c951a7603e20aac6a90e1e350cc17938e8087010c07c819b01f205543348a750b4a1004007941f02fd066e1b389d482ff54c449a89f882b3056485b415f8ee2275a0adc69910f229820accfc5047a42620aac401001e06cc139809701f205465f6955307e9003e1fc800e82931c8cc2b413181f630fa097c03f2c2503be2b28b42817f16bcc48409b8e461c943dd82210bc501a611586d110b900a655b8acb153e5eec4f4400f82fa00a4007806906761d4c05f95c501360d3c1a880ef0df207ac0aa8151033d03be05f95c501360d441a7800f0ea600a40aa80ef0dee05442dd81750cda2f1a077c15104bd026e05f95c5001e01a419d81bf0ea605240ac815102aa026c077812f197a592c336982f03b205fc54b81f31bd23b0474d8fd31d8904be0998069001e02fcae281590ea605440aa809b01de16fc2d9802906761bdc370919f135e007c3369613178e28ec00380090d2e034a077c5b306a635ccbe7409b82a202fcae2800f00d21d4c19d89db03d6026c1a98b3c8137003c034833b03d600a405f86f902aa026a05fc00f00d200a43d2833b003e03bc05f8291079a04bc3ae874d0b660064005850b0216621c4fd822d26023312097c0bf00d20ab40a88029001e1e9419d8291025e1d4c2dd824d03b20f347a9837301f62dcc14a412f801e1d4c582409b837232f2034c0690052003c04d812f0ea61e943a6875d02625714077811102660c842d9815b160a05440ac815502be0e5498e96b70aa6357418f806323c2034c2e3800923da09b4b378703166d057e0af8375046206820afc2bd02be19140398cd1038203ec65a415b8052003c04d812f0ea6) (q (ReplayFast.packedGroup 6 0x3c6bc4645801e35ea31ac00f211918c60078dba8c4f003c87a4617801e4302307c00f1f1517e60078cd68bef003c6d345f5801e36da0b0c00f02c10dbe007836e86db003c1b645db801e41ba2ecc00f1cb5175e00791008b9b003c72f45c5801e424a2e1c00f221916fe00790dc8b77003c80145b9801e3eea2dac00f203516b60078ee08ab3003c6f64527801e3f82292c00f1cb9145e0078e188a2b003c86d44d5801e3af2258c00f1c650dc6007837086d3003c1b44467801e414a1fec00f20a90df600790468593003c81741d5801e38920cdc00f1be905fe0078e4a82ab003c86b4131801e03e40058131027205541ff83ed2c8a05fc0a9819b238216041e68049305e07540a0810083ab1aa4ac1419b809203ac0808539100105fe0078139305e058459785a50b46504c46b812b015a05fc16682cf1d0d05fe0078d370591055600780f914ea26ec54196128263003c137815507da570a005c00f01f2066c200813103aa0ffc0bd83ed00160df40bf87a72bad002e112800a86fb003c07c8a7513761b0c4f841d5801e268a098c131001e03e40cd8225080250b44ee89fd07fe1724530814f042a07540f9422587120df4618419b801e03e4112840107fe04c40cd942d029e27744fe85c914c207cc10a83bb8712075616a84348337003c07c8131305e0ffc2008389001629d40cd89bb253a1bdc43d8a0f1765002e007826f00160754500847882630ffc20080f900860eec0984225801e03e42338401044a47743d487a714ea307c61a83fd02625974022814713ba055c8568d8d2cd61af2112c7a707da0ffc20084d5001e03e41be84b103aa089414f89a1104a57d226ad1dd14e9119e23384d502f6003c07c8a4306fa10041ff800b03aa11e44e585cb140207ccb34843505aa085226ac467096303e4200813088cf119c0bd8a4288cf03e41be84670802129e37b844488cf29d407c85a5141e10041ff819b0776181c4dd982f2ba221ea229c00f157a47dc33286672bc638742c84445801e424210ac00f042a3d8221ac00f20fd10be71e82371c41085610a8f6a882744ec05692ce880f42b4007909104823b0a050c583014108b61168a60879b003c71f4229801e23ca0eac00b1396003c0ea82c88017003c004800b008a012413782290bb20accaf343bb801e0b9c0ae87ae87733c6c11b8f04873722dc8b084fc86eb5fec8314373b15a0012168c48328290a6e0078269096606ca140c1372ef108fe007823f2b9e3e2211fc23f1e920b047e5423f85ae3dd20fdc4430aa6019c31441e98dde5e3a0e7c00f03863f5c1668fe08387003c16b992c835317b40e292208303003cba1890682db184c8cc87b703524d3a0adc00f1a8e400a07bc00f00b251e4a63826e81271dc4c604077878e261202bc00f1bea3cac77c81f105aa3c8a01ac031269d00ae00790950802003c049802b221e015c794816d006a01dc6e08dc322061bc426e91a707d20a6c8c286cd2fe25c0407b918f013a61fca638fe50f32001c9ff92a71006111c246845d128243f207bc00f21ee407c82b82710f1607ac43082b32fc64312049c00f0056443c0df86ef0535015e007816d006a3b9403b901f0056443c02b80db220639843788675001e00ac88786f11dca3f94138803101260a6c0fd81f72212437c1b987ef23b21a7498b90f705ca0ba4862835d0f3a0f3201ac03502da003c86f8259030100d6007802b221e00d4375842e806b003c07b8e61006a3f94015910f31be415c03b901f2212056c0b6d8b7001e00ac377910e82b7003c0e593430fde47642e185ad32323ca201ac1eb006903de007802b221e1bbc00798b704b23f9414d81f701ed024e007802b221e06fc0e2829b0dd6442203bc00f0056443ca7f8e6108020dd437885f701063ca406d8ee5001e00ac88794ff1cc201dc0ad4083801e189403898c704e101de0ef80768057003c881800f212a00ac041820f0489020e00780830056415c1f381ed03de075c7309109203e63a413c80932a021ffc43a816d21fa17ac224863482db60bc0154093801e020c01582591232023c7724083801e101c1fa9102806b0a4c12c402b801e3f940158375006a06fc0498e6100b2020c1f382728107003c0df8dc11b86547c88481c5039e020c80f4093801e07440e183ba806b003c84a802b06ea024c10780348127003c30b8611077100d6007837500563f9401a91090e022014c70901f21be024c3fd87f10326444416890fd244a3e3a049c00f21be00ac1408fe4806b003c07c802b012609c404e80351cc20dd47f28dc11b8617b49a187ef0fee476443a95450c6a1b54223844921fa4e8c254849d03d205b42c8839b23e907a6007809d1b82370c7c896e100a2407ca7a931705060b9487b83610795024e00780351cc20dd40158fe5041e03e40f482490fde1fdc82b88750006407c40291090bda18448ad82910c6a003c223844921fa12b427f4035801e00ac049840103ee482c0078fe500565f2c7c78035080208fc1ba9815088e11b488485ed0c224f22203c00f21290f6e20086ff05350eee84a83b9a212201480f4093a1be003c02c8fe512420b4400f8f8f007a03ac113809304e10dce00790df1fca064c9a790fd22124444168846707710a06140991480ef01dc86f40f781ee437a015c00f0056425203bc00f0232) (ReplayFast.packedGroup 6 0x82c64298890eca320a043c00b1882082c6428b91074e02ec60987e314aa0f0c19788ff02aa0cdc0438ad10bb1082e0058c83172202ec6098771188204e43d28385000a082c52a83a525160d2c2b983df17b635bc41483c518e64d442fa85a525621b2a105c00b0e6e1e94620800519060e1405d8c130ee204e41e392950f621aac19783e3105620bc31c8893164a4d7463c8c730a0a168c2b294592efe35f205dcc83001631041bd80bb14aa04b49458b908177002c05d8c851882320c1058bdb0f4a0014150839706460dec3b38d131ac220a4415856d1042204c92792530f065bd41a389ab28ae1c6433b820918f231cc94980bd01e6629c138420b80163104641837b017632142d8899902220f243a1832f28a231e428287a50aca4ed4002825d07c6550c415924f28ae31cc8048917087e1ea205dc00b18821dac1ce820b14aa04cc5c88377194e0cbc63c92c50b461594079816101761c1a105c00b2572310205dc00b014e31043b5839d067a0d34bba820b06f227cc52a882b2fd64bcc05d84671016001435586cb02ea090c9f78c830d1631ca3f1cc850fc623fe1c28c8291eb0b647df48e3816e35d23f1d93317211ea63d4800b0d9613f43d583c90c4e0e6400587ab1d1203043f18b9090bb002cc5b47a98d961ea45b680c718261f8e471925c8f53002c08885b3078613f431887ab0f165b14a158cfe8e13002c2cc886f2f691b7e1d38b8e8d9731d40058c3d2d4a31da353c3c312891a8e09985b3268a5634744466d8c5a5cc201fc03b007e09ca2b8c27314c206ca1a2c34505cd15264e3826d06a626a229cc133130910060058a9d15560dec54f43ff829e09ca1f9c3852dbd05f6005817c87db002cc7d43cb80160fca1ddc00b180e0dfc63043b980161b7a1d4c3a9077106160c28ab287731f8c1f0433b874e1abc1f08f51106215ac2b841859562002cb528aae8233002c19d40f58232053c3364053836609bc022802b059202440c284b100a603040a7866d119a03d408c8807086a58140ec89cb04ee54621cdc2630e0609ba1b3c00b2a2d0a66092991d11fe01ba14ac29504d20a6413942958d5260bc1b382950b422bb214ac6a9305e0d9c14a89ca86cf266c13742ed803e0044004943d0fd10b562c681608263002c1e540f988fa533a021ccff04e1002e005804307fe100409880f882bb4fcc4c8413185ce09940a7815d04e5002e00580f9306204c2005c3ed001507ce1dc819082f7127c34c826e8103025c02bcdb13239002e005813101f227742e4805719f60da202bc7a901f204c40a7833502ae27f4a16817b027227742e585c90b8e60acc17885d008a0ffc20081870a720e6cbd282b10d4e004c1dd8a1d0a920bb41b38307269250b44fe81f3029e085450e854d305660bc02280a700ae47249cd8081018208140d1958f05a9015ea1689fd03e6053c10a982f014e53b427e933300da03943e8886d227a1c2416d805685db055c9588b1505d90eee2b3808130890b561dd82d517ee33045488a7887370a9c39d93190d46131c29d966d0d960e6c0114539800a157c2de886b254a279c98c8539042a07cc1dd88f493cf1a9c51780d9078229c242ec13101f2055c42e4131880204c2007c00f1acd2786007992693b3003c94e4235801e08d238dc00f0e350936007824c841b003c10641f3801e07ca17ac00f05e9275e0078e1c93ab003c5414839801e20e23abc00f0ead27260078b16938f003c6f049c5801e33f23e4c00f0f9124d600789349377003c5f649b9801e2e92131c00f04c5071e00781c68d8f003c36349b5801e2cba4d9c00f199926be0078b58934b003c5f349a3801e326a4d0c00f1529264e0078c1c9323003c6ca4981801e30ba4bfc00f190125ee0078c64920f003c483496f801e26924acc00f15b5213e007884e928f003c4a34945801e566a49ec00f134124c600789c491a7003c4694409801e1022420c00f10810aae00782aa86cb003c1b2492b801e54ca1a2c00f0689237e00788de84d7003c13544cb801e132a493c00f2c8d24860079984922b003c51b490d801e28ca481c00f1459050e007814291e7003c51548e5801e2642470c00f2959235e0079896919b003cacf48c9801e63a2461c00f130122e6007975a9153003c4fb48a7801e330a452c00f1ac92256007892684df003c13747b1801e1ec2442c00f2cf909de007827690f3003cc21478b801e1e2a43ac00f1d2d21c6007962c90cb003c4ec4863801e596a430c00f2e3509ce007827290bb003c4e34853801e5a3a41bc00f2e1520d6007954a85cf003c1734825801e2f8a40fc00f222120760078cea9037003caa94819801e54d240bc00f1d55203e0078cbe9013003c9bd46a7801e1a9a134c00f04d120160078d9a9007003ca0846c3801e1b0a207c00f081d1ffe00792ae8ff7003c7a647e9801e24523dcc00f12191ede0078fa08f67003c67c47af801e35523d3c00f1dc51e8e0078dbe8f33003c80e478f801e441a3c0c00f21f11d5600790d88e7b003c8474733801e4062396c00f21f51c2e0078f268e03003c87f46eb801e3712374c00f22091b4e00790968da3003c73146c9801e442a35fc00f1dcd1af600790e08d43003c810469d801e350234bc00f1fbd09c600782708ceb003c70541b3801e06ca336c00f1ec1199600790c28c8f)))) (q (q (ReplayFast.packedGroup 6 0x2c8cd4a5180166322527c00b31e5247e005891e949b002cc544a4b8016353a1dbc00b076d234600588d09493002c9c24a4780165a6a522c00b2a0928f600595249477002ca904819801620624c6c00b131926260058988946f002c56348f7801623da51ac00b17ad28ce0058bd49463002c6294a2d80162b02515c00b1891289e0058a48944b002c5e54a218016313a4bcc00b12f125d60058974943b002c6264977801625da50dc00b18a9285e0058c5a9427002c5c04a1180162b0a505c00b180928260058a4a940b002c5e64a018016315a4ffc00b18c527f60058c0693f3002c5e749f7801631724f8c00b18b127ae0058c6a93d3002c63349e7801631824efc00b18a1276e0058ac89357002c4f449a580162b124cdc00b159526660058acc9317002c55b49538016254a4a7c00b129d25f60058bbe92e3002c60149518016302249bc00b12a11eae00587aa91ff002c63743cf80160f3a47ec00b171122fe0058b6a916b002c5bf486f80162a7a418c00b170520a60058b849043002c5c3481d80162d6a408c00b149d20360058a249017002c52647e3801628d23ebc00b14a11ea60058a5287a3002c1e847918016317a39fc00b17151c260058c6c8e0f002c63446df8016303a365c00b18191a460058c0a8c7b002c5e8458380160dc41b782a907a115ae03c897d0aa50a4e149857d0b12160c2c7856d0ad612e4348982f13f209a22b5c56d0ad61756c1782728adb0a4c0a3800b0df20a4c4ed93a88ad7051c149d82f0ad60a4c37c84ab033d15aec17829304e227445d3800b0526276c139452b8a3a1c9a267c56728e50a4ec1784b900de182414984ad0a561474267452b897201bc14986090e1a1c9a149c00b097212942568047096e4f8c29585410a16141429689bb134a062c04b806f0526008c9d3807b291114b6282863d237114ae25284b70b22147e005952c899f1604abb86c3141a264224dc81d137a09c2233c00b32750f2e1c3802a8753002c1498244874b11cc0104347a75e008218cd35d0d562bda146c5251cce0cfc72342898c02178a0d1c3c7106e04fc51e8076823f09bc13480878c0e1a7a041d29b010500860108087023e0a34010808703461e94b528c868347008414481a3068e0c641948107010e157c1d283a907ca03cc4e08b8d15ee1cfc5ca43a98042021c2af81a324d62fd21d2c021010e068c194839512590c6604383190042068c89e887310662fd45b64393814e02c405b958f069b030429c43478042068c1918021010e0e0c57e802086330c64043433b931644f218cc02103460e5c18c83772f690c6601081a30ada15ac6b0420b86ee49720d1c1a304162f7215dc78b0ee204cc2d882bb13790a861d295e4851b5a9464541a383460a2608f820b1915090e340802a8347082c01080870346296489e887310662d5c5ca41a3810e008489e88731066068c3b896a500422e5428f8c168347021c010913d10ce203474480c132a20f249a286ab04162b4c5ca83372ac2068c144828d04120e644938c168417021cb528020825b2044932913c823f008408f86d5010e5a941a3411f80420c64043811f2d4a090c5c9411f80420e9c09680870abe0e4c08f86af065e0f84b7b8f50823f021c2af8021003e0c6419783e1105220b4418956924be4a9493d92eb228615ac296811f01e6090c517820b18f5090e010808704860a82096c319004204b4197808707260ea452b8243144d04b6010833b0f2204b42ea8a58867700841d388bf10664ab218cc021010e0c6419d839d2f250cee18c8021010e305cc428b6c8633277c010421381f60cbc668412d865e008206cc32f067500860058c450016021c01085a3252230fa010c00b010e04b4623855f291621ac9528869249e18e45928c3f0aca00845e493f501e624acc2b87070e3223f2010c00b010e03642af948b10d218e45928c3f0aca25c4109892b30ae082c383871900423002109c00b010e04b462380d90abe522c4348639164a30fc43592a50b3225c407980fd01fe4c1455f8b7d1a9e10dc38c86cb164226548e38c00825b002c04387a5188644f44368893188a04b410985790af6169461d935d0d56577448f8c928427002c06c8133010e157c3d28c43188a084c6009763025a0c6448380f3227a21ac952897107964fd42b2893701fa2f244ca8e888633002c0438c430abe65bc61d421380161cdc3d28c4301b204cc0968c45010e44f443688930abe0f1c3b892950d56007436c8c3b0cee11fcb608213063104b60058087188a1e9489e886d112621cc9668867109a310c36584fd16fa002c7998c3b0b4a133a06cc34d0f4a002c0968a47010e03640058087188a5e0c43688930b32310c1a6812d148e30ec5be849b26ba5b9c5e4434d8016311c5238087188a2df4437852a825b002c5238c01025a021c622973316f9031606293db0d6e5a621a5c38100550d1e0438c87065e0cec5ca42a197ba0976191855f123902ee2ca80ba84871e94043824304ba0e14384425d865e0ea452c4243810e090c12e85990eca0e1445a86df2f69097663e859501762e52121d1c7022216cc39d801f010e4ed403296a504161eec0658b95076a1b2a105d1c7022216cc39d93b500ca168c09c985701e22254ab38161004602e4b9340bb874e155c3eb9142810f002c0438bdb1882) (q (ReplayFast.packedGroup 6 0x6a21d7c3e5075d094e12990868b8b16c43a085528b6b073c2da8f4b0596183a2dac1cf1f0516767f682d9224d163e17e96b485570994155984c8b03267c2e241c183821112239c5850a5a12f207ac473004203d471c439b8df20e6a2b6c74f0b3906e62b689d103710bc617880368a2712b48f444ffa0c6448c11b85d689ef098c8b4899089a71514c3344c981b6134a25dc379006d12d61c1803688f33bb46f78eef08e62a22106c20d215911d668087810d2e0b1c30b44258ac248d4289441ba54a2bd4583811a88072804358882887e324b400243ad825627fc4fb89f914362d4c418435381d60d4c3b0931928450d5e69d8250839b27a49878a3282d30d5c0b481cd1c750cb609c837085f31c2c37482850b690bc6bfd823725524472164c4731bee008212bc257074909de13b88c706590a5e149975084ef61c4178832c849b24040104231872e0eb44d542158f5605de2d8817682a3245c3d540f5a14a112485540e78aca1fe43dd4053806e235c1229778806f054401b8703006e014c37f89e080a7014c01b83bf02a226e40df81d703de01ba029c03700a615b442e4053b05e011c4db80531322083c01b405380a603d4c6684250956181410a80e708f2205a114c0751389085630280f50515014e073860500a646e42168427001212ac0928816832314940afc15f0e15014e07a8053095663320afc0db0b59054642e803680a7181407a8053096a056c145815082b7161c2c0858f140d054607a805301ce00dc0ad8a3b02a1056e20d8137026a23ec90a9807052d0546c1788e10fc103d637c803681cf12e4029c0370df2633201bc03702be014c8f9850526fa12e402398cd049a039c07a86f3127d03d637b803681cf18144ab8547087a244c57f407188ea0082029c05313c200dc2fd8071006e057c3228647028e3742038c6f3006d014e01b86f702be33dc01bc15f088a054402286450c8e056c0ee822909f2008402980372d92055c1f8814709ee35fc118405382be0544322864702b6077411484f90e7a00ac2e285e7096211145118071091a1b4c2648f350c2218ba01bc19102be053c10a815f09620b24114873d08060544322864702b607742e28053006e03d407382f90bb508a6c17815082b712ec0a88229305e17142dd802b09620544222815f0e7a13e4a72802104ee056c51184f12fa908a611481508977057c0a884a7812e2834b64415182a2057a1fec57f097503d607a8434845360ac0af41778ee204e45a4415f82be111437b88d713ca09a4303826b154a1eac50c8917123e324a0afc15f0c8e235c13782290f5616c40bb422984de057c46b844509e6634c1144177813a28320afc64711ae1114253826f07fa228c04e84fb09fe1eacb92873702be324c0bb930087fb129c139826f11ae111437e822931a613d435c42298b7612c422286fd07fa072c11444a7894e633235cc021237613e2118c2310d432bdc3d5463589ee008228bc7950f55132639986d280df01bc38184c907fa1bdc0ab81b3012e145c40d89bb0421145e03787030dda132436a84b10b8a145c35087b71192551228bc6132a8a16e2264c3fd00de1c0c26484ad09ee008427cc4b10f321712264c3fd00de1bdc01586ed0e061b54b6484c9088e12c42dd85c505921b4c2f39834899300848dd84f90a2e1b24264865d09621ae413c82c887fb01bc37b802b0dda1c0c36a88d70b7612c42e286d307fa0a0c48f863487fb179c02a819887534754139406f888a1bbc37c8aa9088e1494037802b077e1b542da86e90bae179ca7c983510fe0ff43f883a911da1b1a554c02100ea1492037c9e1052215b455491bb00de011c37c884080df46ec9de935900dd2aa64f082910ada2aa49cc8ab123e658a40374ab1a73225fc4208de32e392aa622396150ac6585c37c802b0dde2aa2557cd7f11512aa636a85250b6a1ba42eb94f90bce21f4c1a91d907fa53dca63870a954f38d475f80db1e292a8e51b923d13491ade4cc886f0d6e2842550d709153f09cc30189c0953b1d1c132431b8d8a13ba174c6f70f55071e19085bb038e176c18d82e903092a5e64987aa952b184c0e2921a95231cdc3d5479988921cf2399c6d70b891b26368870108921b2228bc5170e6611243cc48e78e7a239c85342ef85de278623989e100412a262248020950704cc1e48e89268a2654285953693ab06ac6e583410c612706139964304d101ee03d802091d3096c26048258a16261a0d1c7b101d610241e385b30b4603fc2b2882511d2068a432c4090f160f1c09989c113aa1b0c4328ab485670f242d980eb056635748ab957923a24d1253fc75330ad1c7e14989d2887310e401042218e3e01a4110958694fb0b743c74a7585260ef2538d7fd00410f2e34183ca81130ca40444a6fa2ba00821b9c37326c62e8a533c189000e0044031898481ef274c05e82910ca609bc53398d301ee0812533c09d017a0a4413589d30e9a169406980d51256019458e91ae94cb383c29282bf1c8d298619e880e8017002ca8a43d580160f52118c00b04610af600582bc8053002c01442d380160b4a0cec00b03390a9600582a493c7002c4f14a5b8016299a0e9c00b03a529660058ca08243002c09048c78016231a465c00b11950cb6005832c9257002c495432b80160caa52bc00b327d2956005993c94a7) (ReplayFast.packedGroup 6 0x44c2a3843908764acc04d87bb1226238c49784fb12ba0ad448f84888ad7048c4be873b066e159c3b087250b46141489d8869249e211c38c89372ace102c20f8b2b000a1e9414886df040a22fc0d788a1076a1fa43f18a0b0b6613d421c856a8247048c094855f0d961e6436f9469117d1ede31a870514ea0e923ccc7a50246001409486cb0b3244f443592a510d2493c423855f05ca296c7ee93f50b4615943f8807501e6102c20b98572a2625c23c8c0a7016e02c41a697b2852f47c414b83bc8f1b530443992cd0f03029c5fd47698e86307a3aad1d52aca5c24a464743ad4a04a2384c06d00411af688b962321391a2636284e68cf71d0c2d88d328bcf1abc1d3878d30ca1da4a0286db0db21cbc2f3867b250102169178553010a11522c4c9d30009124e00286510c290fce48383f1826605f21e0c023127659221bec3bd00090c8e2cc87ea85e7278c01b42e38aee16240b0412385c60e14094812304ba1e9461c42e38252048c3d28129173630e4bc1887310665ebc5bd427d817a10aa0f1c7a5000904a609487a5000a25440f18bc306460bcc08383c118620fcc91b83e3185220ac4168813254a60fc20b95672b0603cc38c82e3256e20fc3a9875483c70bcc55c833702521d0c2d8896112a20cbc61883f307c610d4415817d03c618e4099811107923a24592822102aa2dd4614837d0b464ed4077827d05fe1af2179c95106660bcc51f8b0f16e90bce094807305e62f0c74480c10d12254419983f307c50bce4a88b7506660e7c5fa81a525920fc2094c129157225441998c33092601cc15e82f28d1320bc294c7d101c50bce17983e10a5222ca30ac4f50b7f10e423745b785220012094cc3312be258c4a885b7147e04a461845b7826616cc4a8832f037e30cc4af896312c230c424983f31a22256c5e18c29066e1cec08885a314964ed45ba98530e321d3c17f87ab0b6e49642df86bd086a56fc30a872b0d660a4434491fa8783048c60d8709147e04cc2d98b752f7e2fd4599882d0ace4a943c083c118511e0600285a3186261dc1c282428e130ca4083926916e91a4621c84ec842f01b401b41238abe0ca4083913d067621ac952812300da1a4410b8d628d230cec902833b072e0e7c1ca869112360e4a348c00506760e5c194810707ca03cc099890705ca157c48e9851073e0e54429913d10da224c5bc8b6f26ba1aac649440f8a0a039a10dc6450347159c21c8020800b1eac0d1817d04360f245178329078e0e54002840f07c24be461a421b8436068c00286912d4a30d2348c1a3000a44f443988330415103e0d1808900090fc6194810700e62c6a188c03d114a00fa10dc17d0f161dc41f893450cde1ec4154840f04363a2420481a3000a16ccb528bb90d222bac19b87852ac20a3c944831109c61c243928719247a32da384d31904da14dc0a991808d23068c19786ab02fa04cc00285b300e6527c3198cad196e138c90343f1800a28bc0d196a503460ca45dc839f07e10c36186871305610f561978383006e01b466841a387aa1e444f580050abe168c0d1869129162c844358719254a1594c2b927f01e6102c98293f50faa276c517864501dd0f5628683d503471eac0d1817d000a157c088813f0b661dc43a196c513d6522c4348639164a1e4428285650d46168ca2c976c8347068c3848a2f000a1e642d289eb0f6e1e04083855f155a522c923886b082e4a943f8d3fd0a411e0600289eb0f22155c3c047b78aaa1e023ccca210346001489d886724be28bc38489eb315620823c0d4691041068e3b8817d0f160f1c3d8813f0b661cdc649866f0f0214140d188650292563498d4781949e28ba3a0c43909d11cce2cf8b2c8c3b16bc30e4235824a08d2385c14717b1028605089bc8dd316c45574391872205fa2c1c7730b0501de09f80768da72b3c01b457591b20d921fec3b3319d07162ba83fc82b715ec0ad417b894205ea0b6c1c502d910be21780368623062c18842d18b4a0b420a0c50b028103be39d80ee8d93165c98946c7827e26ca289c137186d11ce2bb847289fb011c289428181660a02116c22d049d08e611c8fe688ef25fc4bd4447888e13f2213c447084d10b6223842c8853111c214402188ee0082237c46f004111c62388020883f107c01044f189e2008227ac4f50041117e22f802088c311840104417882e008222cc4590041115622a802088a3114401046558caa0082328c651004101f603e80208c87190c010441d883a008220cc4190041108621080208c9f193c010463f8c7e008222dc45b0041192e325802088d311a4010445788ae0082236c46d0041117622e802088d711ac010446588ca00822b1c563004110f621e8020887710ec01045678ace008235cc5b115c919d62b289828bbb53ec9a345d9837e542a2e6c5dd11a515663ff8920842f0e1c01b416b80e605aa0cdc03703360984258419b806e066c12584b0833700dc0cd825b096107563c387aa8337173433a826903aa0fe42ac80310cc2023c01b81bf269e1fbc8da883d042e066c13e83e90bb11ac601582710dae07bc2e64697924e0cb41e29130821b162c2c6901506dd03c608680f08caf1504b4446458cae0082317d5992529010ea4980428c2f3cb477480db1ccd06a630b80db1e623bec7808f2f035223b230bce931d3e3bac9a181a9a8e2))) (q (q (ReplayFast.packedGroup 6 0x9c414982912752174c2e885c70d7608ac29585c70096133c39c85d1003e152433a80230a1603ac07488050aa61e3621d87bb085919d62e384cf0e72174c221862900ba231403388190cea10b401046bb8982004400c8483104e32ba311c6ef07a3174c2e3801f0c76091c35d86210c461e34260827307520a4cc88804d08e61e6421685a1098624c42bf84830aa6261c49d83d1189622e23c6c63b048e1e342e389dd01791e662b3802108de07c420b8af28f1b63540d943a9875213023c1cf3d1e721b5c79d477f8a7205f23b4c43b0c8601c23a1c01f01da24ec91847058dda137422345c38ff6170c7cb82d71fe91b7e0df83f88d970e3c21646af8daa0fe2349d8bf01351a1e04d81911c8e33741a185910ce6389a33ec7370ec2606c2b344ffb22e13ec2b38439130d13de0d783372ac10dd61d282570a060dd214cc2990df2217214cc299041e13dc1078299077e13fc0f6982f05e20e9227fc20f05322642178c2f109fd19b601d981b00226312316c43b004115ae36a885c8533025cc8e85c913ba025c42e869313a227cc09c815727c61c0c14c81b928fa6312156c33d121901866ae801300ca0184156858f2d01151e29f854f08dd140e1ca834109e7249c04d4489836612e4134441b8682026a1f5c43d245e00821cdc25103ea091a0acc09b066e0dfc0ac43878caa001219cc37706fe266a191c32d0686026a16ad6c501350adea7584e6848f22dc094c7050009048e19b87de81df1944002409b8246026c09480ef2d4a2aea091c1290abe03bc19983eb267e045c08297ee822f157c199913d125a21ac4398395254a4b34c41926302064db2077c0ef048e27f2077c11701de25c4094855f293221ac95285970136262c039812312fa1cec2d1856516e24c141988103020a03cc20d87e32ace16cc22893b4848f04a407789710abe526443592a501360a8c4c541178136262c039811714c9075672382bf1c1d045e04d83ef0ace03bc4b881290abe526443992cd131601cc091897d0e7605f42d98111022e282c7a288be822f0fbc08b8439007a00ec1718552822f0fbc21c962f00fe13a42c2922e81df04a42af86cb291621cc966809b131601cc08b80ef01c5045e2af81170d96522c43992cd0136262c1df807307de0c8c3ed8e39000a13cc52c41178abe026c4c58073022e0fbca60886b10e621b442192cd1126091c45f995b1416274c00283f903aa38e2123d4c110e64b349d041d58daa18b433684472ea61b6a08bc09b13166544077c0c114de296204dc09b022e07540778337048e25c42d2817d0266241c15b82b30dbd0ade0ea8005048e05f445f8117013625c4099890701e602f42d28129227a21b4449886b0d5e0ed436c8a0b0cee11fc9858775328613c2123c17d022e091c099890701de16940ea8129066e1224159c1331d120acc58f42478252026cb528c1e842f15e416a41d5822e026c0ea87a50252274c10b96a507361b7a10bc117013607543d2812913a6085c61c41d58ed225c208bc09b022e04a43d281d512e2308460f8387310a2dba0eac117052616940778653066e1cec0ea85670c6a4c6423785a7074a153c2a08547087a01f4ad189130672091cb1a8b0d12fe48244c841d5822e0a4c2d28129298221a492781d50e861b7c15b87fd0737282c1da88be856f04a42cc867713c65ea20eac1170252530443992cd18721f6c06081d50dc24fbc10bcc25076a2de20eac1290f1a0a4c2d284c509821a641cd817a822f1eac09482b7042e045c0ea80ee842f563c9f38241042d0ade3d580050252157c54c862b0136045c60f80ef066e0adc98c8005025244f443688930db21aac42e8b79052a4ee43c6985c856f045c094913d10e64b34077856700ea038c0eacb790182030c7448a42822f0014094913d10da224c439883310d2493c07785992aba1aac08b80050d060e1cb758783072a1d8caa187aa822f0014094913d10da224caae86ab0d06157c07781d50dbe045c4f1975e822f04a43b19543268a0e54aab87e281df048c08b897c8137026c179806d082604a204dc09b01de191409482b7066e140c2b393190e32001409487ab2d4a1cec2af949910ce213406b8567091a2de491e82a101f230ac5218c250d46044421c961a8a071e94244d6a52fea24ca08bc1290246045a15bc123013604a408bd6a5178903be04d874301dd044e079956681df026c03a85610252526443580ef081a30ac2d18565065e106a077c09b065e23c204dc1290136194c002862b0c8a1b2c340859f2b21026e365809b00ea15844a78953037e04a489d886710d221ac92f8639249e210c95280ef0e32270c08989fd0d0219f434385a30aca106c00287a50dbe291cbb382b7151a14cc08b89090a066232077c12312fa03bc59289fc8227167c246877d0efe1d8c0898a46813704a4091897d066e1cec2b387610d96026c03e806d0e3212342af913b10d221ac92792a509121e9436f8a472ece48f454687e713fa040c29987e30b465f042d9867f072a4ed444592b28913048c4be83370e76159c89d886b254a21a492787610d96026c036859f0e32123400287ab0d021df43bf87630227157c091897d247a2a344fe81050d461f8a04dc129024625f439d83370ace1d8438c8937091a48f44fe85a30e4a1c8c2b580ff01fa45c44458071074a) (ReplayFast.packedGroup 6 0x17120cbd1af287a16cc069837701361eac57b877109c613746c18590832b019c8d7943d263a0304079819505de0cbc03a811b0a521f720cac0f300ce009c04991af287a053c98e8133032e0e2417780d313a664d407981970f4a065404d8075065a0dd413986f703a90dd639d91af287a007c0248423004a0db426d961b0eba0f02196c3ed28ce3f744fc42efa63a034c0f5c65109ea068a0cbc9e913ce450c2ab8595269a22744358fdb0e324a9403a807327ea19442b3899b19da28ca0cac33d06fe0ddc1dd89e908ce4d3444e86330e3201d403986510ace33b419c419380ea1eda049c067235e50f498e819301261c0c37f80d300ea068a049c19302a64c74099819b10ba0fe43d5809309b2137426d8c930b0e01d40e940938f561cdc033943d003e054c0a7931d026616cc049804b03d6138421f8439032e245a049c7ab032a4a3404941958a6e1504284858508e21a243268dd881271eac39b931d026616cc04987590c8219342a9891709c1024e98e8133032a024c03495370d410ade3228070835719cc15b419b80ce46bca1e98368327019c8d7943d02a64c7409980d30326066c0d582b38ee21eaa0d5c58b0b0e030404d828d09b6038c3e787d1254a21b40d5991703a71eac2b388508357162c2c380f309e21eaca60876d10a259a43ae963931260fb20cdc19300ce46bca1e931d01a6054c0a7870303361c0c2c586c10b0e04cc2d991f507fa460450189c505221d4c8f081d30721064e03391af287a4c740698153029e04cc2d984e103261c0c37784e70b0a06ac8fa81ad06d906ae381819b804a11da0c9c067235e50f498e80d3004e054c0a781330b6621741fc81bf033616445d6850b0766332c66c81010096336c0c987f5245a0acca6c8945083606aa159ccdb19c613145e9991719b9066e98e813309c61364146809b06da03ac02ac62f0f55009e03391af287a007c0a9814f263a04cc2d980270bf20154069819b0b221364292419b806e162c0cd87030dde1bfc4e984e713c210e402584288337162c2d9800507f2071c159819b0f561e5436842b38d6209c436881ef09ba13945d382ee838f024c3d5419b8bf2066c3d587590c3617ec48b40558962009e033931d004e16cc3238445235e50f40698055017e1d2c39a873b0e9a44c46b58435040a071a02ac0750acd009e03391af287a054c0a7931d0b66034c02a8027056601d421c42b3806e07ac4f087590c62154a0f5c04b0202142c2a98567099e065e214838f2615009e98e815300ce46bc0138055287a034c01b801f0e060f9c26e84db0f562bdc649961b0eda1dbc3a88759032e0acc8f181d704c9065ea2385e3032e080a02ac53d0a9a1cdc3a580550e061eaa02ac0750041009e01b8067235e50f40a7931d0eb61d343ae832d01a60f9c26e80bf03d6077c3d986eb0bea1ebc3d1869d004e01541418a94865b00dc03391af287a4c742d989e100960404285855301a610e4196858908510cb6272843910e21b2c214422bb03613c2100c6df198d047e033810081cf0a440cb827280cf4c7400f80ff026616cc07387a503f61cdc0028011013e4ed490380672012245c21d981b0401019e07385b302664c740fd809f240e1dbc39b93b5013a00443d280050aca007c0a9814f30ee047c138885d07f2065c0f6891700ce10ea0a1cc23077a03de381827281cf007c099850502a6053c98e85b30aca1eac11595830286402453a829301ee1d5423b809d23ea25a4073422ba63a053c07e801f026603fc3d585650a0a16cc39287230ea61d1c3fc840f131e027c23b92070d5247b4148826f0eee2574753880882874c740a7815301fa007c09980ff0f56265428285b322e208ac0a18477013a47d48c080e704631d341324143a2e24c740a780fd003e03fc3d58565132a14142d991d5305e642c0cb8c2d265210ac6b58231013a050c137809b05d21114183c37706fe119a118c01f0a0a1eec073807b0e9a0812115d015013e11dca40990b04dd080698e85b300ce00440fdc01f0a0a1cdc073415f80da057c30b833f1e42036c7664067803e1eec36a814f0b66051407f80fd0a0a4c744c7809f0196481c2238793276a159442b85c700ce186c215819586ea2782033c15d00ce29d43d58a450a321ce420b80ff0a0a007c07387f905a2606c3b88797013601d414640679f821d3c28e85a7003e03fc2e885a1097e15fc0ae87bb1a1a24ec3a185050e72146c221898700ce48bc207847f2ea207ec0ca91ef023207240c280f531ca07a419682570462026a0cac195178e08020cac9e131ca1b94196813106ea1b3a0aec5d30b8e065439385a102ba4ea4260851d02c105762e885c7017a27740ae8946832b065426083070b8e169405e84bd13ba16142bf80a1132106560ca85d30752007c2e88784832b08acc1783a9032a11cc2d280bd09864c2c2bf852a8c47261c0be452b8ba2171c39c84cf135207ac0f8826f178e5c043fc822687a32094011422b87520f44115852b10ba251a295c7390b4a08ac2e3801f017a4ea4261930b02c21aec2c2857f02fa012c4a584cf2eda14aa1e8c5d30362189412381df13910ea611583d107f20ea22a4c4172f2114ae02585c70c5207ec3c643d1817a29dc05983bf046a06ca115c3d10dfe0f441158299017908ae2608293122a188c1e884c13216)) (q (ReplayFast.packedGroup 6 0x434bf988090136057c146410d8c2e06442c5810d0d0e089c04d4143829e0504092808b0aa2153c2a2853f026616cc13582690092261c0a1817104d209bc30390cb2395050e0a0826904de01241358125011604442a8854f0a8a14fc09985b302e223042c5810d01361bdc370844527be0c1a0a0c08b021e531c04585450266049480a85b302a61644338814f021e15442a7853f0286060c0a091710e1a06340ca8bc704e61bcc0bb8753040d0656a4e86fd00e1063601e807f3036195423786f70dda09cc30581db0c520ad20a0c1830286022c07481110a8a04cc09290150b66054c2c898f50316053c08785510a9e040c29f80f3031a00f44c3807f303619540a08547032a09cc13286e115fe181419081e50c52042448b83af08e906560f887608283022c087803d303614fc2308140831b060c0a1808b01d204442a28133024a40542d981530b2263d40c5814f0aa2153c081853f01e6235c0c6949d0dee1bf40388273009660bc4c3810901360ddc1bf8a4907ca27a20c6c14f15be2f1c4e241838286022c2a28133024a40542d981530b22053c08784fb15be060c71c81530a7e00f403f818d04e661dcbc8418d8aa214fc0f881f50ec1060e33887ab153e2a843ca88a907362f1a0a1c08b0a8a04cc09290150b66054c2c8867101d20444c7a818b029e043c0a1818307f213ec0c691710e1a1eac3c288630a8e026c8fa815f0012606c146418d87f2154429f934b10ba092c088854f0a7e06343ad8364831b13ec11480208307022c092814f0266151480a85b302a616440a180e9022263d437c86ff0e0621041488177023209920bbc08b022203a4c7a91710a8e0fbc3a983b900ea0e420a1c53f00920914c1786a902835234bc84125811604440748545026616cc092818d029e05c40a0894b009601245bb81831012169410881432af21eaa0a0c2d131ea0a02092c08b021e04442a8854f0a8a040c29f85b301e6047c0a7814107ee0494205804b130e0b44140817705260a5c08486350136606c46b8aa703360dfc2b087d5267627a20bbc08b0a7e154408f8141024a15142a783f70096261c2d982d1050219c40ca84ab02ee1114084809301350656045814f024a012c0cb84470a9105de302821c824b047c0a083f7029e169404581110aa2153c2a2853f0b6604941688281276e169c33886f705d2111c8fb81770f2a1db404d85a5091a22a44b5863f0c5217640ca85b912821cf20cac1951f7a250484d4195867e3edc4a09072824b04cc0a083f7029e169404585450b66252c024826904e647d40928559077a08520a0c08b023e04cc0a0814f0b4a15442a785450a7e16cc0ca83f9034e092c8cf977906d2026c0d5858b038e0754255828d0322185c113c3410609075625f8447056d071e01e801f130d06ae1b4809b0a8a16cc5a487e1152e5d74366894b0f0a00f402a41a78266053c2d2808b0a8a16cc0d38523276e0db48fa8271030e01244a541a7829e06540cb84470116012c2a4419b87ae0f94ca341978b4a022c2a8854f0a8a14fc09985b3098247c402582d106da261c8fa818704e106562d2808b0aa2153c2a2853f026616cc38186f9052e1304168836d009647d44c3818708ed05060a7885d0e061be414984c0823f05c4045d31d004e022cbe5931d004e00f4b17808b03e2047c02c981b029e16cc13482270a16159c3a6855308aa11640ea4093a0ea0cfc84e408b823e024c045411fa63a009c02c803d30361914b174093a63a009c02c803d303658bc0338153029e04cc2d9818903b607841348273013a089c0a0963f01d60db43b981c70ace32244ae408ba63a009c02c803d303658bc03385b3011607b4049819b019610e427a811f13a64e640d5411f82a6053c50189808127019c0458027263a00f402c981b3082006428585670126027e21c97008127061c548898681174c740138059007a606cb17806d02a6053c06081330b6607fc049801f0116116407192cd1132027c28581332e0213640e9408b8116102c0ea8027007a047a045c5b3263a053c0a98027007a0164b1781ff0126606c03680c1026603cc9f381970116116423580e3259a226404f850b01d62a742a9409f88b2001402c8bdf004609c404f86770db21eac0e986ab0b0e324a045c0f3004e01b498e803d2c5e07fc06085b3029e054c02c809327ce065c0ca81bf10ba07545ef80230116417488990e70e5a409488d83410c2609d417581a683ab4c740138059007a606cb8084390357159c23740938e06024a0cad31d004e01b406093e701e6009c03681970b664c740a78153007a0164b17981b08c2024c22a806702660654b8080d317be027c3d581d30f16275404d4195807a06544ca4197906e0c54202809b12860ca41cb8cd0832b118422a850b01d606541388d0f0946074a0cac1c706da06aa049c477052202741138a032e01021e3a3823080ab0e9412b89e106820cfcbfd9042804f0654049802700ce46bca1e8153029e4c74099808701a609cc134963f00aa161c1b688bd1b260b6469a4055ac7e071c1b692b101d654dc02a4087832a019ca1e8153263a04cc2d984231c3e021c0e3836d23e9021e98e819b1c3e019c2118133029e054c0138093032a065c00f85b304de467c1b4809b06fe181c09987ab010e0eec4f498dd269a245c7d5843f0eba) (ReplayFast.packedGroup 6 0x1eec05e826f021202740be8173028506560c3804d017a18344ab87e901a210b43dd84ab23aa06540c3804d017a18344ab87e904de244c296817d034f009c35c87aa832b09140f68281036205f2068c0bd009a18344ab81870fd2244c29684172f22069c068849d08a2074a068c04d017a18344ab81870fd2105cbc881a7032a096c26f81af05da01343068957030e1fa420b9791178e06c406882fb034506c60ba8026835f1834296818708ca11544b28a450aa5065602680bd0c1a255c0c387e9082e5e440d391d50a5a2e9c0ca930b0afe12040d7845512ca11942a941af8202191400286cd2e0200940d5c4c90f05069e20b8423017a1834026895723aa061c14883bd13a618d432a826f048e2e9c0ca91f10cde15fc4b287170f4a133c3a994e711ba08120cac15d0986120415a418d835e06c449c88bb0f720c24461418389ea00120bfc3c7013505463d8809a815719ac31085e2810709bc04e8bc6807325942a9402f878a026a000c17f1c6200e472c808302a2096c12282591caa388c6f585ef0ef6197c04785e11c9e0b0c7218183000200bc0558dfd0d1e220c8ea91d9236a06fc0f781d70472394c70b833d262e0b948f14183810638c40a882591bd6096c72a82451c46197c01c8e5902fe1dec04785e11c9e183402685ef03061a3c246939908563944b01845f06a5060e01c8e5902fe38c4041815104b639543bd82451c4609646f5865f011e1784727804d0c1a33546698883111246d43e38239015e0cf41a0848d1c9a4e642158e512c06158c228830b0f8a154a0b6c0831c62054412c8deb04b639541228e230cbe00e472c817f0ef6023c2f0990b1c9d054601c8150810738c40bf80831c1208ec14c8dea810738c404189930df2020c369899319ee3942041ce3119aa05fc66981951caa09040c1403999aa05fc669816d1caa00e47118083047a09047048183894e37aa041c0391c4638c41228e0902fe020c0c6408d8e060012041c0391c4638c412280830c1214740c1408381061fd491680391c4638c412282491bd605b472a8e4f082a1434046818392da0e42046c0391c4638c41248deb048a382401880830fea1f1c0b68351015e02346f987f70f7a39542e385fd1ca63944a5c8e570de2631a041c0391c4638c41228e09049237ac018816d1caa17cc0bf82d72f8e37f40df839107f21b540418e570cba060c72783510d1a221c444883b0f8e1054057850d011a25b46f985c70bfa47840e441838c1214744b640839c621bc47284039810600e430481831c1205fc16b896d0a3a37f2041c183072100e60c1839102da39547278e510306382401c817f046e38c43a78e530e0600140d386d7037e080c72b835501061fbc6f991b5012209ec7e88e4d067a0c243ce83d2834f0fe4718418382da39540bf82371c6209640d38e4f06a2060a0d3c1a702da39540bf82371c6209646f5860b009a10acb02990b0c8a06fc0eb80051ca6385c30986d731c6394472b92a71be5069e0b68e5502fe08dc71882591bd612340c18e4f009a069cb029413321606fc0f781d7082e00147298e170c261b5cc718e511cae1c146f941a7891a060c727817f0c16061c1048e4306860b0404d8dfd0a3a350c09c85d30f71060e0b68e5502fe08dc71882591bd6023c019894d234210543e1850d236a504c0c18fd082db38c4301816d04b60654c8d86d2832b096c8fb94db0df606e20b6ce3102fe38240b68e23049608eca0f8dea82db0e447188e090c0605b40ca86f91c12394c2f68e3102fe08bc1308deb0d3e1234100416d9c6205fc11782611bd6023c32d86631cae05b470b874f1ca6069c3f791b5043244cc19e875f1c99069e1ec86df006905b63318e5702fe08bc71882611bd6023c13c94b1100e05b43a78e52832b38c437a817f1c1208bc1308deb011e180c0ca8cb10d3e395c30f848d1c2e484c8de94b083371bf400241978dee00120cac6191c1205fc16c839106c639620c6c2d71bf9060e1a18e4282cf1b9c00241519cb205fc16c8e08821b1c44c5c40e98f2a059cb10408b8116153c08681770136047c07487b111725a1c3d540e98266047c0a98177013601540c5814f021a022c08880e90a9e15142d9942131ea46048bf894b0096012401e818d02a2151424d8182831b2a5c26b81ad0aea1d6c23c80db0591060e1398365052204620bbc08b02e20cf40a1c10d0116153c2a28153028601540a785510a7e05dc0c687030305063633984e8830704cc0a98055021a022c2a785450b66060c8b091f48307022c2a2805502a616cc28b8fc682ef062c2d982730092261ca41899722fe057e376851682870154086808b0a9e19a4ac3814302a31b8437b84ec8287022c08680550266054c33495870ce618743d540558286015404d414381160444099880880ab0cf4086808b0222153c2a2853f0266007cc94814f2992252c0258049007a11dc134827105e60fe40a1807100aa645c24f98dd071e1eac0b8876d0635050e00f85fb0286198c30c87f3056a1d3c8d141438bf619040a88a96821b05040a7810d08ee054c0868143011614fc0af875510020a420afc0492f210436045817102860fe4092814f09f60504045810f0a9e151429f81330b66054c086803d07f607b4c0d827108de18148e5410d8266054c092814f09f6050404581110b66))))) (q (q (q (ReplayFast.packedGroup 6 0x3a60298143004a03a407b415982ea047a074c025014603a40a180530206182421081590b9213d431a80b10916034c028806303ae06cc40781750daa16cc045887502ae460431b887d23b206ec17293171a3a34c416e8d5a83af009405180e90286014c08186090842056427a80a7018218d4205829101c21f343e8884710da10cc56e8ad722c62b820acc5cf0b9204cc07b80b1130a053c43a8703024b06cc1ae880e8207050c01284fd01ed014e09985b30286028c22f845108c211740128005020613ec25684a9093a240c0ac8907024a05d40b9805303d2075c0ec86d71a0a345406d8ce083b3341c67180db1a2d075e6728d1901b6342a0d4c1d704060c4c18781a883af0bf418181a9811604ea081c0a309e2114422e80250206172c2e78609084206a40c941d18b9e142c2c2899509a623ac27741a98b661cec08885532c3615dc54187aa832716cc0c981bb038e1d340d48552838f0aac13641bb8a165e940808756835304ccbc8894b016205820c9c5b30aee1eac39b89870aa60064bc882b110e9040e09985b3028603a4051845f08a2118422e8025081650e427e91e910a60b8c0b0827304e200242c983f90f561cdc2a98103022205cc0b8948f00d215b410183210326069c0dd81a904bd06ee0dd81c7176a0e7c5fb41c7a97a29b416d936283772ebc1cf8bf2834f0fb44f395c91465064e002819307da10cc434886d0c72224c18c819c83270e140158681246e04aa0a1c0a308a2009430284ab034e13d40be81bb23e657840c988530286270454b83e909dd06ee09984f50b5e12ac30285050b46472a0d8c6632e4106be0be81ab8b4604cc0d78160834f12ac37b84fa832b0c04b138264832716342bc943909fa05820b4c10f11c5050e30286e281d3028c22f8461004a06fc0a180e882bb214c54b414387ea0094051846108be54740b481bf08a211740a14159804a02f42558270828702ac6c38d3503a2333a074c3e71c2902ae0dd9664814702ac07481430146168c0ac815d014a18240b1c14f30ad05760128273137e18141a740a3804a028c213838d04e505660a180ab004a056405285c9071a203a0acc1430156009437b827282871c0c055410d8b4603444df40e9815600943818902815700942239917095612a4055890281a3022c0be40ab804a02f40be813302c2022c1f4813302c2022c13887ab0d721e7432b40a5808e09f2051c047017a10a2041c14f1525019e321862c804b4754306804d001610ac013802501624e642b189570a5a061c033845102fa053c4c387472b95019e058825904ce195412381870a3e05f40a781471296572c33582ff151d009e01280b104b2099c00593990c1a0134215856312ae14b40c380270f5616c439b806703f61fe4ae5891302fa261c27f82ff048d019e3d58027004a02c412c8267009a061c03382470f3a1dfa033c7ab0e6e0094058800b009a14b40c384ff02f900e60b1817c804f01340058026804b013400591d52652009412d800b29b6061c026860d12ae4e64041842b23aa14b401c94cd230e019c051843d00f613bc33c40a392260292033c0671226147c8e540678ac610f403d802102fa033427d4039804a002c9cc860d009a10ac2b189570a5a061c28f80390fd227b437b83ea807305140059171004a0f6412d94db030e013430693990856158c8ea81bf0a5a00e437b862d178e25740d787a51352160c0ec815900dd00e6215845502fa022c0b98038804f4ca48ea4025804e061c026860d12ae002c9cc80830856158c8ea852d00ce642c12281ef03ae028c01295a50872008cba08622804b00140c384fb004218b4012843d122617740d540a38ac6028c27d80d5004204cc2a781b102c1028e041899502f9020e00980fd0fd1019e013800b27321834026842b0ac6255c8ea852d030e09bc0338011087a020c0be8011129604cc0d381608107195401084f5202a24ac28f817d01060d840454083828a147c8fa406784de009c00593990c1a0134215856312ae14b40c389130fd21eec28f80a30212020c04d845102fa05dc0b98052804f002c9cc860d009a10ac4ab91d50a5a061c0f681f529aa01ec22a826f048e1fa43dd851f0146042404e917f09d203a2005c3f3028a002c8d784170a32009c008860d009a255c29681870a3e05f44a5806702ea034424e84470b221104aff80ab0aa503460138005001646bc28c851d017a1834026895723aa14b40c380d108fe1204251815d12ca48bc0128bc70bba07bc0d540d1817a2e9c12d84df178e07d418e89a881571c44055402780160fcc8d784170c1a013421683bd017a4754148826f0016004c1a4802717be016e0d7817c804f0ef405e91d50522274c005851904de0044306804d12ae14b40c38145004e017c02d851f02fa154c092805309022592029c5530b220d843cf810c804f0514306804d12ae14b40c38bc7093a147c0be88d71296009c1b086b90136292c183400b817a1834026895723aa14b40c389130fd2034421687bb0906065414883bd13a609bc5d38109013a606c04d805302fa0ddc1bf81430dfa1bb44f888fd03261ae4063800b1bf1065602680d1032a606c9b541af82e206c20cac04d017a18344ab81870fd2034421685190f7614b4255981b032a152c2a78551035e120c05e8187048a23040be41af830e) (q (ReplayFast.packedGroup 6 0x159c3cd83c9078e478c04d809d0a82115c5a4897304de0fe40df80030066023c05787a706863b3a057c66110ee184473d91fd1d45023e76983430d7d00ce7598eb110ee3ad2001c00f091a000c01980db1e1a3c3c43b8f0a806738ac71488771c59000e0078053091a000c0af803310ee00ac1a190ce806739bc06d8f368007023c0198411015e17c42f587c32052000c896409d8ace003c02980710aa6051c300863f2a91015e016800f07e6007c02884f10c6a169402982710536127c0be851f028a022c0b9805705d21e743cb856707f205bc0ea405784e2127c31a845908da00f402b858703a5015e14d800f1692150c284954705d21e745a3402d805a003c1f985a500a605f40a2808b00ae1dd433983c700a2075a02bc00f04a2092c1748d350d7100b60be818f00ae003c1f980510c6a12342d98133011600b4138829b07f206fc4a082e9001e014c3ce87971baa2d22016c00f07e6022c48f8133003e01442d2809d04960ba43ce802c813b003c1f9808b026616cc02886350b4a014c3ba93b70b0a47d41e387aa80af05f408f86ab001e0fcc079801f00a213c431a85a500a612342d98133028205cc48f802d04960fe43ba93b7037e12043398941078e015c1b9402d831e003c029848d04e60e3c26f82e90d725f841e4809d005a22040df89411b01047e0c7811e82f709fc2e0411f801e014427883f30536047c140863507f209c426f838f0d56007c029817b0302159c3b441818876190c0f0807d00f618a401194a30f5505ee138801f00a218d40be85b3001e0e3c26f85e30a1204cc5a4876d0f55047e06a83e9023d013e03e804e82bf418486883430e01051e31f874f16950206592883080a31694007805300a2111c23f84c502fa04cc483808b02ea0ba43cb879d2db90146381800f00a60ef40c087750afe12041358273009216949db817d129609bc339808b00a20d741e181750dfa161402b91af010258143a88753290d020646b8081058602ce03a8e40810301d471740578f7634347e04051877a09cc024826b07de606c073805f151e46ba026c6830695003e107805700a2015c0078037009a0124022808104de1bdc14a8fc1109e0a92040c057008a0c5a02bc29b00ae12cc2578669126a1ba41744057853609cc04b81d880a30144040831680a3584c007803704de268c21784ad11ce014402b84bb013604e40a382371abe02ca0a3c00f085e09bc25688e700ae268c6c680b3856642e2028c26f095a003c21788e700ae014413784a113461eac2d898e680af18d422486fd0b0101460078037000a09bc3d585170ee21e5c04d893d0702140c47e903b20720a0c36b8ff903ba1602007c17b0166076402884a10966015c4d18147001e05f42d9815f31cd06662d8877131cd051e05c947900b208aa028c1db00ba0682007c05702f612cc028800f1dfe23540f98285133901460bd84b3016607644d880570b02128405c84ad03ca026c0a387ab0daa18d41f7981b139606fc02885e9033216ec1c0837911f9051e4d18147107216c4c738797130a05f20f2c17d02f612cc05981d900ae268c0a781471072128405c85a50b660aec4c298e70f560d7c31a83ef03e2272c43d405782f602cc02b81d9846a0a6a0bdc5a502f6147c0be82bb0f560a4c17485a50a460f34050826e83af18d43d5417b82f6026c2d281d700220024361981b08c205f4262817702ea2a120ebc5a50446132c13783f10dee114a0e3c57d153628e20dec3bd01a506ee01288e88357087c04d414b864e1b3430c888f2926052c260419f833e47dc0e041a98aee161425f40d381a61302014c599167e00a20a5c02504e1050e4f4936313cd04de2ea84c081d31bcc074938a8213042404d410b8b4a62ec45340e98526034e0128272813b142431f82b480cb1694275935708fe1504032843f019e178c04e813705a2233c38a876d01d2026c13b80d28207169405e84df104503de917981a81d316444a48797079d034e864862706864162048d931060a034c48c8091011e39e2069cf0301b63a82055c87122320d0483290630dae419a051c9291611020e94b87490aa501861bd824280a7007c07480530b46028c20b841f0a0a050c22f845108ba0094030800509f60fe42d781b304e602c404180ab0772094c1b594610f9205f40a38361130902ae00f80793091020e00f81190156163c180873b00f20c7a030c0e900a6028c228806102321cec28f93b5022205f2030c0a300a6107c0a1845108ba00940818061003e14140be851f038e48c400c8747130d018607b802500a6040c051845d010602c405184f5003e014c20f841d0a0a114422e870f028e05f428f89872c4e0c3c3a287e511860184069410384ca147417340e980a6040c07480b101461174228841f003e14143a68622820703a405880530b46028c20b841f083a14140a1845f08a2118422e80250406081c8af8249052213ec2d781030296174444d866b00c61fb4a2d80cf037a042c0d4961a829702c402980a3083e1074282845108ba259431141038b1a04d40a587ed02920c6c3d540e98146014c20b8025028609cc14884fb0b5e09c40c5846108a210742d1850502fa04cc0d581611136022c0b98a8e80a705f40a180a308be009402981030b96182407481bb10ea1c0c1ff41bb8b8659a404583c32261) (ReplayFast.packedGroup 6 0x16c08185a5026e02842d784eb26ae4c2c00a8441071e033c00d8064826f0b4c09ac05b01a20fca05ec0a100b6002c00184c12ea212fc16484790b1a036c1d480f5035a092c0a340b587a2033a050c0bd00b7016c2b582930016000c0dc80a1074a079417840a180b60efc0f6800303720a64196405b82fa000c0508ec30b4a02d414985b31b06169c108805b041902860018d83016a16cc2d280a7052e02840e040b99ece0b3484140b5800602e410680b90006002c123869b016902e605a941f0006221405a8003001612e407a803b063e07146c18e70816b000c0cf8003026d002e3ad800a81230ccc0398000802b04cc0ac89068017002c0a08090801f05640be400b816a003c00583090506071c24080150a2604d44eb896f017226c40ee8c26826b02d4074800f0bf6002c0ad82830902000cc73819e80b750b44424015816a03a402d801481d316c404e405b8006360a00ac00f016a17ec005830906161694001827d026a04cc06a9357088236d40cf400b801e17ec2d280b5000602f4081826b12ca016c134800b037a169c0d49751097e2764958857f0eb200545e3815923d5016e00782510121005601e896501ee005422d87bb3255003e001800f00b6000c1af8444816b016c00185a503d205bc07480bd052612f4240820912b20da202dc17d00b607a405a4141800645a40f783bf037502d602d816f027e050405a818700b6000c1c68601040611ccc6e40b580b6059c05a414b907209944e38125132a520a05ac14100b605bc41c827300064d5c220874f06b2271c05a4141803e060402d814103d2052c0b7827f06b6052c13f81d512cd060602d814103d2052c001834e829704fc2d98003052600940028489094a12dc0d581a10479050602d80030b9218042fe85fb030217fc132826d098205041df80bc828306cc092814080b7000c02d856b1b0a360c0a58885041a061c30082eb05e607e20a5c05b0ad6000c0e3814b080d071e2fd828a8297025c02d80030ad6360c6c28a0c80b702f402d40918006052c04885148297000c0a58fd705b21d3c876414b800602463a788de80b7071c02d824b0b4a04e400181fb0486057c0a383e919be052c25f847f0121052e2fd84df0496051c251814b0ba61c3c51e823c8297137c0a541fb89be07ec00f814b8f0a1aba02dc1c70006420c02d8003088a000c1658fbe80b71694120800304b6249402d8bc68123000c3578375029606fc04881ac838f000c8f893a90982034c118802504e21abc2d28161009606ac2ff86450f0a25941a4842d0e2e04c4086400f817a034a001c00f017a000a0ccc645087a01c204dc199013506f636a81c6800b06f400240438daa010a0a5c6d50295067e36a819e80530cf401440e981d20012085c33d02150eee36a851683a31b540e841938daa064a0aec6d502b90436086809a804f1b5401343b98daa51820c6c18d013505b60b68004876f1b5470d43b38daa1af21d7c6d509fd0ea619e868687371b54c8b41eb83d600121cbc97f00090e4636a84fa871b571c00241d38daa074a1c0c6970135039e073800486eb1b541fd4297852e00120dcc1b900090dce30a800486e31c7c002436f8daa2a7a112c33d0449056e36a815a86db0cf4b1f4221867a08820fcc1f901350dae36a89c080df01bc0024369867a15c2149c29300090d9619e840086c71a9c04d42bb8576026a03bc07701350b7e19e82de845b0cf4116435986b2001215ec33d057901a619e806885a71b5416943618e36026a145c6d505150d7e19e89e285eb1b5417a435d867a1f221aac9b900090d4e4da809a86a31b1c04d40f181e2026a1a7cc2300090d2e19e8b76865b11dc00243278daa29a218fc6d515790c7619e89f286331b54a4943178daa633218ac4090135048619e812086271b54465430f8daa1b32185c6d514810c2636a88fa851f0a3c04d43079176026a182c33d21410c0e48a800485fb23cc04d42fb91ca026a179c6d514310bbe19e992885db1b5432c42eb8daa283a168c6d514a50b0619e98ba856b1b5452642b39186026a155d89f01350aa600296cd01350a9e36a9876854b5f8404d429baa1a026a14ad46301350a4619e83b6851b1b54aed42838daa27d2140c6d5239509fe9c5800484fb1b544f7427b92ba001213bc33d247d09d64aa800484cf1e2c04d425f8daa5fe212bd2f50135094e431809a8487218404d4241937e026a11ec949013508ee93e800484735a1c00242378daa5a1211ac6d52c8108c641a809a845f1b54aec422b8daa461a114c33d0ce5089e36a961e84471b04002421f9006026a10ed1c70135086694a809a842b0cf4440420f867a222a104c33d0d31080e487809a84031b5467f41fb8ee6026a0fac771013507ce1ec800483d31bfc00241e58df200120edc6ef00090766376800483af1b8400241d58ca6001209fc13f0135068631d8004831f0e3400241818c9200120b7c6f30009057e1b7809a828f0dc404d41398272026a098c35d0135047e154809a815f0a9c04d409d8daa1eaa047c33d07a5015e1e1809a80a30cf409840338b625622016c7c7278d005600a8965245d003600a800d3035000e00783f300ae00b400f80510c6a05f428f8145011605cc48f800308d611643d5879b1c3e154a001c63500061e5c3d54003801e18d424687ab0f3a))) (q (ReplayFast.packedGroup 6 0xe92041c03b0ace07a42af80d325d6219c92f80bb01d2020c2db835503da60bc0a340e98076157c06992eb10e64b3403980e301ba503c39f80c7142d037601d80d30e5214cc3b083212ae1020e01d8082817700ec2af80d325d621cc966886724be029c14c80e50b6e01cc041c9990d6e5e7c4cd406f800600ec4148a1d0e0e26b4500403b810600ec05d801f02fa00c41a2806f02320bdc023406f810600ec05d806f070600c4ab380530b6902460bf879080df05f428f813301ba05cc04180bb0b46058401d85050aca559cc2b8a7f0e8e1d3ca3e801b01225e8403740dd810602ec2d1817d02660584053851f003e0cbc01d850507c620bc3e880e9077e02dc05885391296030498180dd00ea01cc2b197dd03d201ba074ca7f0869020e079808307aa0e540684083829e05f419780f30076022c1ca817519a201b4039808303220e144968ae68107023405d80ff0076229c08180e90105040e045817502ce235a074c00301160e542d980bb065e03cc2d1850506ee0a5466880750305020e05d808b02ea03cc074403b817600ec00f817d0106040c07980a58266168c0b080b1016e16dc282856503aa559cc2b81490e8e1c944c380a508760bfc13d82468207020c0be832f007616dc05d80e902b229fc7af40e981d20ddc22240e982fa04cc00f80e9072a05e44fd8169021903a61978cd100ea2b7c8418563029e1d4c54940838006147c0be832f007616dc05d85a30a0a014c041856303065594079814f02b2022c1ca8cd100da235c0cb8377052a09ba041c03b00a602ec2d1808301e6558a067cb210439020e03a803b00a60cbc05d811b0fba4a943e8882d10d6530404183e101ca0e541cc80a70219020e0be832f0176168c5da838507ba0e540459562807702ec0be81330a3e168c1978383096a56d4036882d254a046c0798161066a0a6401d80bd0b7210d403d82c50bb61414c0d85632aca2a4c22a80828177061c0c581e30176033c0818cbb01d229ca081c0030316033c05d81e30abe65e4975886701ae061c08182a1177a24449e881990bbd040e0c580cf0176078c0c38a81143e24441da819914d5033e00180bb0316157ccbc92eb10ce035c0c38a6305422e7a05dc003030e078c05d81030256056c0c540bb8006078c0c5855f32f24bac4398833030e02ec65d8baf065e4af205dc18b022e078c0c380cf15de02ec55540cf819e062c0ea83371222159c92d9318819f000c0f1818b019e061c5f28bf317fe24440cc8beb0ad22d9a0ccc0030abe65e4975886b254a07ac036814c8317078c0c38cc1176a2c040c380cf17ee062c573833719662ed41d38a79065e329c07d805701163dfa0c5c18719662ed41d380730425033e0c3818b1966156c0f18cc1176a000c1d18c97020e0ca41c58ca92f12033c58d418b8006061c2af997925d621ac95281e3284e09745af4187830e062cbc1886710e6497c419959517ea078c6e48bb08317078c0c38dc91a2232d20c3c003326a0cbc1c281872d4a078c0c5812b196a1d94a26819915c25bcc1d38baa83330cdc2db843483171cec1c2832f0ab6611ca2898af2c1a03ec390807315d20414170833714f60a7c12b4187870a5a945f781e3315e2fe20c0d165227505ee05889870a16238a07bc0033036527407b80590cad059e1f785670b66022c01e807f304a004c02f91af0eaa4ed4186808682b702ec5cf414781de0e920a0c5050b461594ac192450e8e03da09bc56700f610f40cc8053004104d602b8046813f10e42b381eb002a010405a404780061cec2d98111276a15942d185050266022c0bc956330ae058444a87f90c12011c215809f0045042e0018b9e8207000c64e40e991422eba069c0030b32165c4ef40cf80da07aa064c0c10439017610381ff00ba606a05ec0030cd902a6222819b09f102860018922806f0e2401b40658006067202dc0fb22b100d60018a27116a28ac064855c806315943aa402d90d2211c433884d2e564d4c3558431025211bc33b840b0d9100562b384928017000c64b4005a7d61f5a001c0a100b6000c00a800503b6016c00a837d0142000c00281bb04e2062c26085b727521694081837106062e9c067804b0b0a15fc2418229006210644b2817d026a006c35c894b043a00b40059931030a1adc194811911b500c602d80030142005400285b707de01d4016c00314c9002e02d80150006028400285b70376002c2b397a30232072200dc3ef08ca36b200ac00300360284357801515be38e409b8d8500b6034c6c1817d013a04d41f982a50f2e00f4085401580361abc00181371b0a016c05080d309be0e3c13580cf002a019200dc1370036033c050805b0016000c04e817d054a00b41238ba7037608a4138402d826e006c067809d00b605f409a8797054a03a42d28003005a092c6c182c0805b016c05081370036033c0be83f3013a0a9447c8003005a06ec05487ad088900b609b801b019e06fc050800b0006123401691251dde3fb4831817b1e7100b60508269026e06fc00d80cf013a016c0be81350f2e04cc15280e90b4a000c018802d0a4e3ec47f88efd0686198430880db1c8e47f40f08fa4806306fc050805b0006340c7578ef31cf21f843308611017a47f40f08ea0805b17b402d8003091a00c401a8cc70fea00b478440cf80b6005406a401b8006) (q (ReplayFast.packedGroup 6 0x2124c06805314ca053c07383ee801b00ec069802d00ea016c2d1800d1fb65754478400d80b60164006802d006a015403a832104ca06b4029958280b70164006802d006a015403a803b0abe034c975886b254a210c02d832104da03cc08e805f2ca616dc99a405b800601d401d930d11e2041c02d8a2480bf000c03a92a50abe00ec3ea811d0236041c195805b881a27e202cc003005a00d402a802500ea157c01d80d325d621ac9528058801b000c016803500aa01d42af803b01a64bac43592a5001a009402cc44f144a016cac189f8801b003401a802d00ea00ec2af80d325d621ac952844f11be18cc7ed88f113f203cc20595f680272894a3488b4801b00b401a8055001a157c01d80d325d621cc96687810059003600181d907de16dc0cb803f30360164a4e805f2e4208e400985af001a039c10b89650202159407b4055800601d42af803b082622d44ef8a2528d2078c518403582fa000c01a802d0abe00ec03d805b01020fbc2db8055010652740cb803f30360334744821d1642292c4f34083805a00d404083ef00aa01ec2db90b080ab01ec1f785b700ea00ec2af80d325d621ac9528843150e0154298844b088a00ec2af80d325d621cc96681970056123c5fd4081806a00b401d807b00ea034c73b808d00a6020402a80a8810302cc016407b80ea104a02ac2cf05b63f6a01ac003007625e44ba802d00ea157c06992eb10e64b3443592a51086219c92f88b5006a28c405d8905144e04cc08887db01ca03040538179043a0e549fd980b0a6614bc395872f0d561acc943844d0f6a03cc31580dd042e63c201ac03b005a01d42af80d325d621cc96688690c72219c06b803502660f24744808b0182037c05381610b46019201ac003007622d401a8a272be60aa2016c1e3005901060c18346805b00b4040807b0afe161402080030abe00ec06992eb10d218e4592802d010201ec00f857f0b0a219c2b380ef26320cdc0418905076a01545158a27033a10e418080468107157c01d80d325d621ac952883110de615c079930480ab00b423d855f0076034c9758869108e5fa431c8b25010201ec1da817d00061cec2b3858b0afe161401d81110aa610e480a8a1b00aa0d8a020c0030076277c47e88a1076a159c07793190e761f5c4f88373066e04440f58041010901ee001801f007601ec4ef8a330ace049cb5481a680f7157c01d80d325d621a431c8867164a020c4829469076a281440689f9090e07ac2b398570d4a01ec0b34083800600ec45a881d106205940934081800600b423d857f0b0a157c01d80d325d621a431c884710ce035c47f873f14625fa404082292be61ea406a80558ac62a4ca46805500a600940ba808f032a0dfc0a78455032102062af803b01a64bac43592a5010227fc2b18a9301e64fd40be8159043a28d2040c03b11fe157c0699370805b00b404180810e8215cc2af803b01a64bac43380d701825b4c2d7876303d60054036805908160104468920701d21d943b587d706a2040e52481cc81d3000c2b7855f0076034c97588690c72211c47f8a3113fe12443bc85108103020c016856f0abe00ec06992eb10e64b34433884d01021cfc50b96f1018e159c07784310e12038a041c02d030603a4040c03b0eca23f41da89f0805b00b4041803b01a6060c05d855f25d6219c2b380ef01d2040c2af803b01a64bac433925f0102284c45094691412281498c821d066e4fec06e8a108103157c01d80d325d621a431c8847086e485c0299583010103a601d80d3030602ec2af92eb10d218e442380e8810700ec06981830176157c97588690c72211c04180e991fe285c90b80532b06035659289fe8107000c041873b0e52060c06a803b01a6157c97588690c72219c92f940f0f120e541b3808b30ae2c941d640838076034c0c180bb0abe4bac434884710ce21342b380ef0ec20c8404188ff0e7e285c23e96f1242e10c429880532bd201c2041c32101de159c0c180d5018200ec06980bb0abe03a4041940f072a022cc2b836701de060c060855f25d621a431c884710ce2134094921726a6014c21885312bd20932094c03b164a286a041c55f0076034c9758867109a14bc39880dd26a6020a074c55f0076034c975886724be2134a2f87890e620374041ca05066e2842016c0030abe00ec06992eb10ce497c0168977146222d405d89050e820d1c51380cb019a1aac3c48729013d00b6041817d0a3e00b43a08223068e0564001801f087208ec06680cb0266075c0f5809f002a2bec01f874d2732052a016c55f0076034c9758873259a219c92f8129005a27c45099469140a159c0779319066e284403980dd01d2038c1438788805b04a401d80d3086e1404355855f0076034c9758869108e23f490b847d10d64a94927856701de091c016867703e6063c3be86c9092e26a420580db0642560c08d850f106104a62af803b01a64bac433884d0e7e285c063945f0d56051c0778128828f00ec50b855f01a64bac39f80c702de159c016408383ca0234041410386ce4cdc4f840bb800600ec5188a2b086e22d2041c55f0076034c9758873259a076c0f48567068e05f40998083072a022c00f985701760efc3c8810300da038c0608179304a01042a3410382fa0e9401080250a9e10f413894c7263902ee00181e90b6e0a641aa81ed2732) (ReplayFast.packedGroup 6 0x3208ed6790019046e0068003046d045e0068003046904163df800c81fb59c400640f7801a000c11740ef84560032074c003044e0032073cf330019037eac8800c81bb4d7400640d99752003206ac00d000653c2069d4570019033ea01800c8193000c99440c5800614d205ec00322e102ee342800c81671a0c00640a98d020032052c0030bca0032050c00315b1027e0018a2c813b000c64c408d800628a2043c003025502160018a5e8107000c512408180062f8203dc003143901be36c800c80cf000c4ef405f8006269a02ec6db0019016604e800c80ab1b74006404780062e72021c00317c9009e0018a14802f000c013853b0aaa159c2b2812b0086000c00b804716b9005e006800300ea05f400b805909a201546464059800600345ce8b9927ce04b40644017800605f402c8b9d0b7a4f9c43380c124be0874276839d002d01661d3821280ab003452e80c927cd010e013856700ea05f40018be5193a325c6488e88804f000c006803900822f945318c9d1d1203040ac8c972b1e4f9c08b80a700da01d456c885300ce19140d1934504020e94021831904c6009a023c003001a03645f04041801a1e1c04e403b80da01d410d402d871200aa00ac003001a0c5c1e5400d801a05f2002c00511f9004e2b19564801b000c016855f001a1c6401d813301a64bac4348847008248f400989df1492279c51981cd0b46049c036807501e607acab1816119d227c2009c00300b20104016855f0076011c00a8012808f003438c802d0abe00ec02c923d0082011a00ac015001a1c64016855f0076034c9758869249e0164bb383890eca01040ea886b254a219c92f85a30aca015429080f30116049c1ca881d26be534c2998a05250e0dca02ac003003e0054006917100a90166001802d001a1c6491e81e3003e010400a855f0076034c975886914aa28d451889ff11fe3e74a3b85a30e461c9407995d100ab014c052404793f251a44184041803e078c016855f001a1c6401d923d008227fc47f80471642015a020c003005a003438c923d003e005419b873b03aa157c01d80d325d621a4020812b13ce20c4a3b8b21086e16dc10e82ab143603340658b551a86027c4d7805c8083044400f80150e76078c0df802d0abe00ec06992eb10d6210c433925f0b66003438c8047276a0e5402b843130162c843b583671312263447e85ab08721ad4359872b10290056016855f0076034c9758869249e003438c8041002a23dc02a818503c62664bb38339026a2a8a02ac015008200b42af803b03c62664a34886e802b000c020802d0abe00ec06992eb10d64a94434800d0e3260f402a8a2528ee00544fc85a30aca1d5408c930501e6073c0299562802b000c016855f0076034c975886b254a60f402a8a25001a1c640398873259a29b44e1840b002a28147a2881c80ab00b4039855f0076034c9758873259a23bc016855f001a1c640674041805a157c01d80d325d621cc966886724be266c03992bb1466078c47f88fd01c6030410e93fb0a662dc2016c03b005a27dc02f8003007600b44fb80fb143a166c02c800d2c5201544088015020a1034212402d82fa000c00687250b46010402c80b7016201542d7802d007610144a5814f2ac619fc029827480b300ec0be805913ee017e001855b007627a402a802d00da101450e800d0e3262f4a28885b10be21143e0888d0c7a1cec10e80cd01964bbc04f8531260d0166001817d026601542d7802d001a168c0b091710282005202ac1e300761c1c01d8059000601bc01d8a01143a017c02a406f800600ec5008a1d1022078c0828707018a20a202ac0551051017e037805f00ad01be01d8405008d017e01d839507921c1c3b5806e80b327dc07d805880b705fc0864059800600ec50e859b0ab6280423e802d00da003438c943317822154298884d099a031c4144055871618f2020c003007628744f4868b005a003438c83892c1200ac4578603025e0ec442586670cd2198c90b8397140202f4020402d807627a401b8055001a00ec02d863d005a28dc198805880b70154006832500b31d4c000402d83aa16dc006802d0e4a159439185a3007627a40f187070eca101419b8123040e4dcc10285e3004a063438e82bd06fe03f40a7817d00de265446b4055800600b401d89e903c61c1c3b28405143a01d40f58a0102fa20a4037838b072a011c31e402d800600ec0f1870713d228744fb8b2510aa2134016807503d62804b0c8828805b00343a9874f007627a44fb8b2510be1f0442a80d728a222340b6863d066228dc2db82071052350c1558058801b00ec006802d07da000c01d800d005a27dc4f48721143a2c9442c88ab2c12015451b85b710aa035ca2880fb1052016410e81591edd016601d881103c604149ed870680ab00ec00689e9005a27dc592885f0f820a8a016c03b001a10144f485a300aa00b4036807500e6158c51b8a9324fe0e1c07e803700a616dc010843d11c605f40ac8ade80ab003401d8325066218f451b81e3149500b6ac1800330ae03fc079803b001a27a450e859f081600b408d87d9108e493c02a868b071202b4998849880ab05f401280530a3203f428285b3011605cc02a89c508aa021c2a94055861a154c22a81ac806b000c345838915fe00aa016c00308560284001803b0816003450e89e915ea)))) (q (q (ReplayFast.packedGroup 6 0xe0058597227221b4449800300b21cdc33b817d04321aac0374003801644ec433884d00b2000c023804d00b63bc40b78eed0152015c47e89e701f210344f886950ace10e4036847080b7002c001805b00bb06ec0b6405b80160164026831500b61a5403380731335013600580470006016418a81f5227621b44498873259a02b402b805b11fa01340e3806702ca09bc084807100be18ac31f864b0e9e017418386ab234604c46494071862a01b401f80e327ca030403b87d680cf002c0e381f5227621cc9668645026e017c036807d02fa038c0bf8151018204f407682fa809b002c89d8867109a23f407c89f113ce01940b2804d081a159c32285be80cb002cad790ac80b7002c02c8737227621b4449805a808f002c00180590e6e07d428f913b10da224c09c840b008e02b402b804d00b70374355821902f9015e02d817c809b279c07d8142808f002c205913b10d2211c24a913f029602a423d802500a6481c74a85ad05ae050a001c00b00b244ec4348847014e000c2058495029602a402b40038016053c0ab80a700b244ec43488470b2e558c0018047009a015c0a582993289015e00580a7062a44ec43992cd0b2e23f4af580910fad0136005814f014e02a40e98c7108f6026a023c00b0e6e44ec436889310e64b344f388312bd6202c0a280dc8007002c0ab814f2ac6029c02c8737227621a409c87190e9e1d4400189c3029a279a001c17d02fe050410c846f012a000c26940398f4205a2010c1c70099006e0e38a710381005e010805300e1004e005829902dd002e00980670016004e00d803900ae004c042808d0b3244e44398833002e344a009c01b2d4a00d400d838500ae011c00a8081065e34446e48515013a021c0bf808b0025015e023801b002a0e14032817d00ae022c0868353010e061c14f87211ad9019600f80350036011c09c8015029e03c4471817d00ae299cab08058808f0194023806502fa006c1bd850707320524416809d254a01ec040983f0652159c01a81550bee14540b981c1087200ca03dc73702220f2474485f50c4e07040e38567017d0196b52801b80f6006c0418183020e0f940798064803701ec28f80590e6e006c2af923d1642021c0fa81a902f9019603d978310d64a94172810700ca060c545406580f65e0c434863910d64a94064983d013e157c92782e50ace191400e818301fe113c032871900da559c091805f004a070c7eb41458d56086207fc7610e6e0162064c55f27e9006e38c8721003a021c28285652b06615c3b080ff0192006a096c0a92ead04661b2983d10390356036805f00750286074824b070100d600e83850e9a00d43a980152b06014c22280a1023207dc06a81af032103563a680350ea6058a050c7530e9a00d4ac1801d002a014c1c2833702ca111201ac01d070a005401a80590eba1d6c00f87530642071c0e0805f07c610e4036817d105e1f4407180e50182029c744811900fa07dc0f881930b9606aa01ac01d070a1d6c01a875d002a147c3a989e1055e1e3c3188087245e02a4015844504b65984293803d05ba183a01ac01d0ea60c8400a805308160e141f182af1056021c05496d0803b1d4c3ad875d003a056c01a89f70e420514894812d0c0a028406a81ad225505160ad81770642017c036974c825b1c8403d815b223e10342df8829020a280201ac01d00f61d4c0ad81770a3e168cac18053006900763a680590a3e1d4cbc1855f10d221ac31c92a5003a0194282958330ae03fc079801b27ea0cdc041401d8abe1d34054975702fa0864355801c806f16742eb401b813e006c039803700a639da050c12d028a18140df80a0828b00ac0ed9128806b02a43a985052b06615c0a28199006a00ac894802503b70b647f740b3809600f41d2402d832e02cc0164177832e00b2097c14502a604ba094c1290d8a08620a6c0a90e65004e0e380530025029630180a501d22d54abb871d0b460514097405f838e017a085c603014903be0f681648143181407780d5068d01e68418d090889017e0e0805308720932026c4390381009e099817702c2029c05b80b1069a038200bc3a1073e009a005c00b002e0cec1cf810a808718ac0cd4017802e010c005855f0b7a21cc419886b254a1cec02f81c7038210e42d7832f2b6a082c4968053072a0134043810d00f24ed2026c567029a0a8c03682b701410036026800c805300a400641d987760032055c0ab00190186030800c83a307440064193832600320aec15d0019000e00183b90019075e1db800c83ab179c00641d3a80200320e7c003076600320e4c00d00060eba0e3c003073600320e2c003318907060068003072103e607c800c837f000c21341bd83a600320ddc56b001906e6006800306dd06b6201800c83570034001836a8353000c35141a3846600320d0c2d30019067e006800305e9067600189a083372a640064199801a000c193419780060c5c00641958d5a00320c7c00d00060c4a0c6c30f0019007600e800c8317242c0064187800664d20c1c00314ad05be2d4800c82db59740064169800632aa0b3c2ed00190596357800c82b7000c168800c8297003400182b482935fb40064147801a000c153414180060a6a09ac00d00060a32097c00d00060a02096c003273104ae001825f0019025600180948253000c1294123adc6) (q (ReplayFast.packedGroup 6 0xa7200ac027002a059402c817f04ce0544045824528d607dc2da40158006111402c817f011601e47b387530029009e0058197017606ec85640218172111200ed0b111ea111200dc0651d850066a09801585b642c2008d035088a0c8c83a400f86ee000a006c197128d002605e85b4800b05f4005800300b20054054800506f6036445788ad11621f4c449883300de0f7c35583951926007c2bd8026800b000c099800501d2045c02c8737002a08640bf8267056604d408d85fb00120c8407f8079038e159a004c00b00061aac06e811511310016005800300b21cdc00a80a90056018409f81f502fe099c11882fd011600241eb80350006002c00a80a91b5e43ac00290868013000c00580150152373484f9117000b0724122824902ca071c029804e8007002c002800f2276000c00c8868800b002c007800902fa165c0028165008223fc47e913d10ce213407c89f100764f9c0608e8902050026005800f0b2e00140b281bb0082002403681e103ee004447f800d2ac2040a008c00b000a05940e38645037600240fb856701fe1c640078597000602a43b381810ef9003e005817d105227a40738a01015201043838737080a00140b28003002200ec0078e731c8e149408d83431c4d003e005840513d2010438387371052039c500817d002200140b280350152000c0f095610c7a0eac00e801b07d2003c0e7815c803b002c4f4800301521aac03780191121006e001837f05f10046005800502ca00d400187670b3e02a40dd8021038e00242b3864500da01f43b087190efa22bc45687d31126038c06e80c10d56195c8b081c8801b002c2cb800311fa227c3eb400580b2000c006882913d200142d880110aca51444fb40118022000c4f481c706fe1112008c00b000627a4054801b006a1d9c2cf864501fe1c643be88af0fa600440dc954f040d006e11282de8023002c4f480a900060094052837f005500362af800b000604b400d817d001a0074139826f00221cdc00183c904423a2200ec6770abe010c005817d000a23f433b810513e2045c0068597003a01b49f380c11d120044ae683210399007602f803b1c71006e005800d000a029c00d8677003a23f408289f10abe066c34a862b01a90076005801b285a045c33b817d001a02dc2cb8005006a0074ae6862b01be191200ec0e90e6e0f2427b85cd026a07f4095867c8037002c0be800d016e02c40cf801b01521cdc8568d8b0391006e00580a702fa00340cf800311fa0e4c1e4958f0182031c008869513e229841ae807508725c82008c00b146600940938113034d00360058003032e00b4006831d01fa23f2004c1c70c8a017a002c00b0022000c00d80050022000c00d80090e761d9c00e8029005e44f2014c00b0152000c0148566805f002c054859710d221b492788930efa062cbb840118022006c4088a3710520e54061816a8037004400483c900b100460be800b0012000c088931d018200444f48a3700e6038c3e68019a49e0dfc069401180160024088931d0182022c39d80032d7a5b5c05382ad05c6475400d806500f60162004c003005e00c40388737008e01440cb804d01d204d42fd86052b06017402a826900d200440048019306605f4045807f119a017c0494055806201c45288003005e1cdc0238051032e067c1c9817c80a309cc0d9809700d1011e01880710e6e00bc0018051033e016c0238273036642b46c5831d012e02dc0e44047832e000c017804704d206ac1b685fb0c0a0044004807f00be03d2023c00b032e095433b800300a204cc018807114a216c40ab913b033221ac436805d254a224c2ab80548063000c01880510242019c0178003042a06dc08b81b2806300bc00180410062062410a81b7036a018c0d985c7000e004402685390e7e231c1824031808e1cdc00185bb200a0a441a0833f1ff23ffc110834b263900be00580031ef600c403b8081031e02a401788fc81033dec01880470e6e01dc805807b8c0e03da03bcf7b0062011c39b800300a2019e0b990071aa2006a026c73701ed00c6018805d00e21cdc52891430aae21ac43692a51126013433b83570c0e03dc02ac00300a205d4037805510de5e3440e405584f20a14782404d801601c4528803100ba450c436889310e64b3443592a510ce035c02691d5000609bc02d802b00ce01540c2899b07564e443b3819513561c640998d8b328a427c0a986b880cf0464001405580de015414281cb01c50136026805b00cd01c6020873f1332069451a4067a16a000c116802b20720d0c13b907880bb20c44d281a513f1016e00580a9031e23f40d2899a809b000c1168f7b04ee21e2023c00300821cfc0478a35005f0eac802402d8016065c02e4003800600bc01689e8805f000c0208047009a1c1c0058003005e0b544f4874f0eb613cc33780a906c204ac300881e809b002c0238003027201342d889e907da02a401a85a30aca051c3a7881f004a49fa023c00300821c1c023801f00061cdc4f483ed006a14142d185650ec21c94391812902f9011e00580030272011c026802f05aa27a427980a9006a046c12298df005603440b085a313ee03ec7a782cb1f09013600180410e0d011e00180410e0e1cec00181f5005e0b544f4821f09e60bf43378035015e047c023828f098e2da410382fb06220c1a023c69302f9) (ReplayFast.packedGroup 5 0x53c6c184451b0a093c81a8503213a00e4123875b0041001e13980250035001601d8197006a00aa000c007005a00340be8133000e000421c800b0cee0ba40098737026a159c3b0808b02ba0c840b080310d56164c744806f112e226493d88332272009c01180290009002e005801382fa10e402c81a10ace05d432b81730065002e0be80070872022c018800702fa022c4298133000210e40bc89fb0a7e043c00b800b05f600fc03e8164801705f4099817902220bbc000843902fa04cc0bc853f002e0444003808b001a014c009802f0082427c75f800b21350106077823e800701e4001400b891e002a002c00517ed00ee05d800a806b0e0c001402f8732000a014c39f0005009e1f08002804700145da4013800a000c5da808916cd001e0be80130162001c0cf80b712960004006805f00b2159c21c80330a121614a1481d10635004e0058003032e02ec015805906f205f40ab82ba800f05f40058003000a029c000800d0872159c0dd80b700be0964124806d02ca04dc0f084630d2a03944e689cf176a1f2c3e892cd02f6497c41788990e6e075466040018026000c006846902fa000421c800709aa33c402c875b00663aec0b983d71d7d001e001800d08da001c05880970132065c25d89a301360162003c19f02fa003423684390046001c08780cd0a7201ac0a781e7005e009c014402f88720034236817d019a043c035819f0b5e18040b385090b0a0c6c02c4029833e05f429c81b31f1a0b9a011c003001a11b401184b5016d008e0be819f001a10e43158469000200a4060814f026616bc0e28023129614e40bd850b0276186c0ab889b0e2604ac14481248053000c005800501c25af43e892cd176a20bc44c80cf17ea04746608bf7016e19ea000c17d001a11a421c80a70026000406680cb005e09ac0148272805f029c13585fb035600a63a58031009202d2000c00b00260004006845f08723c5c24780271e350006053817d001a11a423684390182036c0098000804f06c409540138c8a0f6a000c00311ae333c02c875b006600040b983d71c6900360be800d005210e40b880131b0600ba009c00d006a00a40098171004e0334099843902ae007c471850b0379004e0068175006a0594013824904c204cc014858b090a03140af80ab0c86193c02c801f0145003601a803b016e01140cb8013001900ee0148691003e0684a41403582fa00a421c80350d220564018403582fa00a421c803b0e8200d410b403b806200d60d0808a80630b8c0b8802f80b2159c019402982fa005600a800306ee11140b280290732189c0ba81a1065e0be40ef8514805300140018bb50ac2))) (q (q (ReplayFast.packedGroup 3 0x5940fb817d02b20642006c01f00b200040e08003000a003c16c82bf21da434c0b2875b01d604dc47180570201002e00081c10012237c02c8003000a149c7f98fd7001e0b0c3ad81f51f9a00dc050816501d6068c19b818d0561002600485271fe60b6c7a54009801229f4307400985b20b5c7ca40078ea60022001c003000200140e08d85088a360c02c800700161e5c006826900220094303812f1ece559c00c400d8cd20d5c085801c801700040e080590e6e04d403d801c800f360c2228d8504aa1c2c81a87970a064272001c001000a07046c28d8300b2001c058800b033a639c0ec8797048e1d6c001400b800e) (ReplayFast.packedGroup 2 0x149c28a82b90cc9002e01e805902fa05640bf813c8013001c00081c111be0024005801105b20034876875b0165004602c87370ace147c00081c1000618c428a875b13c202cc0fb8dac800f007c02c87370ace147c00081c10006001400388df0012012c005800d0c621e3c28a82c70eb619941f580eb11c6)) (q (ReplayFast.packedGroup 1 0x71c00a4001800a000400181c1000e009400481d70749002600180ef000f159c00081c1003e001c004874f0ea6151c1d2846f0b6a10f4005800f041e) (ReplayFast.packedGroup 0 0x17d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41474 : (runProg 6 (evenMask 217) (s41474,get4 s41474 0) p41474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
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
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h12 h16 h24 h26 h40 h64 h76 h78 h80 h87 h90 h112 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s41474 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3510,(R Z7502 u24 24),(R u1 Z3 1)⟩,⟨Z1038,Z5215,Z1038,Z1038⟩,⟨(R u128 (R u80 Z1671 80) 128),Z5708,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u113 Z2552 113),(R Z6758 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3800,(R Z7644 u24 24),(R (R Z189 u72 72) u76 76)⟩,⟨Z1165,(R Z5312 u126 126),Z1165,Z1165⟩,⟨(R u109 Z1924 109),(R Z5807 u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2748,Z6907,Z2748,Z2748⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4324,(R Z7782 u40 40),(R (R Z509 u76 76) u90 90)⟩,⟨Z1392,(R (R Z5429 u87 87) u126 126),Z1392,Z1392⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6074,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2885,Z7087,Z2885,Z2885⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4568,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1528,(R Z5544 u87 87),Z1528,Z1528⟩,⟨(R u109 Z2320 109),(R Z6466 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3181 u64 64),Z7250,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,Z7536,(R u65 Z32 65)⟩,⟨Z1078,(R Z5234 u87 87),Z1078,Z1078⟩,⟨Z1773,Z5731,Z1773,Z1773⟩,⟨(R u113 Z2612 113),(R Z6806 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3866,(R Z7664 u24 24),(R u65 Z237 65)⟩,⟨(R u26 Z1255 26),(R Z5331 u87 87),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z1973,Z5839,Z1973,Z1973⟩,⟨(R Z2782 u126 126),(R Z6953 u40 40),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u12 Z589 12),(R Z4388 u87 87),Z7828,(R u12 Z589 12)⟩,⟨Z1413,Z5465,Z1413,Z1413⟩,⟨Z2203,(R Z6186 u24 24),Z2203,Z2203⟩,⟨(R u26 Z2965 26),(R Z7122 u40 40),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4630 u112 112),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1578,(R Z5565 u87 87),Z1578,Z1578⟩,⟨(R u109 Z2360 109),Z6518,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3252,Z7402,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3652,Z7579,(R u65 Z65 65)⟩,⟨Z1115,Z5264,Z1115,Z1115⟩,⟨(R u107 Z1828 107),(R Z5756 u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2663 124),(R Z6827 u24 24),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z300,(R Z3955 u112 112),Z7697,Z300⟩,⟨(R u26 Z1313 26),Z5374,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z1992,(R (R Z5868 u112 112) u126 126),Z1992,Z1992⟩,⟨Z2819,(R Z6975 u24 24),Z2819,Z2819⟩⟩,⟨⟨(R u109 Z663 109),Z4488,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1468,(R Z5492 u126 126),Z1468,Z1468⟩,⟨(R u107 Z2232 107),Z6314,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3042 107),(R Z7190 u24 24),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z991,(R Z4688 u126 126),Z991,Z991⟩,⟨Z1602,Z5654,Z1602,Z1602⟩,⟨(R u49 Z2491 49),Z6586,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3339,(R Z7429 u24 24),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,Z7615,(R u65 Z125 65)⟩,⟨Z1137,Z5288,Z1137,Z1137⟩,⟨Z1876,(R Z5777 u126 126),Z1876,Z1876⟩,⟨(R u49 Z2694 49),Z6852,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z4238,Z7738,(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨(R u26 Z1330 26),(R Z5403 u112 112),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2035,Z6010,Z2035,Z2035⟩,⟨(R u128 Z2868 128),(R Z7003 u40 40),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u78 Z722 78),(R Z4534 u112 112),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1506,(R Z5526 u87 87),Z1506,Z1506⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6406,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u124 Z3102 124),(R Z7229 u24 24),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z1021,Z5193,Z1021,Z1021⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5682 u112 112),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2519 113),Z6676,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3439,(R Z7455 u40 40),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R Z7507 u24 24),(R u65 Z20 65)⟩,⟨Z1042,(R Z5220 u126 126),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5712 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),Z6783,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3816,(R Z7649 u24 24),(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1171 u24 24),Z5317,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z1936 109),Z5813,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2752,Z6933,Z2752,Z2752⟩⟩,⟨⟨(R u43 Z531 43),Z4332,Z7787,(R u43 Z531 43)⟩,⟨Z1397,Z5446,Z1397,Z1397⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6088,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2916,(R Z7101 u40 40),Z2916,Z2916⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4581 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u26 Z1537 26),(R (R Z5549 u87 87) u126 126),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 Z2324 109),(R Z6476 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3232 u64 64),Z7257,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,Z7557,(R u1 Z37 1)⟩,⟨Z1093,Z5250,Z1093,Z1093⟩,⟨Z1779,(R Z5738 u112 112),Z1779,Z1779⟩,⟨Z2626,Z6813,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z251 8),Z3875,(R Z7671 u24 24),(R u8 Z251 8)⟩,⟨Z1293,(R Z5336 u87 87),Z1293,Z1293⟩,⟨Z1980,(R (R Z5845 u112 112) u126 126),Z1980,Z1980⟩,⟨(R Z2786 u126 126),Z6961,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4402 u87 87) u112 112),(R Z7838 u40 40),(R u45 Z631 45)⟩,⟨(R u12 Z1419 12),Z5469,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u43 Z2213 43),Z6206,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2999,Z7141,Z2999,Z2999⟩⟩,⟨⟨Z959,(R Z4644 u126 126),Z959,Z959⟩,⟨Z1582,(R Z5571 u87 87),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6540,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u128 (R u124 Z3308 124) 128),(R Z7411 u24 24),(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3674,Z7590,(R u65 Z69 65)⟩,⟨Z1124,Z5269,Z1124,Z1124⟩,⟨Z1853,Z5761,Z1853,Z1853⟩,⟨Z2667,Z6837,Z2667,Z2667⟩⟩,⟨⟨Z320,(R Z4200 u87 87),(R Z7706 u40 40),Z320⟩,⟨(R u26 Z1317 26),Z5378,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z1996,Z5962,Z1996,Z1996⟩,⟨Z2834,(R Z6980 u24 24),Z2834,Z2834⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R Z4508 u126 126),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1488,(R Z5497 u126 126),Z1488,Z1488⟩,⟨(R u107 Z2236 107),Z6336,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3082 124),Z7194,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z998,(R Z4695 u112 112),Z998,Z998⟩,⟨Z1617,Z5663,Z1617,Z1617⟩,⟨(R u113 Z2507 113),Z6596,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3380,Z7435,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,Z7623,(R u65 Z130 65)⟩,⟨Z1142,Z5294,Z1142,Z1142⟩,⟨Z1880,(R Z5782 u112 112),Z1880,Z1880⟩,⟨(R u113 Z2714 113),Z6858,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4248 u126 126),Z7750,(R u65 Z434 65)⟩,⟨Z1362,(R Z5411 u112 112),Z1362,Z1362⟩,⟨Z2044,Z6034,Z2044,Z2044⟩,⟨Z2872,(R Z7010 u40 40),Z2872,Z2872⟩⟩,⟨⟨(R Z748 u16 16),(R Z4546 u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1513,(R Z5531 u87 87),Z1513,Z1513⟩,⟨(R u45 Z2299 45),(R Z6426 u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 Z3117 45),(R Z7233 u24 24),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z1025,Z5198,Z1025,Z1025⟩,⟨(R u80 Z1659 80),(R Z5688 u112 112),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u49 Z2524 49),(R Z6719 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,Z7463,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3563,Z7522,(R u65 Z24 65)⟩,⟨Z1057,(R Z5225 u87 87),Z1057,Z1057⟩,⟨Z1754,Z5719,Z1754,Z1754⟩,⟨(R u49 Z2576 49),Z6788,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3827,(R (R Z7654 u24 24) u40 40),(R u1 Z206 1)⟩,⟨Z1240,Z5321,Z1240,Z1240⟩,⟨(R Z1964 u40 40),(R Z5826 u126 126),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2763,Z6937,Z2763,Z2763⟩⟩,⟨⟨(R u107 Z557 107),(R Z4362 u126 126),Z7792,(R u107 Z557 107)⟩,⟨Z1403,Z5453,Z1403,Z1403⟩,⟨Z2176,(R Z6124 u24 24),Z2176,Z2176⟩,⟨(R u113 Z2930 113),(R Z7107 u24 24),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u26 Z894 26),Z4586,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u78 Z1559 78),(R (R Z5554 u87 87) u112 112),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2328 109),(R Z6484 u24 24),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3237,Z7263,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,(R Z7570 u24 24),(R u1 Z41 1)⟩,⟨Z1101,(R Z5256 u126 126),Z1101,Z1101⟩,⟨Z1784,(R (R Z5745 u112 112) u126 126),Z1784,Z1784⟩,⟨(R Z2650 u60 60),(R Z6819 u24 24),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u78 Z281 78),Z3879,(R (R Z7676 u24 24) u40 40),(R u78 Z281 78)⟩,⟨(R Z1304 u90 90),(R Z5358 u112 112),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z1984,(R Z5853 u112 112),Z1984,Z1984⟩,⟨Z2797,Z6966,Z2797,Z2797⟩⟩,⟨⟨(R u45 Z638 45),(R (R Z4416 u87 87) u126 126),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u26 (R u12 Z1427 12) 26),(R Z5476 u112 112),(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨(R u43 Z2223 43),Z6294,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3018 43),Z7148,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z971,(R Z4668 u126 126),Z971,Z971⟩,⟨Z1586,(R Z5576 u87 87),Z1586,Z1586⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6558,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3319,(R Z7417 u40 40),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3686,Z7595,Z88⟩,⟨Z1128,(R Z5275 u126 126),Z1128,Z1128⟩,⟨Z1864,(R Z5766 u126 126),Z1864,Z1864⟩,⟨(R u124 Z2671 124),(R Z6842 u40 40),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z348 u72 72),Z4216,Z7715,(R Z348 u72 72)⟩,⟨(R u26 Z1321 26),(R Z5385 u112 112),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2021 u40 40),(R Z5984 u24 24),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R Z2838 u87 87),Z6988,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4514,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1494,(R Z5502 u112 112),Z1494,Z1494⟩,⟨(R u107 Z2240 107),(R Z6354 u24 24),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7200,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z1005,(R (R Z4704 u112 112) u126 126),Z1005,Z1005⟩,⟨(R Z1623 u87 87),(R Z5667 u112 112),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2511 113),(R Z6630 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3395,Z7442,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3763,(R Z7635 u24 24),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1146,Z5299,Z1146,Z1146⟩,⟨Z1885,Z5790,Z1885,Z1885⟩,⟨(R u113 Z2725 113),(R Z6869 u40 40),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z455,Z4256,Z7764,Z455⟩,⟨Z1382,(R Z5419 u87 87),Z1382,Z1382⟩,⟨Z2076,(R Z6054 u24 24),Z2076,Z2076⟩,⟨Z2876,(R Z7023 u40 40),Z2876,Z2876⟩⟩,⟨⟨(R u80 Z755 80),Z4554,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1517,(R Z5535 u87 87),Z1517,Z1517⟩,⟨(R u45 Z2310 45),Z6442,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3147 109),Z7238,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1029,(R Z5206 u126 126),Z1029,Z1029⟩,⟨(R u80 Z1663 80),Z5694,(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u49 Z2528 49),Z6729,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3489,(R Z7476 u40 40),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3572,Z7532,(R u65 Z28 65)⟩,⟨Z1067,(R Z5229 u87 87),Z1067,Z1067⟩,⟨Z1769,Z5724,Z1769,Z1769⟩,⟨(R u113 Z2602 113),Z6797,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3832,(R Z7658 u24 24),(R u65 Z227 65)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5326,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z1968,(R Z5831 u112 112),Z1968,Z1968⟩,⟨Z2773,Z6944,Z2773,Z2773⟩⟩,⟨⟨(R u12 Z579 12),(R Z4376 u87 87),(R Z7805 u40 40),(R u12 Z579 12)⟩,⟨Z1409,(R Z5459 u112 112),Z1409,Z1409⟩,⟨Z2196,Z6158,Z2196,Z2196⟩,⟨Z2946,(R (R Z7112 u24 24) u40 40),Z2946,Z2946⟩⟩,⟨⟨(R Z930 u90 90),(R Z4602 u112 112),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1574,(R Z5559 u87 87),Z1574,Z1574⟩,⟨(R u45 Z2332 45),Z6498,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3242 128),Z7288,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R Z7574 u24 24),(R u1 Z45 1)⟩,⟨Z1105,Z5260,Z1105,Z1105⟩,⟨(R u107 Z1815 107),(R Z5752 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2654 u60 60),(R (R Z6823 u24 24) u40 40),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u78 Z291 78),Z3883,Z7688,(R u78 Z291 78)⟩,⟨(R u26 Z1309 26),(R Z5368 u112 112),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z1988,Z5859,Z1988,Z1988⟩,⟨Z2810,(R Z6971 u24 24),Z2810,Z2810⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4474,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u124 Z1457 124),(R Z5486 u126 126),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2227 107),Z6306,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7158 u40 40),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z985 u87 87),(R Z4675 u112 112),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1590,(R (R Z5582 u87 87) u126 126),Z1590,Z1590⟩,⟨(R (R Z2458 u16 16) u64 64),Z6574,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3325,(R Z7424 u24 24),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3710,(R Z7606 u40 40),(R u65 Z115 65)⟩,⟨Z1133,(R Z5283 u126 126),Z1133,Z1133⟩,⟨Z1870,(R Z5772 u126 126),Z1870,Z1870⟩,⟨Z2677,Z6846,Z2677,Z2677⟩⟩,⟨⟨(R Z352 u87 87),Z4232,Z7734,(R Z352 u87 87)⟩,⟨(R u26 Z1325 26),(R Z5395 u126 126),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2026,Z5998,Z2026,Z2026⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),Z6994,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z4524,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1500,(R Z5521 u87 87),Z1500,Z1500⟩,⟨(R u43 Z2244 43),Z6386,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7217,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z1017,(R Z4716 u126 126),Z1017,Z1017⟩,⟨(R (R Z1646 u16 16) u24 24),Z5672,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2515 113),(R Z6654 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3433,Z7448,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3773,(R Z7639 u24 24),(R u12 Z161 12)⟩,⟨Z1161,(R (R Z5305 u112 112) u126 126),Z1161,Z1161⟩,⟨Z1889,(R Z5802 u112 112),Z1889,Z1889⟩,⟨Z2736,(R Z6895 u40 40),Z2736,Z2736⟩⟩,⟨⟨(R u12 Z474 12),Z4276,Z7774,(R u12 Z474 12)⟩,⟨Z1388,(R Z5424 u87 87),Z1388,Z1388⟩,⟨(R (R Z2097 u72 72) u112 112),Z6066,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨(R u128 Z2881 128),Z7044,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z776,Z4559,Z776,Z776⟩,⟨Z1521,(R (R Z5540 u87 87) u126 126),Z1521,Z1521⟩,⟨(R u109 Z2315 109),(R Z6458 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3163,Z7244,Z3163,Z3163⟩⟩,⟨⟨Z1033,Z5211,Z1033,Z1033⟩,⟨(R u128 (R u80 Z1667 80) 128),(R Z5701 u112 112),(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,⟨(R u49 Z2532 49),Z6745,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3498,(R Z7489 u24 24),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3517,(R Z7503 u24 24),(R u1 Z8 1)⟩,⟨Z1039,Z5216,Z1039,Z1039⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5709,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2553 113),Z6779,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3810,(R (R Z7646 u24 24) u40 40),(R Z190 u72 72)⟩,⟨Z1166,(R Z5313 u87 87),Z1166,Z1166⟩,⟨(R u109 Z1925 109),(R (R Z5809 u112 112) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2749,Z6908,Z2749,Z2749⟩⟩,⟨⟨Z512,Z4329,(R Z7783 u40 40),Z512⟩,⟨Z1393,(R Z5430 u87 87),Z1393,Z1393⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6078 u40 40),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u128 Z2886 128),(R Z7089 u40 40),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4570 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u26 Z1530 26),(R Z5545 u87 87),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2321 109),(R (R Z6470 u24 24) u40 40),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3182 u64 64),(R Z7251 u40 40),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,Z7541,(R u65 Z34 65)⟩,⟨(R Z1089 u87 87),Z5247,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1774,(R Z5733 u112 112),Z1774,Z1774⟩,⟨(R u113 Z2613 113),Z6808,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3868,(R Z7665 u24 24),(R u65 Z239 65)⟩,⟨(R u26 Z1257 26),(R Z5332 u87 87),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z1975,(R Z5841 u126 126),Z1975,Z1975⟩,⟨Z2783,Z6955,Z2783,Z2783⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4392 u87 87),(R Z7833 u40 40),(R (R u12 Z590 12) u16 16)⟩,⟨(R u26 Z1414 26),Z5466,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2204,Z6190,Z2204,Z2204⟩,⟨(R u124 Z2975 124),Z7128,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z936,(R Z4632 u112 112),Z936,Z936⟩,⟨Z1579,(R Z5566 u87 87),Z1579,Z1579⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6526,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3263,Z7403,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3654,Z7583,(R u65 Z66 65)⟩,⟨(R Z1119 u24 24),(R Z5266 u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u107 Z1830 107),Z5757,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2664,Z6829,Z2664,Z2664⟩⟩,⟨⟨(R u8 Z308 8),Z4190,(R Z7699 u40 40),(R u8 Z308 8)⟩,⟨(R u26 Z1314 26),Z5375,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z1993,(R Z5871 u126 126),Z1993,Z1993⟩,⟨Z2821,(R (R Z6976 u24 24) u40 40),Z2821,Z2821⟩⟩,⟨⟨(R u109 Z664 109),(R Z4494 u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1471,Z5493,Z1471,Z1471⟩,⟨(R u107 Z2233 107),Z6316,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3044 107),Z7191,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z992,Z4692,Z992,Z992⟩,⟨Z1610,(R Z5658 u112 112),Z1610,Z1610⟩,⟨(R u49 Z2495 49),Z6588,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3372,(R Z7430 u24 24),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R Z7618 u40 40),(R u65 Z126 65)⟩,⟨Z1138,(R Z5290 u126 126),Z1138,Z1138⟩,⟨Z1877,Z5778,Z1877,Z1877⟩,⟨(R u113 Z2708 113),Z6853,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z4239,Z7739,(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨(R u26 Z1333 26),(R Z5406 u126 126),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2038,Z6014,Z2038,Z2038⟩,⟨Z2869,Z7004,Z2869,Z2869⟩⟩,⟨⟨Z724,(R Z4535 u112 112),Z724,Z724⟩,⟨Z1507,(R (R Z5527 u87 87) u112 112),Z1507,Z1507⟩,⟨(R u107 Z2270 107),Z6410,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3105,(R Z7230 u24 24),Z3105,Z3105⟩⟩,⟨⟨Z1022,(R Z5194 u87 87),Z1022,Z1022⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5683,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),Z6682,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3460,Z7456,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,(R Z7508 u24 24),(R u65 Z21 65)⟩,⟨Z1044,Z5221,Z1044,Z1044⟩,⟨Z1731,Z5713,Z1731,Z1731⟩,⟨(R u113 Z2557 113),Z6784,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z194,Z3817,(R Z7650 u24 24),Z194⟩,⟨(R Z1172 u24 24),Z5318,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1939,(R Z5816 u126 126),Z1939,Z1939⟩,⟨Z2754,(R Z6934 u24 24),Z2754,Z2754⟩⟩,⟨⟨(R u107 Z551 107),Z4346,Z7788,(R u107 Z551 107)⟩,⟨Z1398,Z5448,Z1398,Z1398⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6090,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2921 113),Z7102,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4582 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1547,(R Z5550 u87 87),Z1547,Z1547⟩,⟨(R u109 Z2325 109),(R Z6478 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3234 u64 64),(R Z7259 u40 40),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R Z7567 u24 24),(R u1 Z38 1)⟩,⟨(R Z1094 u87 87),Z5251,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1780,(R Z5741 u126 126),Z1780,Z1780⟩,⟨Z2628,Z6814,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z260 8),Z3876,(R (R Z7673 u24 24) u40 40),(R u8 Z260 8)⟩,⟨Z1299,(R (R Z5338 u87 87) u126 126),Z1299,Z1299⟩,⟨Z1981,(R Z5846 u112 112),Z1981,Z1981⟩,⟨Z2787,Z6962,Z2787,Z2787⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4404 u87 87) u112 112),(R Z7840 u40 40),(R u45 Z633 45)⟩,⟨(R u12 Z1421 12),(R Z5471 u126 126),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u43 Z2214 43),(R Z6210 u40 40),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3011 43),Z7143,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z960,Z4648,Z960,Z960⟩,⟨Z1583,(R (R Z5572 u87 87) u112 112),Z1583,Z1583⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6542,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u128 (R (R Z3314 u112 112) u126 126) 128),Z7412,(R u128 (R (R Z3314 u112 112) u126 126) 128),(R u128 (R (R Z3314 u112 112) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3677,(R Z7591 u40 40),(R u65 Z70 65)⟩,⟨Z1125,Z5270,Z1125,Z1125⟩,⟨(R Z1859 u40 40),Z5762,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u124 Z2668 124),Z6839,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z341,Z4206,Z7708,Z341⟩,⟨(R u26 Z1318 26),(R Z5380 u126 126),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2017 u40 40),Z5970,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R Z2835 u87 87),Z6982,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u78 Z702 78),Z4510,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1489,Z5498,Z1489,Z1489⟩,⟨(R u107 Z2237 107),Z6342,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7196 u40 40),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z999,(R Z4696 u112 112),Z999,Z999⟩,⟨(R Z1619 u87 87),Z5664,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2508 113),(R Z6606 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3392,Z7436,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z139,Z3760,Z7628,Z139⟩,⟨Z1143,(R Z5296 u126 126),Z1143,Z1143⟩,⟨Z1881,(R Z5784 u126 126),Z1881,Z1881⟩,⟨(R u113 Z2718 113),Z6861,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4250,(R Z7755 u40 40),(R u65 Z440 65)⟩,⟨Z1365,(R Z5413 u126 126),Z1365,Z1365⟩,⟨Z2046,Z6044,Z2046,Z2046⟩,⟨Z2873,Z7011,Z2873,Z2873⟩⟩,⟨⟨(R Z749 u16 16),(R Z4548 u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1514,(R Z5532 u87 87),Z1514,Z1514⟩,⟨(R u45 Z2300 45),Z6430,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3121 45),(R Z7234 u24 24),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1026,Z5200,Z1026,Z1026⟩,⟨(R u128 Z1660 128),(R Z5691 u126 126),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2525 49),Z6721,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3465,Z7466,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R Z7525 u40 40),(R u65 Z25 65)⟩,⟨Z1063,(R Z5226 u87 87),Z1063,Z1063⟩,⟨Z1755,(R Z5720 u112 112),Z1755,Z1755⟩,⟨(R u49 Z2579 49),Z6791,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3829,(R Z7655 u24 24),(R u65 Z221 65)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z5322 u112 112),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R Z1965 u40 40),Z5827,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2764,Z6938,Z2764,Z2764⟩⟩,⟨⟨(R u107 Z558 107),Z4366,(R Z7797 u40 40),(R u107 Z558 107)⟩,⟨Z1404,Z5454,Z1404,Z1404⟩,⟨Z2177,(R Z6148 u40 40),Z2177,Z2177⟩,⟨(R u113 Z2934 113),(R Z7109 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z906,Z4588,Z906,Z906⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5555 u87 87),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨Z2329,(R Z6486 u24 24),Z2329,Z2329⟩,⟨(R u128 Z3238 128),(R Z7278 u40 40),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R Z7571 u24 24),(R u1 Z42 1)⟩,⟨Z1102,Z5257,Z1102,Z1102⟩,⟨(R u43 Z1789 43),(R Z5746 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2651,(R Z6820 u24 24),Z2651,Z2651⟩⟩,⟨⟨(R u78 Z282 78),Z3880,(R Z7678 u24 24),(R u78 Z282 78)⟩,⟨(R Z1305 u90 90),(R Z5361 u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z1985,(R (R Z5855 u112 112) u126 126),Z1985,Z1985⟩,⟨Z2802,Z6967,Z2802,Z2802⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4420 u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u12 Z1430 12),(R Z5479 u126 126),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u43 Z2224 43),Z6298,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3019 43),Z7149,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z982,Z4672,Z982,Z982⟩,⟨Z1587,(R (R Z5577 u87 87) u112 112),Z1587,Z1587⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6562,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3320,Z7419,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3688,Z7597,(R u1 Z89 1)⟩,⟨Z1130,Z5276,Z1130,Z1130⟩,⟨Z1866,Z5767,Z1866,Z1866⟩,⟨(R u124 Z2672 124),Z6843,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4220,(R Z7721 u40 40),(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1322 26),(R Z5388 u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2022,Z5990,Z2022,Z2022⟩,⟨(R Z2839 u87 87),Z6989,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4515,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1497,(R Z5504 u126 126),Z1497,Z1497⟩,⟨(R u107 Z2241 107),(R Z6356 u24 24),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7203 u24 24),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z1009,(R Z4706 u112 112),Z1009,Z1009⟩,⟨(R Z1624 u87 87),Z5668,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2512 113),Z6638,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3397,Z7444,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3764,(R Z7636 u24 24),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1147,(R Z5301 u126 126),Z1147,Z1147⟩,⟨Z1886,(R Z5791 u112 112),Z1886,Z1886⟩,⟨(R u113 Z2726 113),(R Z6870 u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z459,(R Z4260 u87 87),Z7769,Z459⟩,⟨Z1383,(R Z5420 u87 87),Z1383,Z1383⟩,⟨Z2078,(R Z6056 u24 24),Z2078,Z2078⟩,⟨(R u128 Z2877 128),(R Z7024 u40 40),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u80 Z756 80),Z4556,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1518,(R Z5536 u87 87),Z1518,Z1518⟩,⟨(R u45 Z2311 45),(R Z6450 u24 24),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3150 109),Z7239,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1030,Z5207,Z1030,Z1030⟩,⟨(R u128 Z1664 128),(R Z5696 u126 126),(R u128 Z1664 128),(R u128 Z1664 128)⟩,⟨(R u49 Z2529 49),Z6738,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3491,(R Z7477 u40 40),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3575,(R Z7533 u40 40),(R u65 Z29 65)⟩,⟨Z1068,(R (R Z5230 u87 87) u112 112),Z1068,Z1068⟩,⟨Z1770,(R Z5727 u112 112),Z1770,Z1770⟩,⟨(R u113 Z2603 113),Z6798,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3837,(R Z7660 u24 24),(R u65 Z231 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5328 u87 87),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R Z1969 u40 40),(R Z5833 u126 126),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2776,(R Z6947 u24 24),Z2776,Z2776⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4378 u87 87),(R Z7818 u40 40),(R (R u12 Z586 12) u16 16)⟩,⟨Z1410,(R Z5462 u126 126),Z1410,Z1410⟩,⟨Z2197,Z6174,Z2197,Z2197⟩,⟨(R u26 Z2953 26),(R Z7114 u24 24),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4604 u112 112),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1575,(R Z5560 u87 87),Z1575,Z1575⟩,⟨(R u45 Z2334 45),Z6500,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3244 128),Z7398,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,(R Z7575 u24 24),(R u65 Z62 65)⟩,⟨Z1112,Z5261,Z1112,Z1112⟩,⟨(R u107 Z1818 107),Z5753,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u124 Z2659 124),(R Z6824 u24 24),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z292,Z3884,(R Z7691 u40 40),Z292⟩,⟨(R u26 Z1310 26),(R Z5371 u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z1989,(R Z5862 u126 126),Z1989,Z1989⟩,⟨Z2815,(R Z6972 u24 24),Z2815,Z2815⟩⟩,⟨⟨(R u109 Z657 109),Z4476,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1460 u76 76) u90 90),Z5487,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u107 Z2228 107),Z6308,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7159 u40 40),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z986,(R Z4676 u112 112),Z986,Z986⟩,⟨Z1591,(R Z5583 u87 87),Z1591,Z1591⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6578 u40 40),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3327,(R Z7425 u24 24),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3712,Z7608,(R u65 Z116 65)⟩,⟨Z1134,Z5284,Z1134,Z1134⟩,⟨Z1873,Z5773,Z1873,Z1873⟩,⟨Z2681,Z6848,Z2681,Z2681⟩⟩,⟨⟨(R u8 Z354 8),(R Z4234 u112 112),(R Z7735 u40 40),(R u8 Z354 8)⟩,⟨(R u26 Z1326 26),Z5396,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2029,Z6002,Z2029,Z2029⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z6995 u40 40),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z714 78),Z4528,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1501,(R Z5522 u87 87),Z1501,Z1501⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6394,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7223,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z1018,Z4720,Z1018,Z1018⟩,⟨(R (R Z1647 u24 24) u64 64),(R Z5675 u112 112),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u113 Z2516 113),(R Z6658 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3434,Z7449,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z177,Z3774,(R Z7640 u24 24),Z177⟩,⟨Z1162,(R Z5306 u112 112),Z1162,Z1162⟩,⟨Z1890,Z5803,Z1890,Z1890⟩,⟨Z2737,Z6897,Z2737,Z2737⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z4284,(R Z7776 u40 40),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1389,(R Z5425 u87 87),Z1389,Z1389⟩,⟨(R (R Z2099 u72 72) u112 112),Z6068,(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2882,Z7074,Z2882,Z2882⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4560,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1523,(R Z5541 u87 87),Z1523,Z1523⟩,⟨(R u109 Z2316 109),(R Z6460 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3176,Z7246,Z3176,Z3176⟩⟩,⟨⟨Z1034,Z5212,Z1034,Z1034⟩,⟨(R u80 Z1668 80),(R Z5703 u126 126),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2549 113),(R Z6752 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3500,Z7491,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3519,(R Z7504 u24 24),(R u1 Z18 1)⟩,⟨Z1040,(R Z5217 u112 112),Z1040,Z1040⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5710,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),(R Z6781 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3811,(R Z7647 u24 24),(R Z191 u76 76)⟩,⟨Z1167,Z5315,Z1167,Z1167⟩,⟨(R u109 Z1930 109),(R Z5810 u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2750,(R Z6911 u40 40),Z2750,Z2750⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4330,(R Z7784 u40 40),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1394,Z5443,Z1394,Z1394⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6082,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2889,(R Z7095 u24 24),Z2889,Z2889⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4572 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u26 Z1532 26),(R (R Z5546 u87 87) u112 112),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u109 Z2322 109),(R (R Z6472 u24 24) u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3184 u64 64),Z7253,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R Z7546 u40 40),Z35⟩,⟨(R Z1090 u87 87),Z5248,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1775,(R Z5736 u126 126),Z1775,Z1775⟩,⟨(R u113 Z2614 113),Z6809,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z244,Z3873,(R (R Z7667 u24 24) u40 40),Z244⟩,⟨(R u26 Z1258 26),(R Z5333 u87 87),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z1976,Z5842,Z1976,Z1976⟩,⟨(R Z2784 u126 126),(R Z6959 u24 24),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4396 u87 87),(R Z7834 u40 40),(R (R u12 Z591 12) u16 16)⟩,⟨(R u26 (R u12 Z1416 12) 26),Z5467,(R u26 (R u12 Z1416 12) 26),(R u26 (R u12 Z1416 12) 26)⟩,⟨Z2206,Z6194,Z2206,Z2206⟩,⟨(R u124 Z2986 124),(R Z7131 u40 40),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z941,Z4636,Z941,Z941⟩,⟨Z1580,(R (R Z5567 u87 87) u112 112),Z1580,Z1580⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6528,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R Z7405 u40 40),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,Z7584,(R u65 Z67 65)⟩,⟨Z1122,Z5267,Z1122,Z1122⟩,⟨Z1833,(R Z5759 u126 126),Z1833,Z1833⟩,⟨(R u124 Z2665 124),Z6830,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u8 Z309 8),Z4194,Z7701,(R u8 Z309 8)⟩,⟨(R u26 Z1315 26),Z5376,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z1994,Z5954,Z1994,Z1994⟩,⟨Z2827,(R Z6977 u24 24),Z2827,Z2827⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4496 u112 112),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1477,(R Z5494 u112 112),Z1477,Z1477⟩,⟨(R u107 Z2234 107),Z6320,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3045 107),Z7192,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z993,(R Z4693 u112 112),Z993,Z993⟩,⟨Z1611,(R Z5661 u126 126),Z1611,Z1611⟩,⟨(R u49 Z2505 49),Z6590,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3375,(R Z7432 u24 24),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R Z7619 u40 40),(R u65 Z127 65)⟩,⟨Z1139,Z5291,Z1139,Z1139⟩,⟨Z1878,(R Z5779 u112 112),Z1878,Z1878⟩,⟨(R u113 Z2712 113),Z6854,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z4240,Z7746,(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1360,(R Z5408 u112 112),Z1360,Z1360⟩,⟨Z2041,Z6018,Z2041,Z2041⟩,⟨Z2870,Z7005,Z2870,Z2870⟩⟩,⟨⟨(R Z746 u16 16),(R Z4536 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1509,(R Z5528 u87 87),Z1509,Z1509⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6414,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u45 Z3108 45),(R Z7231 u24 24),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1023,Z5196,Z1023,Z1023⟩,⟨(R u80 Z1654 80),(R Z5685 u126 126),(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨Z2522,Z6694,Z2522,Z2522⟩,⟨Z3462,Z7457,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,(R Z7509 u24 24),(R u65 Z22 65)⟩,⟨Z1045,(R Z5223 u87 87),Z1045,Z1045⟩,⟨Z1742,(R Z5715 u126 126),Z1742,Z1742⟩,⟨(R u113 Z2558 113),Z6785,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3825,(R Z7652 u24 24),(R u1 Z195 1)⟩,⟨(R Z1173 u24 24),Z5319,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1943,(R Z5818 u112 112),Z1943,Z1943⟩,⟨Z2757,Z6935,Z2757,Z2757⟩⟩,⟨⟨(R u107 Z554 107),(R Z4350 u112 112),Z7789,(R u107 Z554 107)⟩,⟨Z1399,(R Z5449 u112 112),Z1399,Z1399⟩,⟨Z2155,Z6094,Z2155,Z2155⟩,⟨(R u113 Z2924 113),Z7103,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4583 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u78 Z1548 78),(R Z5551 u87 87),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2326 109),(R Z6480 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3235 u64 64),Z7260,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R Z7568 u24 24),(R u1 Z39 1)⟩,⟨Z1095,(R Z5253 u112 112),Z1095,Z1095⟩,⟨Z1781,Z5742,Z1781,Z1781⟩,⟨Z2647,Z6815,Z2647,Z2647⟩⟩,⟨⟨(R u8 Z263 8),Z3877,(R (R Z7674 u24 24) u40 40),(R u8 Z263 8)⟩,⟨(R Z1301 u90 90),(R Z5339 u87 87),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z1982,(R Z5848 u126 126),Z1982,Z1982⟩,⟨Z2795,Z6964,Z2795,Z2795⟩⟩,⟨⟨(R u45 Z634 45),(R Z4408 u87 87),Z7843,(R u45 Z634 45)⟩,⟨(R u26 Z1424 26),Z5472,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2221 43),Z6214,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3015 43),(R Z7146 u40 40),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z962,Z4652,Z962,Z962⟩,⟨Z1584,(R Z5573 u87 87),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6550,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3317,Z7413,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,Z7592,(R u65 Z71 65)⟩,⟨Z1126,Z5271,Z1126,Z1126⟩,⟨(R Z1862 u40 40),(R Z5763 u112 112),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u124 Z2669 124),Z6840,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z344,Z4212,Z7710,Z344⟩,⟨(R u26 Z1319 26),Z5381,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2018 u40 40),Z5978,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R Z2836 u87 87),(R Z6986 u40 40),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u78 Z703 78),Z4512,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1490,(R Z5499 u112 112),Z1490,Z1490⟩,⟨(R u107 Z2238 107),Z6344,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7197,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z1003,(R (R Z4702 u112 112) u126 126),Z1003,Z1003⟩,⟨(R Z1620 u87 87),Z5665,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2509 113),Z6614,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3393,(R Z7438 u40 40),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z141,Z3761,(R Z7633 u24 24),Z141⟩,⟨Z1144,Z5297,Z1144,Z1144⟩,⟨Z1882,Z5785,Z1882,Z1882⟩,⟨(R u113 Z2719 113),(R Z6863 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4252,(R Z7757 u40 40),(R u65 Z446 65)⟩,⟨Z1371,Z5414,Z1371,Z1371⟩,⟨Z2047,Z6046,Z2047,Z2047⟩,⟨(R u128 Z2874 128),(R Z7016 u40 40),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u80 Z752 80),Z4550,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1515,(R Z5533 u87 87),Z1515,Z1515⟩,⟨(R u45 Z2301 45),Z6434,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3143 109),(R Z7235 u24 24),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1027,(R Z5203 u112 112),Z1027,Z1027⟩,⟨(R u128 (R u80 Z1661 80) 128),Z5692,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u49 Z2526 49),Z6722,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3467,(R Z7474 u40 40),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,Z7526,(R u65 Z26 65)⟩,⟨Z1064,(R Z5227 u87 87),Z1064,Z1064⟩,⟨Z1756,Z5721,Z1756,Z1756⟩,⟨(R u49 Z2586 49),(R Z6794 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3830,(R Z7656 u24 24),(R u65 Z225 65)⟩,⟨(R Z1249 u87 87),Z5323,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R Z1966 u40 40),(R Z5828 u112 112),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2770,(R Z6940 u40 40),Z2770,Z2770⟩⟩,⟨⟨(R Z559 u76 76),Z4368,(R Z7803 u40 40),(R Z559 u76 76)⟩,⟨Z1407,Z5456,Z1407,Z1407⟩,⟨Z2178,Z6150,Z2178,Z2178⟩,⟨(R u113 Z2937 113),(R Z7110 u24 24),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z921,Z4592,Z921,Z921⟩,⟨Z1572,(R (R Z5557 u87 87) u126 126),Z1572,Z1572⟩,⟨(R u45 Z2330 45),Z6494,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3239 128),(R Z7281 u40 40),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R (R Z7572 u24 24) u40 40),(R u1 Z43 1)⟩,⟨Z1103,Z5258,Z1103,Z1103⟩,⟨(R u43 Z1792 43),(R Z5748 u126 126),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R Z2652 u60 60),(R Z6821 u24 24),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z283,Z3881,(R Z7682 u24 24),Z283⟩,⟨Z1306,Z5362,Z1306,Z1306⟩,⟨Z1986,(R Z5856 u112 112),Z1986,Z1986⟩,⟨Z2805,Z6968,Z2805,Z2805⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4470,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u124 Z1446 124),Z5480,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u43 Z2225 43),(R Z6302 u24 24),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7152 u40 40),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z983 u87 87),(R Z4673 u112 112),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1588,(R (R (R Z5579 u87 87) u112 112) u126 126),Z1588,Z1588⟩,⟨(R (R Z2456 u40 40) u64 64),Z6564,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3321,Z7421,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,(R Z7599 u40 40),(R u1 Z91 1)⟩,⟨Z1131,(R Z5280 u112 112),Z1131,Z1131⟩,⟨Z1867,Z5768,Z1867,Z1867⟩,⟨Z2673,Z6844,Z2673,Z2673⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4224,Z7728,(R (R Z350 u72 72) u87 87)⟩,⟨(R u26 Z1323 26),Z5389,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2023,Z5992,Z2023,Z2023⟩,⟨Z2840,Z6992,Z2840,Z2840⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4516,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1498,Z5505,Z1498,Z1498⟩,⟨Z2242,Z6366,Z2242,Z2242⟩,⟨(R u124 Z3093 124),(R Z7209 u40 40),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z1010 u24 24),(R Z4708 u112 112),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1625,(R Z5670 u126 126),Z1625,Z1625⟩,⟨(R u113 Z2513 113),Z6642,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3399,Z7445,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3765,(R (R Z7637 u24 24) u40 40),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1159,Z5302,Z1159,Z1159⟩,⟨Z1887,(R Z5797 u112 112),Z1887,Z1887⟩,⟨Z2731,(R Z6871 u40 40),Z2731,Z2731⟩⟩,⟨⟨(R u12 Z463 12),Z4272,(R Z7770 u40 40),(R u12 Z463 12)⟩,⟨Z1385,(R Z5421 u87 87),Z1385,Z1385⟩,⟨Z2081,Z6058,Z2081,Z2081⟩,⟨Z2879,(R Z7025 u40 40),Z2879,Z2879⟩⟩,⟨⟨(R u80 Z758 80),Z4557,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1519,(R (R Z5537 u87 87) u112 112),Z1519,Z1519⟩,⟨(R u109 Z2313 109),(R Z6454 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3151 109),Z7240,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1031,(R Z5208 u87 87),Z1031,Z1031⟩,⟨(R u80 Z1665 80),(R Z5698 u112 112),(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u49 Z2530 49),Z6739,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3495,Z7481,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3578,Z7534,(R u65 Z30 65)⟩,⟨Z1076,(R Z5231 u87 87),Z1076,Z1076⟩,⟨Z1771,Z5728,Z1771,Z1771⟩,⟨(R u113 Z2604 113),(R Z6800 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R (R Z7661 u24 24) u40 40),(R u65 Z232 65)⟩,⟨(R Z1253 u72 72),(R Z5329 u87 87),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z1970,(R Z5837 u126 126),Z1970,Z1970⟩,⟨Z2779,Z6949,Z2779,Z2779⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4380 u87 87),(R Z7819 u40 40),(R (R u12 Z587 12) u16 16)⟩,⟨Z1411,Z5463,Z1411,Z1411⟩,⟨Z2201,Z6178,Z2201,Z2201⟩,⟨Z2963,(R Z7115 u24 24),Z2963,Z2963⟩⟩,⟨⟨Z932,(R Z4616 u126 126),Z932,Z932⟩,⟨Z1576,(R (R Z5561 u87 87) u112 112),Z1576,Z1576⟩,⟨(R u45 Z2335 45),Z6506,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3246 128),(R Z7399 u24 24),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R Z7576 u24 24),(R u65 Z63 65)⟩,⟨Z1113,Z5262,Z1113,Z1113⟩,⟨(R u107 Z1819 107),Z5754,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2660,(R Z6825 u24 24),Z2660,Z2660⟩⟩,⟨⟨(R u78 Z293 78),Z3885,Z7693,(R u78 Z293 78)⟩,⟨(R u26 Z1311 26),Z5372,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z1990,(R (R Z5864 u112 112) u126 126),Z1990,Z1990⟩,⟨Z2816,(R Z6973 u24 24),Z2816,Z2816⟩⟩,⟨⟨(R u109 Z659 109),Z4480,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1466,(R Z5489 u112 112),Z1466,Z1466⟩,⟨(R u107 Z2229 107),Z6310,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3037 107),(R Z7160 u40 40),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z988 u87 87),Z4680,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1592,(R (R Z5586 u87 87) u126 126),Z1592,Z1592⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6580 u40 40),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3328,(R Z7426 u24 24),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3713,(R Z7612 u40 40),(R u65 Z117 65)⟩,⟨Z1135,Z5286,Z1135,Z1135⟩,⟨Z1874,(R Z5774 u112 112),Z1874,Z1874⟩,⟨(R u49 Z2682 49),(R Z6850 u40 40),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R Z4236 u112 112),Z7736,(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R u26 Z1327 26),(R Z5398 u112 112),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2032,(R Z6006 u40 40),Z2032,Z2032⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),Z6996,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z715 78),Z4532,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1503,(R Z5524 u87 87),Z1503,Z1503⟩,⟨(R u43 Z2247 43),(R Z6402 u24 24),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u128 (R u124 Z3097 124) 128),(R Z7227 u24 24),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z1019,(R Z4730 u126 126),Z1019,Z1019⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5678 u126 126),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),(R Z6666 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3436,Z7451,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z183,Z3793,(R Z7641 u24 24),Z183⟩,⟨Z1163,(R Z5308 u126 126),Z1163,Z1163⟩,⟨(R u45 Z1892 45),(R Z5805 u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2742,Z6902,Z2742,Z2742⟩⟩,⟨⟨(R u78 Z492 78),(R Z4308 u126 126),Z7778,(R u78 Z492 78)⟩,⟨Z1390,(R (R Z5426 u87 87) u112 112),Z1390,Z1390⟩,⟨(R (R Z2100 u72 72) u112 112),Z6070,(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨(R u128 Z2883 128),(R Z7076 u40 40),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),Z4564,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112)⟩,⟨(R u26 Z1524 26),(R Z5542 u87 87),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2317 109),(R Z6462 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3179 u64 64),Z7248,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1036,Z5213,Z1036,Z1036⟩,⟨(R u128 Z1669 128),Z5704,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u113 Z2550 113),Z6754,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3501,Z7497,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R (R Z7506 u24 24) u40 40),(R u65 Z19 65)⟩,⟨Z1041,Z5218,Z1041,Z1041⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5711,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2555 113),Z6782,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3813,(R Z7648 u24 24),(R (R Z192 u72 72) u76 76)⟩,⟨Z1168,Z5316,Z1168,Z1168⟩,⟨(R u109 Z1931 109),(R Z5812 u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2751,Z6915,Z2751,Z2751⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4331,(R Z7785 u40 40),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1395,Z5444,Z1395,Z1395⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6086,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2893,Z7097,Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4576,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1534,(R Z5547 u87 87),Z1534,Z1534⟩,⟨(R u109 Z2323 109),(R Z6474 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3211,Z7255,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R Z7555 u40 40),(R u1 Z36 1)⟩,⟨(R Z1091 u87 87),Z5249,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1778,Z5737,Z1778,Z1778⟩,⟨(R u113 Z2617 113),(R Z6812 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,Z3874,(R Z7669 u24 24),Z247⟩,⟨Z1292,(R (R Z5335 u87 87) u112 112),Z1292,Z1292⟩,⟨Z1979,(R Z5843 u112 112),Z1979,Z1979⟩,⟨(R Z2785 u126 126),Z6960,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z618,(R Z4400 u87 87),(R Z7835 u40 40),Z618⟩,⟨Z1418,(R Z5468 u112 112),Z1418,Z1418⟩,⟨(R u43 Z2212 43),Z6198,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7139 u40 40),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z958,(R Z4642 u126 126),Z958,Z958⟩,⟨Z1581,(R (R Z5570 u87 87) u126 126),Z1581,Z1581⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6534,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z7406,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,Z7588,(R u65 Z68 65)⟩,⟨Z1123,Z5268,Z1123,Z1123⟩,⟨Z1837,Z5760,Z1837,Z1837⟩,⟨Z2666,(R Z6833 u40 40),Z2666,Z2666⟩⟩,⟨⟨(R u8 Z310 8),Z4196,Z7703,(R u8 Z310 8)⟩,⟨(R u26 Z1316 26),(R Z5377 u112 112),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z1995,Z5956,Z1995,Z1995⟩,⟨Z2830,(R Z6978 u24 24),Z2830,Z2830⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R Z4506 u126 126),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1487,Z5495,Z1487,Z1487⟩,⟨(R u107 Z2235 107),Z6334,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7193,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z997,(R Z4694 u112 112),Z997,Z997⟩,⟨Z1614,Z5662,Z1614,Z1614⟩,⟨(R u113 Z2506 113),Z6594,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3378,Z7434,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R Z7620 u40 40),(R u65 Z128 65)⟩,⟨Z1140,(R Z5293 u112 112),Z1140,Z1140⟩,⟨Z1879,(R (R Z5781 u112 112) u126 126),Z1879,Z1879⟩,⟨(R u113 Z2713 113),(R Z6857 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4246 u126 126),(R Z7748 u40 40),(R u1 Z414 1)⟩,⟨Z1361,(R (R Z5410 u112 112) u126 126),Z1361,Z1361⟩,⟨Z2043,Z6022,Z2043,Z2043⟩,⟨(R u128 Z2871 128),Z7006,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4540,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1510,(R (R Z5530 u87 87) u126 126),Z1510,Z1510⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6422,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u45 Z3115 45),(R (R Z7232 u24 24) u40 40),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1024,Z5197,Z1024,Z1024⟩,⟨Z1656,Z5686,Z1656,Z1656⟩,⟨(R u49 Z2523 49),Z6714,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3463,Z7459,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,Z7513,(R u65 Z23 65)⟩,⟨Z1046,(R Z5224 u87 87),Z1046,Z1046⟩,⟨Z1745,Z5716,Z1745,Z1745⟩,⟨Z2575,(R Z6787 u40 40),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z200 1),Z3826,(R Z7653 u24 24),(R u1 Z200 1)⟩,⟨Z1238,Z5320,Z1238,Z1238⟩,⟨Z1962,(R Z5823 u112 112),Z1962,Z1962⟩,⟨Z2759,Z6936,Z2759,Z2759⟩⟩,⟨⟨(R u107 Z556 107),(R Z4352 u112 112),Z7791,(R u107 Z556 107)⟩,⟨Z1401,(R Z5452 u126 126),Z1401,Z1401⟩,⟨Z2175,Z6118,Z2175,Z2175⟩,⟨(R u113 Z2928 113),Z7104,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z883,(R Z4584 u126 126),Z883,Z883⟩,⟨(R u78 Z1553 78),(R Z5553 u87 87),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2327 109),(R Z6482 u24 24),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3236 u64 64),Z7261,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3617,(R Z7569 u24 24),(R u1 Z40 1)⟩,⟨Z1100,Z5254,Z1100,Z1100⟩,⟨Z1782,(R Z5743 u112 112),Z1782,Z1782⟩,⟨(R Z2649 u60 60),(R Z6818 u24 24),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z272 u14 14),Z3878,(R (R Z7675 u24 24) u40 40),(R Z272 u14 14)⟩,⟨(R Z1302 u90 90),Z5353,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z1983,(R Z5852 u126 126),Z1983,Z1983⟩,⟨Z2796,(R Z6965 u40 40),Z2796,Z2796⟩⟩,⟨⟨(R u45 Z637 45),(R (R Z4414 u87 87) u126 126),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u26 (R u12 Z1425 12) 26),Z5475,(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,⟨(R u43 Z2222 43),Z6218,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3016 43),Z7147,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z970,(R Z4656 u112 112),Z970,Z970⟩,⟨Z1585,(R (R Z5575 u87 87) u126 126),Z1585,Z1585⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6554,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3318,Z7414,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z87,Z3684,Z7593,Z87⟩,⟨Z1127,(R Z5272 u112 112),Z1127,Z1127⟩,⟨(R Z1863 u40 40),Z5764,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2670,Z6841,Z2670,Z2670⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4214,Z7714,(R (R Z347 u72 72) u87 87)⟩,⟨(R u26 Z1320 26),Z5384,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R Z2020 u40 40),(R Z5982 u24 24),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R Z2837 u87 87),Z6987,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4513,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1493,(R (R Z5501 u112 112) u126 126),Z1493,Z1493⟩,⟨(R u107 Z2239 107),Z6350,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7198,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z1004,(R (R Z4703 u112 112) u126 126),Z1004,Z1004⟩,⟨(R Z1622 u87 87),Z5666,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u113 Z2510 113),Z6624,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3394,Z7440,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3762,(R Z7634 u24 24),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1145,(R Z5298 u112 112),Z1145,Z1145⟩,⟨Z1884,(R Z5788 u126 126),Z1884,Z1884⟩,⟨(R u113 Z2720 113),Z6864,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4254,Z7759,(R u65 Z449 65)⟩,⟨Z1381,(R Z5417 u126 126),Z1381,Z1381⟩,⟨Z2048,Z6050,Z2048,Z2048⟩,⟨(R u128 Z2875 128),(R Z7022 u40 40),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u80 Z753 80),Z4552,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1516,(R Z5534 u87 87),Z1516,Z1516⟩,⟨(R u45 Z2309 45),Z6438,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3145 109),(R Z7236 u24 24),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1028,Z5204,Z1028,Z1028⟩,⟨Z1662,(R Z5693 u112 112),Z1662,Z1662⟩,⟨(R u49 Z2527 49),(R Z6725 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3488,(R Z7475 u40 40),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3569,Z7527,(R u65 Z27 65)⟩,⟨Z1065,(R Z5228 u87 87),Z1065,Z1065⟩,⟨Z1768,(R Z5723 u126 126),Z1768,Z1768⟩,⟨(R u49 Z2588 49),Z6796,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3831,(R Z7657 u24 24),(R u65 Z226 65)⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z5325 u126 126),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R Z1967 u40 40),(R (R Z5830 u112 112) u126 126),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2772,Z6942,Z2772,Z2772⟩⟩,⟨⟨(R u12 Z573 12),(R Z4374 u87 87),(R Z7804 u40 40),(R u12 Z573 12)⟩,⟨Z1408,Z5458,Z1408,Z1408⟩,⟨Z2195,Z6154,Z2195,Z2195⟩,⟨Z2942,(R Z7111 u24 24),Z2942,Z2942⟩⟩,⟨⟨Z922,Z4600,Z922,Z922⟩,⟨Z1573,(R Z5558 u87 87),Z1573,Z1573⟩,⟨(R u45 Z2331 45),Z6496,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3241 128),Z7285,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R Z7573 u24 24),(R u1 Z44 1)⟩,⟨Z1104,Z5259,Z1104,Z1104⟩,⟨(R u43 Z1793 43),Z5749,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R Z2653 u60 60),(R Z6822 u24 24),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u78 Z290 78),Z3882,(R Z7683 u24 24),(R u78 Z290 78)⟩,⟨(R u26 Z1308 26),Z5363,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z1987,(R Z5858 u126 126),Z1987,Z1987⟩,⟨Z2807,Z6969,Z2807,Z2807⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4472,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u124 Z1448 124),(R Z5483 u112 112),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2226 107),(R Z6304 u24 24),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7153,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z984 u87 87),(R Z4674 u112 112),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1589,(R (R Z5580 u87 87) u112 112),Z1589,Z1589⟩,⟨(R (R Z2457 u16 16) u40 40),Z6570,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3322,(R Z7423 u24 24),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,Z7601,(R u1 Z100 1)⟩,⟨Z1132,Z5281,Z1132,Z1132⟩,⟨Z1869,(R Z5769 u112 112),Z1869,Z1869⟩,⟨(R u124 Z2674 124),Z6845,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4228,Z7733,(R (R Z351 u72 72) u87 87)⟩,⟨(R u26 Z1324 26),(R Z5392 u112 112),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2025,Z5994,Z2025,Z2025⟩,⟨Z2841,Z6993,Z2841,Z2841⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4520,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1499,(R Z5508 u126 126),Z1499,Z1499⟩,⟨(R u43 Z2243 43),Z6374,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3094 124),(R Z7215 u24 24),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z1016,(R Z4714 u126 126),Z1016,Z1016⟩,⟨Z1626,Z5671,Z1626,Z1626⟩,⟨(R u113 Z2514 113),Z6646,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3432,(R Z7447 u40 40),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3767,(R Z7638 u24 24),(R u8 Z160 8)⟩,⟨Z1160,(R Z5303 u112 112),Z1160,Z1160⟩,⟨Z1888,(R Z5800 u126 126),Z1888,Z1888⟩,⟨Z2734,(R Z6872 u40 40),Z2734,Z2734⟩⟩,⟨⟨(R u26 Z469 26),Z4274,Z7772,(R u26 Z469 26)⟩,⟨Z1387,(R Z5423 u87 87),Z1387,Z1387⟩,⟨Z2087,Z6062,Z2087,Z2087⟩,⟨(R u128 Z2880 128),Z7032,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z767,Z4558,Z767,Z767⟩,⟨(R u26 Z1520 26),(R Z5538 u87 87),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2314 109),(R Z6456 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3153 u126 126),(R Z7242 u40 40),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1032,Z5210,Z1032,Z1032⟩,⟨(R u128 Z1666 128),(R (R Z5700 u112 112) u126 126),(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R u49 Z2531 49),(R Z6742 u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3496,Z7484,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3579,Z7535,(R u65 Z31 65)⟩,⟨Z1077,(R (R Z5233 u87 87) u126 126),Z1077,Z1077⟩,⟨Z1772,(R Z5730 u126 126),Z1772,Z1772⟩,⟨(R u113 Z2605 113),Z6801,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R Z7663 u24 24),(R u65 Z233 65)⟩,⟨Z1254,(R Z5330 u87 87),Z1254,Z1254⟩,⟨Z1972,(R Z5838 u112 112),Z1972,Z1972⟩,⟨(R Z2781 u126 126),Z6951,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4384 u87 87),(R Z7821 u40 40),(R (R u12 Z588 12) u16 16)⟩,⟨Z1412,Z5464,Z1412,Z1412⟩,⟨Z2202,Z6182,Z2202,Z2202⟩,⟨(R u26 Z2964 26),(R Z7116 u24 24),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R Z933 u90 90),Z4620,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1577,(R (R Z5564 u87 87) u126 126),Z1577,Z1577⟩,⟨(R u45 Z2337 45),(R Z6510 u40 40),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3250,Z7401,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,Z7578,(R u65 Z64 65)⟩,⟨Z1114,(R Z5263 u112 112),Z1114,Z1114⟩,⟨(R u107 Z1827 107),Z5755,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u124 Z2662 124),(R Z6826 u24 24),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z296 u72 72),Z3886,Z7695,(R Z296 u72 72)⟩,⟨(R u26 Z1312 26),Z5373,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z1991,(R Z5865 u112 112),Z1991,Z1991⟩,⟨Z2818,(R Z6974 u24 24),Z2818,Z2818⟩⟩,⟨⟨(R u109 Z660 109),Z4484,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1467,Z5490,Z1467,Z1467⟩,⟨(R u107 Z2230 107),Z6312,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3041 107),Z7189,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z989,(R Z4686 u126 126),Z989,Z989⟩,⟨Z1599,Z5653,Z1599,Z1599⟩,⟨(R u49 Z2490 49),Z6582,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3337,(R (R Z7428 u24 24) u40 40),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3715,Z7614,(R u65 Z118 65)⟩,⟨Z1136,(R Z5287 u112 112),Z1136,Z1136⟩,⟨Z1875,Z5775,Z1875,Z1875⟩,⟨(R u49 Z2688 49),Z6851,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4237,Z7737,(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u26 Z1328 26),Z5402,(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2034,(R Z6008 u40 40),Z2034,Z2034⟩,⟨Z2867,Z6997,Z2867,Z2867⟩⟩,⟨⟨(R u78 Z716 78),(R Z4533 u112 112),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1505,(R Z5525 u87 87),Z1505,Z1505⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z6404 u24 24),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u124 Z3098 124),(R Z7228 u24 24),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z1020,(R Z4732 u126 126),Z1020,Z1020⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5679,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),Z6674,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3437,Z7453,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3794,(R Z7643 u24 24),(R (R Z188 u72 72) u76 76)⟩,⟨Z1164,Z5309,Z1164,Z1164⟩,⟨(R u109 Z1918 109),Z5806,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2746,(R Z6905 u24 24),Z2746,Z2746⟩⟩,⟨⟨(R u78 Z503 78),Z4312,Z7779,(R u78 Z503 78)⟩,⟨Z1391,(R Z5427 u87 87),Z1391,Z1391⟩,⟨(R (R Z2101 u72 72) u112 112),Z6072,(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨(R u128 Z2884 128),(R Z7083 u24 24),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z830,Z4566,Z830,Z830⟩,⟨(R u26 Z1526 26),(R Z5543 u87 87),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u109 Z2319 109),(R Z6464 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3180 u64 64),Z7249,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1037,Z5214,Z1037,Z1037⟩,⟨(R u128 (R u80 Z1670 80) 128),(R Z5707 u126 126),(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u113 Z2551 113),Z6756,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3506,(R Z7501 u24 24),Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41474 ok41474)
