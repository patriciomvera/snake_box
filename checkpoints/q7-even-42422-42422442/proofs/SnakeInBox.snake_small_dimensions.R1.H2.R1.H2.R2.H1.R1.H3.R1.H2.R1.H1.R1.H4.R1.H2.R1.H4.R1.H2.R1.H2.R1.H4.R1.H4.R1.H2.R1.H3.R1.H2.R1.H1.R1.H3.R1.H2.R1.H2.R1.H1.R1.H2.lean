import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s27293 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 7084324427007554584600) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 9150593972437638709312) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 6493920523659648335884) (lf 1908841) (lf 1908841))) (node (node (lf 13490069641) (lf 89619862372368) (lf 13490069641) (lf 13490069641)) (node (lf 33538393350157) (lf 837769590141796380) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535523156041) (lf 1044957718492545036) (lf 44535523156041) (lf 44535523156041)) (node (lf 13577299093589848621104) (lf 8781505939988143390732) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 26939175837705) (lf 10939777070) (lf 26939175837705) (lf 26939175837705)) (node (lf 11289920813158002606098) (lf 8265069173412979130398) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1826967) (lf 1044951123033391140) (lf 1826967) (lf 1826967)) (node (lf 16376496348) (lf 97867272781874) (lf 16376496348) (lf 16376496348))) (node (node (lf 84628054252196339615170568) (lf 774698303697944592) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1423172670715281452) (lf 1008911876090232878) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1843297) (lf 127557509644348) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 882798990016872490) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3211625) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109418018) (lf 7379535382582227583000) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 99135754527527676485877768) (lf 1008922871206674508) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726091) (lf 738667308461096972) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 107212585287704) (lf 13624500363) (lf 13624500363)) (node (lf 130304007577741) (lf 116553870311452) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510223433) (lf 122605076447246) (lf 6510223433) (lf 6510223433)) (node (lf 16712114405) (lf 747675607495917582) (lf 16712114405) (lf 16712114405))) (node (node (lf 114910844559503) (lf 1116999922454822970) (lf 114910844559503) (lf 114910844559503)) (node (lf 134152365310100) (lf 94566456082476) (lf 134152365310100) (lf 134152365310100)) (node (lf 14564368537) (lf 1004399485335765034) (lf 14564368537) (lf 14564368537)) (node (lf 3187075) (lf 765702100364902436) (lf 3187075) (lf 3187075))) (node (node (lf 3959676955) (lf 7600833256674315042832) (lf 3959676955) (lf 3959676955)) (node (lf 34638576082975) (lf 1117015860944044078) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892581) (lf 6493884492663606050824) (lf 1892581) (lf 1892581)) (node (lf 3195187) (lf 1044931877552980016) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 10000375941) (lf 10000375941)) (node (lf 15637815433) (lf 8265069170114444247064) (lf 15637815433) (lf 15637815433)) (node (lf 5302214667) (lf 14965956668) (lf 5302214667) (lf 5302214667)) (node (lf 7449960527) (lf 7010528436916257636364) (lf 7449960527) (lf 7449960527))) (node (node (lf 774698310208405636) (lf 774708756708950046) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637770743847) (lf 7379472335485979164702) (lf 34637770743847) (lf 34637770743847)) (node (lf 1728707) (lf 116009618112550) (lf 1728707) (lf 1728707)) (node (lf 16577880247) (lf 882793497827508244) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403094675) (lf 954873085252239432) (lf 10403094675) (lf 10403094675)) (node (lf 1107986125593821334) (lf 8265006130714777223212) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810643) (lf 950357389721616432) (lf 1810643) (lf 1810643)) (node (lf 3162383) (lf 882795691481989156) (lf 3162383) (lf 3162383))) (node (node (lf 10551960982613777399830) (lf 8265006115321614434320) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 9150593966940080570422) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 7674584199774221926408) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 936853181466918972) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 107212047613968) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633913990596238000266) (lf 864785690750451740) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 61028331806735) (lf 1004384090159480844) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449976881) (lf 76969840934924) (lf 7449976881) (lf 7449976881))) (node (node (lf 113809185431691) (lf 864785697394393132) (lf 113809185431691) (lf 113809185431691)) (node (lf 4362477615) (lf 819742002056183838) (lf 4362477615) (lf 4362477615)) (node (lf 729159) (lf 127558315409512) (lf 729159) (lf 729159)) (node (lf 2056315) (lf 91270202982438) (lf 2056315) (lf 2056315))) (node (node (lf 3691192343) (lf 1008922871206674499) (lf 3691192343) (lf 3691192343)) (node (lf 67624059232307) (lf 1008900882987483180) (lf 67624059232307) (lf 67624059232307)) (node (lf 6510321741) (lf 122607492333618) (lf 6510321741) (lf 6510321741)) (node (lf 3440925) (lf 1044926379994873894) (lf 3440925) (lf 3440925))) (node (node (lf 123708011454623) (lf 9150593946049359642640) (lf 123708011454623) (lf 123708011454623)) (node (lf 565315) (lf 1008908579568877626) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 1071931485487333384) (lf 16443547845) (lf 16443547845)) (node (lf 3457357) (lf 8781587035567761784900) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 1315106069726666786) (lf 7822194189957278826520) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 13893181639) (lf 954873077803089992) (lf 13893181639) (lf 13893181639)) (node (lf 136904835915977) (lf 8781316788803793485836) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1006739467) (lf 774708756306296856) (lf 1006739467) (lf 1006739467)) (node (lf 59927477723173) (lf 102259682131996) (lf 59927477723173) (lf 59927477723173)) (node (lf 53331750412361) (lf 1071979316256817164) (lf 53331750412361) (lf 53331750412361)) (node (lf 8255332403) (lf 8781587004781436207116) (lf 8255332403) (lf 8255332403))) (node (node (lf 10035389090457605750796) (lf 927848737836482614) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12550824083) (lf 954849990877544478) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002143725928598) (lf 1071972720797663268) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 115457101795695841518534718) (lf 129753110380600) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88520954929289) (lf 1008885487810871312) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738356244527) (lf 1117002666804314158) (lf 35738356244527) (lf 35738356244527)) (node (lf 1013431976714764496) (lf 130856044576828) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3309863) (lf 1071950177185005610) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3244397) (lf 1409359877) (lf 1409359877)) (node (lf 12282290311) (lf 837753102030815256) (lf 12282290311) (lf 12282290311)) (node (lf 114912455598217) (lf 123153758814284) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943787) (lf 8560027917512914272268) (lf 16040943787) (lf 16040943787))) (node (node (lf 42333143932939) (lf 107214866432028) (lf 42333143932939) (lf 42333143932939)) (node (lf 1062946280693907596) (lf 1008919572671741980) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085573321) (lf 1071979316391034894) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712114389) (lf 7010564466812788293646) (lf 16712114389) (lf 16712114389))) (node (node (lf 97317584773261) (lf 107215269232704) (lf 97317584773261) (lf 97317584773261)) (node (lf 31339772796967) (lf 7600878308063751618604) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885001) (lf 116009885728810) (lf 16711885001) (lf 16711885001)) (node (lf 3318163) (lf 8707628904894762926116) (lf 3318163) (lf 3318163))) (node (node (lf 12550627475) (lf 819734300642885648) (lf 12550627475) (lf 12550627475)) (node (lf 69823216672815) (lf 9150422830154240180278) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876131) (lf 6272532570977943535624) (lf 1876131) (lf 1876131)) (node (lf 3178809) (lf 936845484885508144) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 13221666949) (lf 13221666949)) (node (lf 127555161342088) (lf 954846692342661144) (lf 127555161342088) (lf 127555161342088)) (node (lf 1053955576127045770) (lf 122606285029384) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8523735087) (lf 8707628891700623392780) (lf 8523735087) (lf 8523735087))) (node (node (lf 94567463469188) (lf 878307491057238046) (lf 94567463469188) (lf 94567463469188)) (node (lf 61027123585067) (lf 774706005782396958) (lf 61027123585067) (lf 61027123585067)) (node (lf 64327135043605) (lf 122607358967856) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440393785) (lf 1071944682177413140) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 46731190542357) (lf 116559171977292) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136281) (lf 9150485875051465343020) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827027) (lf 116010288382000) (lf 1827027) (lf 1827027)) (node (lf 3457297) (lf 1071946878650122276) (lf 3457297) (lf 3457297))) (node (node (lf 88521357615247) (lf 7600959357463881646096) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356228145) (lf 9150449853951027707962) (lf 35738356228145) (lf 35738356228145)) (node (lf 7315693637) (lf 765686707470549000) (lf 7315693637) (lf 7315693637)) (node (lf 3260741) (lf 936856480001851452) (lf 3260741) (lf 3260741)))) (node (node (node (lf 40133852209157) (lf 107212047761424) (lf 40133852209157) (lf 40133852209157)) (node (lf 33538393350187) (lf 954857684640038940) (lf 33538393350187) (lf 33538393350187)) (node (lf 100949364644900102929432590) (lf 1004393985764278284) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 909393) (lf 1098955282677432332) (lf 909393) (lf 909393))) (node (node (lf 7600770206283894702214) (lf 954870334929666092) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288702993) (lf 8264979101420431556638) (lf 3288702993) (lf 3288702993)) (node (lf 581655) (lf 130856044986478) (lf 581655) (lf 581655)) (node (lf 2056435) (lf 801734202898137130) (lf 2056435) (lf 2056435))) (node (node (lf 12282175639) (lf 116561319805012) (lf 12282175639) (lf 12282175639)) (node (lf 105015911211163) (lf 1008906378532012078) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241755165) (lf 14160461880) (lf 6241755165) (lf 6241755165)) (node (lf 3359007) (lf 6567833617236861780010) (lf 3359007) (lf 3359007))) (node (node (lf 123708011454609) (lf 864774695634042904) (lf 123708011454609) (lf 123708011454609)) (node (lf 1663171) (lf 9150485886046581620800) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 8707800026287440527368) (lf 7449944167) (lf 7449944167)) (lf 3408207)))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 1597573) (lf 1597573)) (node (lf 1417381) (lf 864774695634190360) (lf 1417381) (lf 1417381)) (node (lf 1646665) (lf 8265096218100487585864) (lf 1646665) (lf 1646665)) (node (lf 15638241481) (lf 87970325921804) (lf 15638241481) (lf 15638241481))) (node (node (lf 9597722763) (lf 878304192119652376) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292645) (lf 102263037575196) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412305) (lf 1004392886386851854) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 8781713105571002810380) (lf 2007157) (lf 2007157))) (node (node (lf 88520417992845) (lf 100066497904694) (lf 88520417992845) (lf 88520417992845)) (node (lf 8929061901273685835922) (lf 819749693805674540) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973385241) (lf 950356289538883622) (lf 5973385241) (lf 5973385241)) (node (lf 1040481) (lf 127554087092284) (lf 1040481) (lf 1040481))) (node (node (lf 972865490711134356) (lf 711647909048991760) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 35738356211743) (lf 136347495530542) (lf 35738356211743) (lf 35738356211743)) (node (lf 1013431976446263456) (lf 1071979319612260414) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244331) (lf 8781505956480817807402) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 2483134469) (lf 2483134469)) (node (lf 11208532105) (lf 864774699795087384) (lf 11208532105) (lf 11208532105)) (node (lf 8560262142083443769540) (lf 954876379156611150) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693645) (lf 6494001588452941152268) (lf 7315693645) (lf 7315693645))) (node (node (lf 42334217707533) (lf 113262784528412) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941189349391) (lf 116556688949276) (lf 26941189349391) (lf 26941189349391)) (node (lf 123159329751240) (lf 950356288330924052) (lf 123159329751240) (lf 123159329751240)) (node (lf 2023543) (lf 936826793187835918) (lf 2023543) (lf 2023543))) (node (node (lf 114909770817673) (lf 1008913531800387648) (lf 114909770817673) (lf 114909770817673)) (node (lf 93696104730989123407757334) (lf 7084387488397454164012) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761931) (lf 950373881993625642) (lf 761931) (lf 761931)) (node (lf 3227913) (lf 8560081973902582349860) (lf 3227913) (lf 3227913))) (node (node (lf 33537050976269) (lf 1008885487811018768) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115691405471) (lf 864791192469504054) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990891) (lf 7674512142180183867400) (lf 1990891) (lf 1990891)) (node (lf 3359035) (lf 1098975073886765104) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 90067113590792198824411146) (lf 774706000279355420) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928820162573) (lf 1004399483054063624) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407344877774) (lf 792710503989641228) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 25840603766799) (lf 927848736225869854) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026049777679) (lf 86866519244830) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974708232082422267924) (lf 14161281084) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121032761) (lf 792714902304587796) (lf 8121032761) (lf 8121032761))) (node (node (lf 14295408787) (lf 13087260748) (lf 14295408787) (lf 14295408787)) (node (lf 11511308769138242404376) (lf 94566456328236) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 2056403) (lf 1004410480854859824) (lf 2056403) (lf 2056403)) (node (lf 3195157) (lf 9003056033251550101540) (lf 3195157) (lf 3195157))) (node (node (lf 8191210140627843104910) (lf 1008885487811264528) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362575921) (lf 954865381221695546) (lf 4362575921) (lf 4362575921)) (node (lf 6778560549) (lf 7674638242969750470664) (lf 6778560549) (lf 6778560549)) (node (lf 3375433) (lf 1062963868517138492) (lf 3375433) (lf 3375433)))) (node (node (node (lf 9740205143286557491204) (lf 878307490117713936) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 24741897609229) (lf 100059182383132) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858267791) (lf 1004399483322499084) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315726385) (lf 1044912086343712780) (lf 7315726385) (lf 7315726385))) (node (node (lf 927828394254614662) (lf 107213927465004) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11879686289) (lf 9150449838557864919070) (lf 11879686289) (lf 11879686289)) (node (lf 1777863) (lf 950352990869733412) (lf 1777863) (lf 1777863)) (node (lf 16846250171) (lf 1044928582776586282) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282224791) (lf 123158389571680) (lf 12282224791) (lf 12282224791)) (node (lf 1126004372998078618) (lf 900822184887795758) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826911) (lf 127557509644344) (lf 1826911) (lf 1826911)) (node (lf 3490079) (lf 7674638261661448142890) (lf 3490079) (lf 3490079))) (node (node (lf 1008911880453079184) (lf 83571339657240) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 97926681079912863791333380) (lf 1116998268757835840) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 8781713103371979554824) (lf 16577798375) (lf 16577798375)) (lf 3375445)))) (node (node (node (node (lf 1204363) (lf 3260771) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 83571339804696) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 1117002667207360584) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742763) (lf 1062937482385784844) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403045515) (lf 954870333587488792) (lf 10403045515) (lf 10403045515)) (node (lf 130303739125925) (lf 1008916274136809500) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388905489) (lf 950356287928270862) (lf 44535388905489) (lf 44535388905489)) (node (lf 16712114419) (lf 936836692953399310) (lf 16712114419) (lf 16712114419))) (node (node (lf 97316511015049) (lf 927848738104918074) (lf 97316511015049) (lf 97316511015049)) (node (lf 16443023509) (lf 94563100639276) (lf 16443023509) (lf 16443023509)) (node (lf 8120901657) (lf 122606687060006) (lf 8120901657) (lf 8120901657)) (node (lf 991297) (lf 1071964474192019524) (lf 991297) (lf 991297))) (node (node (lf 1269787) (lf 774698303832293392) (lf 1269787) (lf 1269787)) (node (lf 69823350956063) (lf 113258154016814) (lf 69823350956063) (lf 69823350956063)) (node (lf 942183) (lf 1071984269629177960) (lf 942183) (lf 942183)) (node (lf 3178801) (lf 8781695107665167712298) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630814725) (lf 3195253) (lf 4630814725) (lf 4630814725)) (node (lf 15637733513) (lf 1008889885857775640) (lf 15637733513) (lf 15637733513)) (node (lf 8560262142083443769480) (lf 9150593983432754987092) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676909) (lf 6494019602851450667020) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017453136196747268) (lf 123158389325852) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 61026184060967) (lf 774706000413687838) (lf 61026184060967) (lf 61026184060967)) (node (lf 123159329702032) (lf 1062972117538930708) (lf 123159329702032) (lf 123159329702032)) (node (lf 113039213253971786519593014) (lf 8781505941087655018510) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 7674638247921714299016) (lf 107215269642304) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 135802505322663) (lf 7379562415175108132908) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007691) (lf 1062972119015325738) (lf 1007691) (lf 1007691)) (node (lf 3195149) (lf 1044925280483213348) (lf 3195149) (lf 3195149))) (node (node (lf 10478164998020038606860) (lf 819734305474789392) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 864796144299327646) (lf 7822347328837284118582) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1597603) (lf 936836692550746120) (lf 1597603) (lf 1597603)) (node (lf 3277117) (lf 129749620326456) (lf 3277117) (lf 3277117)))) (node (node (node (lf 11208302727) (lf 3473791) (lf 11208302727) (lf 11208302727)) (node (lf 102815948431499) (lf 86869874556956) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344827885064449117683724) (lf 1071972718918615048) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040902862) (lf 8560081960708442816524) (lf 16040902862) (lf 16040902862))) (node (node (lf 81605370651179753903570950) (lf 1116999920575774750) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 35737416622125) (lf 86869874688030) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834406036) (lf 116011631378500) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905708437720) (lf 90170691354660) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 954846693886673028) (lf 1117005970372755534) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638710399019) (lf 8265096202707324796972) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056347) (lf 1062972119417978928) (lf 2056347) (lf 2056347)) (node (lf 3424537) (lf 8707628905994274553894) (lf 3424537) (lf 3424537))) (node (node (lf 106113677910169) (lf 927820696531877904) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115624206496) (lf 8265096210403906191418) (lf 106115624206496) (lf 106115624206496)) (node (lf 15638241445) (lf 882780298319200264) (lf 15638241445) (lf 15638241445)) (node (lf 3244363) (lf 1099005860212703292) (lf 3244363) (lf 3244363)))) (node (node (node (lf 84122371432581) (lf 954852740864573456) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403964941) (lf 113254932529180) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125297806) (lf 1004407179904008204) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 860241) (lf 7231979437793722482700) (lf 860241) (lf 860241))) (node (node (lf 44531361898509) (lf 109964249595950) (lf 44531361898509) (lf 44531361898509)) (node (lf 1466419) (lf 1008893184392658974) (lf 1466419) (lf 1466419)) (node (lf 2023635) (lf 116009483075620) (lf 2023635) (lf 2023635)) (node (lf 16779215084) (lf 96767761121328) (lf 16779215084) (lf 16779215084))) (node (node (lf 31337759285257) (lf 6346364587667236257808) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222026781) (lf 1116994970222805038) (lf 35738222026781) (lf 35738222026781)) (node (lf 778271) (lf 122608297689148) (lf 778271) (lf 778271)) (node (lf 3227941) (lf 9002803834970951778346) (lf 3227941) (lf 3227941))) (node (node (lf 352291) (lf 9150296712871999160344) (lf 352291) (lf 352291)) (node (lf 954873085387358340) (lf 927847084810944576) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911047) (lf 639588116927201292) (lf 16040911047) (lf 16040911047)) (lf 3539285))))) (node (node (node (node (node (lf 90119) (lf 3391835) (lf 90119) (lf 90119)) (node (lf 1466531) (lf 7379472332187444281368) (lf 1466531) (lf 1466531)) (node (lf 5302198343) (lf 1008911878103760960) (lf 5302198343) (lf 5302198343)) (node (lf 7047258185) (lf 6567707499954620760076) (lf 7047258185) (lf 7047258185))) (node (node (lf 13490135177) (lf 107212048416784) (lf 13490135177) (lf 13490135177)) (node (lf 59927477755949) (lf 1008906378532012060) (lf 59927477755949) (lf 59927477755949)) (node (lf 53331750412365) (lf 1062965519932293132) (lf 53331750412365) (lf 53331750412365)) (node (lf 1990771) (lf 8707745985290935238668) (lf 1990771) (lf 1990771))) (node (node (lf 44531361882121) (lf 13087260718) (lf 44531361882121) (lf 44531361882121)) (node (lf 12550856883) (lf 927828393113272350) (lf 12550856883) (lf 12550856883)) (node (lf 2023623) (lf 1044957720103157796) (lf 2023623) (lf 2023623)) (node (lf 8523833455) (lf 10737909816) (lf 8523833455) (lf 8523833455))) (node (node (lf 10330573028832560988168) (lf 79167924437008) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1423172670715166748) (lf 1116998268757737518) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 12986944728738600517712) (lf 127558314950716) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211559) (lf 936842186350624810) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 7822257240352062128152) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99135754527527676485861384) (lf 1117009263874179148) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726059) (lf 738667308729532428) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 107212987154460) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 123151745384476) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 1004407180038225934) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712114389) (lf 7010510423617259749390) (lf 16712114389) (lf 16712114389))) (node (node (lf 88520417976457) (lf 102265521160250) (lf 88520417976457) (lf 88520417976457)) (node (lf 134152365310100) (lf 7084369473998944649260) (lf 134152365310100) (lf 134152365310100)) (node (lf 15101272265) (lf 950357389318963242) (lf 15101272265) (lf 15101272265)) (node (lf 3219847) (lf 765702100633337892) (lf 3219847) (lf 3219847))) (node (node (lf 10671579283) (lf 8264916043329066860560) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705583) (lf 123153758814254) (lf 69823216705583) (lf 69823216705583)) (node (lf 1925349) (lf 630578718649188360) (lf 1925349) (lf 1925349)) (node (lf 3227955) (lf 1098975073886732336) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 11074117765) (lf 11074117765)) (node (lf 96768164659336) (lf 927825094578389016) (lf 96768164659336) (lf 96768164659336)) (node (lf 99740291179273090748661770) (lf 1004379691844468744) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523735143) (lf 7231889365801174908940) (lf 8523735143) (lf 8523735143))) (node (node (lf 79174300680324) (lf 878296495940796446) (lf 79174300680324) (lf 79174300680324)) (node (lf 25841409253391) (lf 774706002426953758) (lf 25841409253391) (lf 25841409253391)) (node (lf 1990867) (lf 122606687879206) (lf 1990867) (lf 1990867)) (node (lf 16577781943) (lf 936836693356052500) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 1117002671837872200) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220062870) (lf 9150449846254446313516) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810635) (lf 1004400585250062384) (lf 1810635) (lf 1810635)) (node (lf 3293455) (lf 936838887815741476) (lf 3293455) (lf 3293455))) (node (node (lf 10551960982613777399822) (lf 9150449830861283524624) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356260921) (lf 1008906380545622070) (lf 35738356260921) (lf 35738356260921)) (node (lf 7047258181) (lf 747672308961034248) (lf 7047258181) (lf 7047258181)) (node (lf 3178821) (lf 1044939574134423612) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 878288798419763216) (lf 1122313) (lf 1122313)) (node (lf 1053944578863022218) (lf 900814488306286620) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100949364644900102929465414) (lf 116009215295500) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 909417) (lf 1044912086343680012) (lf 909417) (lf 909417))) (node (node (lf 113809185431687) (lf 864785690951942188) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288719377) (lf 7084387480700872769566) (lf 3288719377) (lf 3288719377)) (node (lf 729111) (lf 129756533358700) (lf 729111) (lf 729111)) (node (lf 8523833459) (lf 91270203015206) (lf 8523833459) (lf 8523833459))) (node (node (lf 3691241495) (lf 1008922877850550356) (lf 3691241495) (lf 3691241495)) (node (lf 94905178124558541550600218) (lf 1116987274044571692) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321693) (lf 116010422599730) (lf 6510321693) (lf 6510321693)) (node (lf 3473693) (lf 1062940778772791334) (lf 3473693) (lf 3473693))) (node (node (lf 106113677861009) (lf 1008885489824694288) (lf 106113677861009) (lf 106113677861009)) (node (lf 581699) (lf 1116994970625966138) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 7674701293364533772296) (lf 16443547813) (lf 16443547813)) (node (lf 3490125) (lf 9002947964452679057476) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 10773348923200854310916) (lf 8264916047727113371672) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503794375) (lf 1008916274136842312) (lf 15503794375) (lf 15503794375)) (node (lf 16712016103) (lf 738678309214519308) (lf 16712016103) (lf 16712016103))) (node (node (lf 2885787659) (lf 878296495538143256) (lf 2885787659) (lf 2885787659)) (node (lf 59926403915789) (lf 927843783054671900) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465225) (lf 1098994316951322636) (lf 5436465225) (lf 5436465225)) (node (lf 16443662515) (lf 8707908114877520871436) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389090457605750792) (lf 954870335600754742) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16308986035) (lf 9150593953745941037086) (lf 16308986035) (lf 16308986035)) (node (lf 6510288981) (lf 1071979317867429924) (lf 6510288981) (lf 6510288981)) (node (lf 1040505) (lf 134151156957240) (lf 1040505) (lf 1040505))) (node (node (lf 88520954912905) (lf 1116971880478375952) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738356244511) (lf 109959619084334) (lf 35738356244511) (lf 35738356244511)) (node (lf 8302034753247350751392) (lf 130856849883196) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326247) (lf 1098971775351881770) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3342701) (lf 2483101701) (lf 2483101701)) (node (lf 15503646887) (lf 7822284261949826400280) (lf 15503646887) (lf 15503646887)) (node (lf 128106595131529) (lf 136347898544204) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250155) (lf 8707601870102859120652) (lf 16846250155) (lf 16846250155))) (node (node (lf 15944059559941) (lf 107215269134364) (lf 15944059559941) (lf 15944059559941)) (node (lf 1062944631225090188) (lf 113258154016796) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912858284177) (lf 116009215361044) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443547861) (lf 855761998687174670) (lf 16443547861) (lf 16443547861))) (node (node (lf 114909770817677) (lf 927848738507571264) (lf 114909770817677) (lf 114909770817677)) (node (lf 34638441930791) (lf 8264961094718503436332) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564270233) (lf 950363986388828202) (lf 14564270233) (lf 14564270233)) (node (lf 3350935) (lf 8781415881189735350308) (lf 3350935) (lf 3350935))) (node (node (lf 12550627467) (lf 837748699420803088) (lf 12550627467) (lf 12550627467)) (node (lf 69823216672799) (lf 837769594705231926) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925351) (lf 639585917903945736) (lf 1925351) (lf 1925351)) (node (lf 3211577) (lf 1044931877553012784) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 127555161325704) (lf 9150593950447406153752) (lf 127555161325704) (lf 127555161325704)) (node (lf 42336231399437) (lf 1004392885984198664) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 8781415867995595816972) (lf 7449731119) (lf 7449731119))) (node (node (lf 94567664820356) (lf 900827138461597726) (lf 94567664820356) (lf 94567664820356)) (node (lf 61026049810447) (lf 819741997224280094) (lf 61026049810447) (lf 61026049810447)) (node (lf 102762974726248130400632900) (lf 122607493185586) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121131113) (lf 6494019607249497178132) (lf 8121131113) (lf 8121131113))) (node (node (lf 10182728842672787832836) (lf 116561319460940) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524816023577) (lf 900814491930394668) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056415) (lf 122607358148656) (lf 2056415) (lf 2056415)) (node (lf 3522833) (lf 8707718976887310499876) (lf 3522833) (lf 3522833))) (node (node (lf 105014166282383) (lf 8265042144118633463824) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592313) (lf 864793391492759610) (lf 4362592313) (lf 4362592313)) (node (lf 7315693605) (lf 7674611221371986198536) (lf 7315693605) (lf 7315693605)) (node (lf 3293509) (lf 1044942872669356092) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40133852274697) (lf 878301992559493136) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055131661) (lf 1008900880973791260) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644899552838074382) (lf 950352989259120652) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 909361) (lf 855760899175579660) (lf 909361) (lf 909361))) (node (node (lf 927820697673220230) (lf 1008900885470511148) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4362477585) (lf 9150422816960100646942) (lf 4362477585) (lf 4362477585)) (node (lf 103367511432038938879508502) (lf 130856850292846) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2056427) (lf 93469226237994) (lf 2056427) (lf 2056427))) (node (node (lf 10671546515) (lf 1117015863829921888) (lf 10671546515) (lf 10671546515)) (node (lf 138001528610987) (lf 1116992771199516718) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101305045) (lf 14965768248) (lf 15101305045) (lf 15101305045)) (node (lf 3408159) (lf 792726996664057898) (lf 3408159) (lf 3408159))) (node (node (lf 864779649745617040) (lf 83567984214040) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1613893) (lf 900825487046672448) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 8781587002582412951560) (lf 7047274535) (lf 7047274535)) (lf 3440975)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 1351813) (lf 954846689523777560) (lf 1351813) (lf 1351813)) (node (lf 57729259987013) (lf 9150539933640156676168) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016073) (lf 87970325954572) (lf 16712016073) (lf 16712016073))) (node (node (lf 10403029131) (lf 878307490654584856) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292621) (lf 1008911876090232860) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465169) (lf 1004393985898496014) (lf 5436465169) (lf 5436465169)) (node (lf 66528306159701) (lf 720657313769357326) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 97316511015053) (lf 107214598553654) (lf 97316511015053) (lf 97316511015053)) (node (lf 12013838485) (lf 837764092583591980) (lf 12013838485) (lf 12013838485)) (node (lf 6510288921) (lf 1004399485067329574) (lf 6510288921) (lf 6510288921)) (node (lf 1040449) (lf 129753110380604) (lf 1040449) (lf 1040449))) (node (node (lf 972861642219094152) (lf 6715326490739862650896) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823350956087) (lf 8456339502) (lf 69823350956087) (lf 69823350956087)) (node (lf 843877) (lf 1062972120760156228) (lf 843877) (lf 843877)) (node (lf 3375405) (lf 8707746001783609655338) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 15637733541) (lf 900803496814116888) (lf 15637733541) (lf 15637733541)) (node (lf 7969930299079227113608) (lf 9150593980134220103758) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315497005) (lf 747674507984289804) (lf 7315497005) (lf 7315497005))) (node (node (lf 42334217805837) (lf 116559171977244) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026184060971) (lf 1117015860944044060) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912791167120) (lf 1004399483859370004) (lf 114912791167120) (lf 114912791167120)) (node (lf 8523817079) (lf 1044913185855340558) (lf 8523817079) (lf 8523817079))) (node (node (lf 114910844559497) (lf 1116998271643877440) (lf 114910844559497) (lf 114910844559497)) (node (lf 105015642841255) (lf 8264979109117012951084) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007709) (lf 1044951123436044330) (lf 1007709) (lf 1007709)) (node (lf 3293449) (lf 8707655926492527198244) (lf 3293449) (lf 3293449))) (node (node (lf 10478020865789331144716) (lf 1116971880478523408) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115691372703) (lf 900819989488533558) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925315) (lf 765699906710355976) (lf 1925315) (lf 1925315)) (node (lf 3391803) (lf 9003056039848619868208) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (node (lf 90068884532267570048622626) (lf 86866519113756) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 59928551661581) (lf 116007604027400) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040935654) (lf 792710504258076684) (lf 16040935654) (lf 16040935654))) (node (node (lf 43432789811215) (lf 954852741804097566) (lf 43432789811215) (lf 43432789811215)) (node (lf 61027123585039) (lf 927828389891784734) (lf 61027123585039) (lf 61027123585039)) (node (lf 134704470204565) (lf 14966587452) (lf 134704470204565) (lf 134704470204565)) (node (lf 113643491687329514818043960) (lf 7674638249566820237332) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10268876933) (lf 954876381639639118) (lf 10268876933) (lf 10268876933)) (node (lf 1405189058732695576) (lf 8265069181109560524844) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1728667) (lf 1004417077924724784) (lf 1728667) (lf 1728667)) (node (lf 3293461) (lf 8781713118765142343716) (lf 3293461) (lf 3293461))) (node (node (lf 8191210140627843072142) (lf 1116971880478769168) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362543153) (lf 102263037722682) (lf 4362543153) (lf 4362543153)) (node (lf 15906709733) (lf 7674647250169005228040) (lf 15906709733) (lf 15906709733)) (node (lf 3408201) (lf 1071971067906097212) (lf 3408201) (lf 3408201)))) (node (node (node (lf 84122371432583) (lf 89619861962768) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403964965) (lf 102258474074140) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405666967695) (lf 116007872462860) (lf 131405666967695) (lf 131405666967695)) (node (lf 893009) (lf 1062926485121630220) (lf 893009) (lf 893009))) (node (node (lf 1187857) (lf 100060054863918) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 864777998329970718) (lf 106114751766673) (lf 106114751766673)) (node (lf 2023641) (lf 1004396186398179364) (lf 2023641) (lf 2023641)) (node (lf 16846332141) (lf 1062942981286101034) (lf 16846332141) (lf 16846332141))) (node (node (lf 12282159239) (lf 136350381621368) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998013082) (lf 927843783054671918) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 794719) (lf 129756532932664) (lf 794719) (lf 794719)) (node (lf 3522847) (lf 8560081977201117233194) (lf 3522847) (lf 3522847))) (node (node (lf 1008911880453030032) (lf 6346391613663047041048) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 97926681115941660810297348) (lf 105561572606016) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 6051171644292049518604) (lf 15638257863) (lf 15638257863)) (lf 3391829)))) (node (node (node (node (lf 1335435) (lf 3309923) (lf 1335435) (lf 1335435)) (node (lf 30239724199943) (lf 6863008534118911098904) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259970569) (lf 954876376337989708) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 1071944681640542220) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476787339) (lf 1008913529116033048) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 1117002666804314140) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223437) (lf 1004399483456716814) (lf 6510223437) (lf 6510223437)) (node (lf 16712114419) (lf 1071944681774759950) (lf 16712114419) (lf 16712114419))) (node (node (lf 114908697059465) (lf 954865386523361338) (lf 114908697059465) (lf 114908697059465)) (node (lf 11946721428) (lf 927836086473179180) (lf 11946721428) (lf 11946721428)) (node (lf 15101272277) (lf 1004407181648838694) (lf 15101272277) (lf 15101272277)) (node (lf 8120967233) (lf 1044949473497514064) (lf 8120967233) (lf 8120967233))) (node (node (lf 2080612379) (lf 6715389541134645952528) (lf 2080612379) (lf 2080612379)) (node (lf 34638576148527) (lf 1008922871206674478) (lf 34638576148527) (lf 34638576148527)) (node (lf 942187) (lf 1071986468652433516) (lf 942187) (lf 942187)) (node (lf 3211569) (lf 8781713122063677227050) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9463472261) (lf 3277173) (lf 9463472261) (lf 9463472261)) (node (lf 11879620745) (lf 1116976278525280280) (lf 11879620745) (lf 11879620745)) (node (lf 8560262142083443753096) (lf 1008922873220038740) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 130307833233580) (lf 6567806579146423091212) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 81000834017453136398098436) (lf 136352529055772) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 34637904994319) (lf 6715389548831227346974) (lf 34637904994319) (lf 34637904994319)) (node (lf 696403) (lf 1071972719723921428) (lf 696403) (lf 696403)) (node (lf 16712130803) (lf 765699907515662356) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 109964249628744) (lf 3422724115) (lf 3422724115)) (node (lf 855784546461073558) (lf 864785691555921964) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 614427) (lf 1071972721200316458) (lf 614427) (lf 614427)) (node (lf 3244301) (lf 1062939679261130788) (lf 3244301) (lf 3244301))) (node (node (lf 10478164998020038557708) (lf 837748700628860944) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 105565935583390) (lf 927841587252805686) (lf 105565935583390) (lf 105565935583390)) (node (lf 8929278100447367282850) (lf 1044923083607834632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 130849266171960) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3506559) (lf 10134610055) (lf 10134610055)) (node (lf 837764100167843978) (lf 94561087356956) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100344827939109294114947084) (lf 1071979315988381704) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407344877774) (lf 8707655913298387664908) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 81605370723237347941498886) (lf 89620801896478) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189365777) (lf 6863008537417445982238) (lf 26941189365777) (lf 26941189365777)) (node (lf 9002984002601856041108) (lf 114359947386960) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521933528) (lf 90170691387428) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1237015) (lf 113262784921678) (lf 1237015) (lf 1237015)) (node (lf 67624193466427) (lf 9150539918246993887276) (lf 67624193466427) (lf 67624193466427)) (node (lf 9224371956932425629850) (lf 1071972721602969648) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522841) (lf 792724797909237798) (lf 3522841) (lf 3522841))) (node (node (lf 123705863954585) (lf 8265096187314162008080) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953567408) (lf 9150539925943575281722) (lf 12953567408) (lf 12953567408)) (node (lf 16443613413) (lf 936823494652952584) (lf 16443613413) (lf 16443613413)) (node (lf 3375437) (lf 1071986461069115452) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9731907717) (lf 954870333050617872) (lf 9731907717) (lf 9731907717)) (node (lf 33538393350181) (lf 123151745138716) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781650092566125265038) (lf 950367282910494732) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 860209) (lf 7674701295563557027852) (lf 860209) (lf 860209))) (node (node (lf 26939175854089) (lf 123156241842222) (lf 26939175854089) (lf 26939175854089)) (node (lf 63225878437907) (lf 1116979577060163614) (lf 63225878437907) (lf 63225878437907)) (node (lf 1728663) (lf 122606552842276) (lf 1728663) (lf 1728663)) (node (lf 16779215068) (lf 96767761154096) (lf 16779215068) (lf 16779215068))) (node (node (lf 10330428896601853558792) (lf 684626313297985552) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064438813) (lf 102263037575214) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843423) (lf 116011630624828) (lf 1843423) (lf 1843423)) (node (lf 3260709) (lf 93462515351594) (lf 3260709) (lf 3260709))) (node (node (lf 417827) (lf 711652312464211992) (lf 417827) (lf 417827)) (node (lf 1026930679425286276) (lf 8265096213702441074752) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 8707502790911056789516) (lf 16040911015) (lf 16040911015)) (lf 3359063))))) (node (node (node (node (node (lf 155655) (lf 3473755) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 774702703892070424) (lf 1351717) (lf 1351717)) (node (lf 6912811079) (lf 1116998269160849472) (lf 6912811079) (lf 6912811079)) (node (lf 8121032777) (lf 666609714691473420) (lf 8121032777) (lf 8121032777))) (node (node (lf 7379382255801213173892) (lf 107212584484888) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416781) (lf 1116992771199516700) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465229) (lf 1062972117002059788) (lf 5436465229) (lf 5436465229)) (node (lf 7852679219) (lf 8560226075896518934540) (lf 7852679219) (lf 7852679219))) (node (node (lf 44533509398537) (lf 878307492667850806) (lf 44533509398537) (lf 44533509398537)) (node (lf 12282388627) (lf 8265096195010743402526) (lf 12282388627) (lf 12282388627)) (node (lf 1630359) (lf 1062965521542905892) (lf 1630359) (lf 1630359)) (node (lf 8523833407) (lf 114359947362360) (lf 8523833407) (lf 8523833407))) (node (node (lf 10330573028832560971784) (lf 837748699420655632) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564735) (lf 105561572507694) (lf 1564735) (lf 1564735)) (node (lf 123709890896033) (lf 129756532932668) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227943) (lf 1044928579018129450) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3342697) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 8264979098121896673304) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107132035271) (lf 116556688949324) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846282987) (lf 7010501415318493364236) (lf 16846282987) (lf 16846282987))) (node (node (lf 1155085) (lf 100066497314844) (lf 1155085) (lf 1155085)) (node (lf 792728653582860428) (lf 136347495530524) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436416017) (lf 1062972117136277518) (lf 5436416017) (lf 5436416017)) (node (lf 2040053) (lf 765690006005432334) (lf 2040053) (lf 2040053))) (node (node (lf 97316510998665) (lf 107214866989114) (lf 97316510998665) (lf 97316510998665)) (node (lf 16375906452) (lf 7379517379178834346028) (lf 16375906452) (lf 16375906452)) (node (lf 16711950553) (lf 116009885696042) (lf 16711950553) (lf 16711950553)) (node (lf 3252619) (lf 7674611236765148987428) (lf 3252619) (lf 3252619))) (node (node (lf 10671579275) (lf 9150359758868735950864) (lf 10671579275) (lf 10671579275)) (node (lf 69823216705567) (lf 136347898544174) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990885) (lf 7674476113383164837896) (lf 1990885) (lf 1990885)) (node (lf 3359031) (lf 855780690384879664) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 13221601413) (lf 13221601413)) (node (lf 127555161342116) (lf 8265096191712208519192) (lf 127555161342116) (lf 127555161342116)) (node (lf 15772278987) (lf 1004380791356112904) (lf 15772278987) (lf 15772278987)) (node (lf 7449927759) (lf 7674611223571009454092) (lf 7449927759) (lf 7449927759))) (node (node (lf 774698310208405636) (lf 107212987285534) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61026049810471) (lf 8264916051025648255006) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728659) (lf 116009886548010) (lf 1728659) (lf 1728659)) (node (lf 1117028513516142774) (lf 1044923084413141012) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 7748434236364146507923) (lf 109964250038344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 864785694911365164) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056413) (lf 116010288349232) (lf 2056413) (lf 2056413)) (node (lf 3375377) (lf 1044925280483246116) (lf 3375377) (lf 3375377))) (node (node (lf 10551960982613777367054) (lf 864770301748576272) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356260913) (lf 1116992771602710582) (lf 35738356260913) (lf 35738356260913)) (node (lf 7047258149) (lf 7674593206973476683784) (lf 7047258149) (lf 7047258149)) (node (lf 3195205) (lf 1062953972912341052) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13745036271623) (lf 774708755769425936) (lf 13745036271623) (lf 13745036271623)) (node (lf 1417261) (lf 94563100622876) (lf 1417261) (lf 1417261)) (node (lf 100948774286038799349235726) (lf 122606285062156) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449944145) (lf 1062926485121597452) (lf 7449944145) (lf 7449944145))) (node (node (lf 113810124972175) (lf 878307491996762156) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416605713) (lf 7379535385880762466334) (lf 35737416605713) (lf 35737416605713)) (node (lf 680007) (lf 129757338665068) (lf 680007) (lf 680007)) (node (lf 8523833451) (lf 1071947981517602854) (lf 8523833451) (lf 8523833451))) (node (node (lf 10268893331) (lf 1117009268907638868) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124557991190806554) (lf 837769590141796398) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6241820749) (lf 122607492366386) (lf 6241820749) (lf 6241820749)) (node (lf 3490077) (lf 1071947978161750054) (lf 3490077) (lf 3490077))) (node (node (lf 123705863905425) (lf 1116971880881782800) (lf 123705863905425) (lf 123705863905425)) (node (lf 1614019) (lf 900825483691229248) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 7674728314962298044424) (lf 15369543845) (lf 15369543845)) (node (lf 3539277) (lf 8781713136357328388164) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 1315106069256880132) (lf 9150359763266782461976) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15503843527) (lf 109959619117128) (lf 15503843527) (lf 15503843527)) (node (lf 15638257865) (lf 765699906978791436) (lf 15638257865) (lf 15638257865))) (node (node (lf 5033271307) (lf 107212584632344) (lf 5033271307) (lf 5033271307)) (node (lf 59927477723149) (lf 1008908577555300380) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535523123217) (lf 1099000914021089292) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880243) (lf 8781695091172493295628) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389090457605734408) (lf 1008913531129298998) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16308920467) (lf 1008893186406088734) (lf 16308920467) (lf 16308920467)) (node (lf 5973385289) (lf 950352991003951142) (lf 5973385289) (lf 5973385289)) (node (lf 8523817057) (lf 107762877497404) (lf 8523817057) (lf 8523817057))) (node (node (lf 119307817394313) (lf 79173293146128) (lf 119307817394313) (lf 119307817394313)) (node (lf 69823350956091) (lf 116553870311470) (lf 69823350956091) (lf 69823350956091)) (node (lf 1013431976714764448) (lf 134154579509308) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162411) (lf 8560145027595900534826) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 8265006119719660945432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668971721) (lf 8265096221399022469198) (lf 128107668971721) (lf 128107668971721)) (node (lf 15772246187) (lf 8781388846397831544844) (lf 15772246187) (lf 15772246187))) (node (node (lf 24740957921293) (lf 109964249595932) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062946280693858444) (lf 1008922871206674460) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085573265) (lf 950349691261059092) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007269) (lf 855761998687207438) (lf 2007269) (lf 2007269))) (node (node (lf 114910844559501) (lf 954870336271843392) (lf 114910844559501) (lf 114910844559501)) (node (lf 65425170178103) (lf 9150404810258172526636) (lf 65425170178103) (lf 65425170178103)) (node (lf 16711884953) (lf 1004407181917274154) (lf 16711884953) (lf 16711884953)) (node (lf 3547567) (lf 792723698397610020) (lf 3547567) (lf 3547567))) (node (node (lf 837756402512576650) (lf 864770297587679248) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216607263) (lf 8265006136212335362102) (lf 69823216607263) (lf 69823216607263)) (node (lf 1990887) (lf 7674485120582419595272) (lf 1990887) (lf 1990887)) (node (lf 3277113) (lf 1062946276330930224) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 1008889887871205400) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 950352988990685192) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438324271) (lf 9002776796880513089548) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1171471) (lf 107212987531294) (lf 1171471) (lf 1171471)) (node (lf 34637770711055) (lf 837756396002197534) (lf 34637770711055) (lf 34637770711055)) (node (lf 102762089264516544363790356) (lf 14161281080) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121131065) (lf 765693304540315668) (lf 8121131065) (lf 8121131065))) (node (node (lf 10182981046450943836164) (lf 123158389325900) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1405158271937331224) (lf 1008900880974053420) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1826971) (lf 1004407182319927344) (lf 1826971) (lf 1826971)) (node (lf 3391763) (lf 8707800041680603316260) (lf 3391763) (lf 3391763))) (node (node (lf 8191075032088930599054) (lf 900799098767605776) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738222010417) (lf 7822320309438543102010) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852564549) (lf 8707628889501600137224) (lf 7852564549) (lf 7852564549)) (node (lf 3227975) (lf 1062957271447273532) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9739988966106397196292) (lf 878304191582781456) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 59926672416811) (lf 1116987273641295900) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912858300559) (lf 1004396184787566604) (lf 114912858300559) (lf 114912858300559)) (node (lf 893033) (lf 882782497342455820) (lf 893033) (lf 893033))) (node (node (lf 927828394321764490) (lf 1008913530458210348) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11215908654132681342992) (lf 837756400565698590) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1777875) (lf 134154579869812) (lf 1777875) (lf 1777875)) (node (lf 2056379) (lf 93469226270762) (lf 2056379) (lf 2056379))) (node (node (lf 12282159251) (lf 1117015865977405536) (lf 12282159251) (lf 12282159251)) (node (lf 855786745484361882) (lf 100064014286894) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843421) (lf 116011227922488) (lf 1843421) (lf 1843421)) (node (lf 3440927) (lf 792726996932493354) (lf 3440927) (lf 3440927))) (node (node (lf 1008894837821472912) (lf 1008889885857382424) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 46734412161093) (lf 954868679756578880) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 9002947931467330224136) (lf 7449927719) (lf 7449927719)) (lf 3457359)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (node (lf 1876133) (lf 1008889885857529880) (lf 1876133) (lf 1876133)) (node (lf 40136939708425) (lf 954873080621727816) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 936836692819181580) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11476770955) (lf 107212584878104) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577771) (lf 1116998268757737500) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750395977) (lf 950352989393338382) (lf 53331750395977) (lf 53331750395977)) (node (lf 1675405039932162148) (lf 87970460139534) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 114908697059469) (lf 878307492936286266) (lf 114908697059469) (lf 114908697059469)) (node (lf 16443138213) (lf 864785690750468140) (lf 16443138213) (lf 16443138213)) (node (lf 8120901705) (lf 116009617260582) (lf 8120901705) (lf 8120901705)) (node (lf 8523620417) (lf 130852622024764) (lf 8523620417) (lf 8523620417))) (node (node (lf 972865490711134344) (lf 9150296708473952649232) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 35738356146207) (lf 954876376337989678) (lf 35738356146207) (lf 35738356146207)) (node (lf 876645) (lf 1071979320820219984) (lf 876645) (lf 876645)) (node (lf 3506477) (lf 8707800044979138199594) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2483200005) (lf 3506545) (lf 2483200005) (lf 2483200005)) (node (lf 11879637129) (lf 927825091357147160) (lf 11879637129) (lf 11879637129)) (node (lf 8560226109437932765320) (lf 1008919574685155406) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429720636300764741676) (lf 8707610877302113878028) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 80999653353768227677749252) (lf 116561319460892) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34637904994343) (lf 123153758814236) (lf 34637904994343) (lf 34637904994343)) (node (lf 123159329751184) (lf 116008409301012) (lf 123159329751184) (lf 123159329751184)) (node (lf 8121147447) (lf 1062927584633257998) (lf 8121147447) (lf 8121147447))) (node (node (lf 114910844690577) (lf 1116999922857476160) (lf 114910844690577) (lf 114910844690577)) (node (lf 105015642841239) (lf 9150422824656682041388) (lf 105015642841239) (lf 105015642841239)) (node (lf 761883) (lf 1044957720505810986) (lf 761883) (lf 761883)) (node (lf 3326217) (lf 8781442902787499622436) (lf 3326217) (lf 3326217))) (node (node (lf 10478164980977407000588) (lf 79173293293584) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015911309471) (lf 954863182198439990) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925283) (lf 87970057486344) (lf 1925283) (lf 1925283)) (node (lf 3178813) (lf 114354578489400) (lf 3178813) (lf 3178813)))) (node (node (node (lf 2617368583) (lf 3408255) (lf 2617368583) (lf 2617368583)) (node (lf 90068884478223274941366282) (lf 1008893184392282140) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947140) (lf 950373879711924232) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407344877774) (lf 7231916387398939181068) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 43433863553039) (lf 954870333990141982) (lf 43433863553039) (lf 43433863553039)) (node (lf 91277957943850287122169870) (lf 1008893184392413214) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9003002018649834406084) (lf 116011228725310) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521933528) (lf 8707908119275567382548) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14295441557) (lf 954876383787122766) (lf 14295441557) (lf 14295441557)) (node (lf 1531963) (lf 9150512896649229615148) (lf 1531963) (lf 1531963)) (node (lf 2056395) (lf 1044957720908464176) (lf 2056395) (lf 2056395)) (node (lf 3375385) (lf 6494019617145101828134) (lf 3375385) (lf 3375385))) (node (node (lf 8191210140077751713934) (lf 79173293539344) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806208975238779568176) (lf 7822347331036307374138) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443580645) (lf 936823494652919816) (lf 16443580645) (lf 16443580645)) (node (lf 3424585) (lf 1062977062656868412) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9731907719) (lf 107212048007184) (lf 9731907719) (lf 9731907719)) (node (lf 33538124898317) (lf 105557411610652) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092566125297862) (lf 122604942229516) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 892977) (lf 1071933684510588940) (lf 892977) (lf 892977))) (node (node (lf 9346855575561) (lf 107214866432046) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953460881) (lf 900806795349000222) (lf 12953460881) (lf 12953460881)) (node (lf 1777815) (lf 1004399484933111844) (lf 1777815) (lf 1777815)) (node (lf 16443613405) (lf 1071950180540858410) (lf 16443613405) (lf 16443613405))) (node (node (lf 1253401) (lf 136352529105016) (lf 1253401) (lf 1253401)) (node (lf 1126002723126591642) (lf 954865381221548078) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778319) (lf 130856849883192) (lf 778319) (lf 778319)) (node (lf 3178789) (lf 8707655929791062081578) (lf 3178789) (lf 3178789))) (node (node (lf 303139) (lf 7822131139562495524888) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 8265069192104676802624) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 6272532573176966791180) (lf 15638257831) (lf 15638257831)) (lf 3424597)))) (node (node (node (node (lf 1597579) (lf 3342691) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 819738703521300504) (lf 56628540203047) (lf 56628540203047)) (node (lf 99135754527527676485877828) (lf 1008919572671742028) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040960235) (lf 6272631652368769122316) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 1116999920173121560) (lf 13624270987) (lf 13624270987)) (node (lf 97318390243469) (lf 109959619084316) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395921) (lf 116008006647822) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662549) (lf 738668408241160206) (lf 16443662549) (lf 16443662549))) (node (node (lf 97317584773263) (lf 954870335869190202) (lf 97317584773263) (lf 97317584773263)) (node (lf 16376021156) (lf 1008900880973807660) (lf 16376021156) (lf 16376021156)) (node (lf 14564368585) (lf 1071979318001647654) (lf 14564368585) (lf 14564368585)) (node (lf 794689) (lf 747687702123823140) (lf 794689) (lf 794689))) (node (node (lf 3959660571) (lf 7084324422609508073488) (lf 3959660571) (lf 3959660571)) (node (lf 34638576148511) (lf 1117009263874179118) (lf 34638576148511) (lf 34638576148511)) (node (lf 942115) (lf 1099008066416705644) (lf 942115) (lf 942115)) (node (lf 3244337) (lf 801737494722134064) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 15637815461) (lf 83571340050456) (lf 15637815461) (lf 15637815461)) (node (lf 1663051) (lf 1117009264277127252) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 765688906225369100) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743115) (lf 10939777052) (lf 95117487743115) (lf 95117487743115)) (node (lf 61027123601455) (lf 6862963501421172195358) (lf 61027123601455) (lf 61027123601455)) (node (lf 679955) (lf 116009483894820) (lf 679955) (lf 679955)) (node (lf 16712130791) (lf 87970862792724) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422773267) (lf 927851487487967304) (lf 3422773267) (lf 3422773267)) (node (lf 1107989974220161190) (lf 7600923344060025405484) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 104576584825608356753915930) (lf 1071979318270083114) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3293453) (lf 1098968476816965668) (lf 3293453) (lf 3293453))) (node (node (lf 1302559) (lf 9150422809263519252496) (lf 1302559) (lf 1302559)) (node (lf 105565935550622) (lf 8265096208204882935862) (lf 105565935550622) (lf 105565935550622)) (node (lf 1876069) (lf 1062937482117349384) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 134148203708472) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (node (lf 1053944578930204834) (lf 819749693805658140) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100344827939109294114897932) (lf 1004380791624548364) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976937) (lf 8781442889593360089100) (lf 7449976937) (lf 7449976937))) (node (node (lf 81605370723245044522893318) (lf 107212987940894) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3288719405) (lf 7084369466302363254814) (lf 3288719405) (lf 3288719405)) (node (lf 9003002017000365523092) (lf 116012436684880) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905708339416) (lf 1062939682751217700) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1677910035) (lf 1008922871206674467) (lf 1677910035) (lf 1677910035)) (node (lf 33539064487979) (lf 954857687458938924) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 1071979318672736304) (lf 1810525) (lf 1810525)) (node (lf 3375389) (lf 855775192826740774) (lf 3375389) (lf 3375389))) (node (node (lf 106113677910161) (lf 9150539902853831098384) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953567392) (lf 954865384040333370) (lf 12953567392) (lf 12953567392)) (node (lf 15906676933) (lf 1044909887320457224) (lf 15906676933) (lf 15906676933)) (node (lf 3391821) (lf 1099009158747635772) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10268844169) (lf 1008913528579162128) (lf 10268844169) (lf 10268844169)) (node (lf 26941055082509) (lf 136347495284764) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092016033906830) (lf 1004410478438940684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7047094321) (lf 8560145011103226118156) (lf 7047094321) (lf 7047094321))) (node (node (lf 44531361898505) (lf 123158389325870) (lf 44531361898505) (lf 44531361898505)) (node (lf 11289668611578869858322) (lf 86869874933790) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1827015) (lf 1004407181514620964) (lf 1827015) (lf 1827015)) (node (lf 16779149532) (lf 1071953479075741744) (lf 16779149532) (lf 16779149532))) (node (node (lf 10330573011789929414664) (lf 9150269686876188377104) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738221912093) (lf 105558217064494) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827023) (lf 122608700391484) (lf 1827023) (lf 1827023)) (node (lf 3309861) (lf 1062942977796014122) (lf 3309861) (lf 3309861))) (node (node (lf 1351843) (lf 774702701878804504) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 9150539929242110165056) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 8781289767206029213708) (lf 15503777959) (lf 15503777959)) (lf 3424599))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1315075282931302404) (lf 7600833261072361553944) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 98531217785703672605851654) (lf 927851479636213832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757368004680) (lf 7674512144379207122956) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1138699) (lf 878288798956634136) (lf 1138699) (lf 1138699)) (node (lf 33538124849165) (lf 100064014286876) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523155985) (lf 1071972719187050508) (lf 44535523155985) (lf 44535523155985)) (node (lf 8255365235) (lf 8707800028486463782924) (lf 8255365235) (lf 8255365235))) (node (node (lf 10035389073414974177288) (lf 107214598144054) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16308953267) (lf 9150539910550412492830) (lf 16308953267) (lf 16308953267)) (node (lf 2023575) (lf 1062972118612672548) (lf 2023575) (lf 2023575)) (node (lf 8523735103) (lf 127554087092280) (lf 8523735103) (lf 8523735103))) (node (node (lf 88520954929301) (lf 864770297587531792) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356244535) (lf 1008916274136809518) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709622460577) (lf 129757338239036) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260711) (lf 1062942977796046890) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3178861) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 9150422813661565763608) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035269) (lf 1117015860944044108) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 7674584201973245181964) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944059559947) (lf 107214597963804) (lf 15944059559947) (lf 15944059559947)) (node (lf 1062946280693907620) (lf 8456339484) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510223377) (lf 1071972719321268238) (lf 6510223377) (lf 6510223377)) (node (lf 16712114405) (lf 792711603769704462) (lf 16712114405) (lf 16712114405))) (node (node (lf 114908697043081) (lf 900827140743299136) (lf 114908697043081) (lf 114908697043081)) (node (lf 1499191) (lf 819749695282135084) (lf 1499191) (lf 1499191)) (node (lf 15101272217) (lf 122606955462698) (lf 15101272217) (lf 15101272217)) (node (lf 3293443) (lf 8560054952304818077732) (lf 3293443) (lf 3293443))) (node (node (lf 12550660251) (lf 774698309201002512) (lf 12550660251) (lf 12550660251)) (node (lf 34638307647519) (lf 7084387493895012302902) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876163) (lf 8707493781512778776584) (lf 1876163) (lf 1876163)) (node (lf 3424567) (lf 882802288551755824) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 127554490237064) (lf 9150539907251877609496) (lf 127554490237064) (lf 127554490237064)) (node (lf 13893197963) (lf 116009215262728) (lf 13893197963) (lf 13893197963)) (node (lf 8523735119) (lf 8560054939110678544396) (lf 8523735119) (lf 8523735119))) (node (node (lf 94567664820362) (lf 878304192522305566) (lf 94567664820362) (lf 94567664820362)) (node (lf 34637770743823) (lf 9150359766565317345310) (lf 34637770743823) (lf 34637770743823)) (node (lf 1744981) (lf 122606956314666) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 1062937482922655764) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 113262784528460) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 8265042159511796252716) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810587) (lf 122607358115888) (lf 1810587) (lf 1810587)) (node (lf 3408145) (lf 1062939679261163556) (lf 3408145) (lf 3408145))) (node (node (lf 86441664369572064459407374) (lf 900799095412162576) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592317) (lf 8265006138411358617658) (lf 4362592317) (lf 4362592317)) (node (lf 7852630117) (lf 6494019600652427411464) (lf 7852630117) (lf 7852630117)) (node (lf 3227973) (lf 1071961172301299772) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40133852209159) (lf 878296495001272336) (lf 40133852209159) (lf 40133852209159)) (node (lf 26941055131685) (lf 927836086473162780) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929465358) (lf 1004392886252634124) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449944113) (lf 1071933684510556172) (lf 7449944113) (lf 7449944113))) (node (node (lf 711647915559436422) (lf 954857689941966892) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4362477613) (lf 7822257243650597011486) (lf 4362477613) (lf 4362477613)) (node (lf 974919) (lf 130852622024787) (lf 974919) (lf 974919)) (node (lf 8523833403) (lf 792727003643379754) (lf 8523833403) (lf 8523833403))) (node (node (lf 10671562903) (lf 116559172321364) (lf 10671562903) (lf 10671562903)) (node (lf 105015911276715) (lf 864791188308672558) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820701) (lf 1071979318806954034) (lf 6241820701) (lf 6241820701)) (node (lf 3522845) (lf 8781713119864653971494) (lf 3522845) (lf 3522845))) (node (node (lf 123708011454617) (lf 774702701744455704) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630403) (lf 8265042170506912530496) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 8560226073697495678984) (lf 1892455) (lf 1892455)) (node (lf 3359055) (lf 9003083079038570184784) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 774702707247513624) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893165191) (lf 8265069196502723313736) (lf 13893165191) (lf 13893165191)) (node (lf 16712016101) (lf 792721504743063564) (lf 16712016101) (lf 16712016101))) (node (node (lf 2885804043) (lf 878301993096364056) (lf 2885804043) (lf 2885804043)) (node (lf 90673421238059478307651596) (lf 1116994970222805020) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510223439) (lf 122606285078542) (lf 6510223439) (lf 6510223439)) (node (lf 9224480056519836713138) (lf 9003056020057410568204) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724190736521) (lf 1116999922186387510) (lf 79724190736521) (lf 79724190736521)) (node (lf 133603213631667) (lf 1116979577463177246) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120901717) (lf 1004396186532397094) (lf 8120901717) (lf 8120901717)) (node (lf 8523817025) (lf 114359947362364) (lf 8523817025) (lf 8523817025))) (node (node (lf 720660063086346376) (lf 6346391609265000529936) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738356211759) (lf 123151745384494) (lf 35738356211759) (lf 35738356211759)) (node (lf 1013431976714698912) (lf 1062972120357503038) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195179) (lf 8707718980185845383210) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409392645) (lf 3375473) (lf 1409392645) (lf 1409392645)) (node (lf 11879637157) (lf 9150449835259330035736) (lf 11879637157) (lf 11879637157)) (node (lf 128107132035209) (lf 9150539936938691559502) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 6272640659568023879692) (lf 1941613) (lf 1941613))) (node (node (lf 42333143965709) (lf 13086851100) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189349415) (lf 1117009263874179100) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709085524113) (lf 950352989795991572) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007253) (lf 882783596854083598) (lf 2007253) (lf 2007253))) (node (node (lf 97317584773257) (lf 1008911880586788928) (lf 97317584773257) (lf 97317584773257)) (node (lf 93696104730989123407855638) (lf 819749698637578284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778333) (lf 950367284923760682) (lf 778333) (lf 778333)) (node (lf 3178761) (lf 7674638258362913259556) (lf 3178761) (lf 3178761))) (node (node (lf 33537051025421) (lf 79169937850384) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115691405495) (lf 9150449851752004452406) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892547) (lf 7231790284410349322248) (lf 1892547) (lf 1892547)) (node (lf 3309881) (lf 1071953475719888944) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1006706695) (lf 3416479) (lf 1006706695) (lf 1006706695)) (node (lf 32438747504683) (lf 1116976278928293912) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388872717) (lf 950356287525617672) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438094895) (lf 6567833600744187363340) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 25839664226311) (lf 927828389891956766) (lf 25839664226311) (lf 25839664226311)) (node (lf 61027123585063) (lf 864777994169073694) (lf 61027123585063) (lf 61027123585063)) (node (lf 102762974726248130400632852) (lf 14966587448) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306077753) (lf 7674611227969055965204) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268876947) (lf 136352529055820) (lf 10268876947) (lf 10268876947)) (node (lf 1405189058732695606) (lf 1116987273641558060) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1728715) (lf 950367285326413872) (lf 1728715) (lf 1728715)) (node (lf 3178773) (lf 8707908128071660404772) (lf 3178773) (lf 3178773))) (node (node (lf 8191210140627843104918) (lf 927820693310636048) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362575929) (lf 900822188511789114) (lf 4362575929) (lf 4362575929)) (node (lf 7852564517) (lf 792708305234821128) (lf 7852564517) (lf 7852564517)) (node (lf 3260743) (lf 1044949469739221052) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740205138888510980100) (lf 864780748316999696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33538124898341) (lf 94566456066076) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405666967751) (lf 950356287794053132) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315726417) (lf 936825693676208140) (lf 7315726417) (lf 7315726417))) (node (node (lf 927828394321764486) (lf 94568939765804) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12953460909) (lf 8265006123018195828766) (lf 12953460909) (lf 12953460909)) (node (lf 1827033) (lf 1004393987374891044) (lf 1827033) (lf 1827033)) (node (lf 16846315707) (lf 882798996190953514) (lf 16846315707) (lf 16846315707))) (node (node (lf 10671546503) (lf 123156242088032) (lf 10671546503) (lf 10671546503)) (node (lf 1126004372998078634) (lf 864793387331960878) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810645) (lf 122608297689144) (lf 1810645) (lf 1810645)) (node (lf 3473695) (lf 7231916403891613597738) (lf 3473695) (lf 3473695))) (node (node (lf 1008911880453079192) (lf 1116976278524887064) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 55530505183301) (lf 1008911876090331200) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040927463) (lf 8707908112678497615880) (lf 16040927463) (lf 16040927463)) (lf 3539279)))) (node (node (node (node (lf 1597575) (lf 3162467) (lf 1597575) (lf 1597575)) (node (lf 11611185285) (lf 1116976278525034520) (lf 11611185285) (lf 11611185285)) (node (lf 57729259986953) (lf 1008916276150272072) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 1044923083876270092) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 927848735823216664) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 105561572507676) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448841) (lf 1004396184921784334) (lf 5436448841) (lf 5436448841)) (node (lf 1675405039932047444) (lf 87970460172302) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 88520417992841) (lf 107214866579514) (lf 88520417992841) (lf 88520417992841)) (node (lf 16443138197) (lf 900814488306303020) (lf 16443138197) (lf 16443138197)) (node (lf 5973286937) (lf 116009617293350) (lf 5973286937) (lf 5973286937)) (node (lf 991329) (lf 134151156957244) (lf 991329) (lf 991329))) (node (node (lf 972865490711117960) (lf 711647914417700880) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 69823350956079) (lf 1008919572671741998) (lf 69823350956079) (lf 69823350956079)) (node (lf 876647) (lf 1062977070374420584) (lf 876647) (lf 876647)) (node (lf 3457327) (lf 8707908131370195288106) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630683653) (lf 3178869) (lf 4630683653) (lf 4630683653)) (node (lf 15637815463) (lf 954846689524023320) (lf 15637815463) (lf 15637815463)) (node (lf 8560262138234951729288) (lf 1117005965742243918) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726061) (lf 8781397853597086302220) (lf 15906726061) (lf 15906726061))) (node (node (lf 81000834017446539126980612) (lf 123156241842204) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189316623) (lf 136347898544156) (lf 26941189316623) (lf 26941189316623)) (node (lf 1008921229322158224) (lf 116008409333780) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800631) (lf 1071934784022216718) (lf 8523800631) (lf 8523800631))) (node (node (lf 6493974569610265067656) (lf 105564056043584) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 135802505322675) (lf 837764097147093036) (lf 135802505322675) (lf 135802505322675)) (node (lf 1007699) (lf 1062965521945559082) (lf 1007699) (lf 1007699)) (node (lf 3178765) (lf 90163980468260) (lf 3178765) (lf 3178765))) (node (node (lf 10478164998020038606868) (lf 9150404794865009737744) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 864796144299327646) (lf 100064014467126) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1990851) (lf 87970057519112) (lf 1990851) (lf 1990851)) (node (lf 3244349) (lf 127550328635448) (lf 3244349) (lf 3244349)))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 90068884532266470469812234) (lf 1116979577059786780) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100344237589254090412032012) (lf 1062972116733624328) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040935630) (lf 7674638245168773726220) (lf 16040935630) (lf 16040935630))) (node (node (lf 43433863667727) (lf 1008913529518686238) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450033) (lf 1116979577059917854) (lf 1450033) (lf 1450033)) (node (lf 8117540287063797563540) (lf 122608298491966) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905708437736) (lf 765702107344224292) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14295408773) (lf 1008919579315667022) (lf 14295408773) (lf 14295408773)) (node (lf 34638710399027) (lf 927836089694666796) (lf 34638710399027) (lf 34638710399027)) (node (lf 1663131) (lf 1062965522348212272) (lf 1663131) (lf 1663131)) (node (lf 3408153) (lf 765703200144965670) (lf 3408153) (lf 3408153))) (node (node (lf 88521357598865) (lf 8265069165716397735952) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115691323553) (lf 927843786276061242) (lf 106115691323553) (lf 106115691323553)) (node (lf 15638241477) (lf 1098953083654176776) (lf 15638241477) (lf 15638241477)) (node (lf 3457353) (lf 1071984262045827132) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10268778631) (lf 927848735286345744) (lf 10268778631) (lf 10268778631)) (node (lf 59927477723179) (lf 5100650524) (lf 59927477723179) (lf 59927477723179)) (node (lf 8191291231262545068174) (lf 950363984375562252) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315529777) (lf 1098955282677465100) (lf 7315529777) (lf 7315529777))) (node (node (lf 26939175854093) (lf 107215269134382) (lf 26939175854093) (lf 26939175854093)) (node (lf 105564995944592) (lf 954849988058906654) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728711) (lf 116009483042852) (lf 1728711) (lf 1728711)) (node (lf 137455329968348) (lf 1098971778305130538) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 31337759301641) (lf 684626310076760080) (lf 31337759301641) (lf 31337759301641)) (node (lf 35738222026797) (lf 1008908577555300398) (lf 35738222026797) (lf 35738222026797)) (node (lf 1040479) (lf 116011227922492) (lf 1040479) (lf 1040479)) (node (lf 3195173) (lf 8781442906086034505770) (lf 3195173) (lf 3195173))) (node (node (lf 319523) (lf 8264852997332330070040) (lf 319523) (lf 319523)) (node (lf 1026937276696404162) (lf 9150512907644345892928) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577847527) (lf 6493893502061884063756) (lf 16577847527) (lf 16577847527)) (lf 3473749)))) (node (node (node (node (lf 1335443) (lf 3178857) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 7084387477402337886232) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99135164195684672269221896) (lf 113258154016844) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846266603) (lf 6493992581253686394892) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476885643) (lf 89620399243288) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577765) (lf 113254932774940) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436448785) (lf 116008006680590) (lf 5436448785) (lf 5436448785)) (node (lf 2007283) (lf 8707601871202370748430) (lf 2007283) (lf 2007283))) (node (node (lf 114909770817679) (lf 1008913531397734458) (lf 114909770817679) (lf 114909770817679)) (node (lf 16376021140) (lf 1116987273641312300) (lf 16376021140) (lf 16376021140)) (node (lf 16711885013) (lf 950356289807319082) (lf 16711885013) (lf 16711885013)) (node (lf 3162371) (lf 6494019616045590200356) (lf 3162371) (lf 3162371))) (node (node (lf 2080595987) (lf 774698305845559312) (lf 2080595987) (lf 2080595987)) (node (lf 69823216705591) (lf 116556688949294) (lf 69823216705591) (lf 69823216705591)) (node (lf 106994141370981130044981282) (lf 6272523563778688778248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162419) (lf 96761050234928) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221568645) (lf 3277175) (lf 13221568645) (lf 13221568645)) (node (lf 15637717129) (lf 7822347312344609701912) (lf 15637717129) (lf 15637717129)) (node (lf 5302231115) (lf 1117015861346893920) (lf 5302231115) (lf 5302231115)) (node (lf 8523735147) (lf 765688906493804556) (lf 8523735147) (lf 8523735147))) (node (node (lf 95117487743109) (lf 13087260700) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026184060943) (lf 7084324430306089467934) (lf 61026184060943) (lf 61026184060943)) (node (lf 1745107) (lf 122606553661476) (lf 1745107) (lf 1745107)) (node (lf 16712130743) (lf 87970862825492) (lf 16712130743) (lf 16712130743))) (node (node (lf 82814444134824463330082835) (lf 954873083104755784) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1107989974220161174) (lf 7822284272944942678060) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827037) (lf 1098994318964588586) (lf 1827037) (lf 1827037)) (node (lf 3326221) (lf 855774093315112996) (lf 3326221) (lf 3326221))) (node (node (lf 10551960965571011592206) (lf 837748703984304144) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105015844192414) (lf 954863185017077814) (lf 105015844192414) (lf 105015844192414)) (node (lf 7315726437) (lf 738665109706276872) (lf 7315726437) (lf 7315726437)) (node (lf 3440961) (lf 1062977062656868408) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 878285499884830736) (lf 13355835527) (lf 13355835527)) (node (lf 1053936882281627786) (lf 837764092583575580) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1695823) (lf 950340894631034892) (lf 1695823) (lf 1695823)) (node (lf 909421) (lf 9002803818478277361676) (lf 909421) (lf 909421))) (node (node (lf 87420906365067) (lf 864785690750451747) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416622097) (lf 7600878300367170224158) (lf 35737416622097) (lf 35737416622097)) (node (lf 778329) (lf 122609506451536) (lf 778329) (lf 778329)) (node (lf 136905574121688) (lf 765703206855852070) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 2080579607) (lf 1008922875703066708) (lf 2080579607) (lf 2080579607)) (node (lf 33539064487963) (lf 9150593961442522431532) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510321749) (lf 1099000916437008432) (lf 6510321749) (lf 6510321749)) (node (lf 3391773) (lf 936839987327369254) (lf 3391773) (lf 3391773))) (node (node (lf 123705863954577) (lf 954842294296150032) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953452704) (lf 9150593969139103825978) (lf 12953452704) (lf 12953452704)) (node (lf 15906676901) (lf 1062924286098374664) (lf 15906676901) (lf 15906676901)) (node (lf 3440973) (lf 8560226106682844512324) (lf 3440973) (lf 3440973)))) (node (node (node (lf 110511187435657) (lf 1116999919636250640) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926672416805) (lf 8456093724) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 1044951121422778380) (lf 1712209) (lf 1712209)) (node (lf 663601) (lf 8707718963693170966540) (lf 663601) (lf 663601))) (node (node (lf 44533509398543) (lf 136352529055790) (lf 44533509398543) (lf 44533509398543)) (node (lf 11289920815357227327522) (lf 7822347315643144585246) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 2023647) (lf 1004417077119418404) (lf 2023647) (lf 2023647)) (node (lf 137455329968348) (lf 97867272749106) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 10330573028832560988180) (lf 684626316653428752) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11658630518499585654812) (lf 927847081589604398) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1826975) (lf 122609505796156) (lf 1826975) (lf 1826975)) (node (lf 3326245) (lf 855777391849996330) (lf 3326245) (lf 3326245))) (node (node (lf 1368227) (lf 6715389545532692463640) (lf 1368227) (lf 1368227)) (node (lf 1026937276495052932) (lf 954868682575216704) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870068535266164902) (lf 6272559594774731063308) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539287))))))
set_option maxRecDepth 524288 in
private def p27293 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9423cfc77500663704018875b80663704391c1f5040d1b7e2e28fe88daf012480b43f58dae13cc36f403387ea00cc6e882330cf6379a390c1ab0352008a2cdc05d04590fd63ad8033204a37146e581f90f3e37541fa87211ba60ca411087830e461e3c3d08ddb06ba41942cd82528e4300cc6ea8dd1203a08441fa90270eb600cc8128dc51b961e7c6e88ddb04260c4c6d8903f1bd2186439c87210f321ed417687a3070540fe01982490bb240fc30e9069842218ea81fcdeb006619ac6e8473983f21e043c6822300060952392c84d0e710fd610882131bb61c940198dc50b2e37543ad90251b9607e43cf8dd1079a0fd412a8003043e1e0439087a916421c2c1a743f5806637446ea83cd0e4a37143ad90251b9607e43c6878f0e421c8c3d48783069e087c00183f51ba60c543668dec8e4b1d6c01990251baa165c6ed8dd1079a409c6e581f90f3e1c94390878d04aa022c0478da51b5a2c541ef811101891c960198dd11baa37146ed83cd207e36c4813875b204a1e7c3cc87b505da1c943d1c0f3036203046d24725806637441e6879f07050fd63ad8033204a37146e581f90f3e165c2cc82550f1e1e4439187251baa1e0c3d1832907ea087a813c211204d419e2d88652a04f021c3ad8033204a372c0fc879f1ba2409c1aa82510f1a1c843da8dd51bb60f341c0503f862640fc6e950278f3e1d6c0199025010e37146e581f91ba237548138deb0c3617b412a878d0f1e1c8439187b50f06088481b83291b5a374c04883131b4a36c46ed81b1079a0e0a813c0330eb640946ed875b1b9608540198dd1204e374c18a86f92077187431d471f8e3e001a3adcdd5006637443ad901d879a376a3adc2110f3e00cc6e881fd0eb6378c80e8dc52076004c04a809b1b4a04e46d680f71332267415f8deb0c5217ec12e83af045940ee80e90691b8940763ad8de3042237540fe903b0652374c1b3825b0eb6378c6ea903b0652374c1b38327042207f400c901d062140ee108879f0066374481d80950136369409c8dad01ee0adc4cc503b8eb6378c108879f006637440fe825b04be18a46f582b9162a0ebc588475b842237540198dd103fa1d6c390878120ce37140fb82b50656088410f85ed00aa40ea833d069012a026c83350698466379c10880331ba207f4338904b1bd1419e6d282110f3e00cc6e881391b5a03dc15d89988eb71e643ad879f0066374404a809b1b4a36b415d8fed81ee0bb23adc7b50066419c3ad86291fd91d6e108875aa0cf08440fe862304c21e7c1aa83811bb541960fb832905fd418e41e87b6a0c3072c6dc479f84ca00cc6e881fd1bb60a0413482831b4a372c6f4809520951d6e0fe825e8e5b212c3cf47018e5a1d6a37cc6f90a8a1c0282fc6cd0d2d417633a8de8a0b71f2482cc82d1075415e1f283fe905721343cd472b8e5620aa82ac84b0f011e163928784903b167c395881ca0a7186412950518c3e18842ad504f8f064136426878ea097188c12f504982760bf22f2c2c11b960b3c166903a806700cc11e8de680970f9402585e507f500ce01990490cda37a2824c5df0c7618743318deaa08f0f9402585e507f9209e1f2804b0bca0ffa3a9c8271b711ca63948752a08b212c3c64c558c4618ea413c11d05ed1f1e0948db887eb0014180414d8026097a05cc1cb03d500ce0198de50bca0a7c6f48ddb053a36941488dcb042e022c30c8265017236c40a68dd3062a31541fa473d90121cf21fac3e507f60ffc28e856f09b1053601781b107ca022c0fc835d0276095c3c687210e9e053426383fe817318640fc8313063237546e98ded06ba171c34282570f1a1e4439087250f6a20dc3d183810d2a0d1c17f4033853a36941488dcb01160a7c6f4861903f2376c13285c908a600cc6e9835d04ae209c3c6403380660f8418983151b6237b40d884c901720fd439d883d0f8d209e39088270c69410e02180c4a0830f5c6dc503f8652375281ec83d0ef140ee6d68deb013640e6314825ea06f07e402a82c3044540ce3a280ef90a61da2076c0ed002603ba4e4c9c9094a125c81949c9a06e40cc24289c8a06f127c2498c06a06b376c1e78dd4a067273c24589c6a06301442f58222a05f092412185d90c2940b630a823d0ba60aaa6ebc6d10d96375a815c09b0c46098a814c5fb0c3a196a813c26906ba2c4a3ebc8330fad40966e28dd1055e372a811c57b0a4a1632800c57d2001408604a82930181354631486549a9f35446a7850898ef31dc63c8508a03f0d9c18885b104c540762d8825ca0370ef467e46278c4e194280cc3750de31bc437785ba88770f341a64435887613c421a501787ca134c2f083fe8c4f189c312855aa02b14ac0c95013909e1fca808c567099a06d4807c7f5201b211c3b0500b8ac606d42c190098ebe213c4065007887e115a802c5230af612a47ff85430b11400e2f78652a003102423d4fff881215ec25484768cb318a413146578cb216ac32b436f8ed2214c3aa41978ee2204c42d418f832e13d40c7436d86de15641b64ffd8baa18521bbcffd151a0ddc5354ffd86f20df45994ffb85d6127c7fcc0af02113fde2bc819b0a5d3fd631b86390b753fce0d381ce9fe3140c2798083086d14be1c88fee89bf12ec26f852f099d3fbe0b181c09fdb37ac6f486611ba13fae0fc82c906b2094a7f4c1f50415) (q (ReplayFast.packedGroup 6 0x371411b86631bcd1e3611080b9040600cc6e081f504b6097400c809b0b6218a4188901f1b5a37ac1938dc505a2015410f475b8406407231acde70bf608b400a8634844f176c37d4221844241c46d280cb81721f1c063c0c70016032a110c2210606089a128d0630ef1089e1138221006637041288da500621d6a128c78d044e0bd411083551bc602e46ea80331b8207d481080c11b96021c0488dad058e2c44128832b0f22371441e82370ef2379c2e282088f1b089c11080250eb70f041aa80331b8207d410387a31bb51a362968192844f08846f180b91baa376c1e1830316462c541d48b44829b17ec314814d045908866f18ddb040603741ff877510961e346ea83c3006608841238de7017237041138de904ae372c1ac8feb162637ac16385fb1b5a017411685e5864e1d6a113c20301ba0ffc3bc883d0f6e37541e182272106372a113c2211bce02e4101825d0c52089a12bc62304b9088611b8dc51bb6080c05c85e51baa0cac0198dc103ea03741ff877510961e0483b82211b9617b46f5862904b9083e34686d881bb00cc8328dc0817303746e58265052a37a41498da5017205d410782571bd9083e0198dc103ea37542e58031041e1ddc42687ab206a1b341a9425781ba372c18b882881bb00cc13280dd1b8a0ffc3ba884b048e1e3c6f585ef04ae185c329425781ba00cc12382651b8a37546e08ddb07fe1dd4425878f1bd602e40ba8777109a1eac81a83530d9a37b42ea868b069a0c9c2f782f10ef220f43db878d0b2a36b4126820303ea1e7c6d282ab0116187412b85bb06aa0084188479f84ca080c048838106aa030c00683108f1f186c39c40dd806637046ed826503ea0bc41ff877510961e3406e85fb0f3e37ac6d686838c360b2c047825481bb02e40ba8ddb04ca37540198dc107fe1ddc42687ab01ba1dd4425878d046e379c10181f5045a005402e8dad011e18d41aa82570c3237a4368878e8c6b00cc10183110d160c946eb868281bb37541938333069a0f0c6f140b9840602e46e280dd046e379c02e86351b9609946ea80331b82376c178879f045a0c9c1998de307861d6a3cfc05d07fe1dd4425878d0b5a08ac2fd8deb0c363fac6f1879f003241823cfc203006637040fa831106aa095c0439060844f19746f540dd8172371411386351b9636b406e82cb1bd617ec329478f84ca37541ff8779107a1edc1e782a11b4a0e0c1c081b106aa1a0c6d840dd8c6a372c04780b91b8a089c1328203006637040fa8ddb0f1e0ccc1ff877510961e343a0825504a2186c1aa8deb0bf61954116845f05de013406e81bd076d0ffe0198dc103ea0ffa3c7c265006637040fa8de306b209443c8878d107a212c3bc879f041236942e582a11bd102e631a8dcb04ca37540198dc1208202e46d6859580aa0b0c0fa85950446164c2cb820920ea41fa2cac1f50f021e0c425884d0eea1e3c104859520fd41060198dc104ca07d46f1832b1bb641dc425877507ff082480b82070b9637b41ff8de8a07f039c02d85088173410405c8db88f7320b43dc46838286080c0198dc106221a0c3458ded0b9e40fc80b475b83ea17143688209069e1ddc42687aa844f18d46e582651baa00cc6e081f50c2e1d6c6d282a11bd2376c2e590811b8a08243ba884b0f021e341138de320a641fc6d6811305de42241da81eb1b7142266dc908783960eea83fc08f05860952829c2650c6a372c8408dc51baa00cc6e081f50eb636941508de90b96376c104877510961e043c682271bc60bbc6dc861720a60b0c6d681cb0779414e0198dc103ea0954829808f06aa41fa39cc2c50bda1ce2842d0350701089e1958226a10300cc6e0875b1b4a0a846f485cb0c6a372c13281f50412376c30b8265006637040fa877510961e34842825706aa4202842c779107a1edc6ea8ddb0b560994101808f1b5a017411683331bc60f0c841c3590701420630b80331b8207d412b83592106378a3adc6170c6a372c13280331b8207d4018808b210237a430e8ddb1bd61d6c3ba884b0f1a095c12a8feb06aa0b146f18dc521070ccc812475b84ca1d6a840c6350066029431782aa8173047405c507f9b5a072c1db507d8ad6136282fc6bf107714a430986da8c6b18d4414c2931b4a376c6d881b104ca0a546f480331b8207d42e580311bb6083c3bc883d0f6e40d41c14635806637040fa8265052a37a42e582931b4a00c46ed820f20fa1de441e882904060c5c6f686351075407e10183330622407c2d68013045920ee0a180331b8207d42e580311baa083c3bd882d10760564263905e9bcb07d416782208c6b00cc6e085cb001601246f284530c6a185c131507d806637040fa85cb006237541078779107a1edc1aa83671bc60f0c1c0507b8136097a83cc56f0df541de3c0878d044d418683080e6a0eb41143ba50738012039a3e5c8090f9541c60198dc1050e376a837d0550ee941b62f58606a0cb0a1c13782891b4a372c6f480950c464192113c2c106b2094c12885970006089a835c6190c6941961498260a07f1dec416883b0d29409e1f084c907e51e86158808f0f41409610185ab0b6208b400a83109fd7186c7f5501d8026006411685ad06210ffe2ed80331b82009401c80351bca36c41f284d307fd405e0fa85cf04111ed604480f701691e8e3bc883d0f6e0e023d0c1f504ce) (ReplayFast.packedGroup 6 0x132e25d84ca838f15e40e341bf8af206fa0e2c57903891c262bb870888d715d423544698aea11a2231c57508c5119e2ba8466841b07d4106476590261d92203c83d080d1cc641e8730900b213441c47c5909a1f123a8c84d0ea11dde42687768fc320cc3f0474990661d223a6c8470e99200e42388448f9b213c3e6413f909e04fa3eec84f0fb91f6642987d88f63214c3d847bb8f7620923a1c8090e851cce40487328d7320b435c47ad905a1eb2400c84b10011c7e425871e8e83212c3a046b9907e1ae22cfc8190b3d200640b859e8fff206c2cf453d900e14f23fec8050a791f66400853c8f9b200c29e44eb8ffe13aa3a6c7fd09d5110e3ec8442880f1f34203413f8e9a04fa891c5eb044b07dc112512182c607062bc81c0a23f144c2c1c5730b05073e0b381ce8a5f15e429740dd83fe0372341c1f90d0541ee100907a8f1f08043c7502b840240aa88ec5fb1aa11966100865887ef0f941fb43fd87ca0ff2347c4c30d1d05162628144845b07fc116425b8402096a2c7c57b0b1d16362bd858c8b1715ec2c545898af6162226ec4bf09b9135e25f84d689b712fc26d444987d211221fcc3e507f10fee1f283fa88ef15f423b45918af61642131c20104c50976100825c84bf080412f44798afa11e223ac57d08e911ee2be847a88fb15f423e4dd38172374a188c2030621074e2bf81d2839b15fc0e641cf8afe073a0e8c57f03a142de1da90b684c30804130511b8c020fd288cc6a107e907562bf81d4a22f0e14883511588161422889c1bf0a76119284cc409095610e23cfc5130ae6060c84c879e8663058419841a58afe0692864c7d30eae05f4274815f08422afc25290c88fc7204c3f151118d220fd2887c403200e107c6f4cde90fb944366f5841c8f9f1f3c203510b83b640e2884c6010c5e1a02883c57902be0702882c5670292420a881c7130e322d8a3eac6eb0dd216ea3e0c8470fa9133625d81492106403c26647678f821d9a880c52d21c943fe35283f4a11715fc20484ab211543f61f68422a153148485450fb814a116a87cc4bb099943de05781b8a1eb159c879c1491bc943c63f38744a1df2d143858b42867b15a419e50aba15605fc5ac81470f8d43a639390e921db1c4c5b050eb8a5a1b62874c71d0e4d439e35f90e58d4a1b62871c1fd063943861f6841ca1bf15bc59d83ed167d1c9e5a087111689001e00388090e4d42a635790a8a1bb057c0bf50db934e02bc5a84b27933602bc5934fef8af20eac7f750d98976051c26750d79682435638b8b42a1a715e41d38feea1a31d7c3a350cf8e322afa3a5c7c10e951f9e42987e6a19b1bb435286faa1971bb4832504b8ab61bec37e85db0c4218ea0c2c201209505ee0c284e302f543260ef899ca18f15b4856c57b03b642b2862c0af090e0422418c8331061430e27a85070db142fe28890aaa15312fc2b790a881bf059c2bf81d7039a06540c880df217d43060a48b3f0f8f1a943e350bf829e01ca3cbc8330f2d42f60a481b6a17712fc854500d82fa15a405787598eb240340da50b982ae054401150b78afe05c40d381d4867b02bc0da433b8676141c19e50b58ace05240af8de4a16715142a3837089b312fc35784d8a07315fc81c50b18af642b203cc47301d901ce03c807300451ece42787b2a15f12ec1f684ca8f4b214c3d250ad8a4e16323fdc8530ff613aa3f6c8330fd941e63579078a15705240bf4dc18af63702854c15509b1429e1818340a14b1ba437d50a38d7e1b62850c4e902f9427e035817c9fe715fc7f9509d8346008a7f9c3b11fe51f1e25f87c6a0fb12fc83e47738f821dca84dc5590df51e9e42387a6a133203c84bc8470eb1425635e86bb0b75424e2b690918dda1bea830c161073a424282ec5730342160c405885302be0e8482e4769a0c21da2848c5130ae606841b781c0a11f0064064508d85963eba845c0e508ed422625f84d889ab12fc26a50858c3a1ce2841c19d06f206da840c75f0ead41de0cd815f105607021b7c36f02fd41d62b686fa9b97052425d8dcaa0e30c0c1b6506586060dc2831c52d03214186429880aa0bb1da40e04de78afe0ecc0b881ce834b069406f81cc9bcb144425d8de48fe7379c3f9485190a62142829c0f503694106181833ea0730ed40b88ff29ba315ec6e85035881210e280ec579071606840e04fff884637ae3f98de9909e1f4a6e2c52d1b891fd642387f49bcf213c42a4de5899e05fc6f1c7f3109e1d5a6ebc7f3109e1daa6e8c5251b81372e26787f5108e1d840db4dc583b2059c0c846a18d321a842dd477190261dc23afc84f0ebd37062b6858c9b63018c0854dad83363fdc415c1b710531da4429875c8f8f15bc28f84d88f3f144c2c1420b8072082a3c8c4471ffd1e3e04a90388f1b18a43294781808203223bcc09501811d4e39687748e73174c31d40cb8226030205cc0cb006602e412142618c46025414d8260819702e46e880cb0172374482e86358bf6166e30e8652844320ac3bb4207865617b46f240dd8bea166a065c66b1bd502e60198dc10196369401881f501720d5483882070ef220f43db90851bb502e61018ddb01ba0ffc3ba884b0f021e346e580331b8218d46e285951b5a088405c8db907ae1d4a31ac2031bb603741ff877510961e043c68dcb0e7237ac1108333046e18d239cc61b0e72))) (q (q (ReplayFast.packedGroup 6 0x2cc2808ca010a221fd488884ce9e3720f45308a0102921444033899d167602bc6f5847f0c02184c59c806b07da37a48644f058fda1dba761c69121b13b0630184369bd720f42b68b1521dd37a62b4875f0fba06d429d84569b7301040604cdb8d820c1c34748e5834e0752470c4231bd6132a41cc76d0fd620e241ec06703e51ffe01d80c5002602123c8c40308c90ffe01f83f880cf019c23f87ff07fe3752364c09101910ffe59d87ff14c228040ef8abf02be019c47088e5092e121459c8b3d0a46020420490990c262d0c28c87910ada1b2459f83ff107a05fc1a48b230d5e422485c81730452038c030416d82e605b23c8c0e10f212c5629285888d93280428c87ff03be2afc0af8a6100ce11fc3648149107a05f2471c15f033606fa3ffc7ff21ad211e40580ef037d1ffe5a087ff00cd20fe0da8829905206fa3ffc4a1091e2ce459e817b810214a4309909882ef0fb487c845502bb1f843fb40698aca20fa033c06702ee01a459d84af167212b459e8a010a2e05ec5a1860502ba100c53085690ffe20fe1f6910d21f105760a3856d02ba29823ffcb3f0d73146c6e046b1883a37a422a417b82ee019c6e8417796821c5c0bb416b82d6008a0bbca011682144c034806711c223940bb8b15101e425c0bd806300ea01ec08d817d02b6057c55f81a5213a07320bdcb4102ee05ec59f868716851906351856f108d05ee5a18a610ac628042898b15101a404c26790f90d220fac422817b167115ce1f68ec082ef2d0c500814721822982034c0690ada019c2c780688173404c3a6841521f101a65a090d50c82019c7618069167e28045a0851311c22394530884f101e425c05c8db902fa01d40ad815f157e069485c40b994022d0403380b900d22cfc530884f101e1f0440585130ae605dc2b7851f0d5220fc59c8cdb09aa0fac35c87fb083a1ac430086da8d732ce4354851f082e1ae478d464196821c5c0a38069167e1f1c5a140699682280428987ff00d202e42af8583101a404c471406996822d0c32087ff0abe280428980671b72160c040880d101e2ce480987c1212e133c0be869109d201a2320cb430ffe2d042af8a010a26019c47088e500c6160c4069013099e43e434883eb0c822ce420d8f1b0c16183c86f8ded8faa1bea6eac56d0b1d372e32584688fff28040a48a608f3f14ec23240b99e0a019e05c8a611402019c5a18519202216140ef84af095a161c55f8b3b16722cf40cd860508061ffc883876d0f8210741f583ed167e1d4e35784d48d271374025832489b318bc37c436186c21f621ffc14709b1067e2b48149217e0fb40cf417b87da2cea05cca611402019c5a185191b9602e40ef856d157e066c0af87ff220e1db484b817d028e05760a48b3f0a36136205ccdcb14c228040338b430a322d042b1884f101a203c80987c1212e05ec1a4879f02fa13a40ae83ff167e1abc019808116721b442104033817200cc18e43ff899e1a4c3678421167202046e983ff0ea60c023cfca0100ce2d0c5a0817b06922c8c530884f101e1f040f78dcb0a322384472814702922cfc2b786af21121374278851d07d62ce420f842308061b3c59e804b1bda039423b832100ea01ec2238305004505ee5008a61109e203c84b87c10ac6372c0338b430a321e7c0bd84e9028e052459f86af0ade13746ea83eb0102107c59c4dcb94c2019c5a1901103be2afc6e586c99402057c0cd85790a3212ec2b38149107a42fc82e8b390ffe441c3b58773202643e426784150d9213aa82ec56d2093148c2c4483d83361d54077883ca03f175c1fd501b8cba118a808c06721ad402e6f1817c9b972cfc5a2c56b0a36162258ad11f0ac22cea471c6cd099d237e21f846290a70c4c1198340909f158c88f484d86060cea41fc0810c2620fc21c484b8d46211e28f83f50d731354844860f0659019e03386878a3e1a8c35c83f50c1e1f1c2b786868d73184c1fa4687865a1352301c5030db90cb602483fa8153147c0a386a92111019e5308a01167e14442b3814900ce02a4098813516760cb42c18b4103be12bc55f8b3902be0fb40be819f9bc643e2054c06714c2280459f81490ace144459d86b901022ce41f690f90fee1fe43eb87012142107a034d11b0841019e5308a01167e05242b3851109761b1c47188df00c62cec35c8135065a160c5a081df095e12b455f8b39167a15e40cd815f00ce01a41f68403087e209487c80a90fe21fdc3fc80ef0fce1f643fd87d70e02118c343841d217e180c0cf432d9676280459f81490ace1444406901321f2133c19683ed0d222ce4422c5290c2610dc41fc5030db51ae65308a010292159c28886b921f21fc480980ef101a160c5a081df157e066c0af883d83821ffe58a83ad16891ae61f583ed0c822ce2322c64708c519063098434865b209c12586130bae0fda0cfc6450c8e19042cf86b90ffe0cb4003819f220d05b60b68022907315d488948338af241da416c5671b95209625d9010903715cc80548198a26417240bc57f2035082e2e8820a90270d9c80f42578402095a404c1f720fd0536100814c900f07ec82441c38af2070a10fc1f7043d0c060fd830085ff07ec17f42fd83f60bf2111c1f7044509560fc825484a707e412943f187c20fc21f9c3e107e5134625d84d0841307d410444658aea1192267c4bb099d) (ReplayFast.packedGroup 6 0x1b3485f87570ebe436c0da46438a4a428a26cc15f033614440a485672016133c3f887f901de1d9c82981be811b425c84f40538ace07840f4856d00a627fc4bc89f302c6283c89b876b0fba404c0468a03094a143450280af07da132c22e84078d22136205cc50d02ed02360cd85230b12281425480af2272281a029c56d0ace07840f481490a22190c38580531576263c56381610a4a0234805806b22862b02046c8c311821a4436c83f50d7a183c6f640538a2205242b685670336057c029899b16522c940358b270eb205f2029c15f033615dc28881490ace12ec35b83ab1fde1dac3b687710ee61d7c80990970e9a216c0da84cf21f205f41f186910172014c37d86e10a7a1c24046844b080d190e0f08ac90ada190c597815f0292159c1a490111bca1d5434880ef21222d0c59b4b2982be066c2918589164e12a40da8b311651190e0af8511029215b42b3864314c22cb441f8b4900d6402c0be86910eaa42440778b43166920fe0cd85230b122d3c25480af107e2d52598c0d3105129860af819b0a2205242b6856703d22c5486d8b51036a20941f6875d169603bc2548b31037d190e0f489a6815302a45ac863f8e222d72054c0a90887453453044078c8e190c31f840708852d7e22587d894c344fc5af40a994a21c9c03380a922d602a40f68a6122c542ae1d783da94c31c445078ac90d4a1afc2b386d90a52459c5a58b370942206459040a98ace02a40ee8a6114162cac4d1814902c242ac805806b168e450e30990fea15705240ee89a30d220fd43008613168e12940358fff169941862e986f894c3159c38889a7141e2cbc253814902c2298c406880f2026425c267817d0d2201ac1fa8613169502a635281ed01e6159c0548a0b158a2cac0a48a61033642ac8b040a98e22283c0798a6107ea450c0a4856722ca0e145978ac9166e066c0e090610ed61db40779013212e202c0be8583015245b62508b4aa2871bb484886f9165e2b242a385d3033618ec5a8862309360dcc5318385228545ae35281710d7e0ecc8b4c34307ea08dc1ed516394162b14352815f02922d842b3916716662afc855c76b0eda404c84b90f92156458c0be5167875e459617a83daa2c702a45a383ed169945867f78b6082170b8c085515f8c2612e28aec62904bd456e1ab8380a2b33c1423451578a8616228aac063043209228a9c49d22a32d443868b4ea1fb2c7c3868b20a1df025412f4a6787d2156a532c0d7037d104e20986d294c7157c2c14a5180ce43bc4f38a5114d1297e348909094a329445368a5d8e1629ba528c1e114a207a44c0852514de297c8738a5c94bf15b458a847f0a221adc1d590cd14be2afc373876d0ee21f0442d87090cc6191c53384a914c6299403590fca29f1bec307860b0fa9453638b871116c5452e38b8b5aa2930b8c068810aa28f17bc2ea85baa28b0e9c06881c4a287202c0779120a28329ac38b8a6ca27f1c2c5b0504189ea13cc1d79040a27b0e840e150ef94d642663888a6e9cf3069c86546118c1a18442dd4b3f81de2afa59ec5db167718742dd4a0181a628042334b398c261b72598c0d316ad2c8e06981be8153018c0bc80a910892afe0d0909894c305840af899b03ba2aea393c7271412144c5ac47278a22142c50540678e4e019c2938dc11097212c877499d8bba0fea425cb3d0e4e15b44258b3d16721c9c2b6806703ca29844ce8b3b015e031c0ed8abf0a4e2cfc1f690ff219a439c3078b3116460fdc1ce83b91cf12cf603387270a4e15b42c481e514c2267459d849f015e15a40ed8abf033612a40418b3d087e034c89c815b09d24054232814722772d043f45139893e10fc06981bf0ed61dbc3ee87ed08b6197c233513783363fba89ac19b038120fe069883e8f23034c3c851338996057422e51318aca401c0ae84caa25f1d7407787e720ff41fc0df512da18a198422d40b9897615e40b18fef0ed602e43b6512b881211d2894c53908b5449e21f87d8a24b1aec347511b808a0fe2889c0d30385237e20188de81c7038c011511180ba08b2886c6ed0dfd437e3b48582a1b301f40ca50d78c5e1bda187c30f0d1d435630785baa193020c80a50c18a0e065285cc1670329427684e84cea14343e484ed013101a160a83fc4e908c92d0e1ce81a12241280629d81be907b102425a40a987d643e2033c067133a02a424f8b3a815302a441e856d20fe20f40548dd1168642745008067133a298459f814921422ce403586051ffe2cea850c83d0152417e2b6905c96831d7c0da44238dda1bf2054cb4121aa108c59f856f14022984033899d1682129c427880d0d46147c05484d507d62cec6f4c0af1bd140460b08349217d108e5a090d514022d042898a610292158c033899d094e213c406901321f20fac2678691101e425c3e084231402211482f8063164605840be4423967201ac21186012021427641e8a010a2614645a08dd116853ffe1f685651ffe43e284cc3a5220d41fe28d858c9073057c069817d212e20e283bc0910189402e80584ce8847108c21084c921414176291858ca09708ac36185fe9e37116c6f5c7e10ec520f68778deb107a161c2c28f1b167e1f1c35184d500920fd4309860f07f53c6e033899d167620f453080af0ad237ac2c385850af628040a48f1b0dba13e48088761036a06640ce904b0dda)) (q (ReplayFast.packedGroup 6 0x186440b877520aa411462182071fd61a0c65082f101d9081e103865d1a69081e11b8d27040e343a621c26519e63fac63682a11a71205e0fa826504161c8c104802b006a17142e785cb1902315c1508c7d1886318440b8c8c98af315c65c8d9d1b26205e269842a8c33000c40b91e90c3132066cb82a1190133ce6c382a118e91866132857d0afe322469e8d991b160a842e283591b36082430c8775208a094c1638ca912f3044c0764817800609948f48c891a7a362c15083591b3618642e582090eea41148ca82371a39000e1088c6723b615fc4bc8cf319ea33ec00183c5102d33ce4bc857d239e33cc32b8d0aa39f14042778129024a06548ef4cf399f633cc2be857f01da479c64891e10596473c1dd89ab06b233f24bcc3c105de000e67982650afa15ec2bf8cf523d2342c30d82b3000603b4648808f12f203fc25a8cfe80070acc30d82650afa15fc07980bd12f20bb4001808f0f3a32443c280f100ba33bc8f5c5ed044547a62be8656a3cf33cc2be857f01da32448f182c7102f33f440b91e5a39e0eea8f1c57d0afe2b645cc80d3136947862a6854b0afe205c1de837316e715fc42449ab8afa15fc5668b7301a626aa8efc57b0afe07bc65f511d8afa44728eec57d0c5217bc32d51db8422319c14d91caa3b3048c12151d7813619628eac19b0ac606d28e9c19303dd47464058a62a39f15342a591ce94c7142c53151cf86060dd28e6c3150dfd472e2a5853f0df947263dd878aa38f015c074497992f20bb28e2c0310e45470e2be857f0136017407851c18a5a1b7255ec3a3075a2af28dfc02b1fd146f6311829520f546ee0188fe892f325e412a51b98c96123c23351b7929625240114c078936301a8dac4850916302a603c48f0942301a8d9c51f0ade1a8c26a442b8856175c01f83fca01f133c807833c96631434598414182820264011476989c213a42c18769038146c67298f2d05163eb28d7c25d04c6025415651ad807e175c21583faa357188c2ef82990c7546a614b80430191469e486889b117237944b151a5801e006c06451a38bba178437c5073a0e6030a798cf311f0a3d141338faa9e633cc4134827b1e4d3cc6798826f1ee546868d08f451ce209f47d551a1a342396413d8e28a3430a1c1408f30a33f467c7a182711cdd467e13a826f1c4d46767c18e45050e3c928cdc3252333050c188517fa33245fc71f82731c4545fe13c917ea33339cc7a382711f0d465e8cb8275050e3ca28cbce4904de38aa8cac2c104a5464e13c8fd0a1eb1a4487a5191801600640ac518f801200540ac41c9839202640734f8fa31e46447c782751cfd464613b828d1c81463e7e28f7f04f239aa8c6c2ef07b5462e7e7866d1fa14276285909ca3131b4473051878da23dea8c2c74b1029216e285885aa30702bc08649bb83ce37024c2c985016602b44dd51818292101a705ce0d04de382a4c2c98501622a228bfc28b1e4523a6474876aa01340240dc51118c5209720ddc5fb222106ce0d98535037545f6233917b8a62160a8bcc095018545de2d785b30ca945d61b683710356097a8b9cb410ed545c628c817ea2df15142a38372888f111c01151638762069c1b841d1834e07428b0d06f0445456683d8372a29b0ec40e8513f893602cc40d51398a16158c3b580ef0ebe404c40581b521f2113c2c144078a16159c24e80af0b06206c406853b0fba404c22d8407099d44ce3998822a22f11cc25a50f38076030a86dc43f08cd406e3858a4c82df1c2c4f1416b82de05aa322c497087e100c3224177892e10fc80d817686df0524288819b06dd4186256858ea0a7193c74d504d8e1627c2805c6b50d662a1a7bccc310c962e7a73dc7c10d9610722c8c523095e16426f2c56702c243ca5d4c19b220d2dae2d8863a966b45640e34b318aca0fb4899436f82c60dbc8904b2d880610b2594d03d0e752c465888b2d16523db41438e38965b099c13e827b1c7d2ca613782711ca52c465888f2d1c3e09d478f4b11962238741408f22964f099c13f827b1f0d2c9613782731f592c4613582691c452b5e7d88e5f04ea3de2424c84915ae0eb41d18ada95af2b2c1d28b64909320e41cf83ab159921064208ba9178a0e8c5b5484190722de41ce8ad690730e9c1cd83a915d9105e3858be0882712ec20987f10ff2404c3fd87011086060420b86d289bf057c1b7910689a31c2c50e44158e162922209c4bb09be134420a81810eaa1c043fd88490825105620a841b0ff62104369442d80d620e2212c42d084a1422560c5f30be21422530c15f06dd29462b2845b02ba133a2eac70b17850e0e2ea906084a308241288382940f15fc1df4a0382c205fa4ffc3ed21f1266e14d8184931f0bbc1564979a09a1e6a474c75f0371239e0af8abf0eda1b3484b90be91870eac1d68b109183151c1d790ca90b71da4531483f9d121c1c73d4771893a02bc40d47678e1a26923abc5f5045902a688b83da80a702a4029856d11ce23a45ae870b16b61a948a783f4811b002c042405380ce02a40f081e914a2014c3ab870b011a1d64506408d811a2b1c3acc52521cd023628881490ada159c0af875909b21a448488643166a20fc55f8b49011a1db23acc19b0a2205242b389a50c861a4426787f101de441c1d689988eaf159c0f081e9141e269c564814909b2066c0af8a6116c6) (ReplayFast.packedGroup 6 0x4f400180a504220ad415282bb037601341e48d4b0786351a15dc57f06ce0eea15ac1bb190219641788c7d19a6335c1e18cce8377084400182650afa15fc0dd82f118fa03b432b8cbf191e33ac8e2877520aa411462b86831986331c11b829519c2197467241bb827a084400180a50afa15ec2bf82ad054a0d840dd8c7d03de0c1c8f4807d002e0074010824301e2204c1cb41bb999215c4181836719ae0af415a82bb19d6330c0dd8c8e8ae315fc1dd902b19ae0aec64743618006029410882a5055a04f4132857f11ee0c1c1b0825915be0eec66b43078c46080c2bd857f18fa07bc03e82430496174c2fa85bb060e0c2c3ad8262872f0e5c15ec571057a19f22b8c6771a990e5e6548d91057635721b0c57d0afe32fc66491c50eee1e6c17680f302020e5c8e38618827b0d8409e82110ae21a9418e45718af6300c3858c0086c3000c05282110ae231f417882a504020ab4311813d0afa1c445fc8bf30ac2310438b8c0486bf0d7c1b04c4192720c6c18e81470d221aa43508bff0c164274125848901022faa2b8c13d0422000c1328cbf238a1dec3dc8cd3199609942bf915b0702335c1aa83ba827b15342a58c7118fa04f463b837105e215c40264b5f8b9e2b6e34286948ae315fc2b8868987320e4c1c68ada8ae315fc2b88bab07162b822b8c57f070e0e44576404d809a353209ec57109fe140409e833e8ae335941e78d60827b15fc1dd83550cb20c9c6388211000609942b884ff0a020c6c18e8341028e470c63e80f3194a33ec6208ca10062471404487750efa1cb439e82ff05fa02dc05a8689027a15a40db86d70eba2d7c6be4ca5990232361e783d11a8d32062a5853f052a1bf263ec57b0afe07c263bc57f077931c666983cf199d31b62a6854b09fe14042bf837106820ef2634cd6b07a6352a624c31506812b7e2bf8b6f159e0e945c248178afe0eea3d0c05123d519f616982cf1936470c6894677857e0ae465191c31a3518662bd857f01e607c462443978af615fc07980f703e2323a1c4c3a107462bca14dc57b0afe04bc0f842078afe0e5c1ca838915d9000e2be820718da15f432b800284a70144112404d87a235e2001c265009a081c33b800300561c8c3ba90550eee1e6c108904504a60a6c33a8d9a84a70b5c13282a7054a19f440b861923d215f42bd857f1b163474028821f04460c9c2cb825306aa0d646c883b907820bb4079810518e118662be857f0c3215fc6348d8b195203ec3d082ed06aa0d741ac83c11ace364419983b8902f47a469e467d8afa15fc40b809101e203b402e811119860abc6634677840e013416b8003042219dc33e82a4902f15f440b902915be325c1578c9295bf0ac415b8d0e902f34f41588ca88cfb47a469e8c5b102e099456f8ca90b2a34742be857b0472366433e8c71896a365256fc57d0afe2b7a634c57d205119de1038677053647a46444677840e013416b82110cee0ab2621c57d0afe015c07846778cee47a462d8817824633aa33bc57d0af647a462d8d9b0ce219dc6cc8d95085e12da1e4c3c5079235aa30cc05d012203c2103c66b009b000c27e84ff0a0213bc1038619102e1dd482a8c43052a0a4c6428c77009a31a488e865f19110136149857d009a317462b8c6d8cae322262bc05505a247aa026c2930afa15fc04d80ed01e20bcc02683bd0cae0c9c64485ed0449310e0018619102e1dd4822820704ca15f42bf8c4318f234b48f48d910d0625e46514c438006205c3ba90450afa15fc32c82f307ae03b4621865719d5310e1328c430d063174150865f1949310e63682a10cbe34e232cc57f23ca0ef230cc00304ca15f42bf8c710cb2348430c877520aa41148f48d5d0d06326c04880f100ba013468982c523d52b7e08780ec8cb331c400182650536352c6218d590b9608243bd87b9012a352c56f8d590cb2197c6ae4c43879e351a56fc3550701081e001821104ca15342a5857f070a081c1aa837306e20c0c6218c711a960a6c6ac85cb04121dec3dc8adf18ae2db456583990701315e2be8c7d07562e646648d470656344c8e1911d193635748f1846118ad31f66a5857f15b20e4c1c04adf95be351c1958d132386447464d82d31ab92b7e2be857f18fa2b7c570864f1aba477488e824498fb15f42bf83ad1776035c64d8cc9022203b2621c2950526310c63e8c81075a0e544c78bb0990331f42bf8ae1131e0e5c56e4c7d8afe0ea41d3838f1919310e2bf8c4318fa2b641c98cf298fb0eac1c88c7c988715fc5b68acb131e0e645b342078422081c62182950526320465c8d4f16f60e544c78bca9a9f32e46408399075a263c5b74cb9990215fc5768acd072e263c5714c818afe320465c83a3071a33ce4c78ace997332042bf8ad9071232364c78af299030e941c583a118fb263c5c24c61873a2dea621c207000609946388d4b053635642e582090eea1dec82a87ad1885315e0958d529887025410082630cb216ac2d885b31aba310c68991c319360b4c62b801504520c445b98d4306ae2dea62bc38509fe14041168327067e351c18283c3069a008c01d804118a205e46594c438afa15fc2f682cf0446013402a80f11935081e00182650afa081c6a58d210c321dd48228feb0cae357230cc1f509fa13fc28084ef04161c8c80b8d4f006a357c36b8cb2840f000c132857d0afe)))) (q (q (ReplayFast.packedGroup 6 0x22e4008801d002e253406180af11fa194c073864901a237f22a5c6a50df20f948d9801100420564834832489fb16ec27e8501926213fe389897089fb16ec1ef84d312da0bbc352863b0df1135e11e83f489a71c5c385897088c324a41f6892c87930cec114822b0e421bc41b843c384220c720bbc4030ad2145c1f6814921f201a43f887e702ed0e5e2b584d68727134c1fe43078c16435217dc51110590b4e2f786250b750aee15d8b1b01a2268215dc0d701a6266215ac09b22b9031600480130189088602282078bba415a0ddc711166d04be031810c819f15f42a6854b025e081c1c2822106e606ec06782fb05760bd41178657060e0b4c15a8ca104de324215ac57d0cae15fc4d591e306b20e9415a8d8a85a715f432b83070afe325c69e89ab23c6191c1d28ad2857715f42bf8392819f15fc5b980cf057620e41d08baa840f081c09782d30cb20f5c2be857f191e0e4e17a80ec85a715f42bf8ca301da047466b4207840e04bc16991e907260b2c69683c30cb10e4e69e8d8b058609bc68e822f1a150b4e2a5857b0a7e1bec352829b87921c443858ba0840f04bc001857b040e2c843888b1c840f03342be84ff09de47a410382cb0726349c11b86dd1a6a1b445aa864f16c5081e69e82c31a3a08dc6ba857d09fe15fc2778d990dba1b445aa80d7158d04be14d80030a96081c8e5862323d209748ba825f06aa0c2c00e809509fa04bc67e8d7918f20a1c1cb412f8006472c8f4862304ba081c2a591750616097c00e84fd012a46f41108461025e32441438c5c825f472c8f480030c46097c04a825d040e152c8ba830b003a13f411084610a020b4c097450199120a1c685412f840e04bc383916523c513f611e84fc88c347a48de8ca11b161404383857d23c62e642308cd3026a35fa280c2d3059a362c88e8d188443000c2bf822115722c8446183a5009a2c4a110c0030afe14045648221009a2af2280c003075a0e841d38b37009a2cba15dc57f019e20e45b98ae0844315fc5648ab907522aea097c207000604bc15d878f0a020a6c66b8ceb191e0b4c11044fd8c46080427e84ff045e177c2ff85ba857704bc103854b0a9a0aec1b885e923d2000c311825f003a0c2c10084fd09fe19742ef823d0b7608bc2ff45e98a7e000c14d80670a9647342f442bb80060a6c15d8066825f000c14d8067040e31f4094812f057706ec12e8c791af2188c1468d8e825f31f409782070a9a152c29f83710f0a19da103c57f040e0f5c1dd82bb18da081c1eb82bb0afe0ef4001829b10960804117831d18fa04a42f4862304be00742ed822b0bc917a62f48c7518ce0a2464245018afa15fc4bc4207840e46ac8e542078afe205c10382f5119e0d9c18d85011026020c2bd857d096e2002409c03d0a7e000c2a586fd0c46204c12f48cf8006095c8e54817846a14041998367140d140628084ef032a000c2a5831b2396188c12f800b1027006483c81589003272466f465d80060a6c32e80668f4702544cd479d840608041ba479983ee40c2392c30307791a0e0229056840f081c1de465d98ca32fc1438cd287130474076429b871231c41e0829b18e20f0432e86830a9614fc33b87250f0b0c5c37d4725878215342a58817063a0dd4001854b0a7e1bf43568c548d0731f409786770626205c1178c6c8cfb068488346778af614042bf84ef23a517a62f4828b050e361a332c77d0e6601b232ec65d1af20f3c6b7465d878e0f2c6b5464d8e661df230cc5ab0c7517a667d828d1a0d179634f85ba8ae32a4c54a870d152d0e266468c68840f13fc280834306820aec32c41bb8afe06ec103838904410f265d2871717450f0e1eb8cc687270e4c16882c5192d0e4e64982cb1a1d0bee27f85010685081e17d81bb840e06ea17dc57f04422b8c1d68bca844315fc5c28adf009a088215ac64715a508861108acf07262b2a110c39907562d9a0ddc57f03762dec1cc8acc837715fc1c5838d15b1033e2bf8b7315b231845b6404d8a9a152c83240038786013400180a504ca084417782a523d215c40678ca90cd6326a067c3c9238a1df439980310afa15ec0dd80cf01ee0adc15f8d1d0cf619fc6cc8d95047212c462d8411009e01ba067c1bb079247143be87330e7a1dec3dc877520aa00c4052857d0af615fc6ae8d4b18ae344c0678c5101ea013c037806d082205d466481ed096204e2067cd5d011200c40fa83c10afa15fc11c8d55056a17142f4837f016a0d5406880d5019e281c58188cf0666193438f8d4305f620020ddc3c9238a1ddc3cd877d0e661dec3dc877520aa00c41e082211fda315c6a38d4b1a2606ec11c8d55056a0dfc1aa85e5140d0ad66aa81b1199232cc0c582b483773fb462880f5009e01b40ba81bb19910f2667a8d0b19220afc1e44571a386026c62182428793342c67a83c10afa15ec0448fed01ee1e743cc879b0f0a1cc43a0872518ae33bc1e48c4b004e013c03780b701b6104424084b119fd0f266858cf50472199c68143c3a31a0132110c2211ab90e5e3d191c486c303d4027806c832f065c3844307860e325c1698d3c860f0b241638ca8857b0c5437d42219a1632a48e282211fd90ad62bd857f03da04c43328d52837706ec64d8c4502020bb20ddc57b0afe07b4052857d0af603cc09c82ed18a2013c0378411096104f68378c56809b) (q (ReplayFast.packedGroup 6 0x12048874177890a05da6fec6bd1bd7182436a44e789ce1c226dec51f1b79372e30984369b7b1a8c851460389e2180a6cec71d0e2227126cdc5fb0f1936662488d9923a10e661c88399177d350e0698d4308cd366624881c49b2f0a147114d958d7a1b726c9c3070495364630486dc9b1f1c446024d8b8e22293a6c3c711186d1e7e35f831d07ea1b6427a8852838b1f9c07780d3038a070c274879e9aff177c834429780860a5a5d3c3a1174d299e2608a6698ef080c63b4a1b8696286a16ac2e301a20eb432482d49afb0d245d54d798f8a2082500c0d3140213a4234410b81a2042a6b2c1a11ac920662b088189aeb1dbc07787ed101645ec2324d6f887e35ae069907e9acf1dbc07787ed101645f26b2c0d1227935861bd8bc69abf13cc8604d5d86f6019a6acc149099d34861bd8d208897112c6254d5584e63bb21c9d055044509260248392829f09244298242828b053c0a24c438732310a6a9c6af19fd14762b7851c9a9f0df46904d4d8fae20426a5c5dd0bb613526a3c04102b1350e3f78773037d2cd6245840301ae2cd269ec3a117092cd61d0864b166934e62018dca9a6b015c0114d2d815e0fb441241a9805608320a2c1a9028914c629881b89a4f00f40ac4d218ad202cc0dc4cfb99f6070a12cc25906e91bc60d086f09a3b02b40dc44cb87da132c46fc48111bd346e21f8deb08ad3466069843f225e06e2669c0af1e363102265ccd30995344e3a587f88997143c2b284ca8ef31b0c88a4297852e1de2687c43d08f9342e2ee83f69a0f05a486445e58d5a179267ec49721c11f9624f80b10fca33f2677c52319dd112631684489a07121c803479186060f0a24cc499087e1e4267fc51b20f910262918409095210ca3f2c1090e961f925b9c06b16e533f624f80b10c66116a67dd033021133d62bc843f01a6121c63381bf09ca33ce3e6876a99df12a42c44ceb810233962e9861480eb0844178807499c310fc625472586ea1c941b94007800e1e22638c48501ae31c266fc24d0549335e24280d7038e3c146384cd38fda1fda667c7ed0ff9332e6658bc707322f82665c38b074a300a664c5af0b6e1b1405f4cc78b4e16bc30a4cc38486037412549798b5e0f9c2d983e912f132fe1df83dc99730244659c05701cd32a617783de994b188c1314ca3a3460fda650c5db0a99326e1088324992f466c18e4c938122039a2dac6c30d823fd22d4c5a90b6a18ea5b5c63305d202c472d42298b4a2daa03ac0750452090a647c1fd04020a9222ec24b0c22323a22cc4590a62117228ec6af0a39324627984f50681323e12582430bea3ff24c7c211131d3236213901e99130a548b74c8581a20b8c0844c8194920fb451946839e123b1c0bc8dbc8bc3178434140e382be2c8a070c0e101c531f663e83a5075a2dda63ecbe107422e8a41ec437107a10d263cc47908fa102425c451d8a3a4222349c3af06060f6c19d822f0635147628e869298ef07f418d4c7581a2070a1b1c24f06c50b9e17082e713f9310e1c8838b17551a263448c4315d931c632590da98db002400580e698d3148c254903498cf10fc06981bf18cb3c1423245338a6644a2630cf330f9e3dd262ec211048502fe1f384c10a1102f605e80bf00450516184814482cb397c2648e00828b05940a24c5b840607fc1a04c579f4e3ec42648ed098870e2c6214c51887210cc2eb905693af127c24d848513ad312e25d85650f99229645988b5004518c645388a500450fbe24b863107de11525b9c4970c0a2dca622c16921b11a2e192831b0d160c422abc4ad0b1613c427a84770aae07324ffc56513fd310e1c3838d15c131062b490f696e714347ff40698a1a01a2565c51915951536311854c964b123c8da47cf84ce2c9225ec163228904fe25e813e87c70f8c3e743938bc20e4a5b6c09523510ed604d825a84170ed473c41f583ea082a59fc29504ad2cde285855f21412b360b38acc872f146c1cb49bb8a4e26ea58ac56d16292b7e3769078888f11ec23c840f088d0f26181821504260f22569c1e70d712b360ec8ff295971ad41a486d2834b069c0e6410b80d6042a039c1d702ce06540d28072957b11f42584abb8d4a1be2503c2f507bd26ae28d856b09a9266e1f485b307ce16bc256899a93430f941f38523095e0204219499b8ca611d24bcc65308f915662ac86fc9277192c467c6471205230e8cf919c90b70bcc1ef484b967e1fc241cc20522fe0a248cb436986d2156a416c6d11e4d205e8d782a690271bb42ad46f1874a444a244c4890906125449e4489928e122449d407f87ca0f9c03f852b086513f627e871b0cb31c544ba44fd926a1c3449c40cf8b76134c27e871d0e22033c49c462586220c7a067c5bb0de225d44b488bf0cb223740cd862514c6202c0778813070a0f7406783da9027441c89088a112261e3e29690e6819f1a9437c83d7019e1e3c49290cd0a9a45ba32cc8bf12d2008440981d903ba228444181490cb1204e35283f507ba0f7c1d983b10622200611e831c8f1f157c531880b01de2d0c489865d114220644814785834213fa378c3e5236625d233bc19d05f5197629684c107ce1afc0b485088cb3101c4a846258936254227fc85b038113f62dd84ff09f917a61f291b28a9b0a5431d454b8a522ce227fc4d312da13fc498854b03c6076446b887d12e2) (ReplayFast.packedGroup 6 0x44a43678ef704ea3c5a894cef104ea3c42781ceeb04ea3c0a887d10f1de609d4789510f851a09e47764e0f9d82443c707512593a602cc4c5510fa21e0a041358eeca21f384c1348e0c9c1f3b047738e0f04ea3bea760c265018d14c64bb80b113d50b96069819b015a0b9408487450e8e35ac3af85309673148c254915722551f262948ec08f8714a435f8b388e3f0174075459da21e27fa1b7c391068a0dba1f8c56702920e2c1bc883282d705ac284413f87c217341f887c30f92416434a859d0d0a04fc38f511d9a8a35041948d109fb31ba466d42db85b63f6216cc37d05b20f5288ac14921f1444e3538ef8a21f1fc43f388dea11307a4811500d8ace356226ac5250ad62d14354908909aa055c80650f78a762942878c6af135539e60a485111cf143860a38d52a1b307847f984f520b5435601d80850026030a0dac567029206d2864c6912125430686881b2a177148c82dc1e11b81340e2b480af1a05403664683f49fff07946e84fef9fea2aea0ebc16703ae069206fc52d01bd3fb635e86bb1fe9148635485209a33066c05784871a313f66056810c990301f40c94c75872a31d25b7c61f0c7502a60cd80a896cf11cc32b4b1f8b863ffa404c5990449165e82a9045206e165c4044b1d9f0a3d841618eb2963710fc640846496332c5c4fe8ac4962f1abc2b789ab0df21bec2ee86eb0c7527f63888ac88353173c0d4499996de2b3c1ce8b6683472c744cc81a313f92c4e2b6858883472c840d181e715731c4c0334999963a26640338713164126660ba81a3078207a40f0805313322ae452d8b4502be2c5c5898b1f1636068c52d81e11572066c0af81e91332145c035900d16312c6e0ba81a30782014c0a386a919fd2c5e58b84a91636403c58c4b1382ea068c79683c100a6078455c856b16262c82796c71900cd068e6e881a3163d3c2e2b690b09e1304a408981cc8f9f3c2459387cf1ed93c267968f4704da3c8a77cc51f0ade17c23cccd7917421a943cc4b8787620ecc18847998f323be41778b1c8f331e645c383f51742277e36889de970f0bbc58e82f513622e8c3858ba10c262e1c53d84a50972031c0568e6e9e0f0e0c77fc5ef0c3a033a3ccc2ef163a0f5c3cc8a7a9df335e45d0826514f60dec5bb83b1075e2b7c7f6909117462b545b48b9b142a15740cd8149171e3fbc05991729af31c2c5d149df8d9a3f62470c3ed11c11a6e2968b3886171a6c18591248713072c1c443f38052170420d84c907e635e430349dd8b960a2c8dd49db83c2453243dc16703b6069243cc87b10f23b820e9c9df03a6276c43d88791dc21c2c4ee4ee18a4a15b455d86a50d4e17c20e9c71113bd015e02b81d29db307846e84ebd8936160a1b1c19d06f60d8a235c76b0ede1f343f684e508d53a562b690cc8be31bec1fa86d90be21f520bfc161069205fa6dac4fb09da064a353c6a70ba60fd23cccf030f323be41348283050236d23ccc7991db20a2413782871b6b3c2477587a31c211e663cc8db51c2209d41468eeb23563c226dac043045e0bd4770907720423a541618eea8f331e6475e81b11c220bd4063479986323c2c189822f047608f477f8ee11b6a3c1c34287990b821e0c40286cb0d2935761bc8d5c8baf173482d43fd8bae0ff2226c44d08320fc2850c2650c75416e264902720b61a5a84ec12d018d300660087190e2e1c2c601413d827a083283fc47d096541f60608093039938768bf9197051a09dc70e506f8b8a08320a0c3290281280e1a28a02a0d7077c2c85049895e4122834c1e5216141962b0849d223d415e0f390b09adf1f9c077819b1add346e2b48cff1356051c1f58d1b03651416256850498cb035c1ca81c30ed2319281ac27320d540c609d814a907b363c41e84b89b1f14a429284b8888b111423e4c0198021c4c38e8c3e9803363c600502996161c2c586502583fa07fc1214829833620a48ea501f8136098a80bc1e310b506468c281088283415439682530b320c0202bc52d032a064402b803d0281071e0d08163073a071a6cbc04f004e03d403748e78b861e641f887c50f0509fe13f8d968a43148485d484b8a22159c473884b1ab12c4e03381e903ce296c4cc89fd00a62d1423f86af212233fc4d58b13028e0fac55f876b1bd22c621e4c3af079138ae1d983dc8c3f188c30f8372881f11d423c840f01cd02d601781b10169387e04480b68447015415b822284ff09fc70f827b04fa39ca70fc27f1cb60a1c8d8427f85120a2c13f8e529b2f38ac6cb8e1f051a46c26cbc2831b2d38ae7998e2b05023d1a315c62b04b935ae3f380ef1ad5119e21f848701aa119c640d0f12189155e6408a3c8a0b03942ab81df0a86151c23b85050399403e21f848701a615a4057819b037e350c3b5876f0fba1d248965007804e16fc2298fff88360fc27f6c6ed2122151c3ce86f90a5a1b641fa85070d7a0e0c7f581e307ae031c31d85b30c464064588823f0626064a7f5c3df1f6309046af4f1b8ade1a8c84841a38e162c8206fc0df034601ca316c62d04bd3b1e0a484de9acf05244194c438e222ffa500c71117611b063f380ef140113863b78d670fda1384234468998861a222abc1df0aad0c3e360830e93ff14344ff475b86660d9c3ad902504c5104e28b8412879307f41e44e798ace403a470c50d11c1067e288819e9cbf))) (q (q (ReplayFast.packedGroup 6 0x6ec86382bb07c6440c0dd858103460aec1f18a0d03761ae45ad856d11d641745a48865134a11fc53682e30e4e2d3a432c50516aa2d3c0bb8a6c87c70f8c55c8ed903750aee4d188891116019c535886710ca0aea535c1bb0ada4222445c71307c52226444817501e606ec6e88b17111513962b4819b0aee10fc2438c671646350c272876b0e061f32445c1eb0782014a444c3e30e26019c535888b11120aea535c9bb0375268e56381bb13462c5c5ad4a0b8a2e427a4d1cb4f16c606ec263871300ce26ec029856d20ba2d244758a0d14da0fb4288819b029205dc4128b55015e12b44d248f182be067a477cb1700a523ae0dd8b4500a6163a474c567217914be2b480af033623a4297474d9d8e0f3c6b34727829201ac4ff8d13230518fe0cd80d119f50f8e47888ef05773b840dd421b82ce2b220ddc2bb037643a41f181d903c61c9c8a0821b0c7e066c3a690fd01a223ac531880b102a03bc3a581c3070a0f6c16b8ff922a123ae8748727057606ec1f181e322a618fa3a6c727037642a48a582ba8e4f0aec38881bb0d4a43ac35d86bd0a0643a455d86a7218643fc3c7852d07c6078c0ec90a9057623c44778b5d14de2b244d38b2f0be216ec0b185430c3a2d44807840716ae051c23a868d088710bc25c43e387c61a9422143e3888606ec1ef90ff1f6243aa15dc1bb11d623b45b082bb16560f8c221852d14d61a9455d90e521fe430c11486a70a063bfc2f885431fd62d340ec81e3158a268c0b1819b226e403c3b58b530ebe11d419e86d78972051c217901487c72ae45b042bb83761e3c221421d8a0e3fc404186d7202906ee0dd806721da06ec77d421b9dce2b1a0ddc3c10376014c35786f9043a23c4477821a843b1c441e081bb00a623ac47686af0df2086e8898442837706ec15d8a0b02c22d8435b857711da23ac1ee838507be0c9c1e084430d4a2aec1fa90c30d4e08a477f8ef916b21c9c25d8801046e27f41aa8ff303462b145358649169a359c0a4819b226e3b9466b83810ed61db410d821d0f72404c3a689ff07c527f68cc823d06490aee1ef81bb064e110c3528abb07ea08a415d8f1b0f8e1d9e8cc88008577110c3528abb04521a9c1fa83dd07be06ec19382f5047a184c192831d02862e1c8cc89fd2122150c8c78159097240ec005840f01ce0aec4e48e988c7f1d9c4d341bb96663c0c59981bb13fa0f041d9863f00a60f7231fc4c70c7d2cce0dd83c116562b1471580531b7a110a0ddc1bb165629ac1e084431b7a014c5058b5916c23c3459983a507ba0f7c3cc82d70e4e057c2b38149226a1dac3b6876f2026425c41890e70d4a2aec88a817d0a520fd43178b470c02192420c868083773c0c0dd863f888636f431f41bb8782131c029844303761c4450741bb87ba0e1478681bb0342057c33e84ff0ed6404c78b8691214614a4388916c9e2f157c2858d5921313c361d783dc9e071c44597498183c62602780c5630336437c8694efb8e3a019a73dc3451df51fae73d87ea9df7058477bd105210242fa58fc02d163d33ee17180af19f53bce0df880b09c6160a778cf5b1d4e0b0c7b64ec7833614447634eef803a00840d68a669dd71c2c5a84ee98e162d72773cac90e1a2b1258cc3c100a6078458c4de383d241820c0cde30301359e2b38d6689bf066c26f4e1985be193c2334d55881e03b22e3cd550b8e18bc75f45c78b8e09b413b862f04ca386477d823d1e2242743378f0e9dbb0d541884ed7824e031a75dc6cf0bad36ce08980c695b7106c016863311cd175e01b85d68e6b00dc81345c79aaa3b5c2e38db3047e08ec39a45c79dd6355476b8adb0822171c77b8319062a3aec7768ee9005205e4141813b1dce08bc76f80511e0127ae39780708b8f355476b85c71dbe08bc11987359dce19c477845c78b8e355476b8adb082201444f58ebb005205e403887350f763bb41418ee7047a3bc4367906c828304ec0a049eb8b8e355476b8adb08220c4c7768ee905060ca4773823d1de21b3c2f589eb22452b6e6aa8ed715b63bba41bd055106d2b6e7798d551dae08f4778822f1dbe17ac76e8db300a23bac016841b15b63bdc18c83151d763ba40bc813b1e0301c40a0872e95b7106c2df86cf07e6181c75d88210626201456d8ee89de73b9c1418eec9ddf012c7774edd9aaa3b5c11f8ef11dba19c47734edd9aaa08ec76b40cb8122032a70cd10f1c26383413b8e189d7f3b5c76e82771db506a62e7841b03521dec3bf90590f761a542cc86069b6f36dc6aac2891aa936de779826f1e25135e29884d71c1e08ec6d982751b6d135e26b85318a623b5c1438eec8a6309d41388eda89af383c26b8827225a1b1c29882751e1a3afc18c8f17062608bc11e85cd1e023c0c771912f22513afe298827500c63afc781818f12f544ce303913300e114c626b88271dde44f477b85cd225a1b1c7078f030a620c4c117823d1dd23b7c778912f8bd60ca420d912e8a633c0c77680631d76063c298513d9dda018c8a2512d80c644b4776913d1dee451618c8ebb031e3c0c298c1b102f214c289ed12d1dd6383c896823d1de21b3c892512d84ea383c11e9125225a3c42897c25313d74724303497b82f225de4bd80b1016625da4bdc97b015a27aa26bc6af09ad44b63688f0289af383c89684d7224b449405680b1154944b6707823d1e06) (ReplayFast.packedGroup 6 0x1dcc42e876f0fda191c1d284e708d105c60b884890a4a0e2c31890e7111d18c61c584890af623b4458833f07ca0044010801d002e19748d98fff0c62242c43583790ace3464483438b867e05c447688b1091223ec19383c106aa3ffc1dc857b06aa15b400b801d01d200840d6838b067e13042d787130c4e220c069893b1d7123ee0d0857507ca46cc44c88a116861b9c3b58ce1112923b60b888ed11df1c4c45048ed8b6616dc2dc85af0b4e033c468c1db1ba121de3af8d4e82e316dc2dc85a70b6616bc46880cf109623b447785810e2622fc43b817091df1c4c4b448ed8b020584389817091a31c4c458889707e222fa458c71311b90c8e191821111d9225e1f291b312d1128e1f2889682e325c448981710945225e8d9896291130f940088021003a005c8d988a490ef0d1477b484b87ca1aa44d544a38d7e128a209c6ed0825136e28f86a909b50cfe19f892b0e26256a209c57f034e299a19fc4130dda0cfc4ac8889112e23bc484834911f6255442589010d2221dc4ab857b14ce22c40d390b511a1212e19f895912b615b44254901a122104a47dcadf082523be20983e5118241043a984131112004401081590d2522264ad833f12b226ec425c70d12ad104e4ad833f12b221dc4ab89bb112e1464425890902c20d242b686b5004216dc1888919002215dc1cf88b11112137c46881e10d7241744aa8159127a104c348831e9097212c43b8956909726ec44b8919067e2564458888b12aa256c42588d103c238aa445c3e521e121de19f895b0e1a2562251c57b0a4a02fa245cdb71d7d0cfe19f86a50c86256c3888956867f0cfc46888b111f617a44aa80110b6e008448483110d4a0c7c0a381591376256c4ab88ef128d0cfe47d85e9067e00842db831100221a9418f815903b2122a19fc49910ee15fc00880170d7e19740b883b31116225c19f85250a520be44ab893d010a01ac25184b71ba523ee866856d091110b60ee842c91df066c89c913691d71afc445c57f02e202fa244c5b30b6e16e42d785a7019d01fe23f807f091122261f2814702920e5c4aa48678a7e1504560486581a62e620c8c1910b05215e1bd8d1c8ab3151c2ac47fb8dda1fea412cbf90c962e123fdd0b30df9123605980ad13a9100673486d11d1d04fe09580c6822f045c36586cd1f423ce413e8e62822f045c09f86d11e7a09f4734413f9ea209f474741179f661b447d140ab87b60f7c08b81cb1965029e1d883b3070a126424681e103b2072c4128b6911f62ddc47e8ba3136229ec50a86e70aee1adc0ce81610e162e8455d86a50d4e3be45cd84bb0ace144405387090c7a191c5cb80ab0eba1fec3ec84011a1d02ae0a4833d171d029e42a8857212e404c3af8ba111fa23ec55d86a50d4e3be45cd8567029206d4288833d21f2133c505817d0156029c032c065027d20963e987111202240c5bd8a7f14321c5c5d28abb0d4a1a9c1fa8ef90c262e7c5c5879917251f4e38889b4891b1f4c24687578e2e35e2246c48d0fa61d5c5d0871117491d5e3e986a323660f948d18ef912021c4447d448d8fa61d5c5d18b9f091a1f4c5d1855f0a1612644da84a70b0620543a583df0d4a0b5c8618a7f104a151c0e68b93019a3fe2412c3f5120624048a747578e221f4c3ab481da252385a3e9d05f103a1f4c3858b8a903b1f4c6e890bb17111f4e4128499136a20743e98b93137628643cc8a7e904b1f4c40e8dd113761c2c24c89b3142e2e443cc8a7c903b1ae45cf870b1ba22e723e9c3b116f63704292870b16f10606286818113fd1f4605980b113051e660ce851707da02bc0a488248eaf1e641ef449983ba281a246c717174907de0fb85ed1039122e35283f510020f7a232c2430eae092a216c3b107b9107e34f8fd887c7034c175900f09d22c6a15dc7db08b506ee020908f02b101a615d870b037615b403482bb1696148c82e904907c616244d384a90e322d5c03389bb141e2c6452e81a382be403a034c2bb0d8e440c0dd81a302ea23bc03441a3837615b444582bb0d8e06ec82b886680d306ec034856d037642c44454069837615b40dd858f05761c2c0dd86b900d20aec5378b5d16ae052425689a716e60f8a034c403057614540dd858110ca01a4216848d00d6107c3e887e70346035423484650c9e10fc5a8442d80d2219420182bb0a2a06ec2168a6f134e1c64302848b00ce10740f487d30d72404c5ae8b51029227fa216c70b057501a615d8069085a0aec0dd88eb0376269c10dc56d20d101a64448865057614540dd8069028e222c293899f14de15a40578d031cbe1f6c03187e70326126410d488b857610b63858a0e80d30aec0dd842d00d21ae44458a0f13e61c3c0f08066911706ec35c82bb15a6076c8674069891a2224432840305761454445899f14de01a45ae499f857606ec475c70f1376019a445c48d1112219420182bb0a2a28244f3806980d202bc3659130885b2194216888b11132224502488b89321fa43ee90131a0627fc534442d885a2224507442d83761ae45a2856b091a219415d870f085a019c24c90570fd237a44f3486583760fac8788864885b222423f8403057614540dd870f00ce07840f48a05158610b44cf488983760aec44481e71e59222678581ba90cb0aec77483ed07c73bac15dc2bb07c606ec43281e110cf440c03348658576)) (q (ReplayFast.packedGroup 6 0x1fc244857b01d6019419f89151152066c4dd8891109624742b3856d21123bbc43686e108d2245a248c76b226d03c603f84890eb203c21c8c1eb1ba107962bd83e9098215b440940f181e21c4c48941c38336070a078c48900fe01940788e9511e903c600b85af045a007407580f107220f0419f85b70042035c0e88311076e3aa475183291d5507462448e9500fd065e1d586b7032e44da075c90b067e079407581d110fa25c445c894d1c3223f20e8c0eb00ca1c4c49281a58ada104a075c1e500fe1224292905b00ca245424881a5112621c40088021003a005c455884b125a05640a480eb03a11246438833f0926019448a8011004200740ed889310960564455892d0292030c49480af09c2381a241c1491c11079603f81e505bf374424441e583be12220ebc8dd0c9e23120d2c167003a005c07581a483a30cfc749917701aa233c76440e9870a44d2071c149140501fe0748065124201fc4b6857b0a4e038c46c8167035b442c66440e381c6079419f8065124223fc0e885b3003a16bc00b81bd01e21954495407f9176019449080e9035a23640cd801d002e0cfc032892101c6253c07488ff035a03c446c856100fe16040e8843f18ca24d40f18e9903ae14ac25841d791fe243c8698f05237106b656681ac83a3033406b81d711b103a619f894f087e038c0328921113a03a44b684831176213c40580ef0fce0b7c47f83e311b246e406681d1076206b21f1c15f0336299216fc89d129e0cfc07180e912da120c45d884f101603bc16f81dd11b2057c0cd81bf01ae23fa16fc33f01c603a44b681ad8cb224d2074c8bb113a253c4d0894302ee222c4b240e380ca248419f8011003a21fc071889d117603a449a8493035a253c06183e3015e236481c890f068a38420d6c0e301d207ac43f8935067e019449081ad05d6124c45d8011003a253c06180af05be148c24884e18b0a104a248c3e507ce395c219824108610b7e45d887f129e02bc008801d01860cfc0718493113a005c4a180850966251a074c1ad002e007416f80e900ca436449042df867e0194490887f035a038c44e88bb05be23640af862685bf069c4ed41ad835a0cfc43f80d511fd06b600e801701d6019449081ad11b242dc48780e3067e124416f81f3076225d427088fe892325b445d80e3113a0cfc43f8491109e202c3f3863d21b6253a270c64f07523ae216fce9b11fe193c4ba41ad90fe038c44e896d067e1244069815f1176066c423884e81c70cfc07181ad11b221fc4b6849101a622ec0cd82df09c2189e4ba84e5129d138627184e91aea070c383897485bf158c0cd849101a613843608ef2835b21fc07188d9067e034c00b801d01d223fc0d681e7126a22ec16f819b18ea1dbc3a490c5129d06b647f833f01a616cc2d789750cb6414a071c0651242007400b80e312da03ac43d40e392ea01944908acd0e2a24d2032c5b30b6e16e42d785a7019e0cfc03280e311a206b446c89750c8e16cc2d7865120b6078429189430d7225941f28f1907da253a0d6c06501c622ec2d985b70b7216bc2d380cf003a00840de8355035a234403280e3067e004426085af0af626ec445856d113a25940ac862712ea05243238abf1d920e2c0f4887e81c72344032833f09a626ec38588bf11161c2c008802102b215b445089690292038c82e8cc7128a181476240e3829214640f081e911ba220c26c80e30d9a29824a3c06b1b4924266f389089283222c46a48d78e1a235a49ecf891eee09ec795493b9f063dc413d8f249257192c74d452b8a56311248cc70f12e11d4e1f2856f0ea5242e2c084889213059c66448d191a20194484871312e9242638c88d092030fb42664397872e0c644d548ed83422cd2468c065116324d4444c70b127120e603588390a52249a41cc3e507ce018c0358dcb124d14f60ce8563109e02b41bd90088717034c37384930715038e0d080e2894701a441c8e1c86bf437c89a417182e222e42b384a280cb019424441c787ca46cc4a041718ac6157c444406582e20cfc032835f038e3ffc43841c7838e234446441c78af6197448283550aea0f940de81a101a6071c3b991b30ada22ac777892d0dc212ec2b3853d087e24a21afc9bb00cb14940b8833f00ca0d7c42588b120b62352458c33f00ca05c41af88b111da10fc008884b004205642bd83550aea007425d85651ba207840f488a30186218c0ce8149090e02bc19e8e070eba16143ec86e11ddd23ee35b870891db149482d888691630cfc032817106be149482d88cc86bf23244948355109624b425d8893115605242b3819d0a4a23ac01085b7062200440ac8575003a10fc31888710186121c057833d1c061d741af8cd310eb18bc55d463183be3742032c171067e0f9403291b30ada18c4449892d10ea21c482488ab02ee249a43ac3e5236624b42b281a108d21b9c49c46319ba215b41f291b3034206f42bd835503d23bbc370863110ea222443c856908d121d621f81a10aea159462584690ed62afc4414631887e06842ba889910be2284625876b0de111a60af8cf480cb05c46e88065088324a40f4887480cb2c5423f856d07ca46cc0d081bd0af61b1c1aa833f0aea0044010801d002e22548db815f097614445918eef115e1dac3b686e10ace13640a49013212e1f3488a8b2d02fa110401680648717) (ReplayFast.packedGroup 6 0x1dfc3dd877d0e6612fc02282fd1a620834699842b07fa3134208802b00a201c42c9c32306af05d417fc651195d0bf602284bf191a34cc2f083f90bd634fc20886cf0c0d083625f82210cde34da01ac035097e0bf2002c4bf000a1e0c3bb820d05fb17442e58d2f1a6e088463591c5050e34a2106c0050f061ddc01ac20d004a00ac01a8c4d195e196c66240059a560cac25f80050e5a1dd417e9123044a34cc2c9820d007200ac697842b18990bf625f800100a208348378c4d0ba234cc2158d2e800b34a4695832b09f213ec10c83430aa6154426184c506e60c44691835705fa0bfc00288088d2700ec26084c5012234d232ec3cf0701196e25f84c50cb3062c0ac4655851209bc69b4651897e13146a34527996e05e4629446d996205e462743bb805605e4332820c87130504397433984d239ca0e4c1c9067238e413b8e5286730a3413c8f6c8393396c7ba82751f5905560aa8bf2817f16842d1865280ff40cc8a44077802e0074073405f83960f5c1dd86ed017e072c1eb807f00be04740f5838903e20ef419c84f905ee1614236857d0ab6072403b8247053e1bf205fc1cb07ae0ef40e583d700be04740f5838900fe07c429382f70b0a11c403c857d02d2412c62d80bf0a120eec2618ff5084518fe28690ae8c7b18f424f849b139518f64e384a71815061e24f863e80ff072c1eb811d00fd055638c8c2a813b026c073407f80fe07c204cc0150032039a02fc3d7023a09041c481cb03d607c4293805f032613ec02d81c901ce0274328405f8caa0f5c08e81cb0712017c04d8099013a19442a8872480bf0f5c08e81cb03d6061c32a823702aa017c27c90a70779017e0e5811d01ce017c32a83d703d607c4293824105ee31b41c4857d0a122b0431e86590a861614061847518a21e3481646598c7a0bdc63686588c9b00ac391864d00e119662c4857d08da12a41b480c3205919561eb90868ca307c42be856d0ab61bb41dd464383ea07947e6436b8c360b141b5463d8d7e0ef21b5c7a1209e09521b4c36b06d118b6081806e8c4f39d47a4828b1fb517a60a1815882cb059472a45c98912007400b84490882039c2e488f703c23744032848907ce0fa42d985af0ca611d425488f9088221a42f4888d00d6005c0088085003a112407385c911ee07842d388ff0c2a18146dd45e9891217244dd88f68b931c4c48141a585d206922cec34f07020c9c76e456181220454239871e8a571a244cc44fd805a239a1b0c02706c113962889114889b172422644e18b9640d2269c10f1971120e288900c88bb173439a444992f20192220c99b00c902860508448885b028431644139b2611721c8c2e90fc902e62b280b886bf158c1af434b86fa347219fc03b20ed0c3e377830e84ff09fc197c2ad00d10c8e0bc807083cb172c7f441d783ae2ca44ee41d78062114407c80b683333ce43658f3c82ff172c8df40f181e23b941598ede81e30ae41578ef481d714b40ec90b880ff15b42c78b130a4e07aa032c17f033201fc2d985af0ca203c4032870b117d01962b6806501d601fc19f90b100220084445815903ae24e4449892d0c8e052476441d78022222c01081590ada424434986910e16244c4508969069242d20d6c713117d06660788199111201fa0ccc07f0e2e06620d2c0ad0211066603286ed01d606644b8856d137607a445f86fb11162284441869109b225a20ccc70b00fd05fe269807e80cb01940bf807e81d701fc03280eb02ff1c2c49240eb833206b40d280eb00fe075c498820b1172226c1a581d112c60524008802102b2146448691a70d6a05840bf86910eaa425c3d287bf11fa0e3c19782d905f20c8a0ebc07f033206b40d2889b01d6074445c89630292082c486834902c2069c37683b106e20be44b886b30a3205fc3aa87a5065e0ea447e41a5834a03aa0d6c0eb0afe01fc363816703ae079429381ac83cb03ac0eb8acd033201fc48c893083af03ac0cc8065123e0194492807f03ae1c3c48a41d78afe149c0ed86c71212151c82b4199833203aa0e8c56f0825041e0318106833301fc36384fd00fe1c34032892500fe1c3456688bf114210b42098951110615bc8c0896881d701fc07588d711b903ae07588c901e31c6403f40eb92822334451833f03ae03ac46589a110c602bc008801d0186131c2d980210b5e26ec44381590ca2120a075c59d029226ec443407f81d6019403f81d1118d01fe078819912720664270848900fe22fc6e889bb0ada424444b81e911421a4426c8882833312242b68198837f07a42c84199888203c403f84890a4a0cfc2c484e5125a066483484af112622ac4938177125106660788441091201fc292858908fe139449684e10af603ac19f887101a607941c881990cba24140b181bf125113962f4807e888301fc244833f2112415c425844110f222640af88b509ca252a220c07f091214942c4847f20ae422419f8441110a21844578647067e10fc0af848909c2350c0cc81e48883122403f902309c203c419f852b0882422482b885f029214440af8567033612ec2ba843f0ac21dac89b913510d6190c3488d590fe21c143ec4561a026297c26741bf887e15d40df876b0ede312c3f6870321b514ae2b3848900fe415c292858908fe138419f852b087e35bc05787db08b618bc211452b912a297c26c44e181e2))))) (q (q (q (ReplayFast.packedGroup 6 0x34a41768d1f09f213ec69283cd00520c546918035047e08c46998d0d06820ca435286d1175d00d6657800519e200a418a8d23027615442a9837500020c9c1518d2905da347c69283cd00ce12fc1108d2f006e13ec2768c4d032605e450f837b0d4a052c517874f0da2050469982331a1900a669482ed1a3e34941e68327097e08846978001195e13ec2768d3f005213242e68a2b006a064a000c00519e215442a082bd000100d619382ed1a3e001467881fd0d2608fc1188c951a6634343678223106e1a5a014cd25064e154425f8541005234bc11086fe805334fc2a885410dfe0014678832702f23134662812302ea0a8c11f87ff1a66104475d4001995e348c0008d2507820c9c1768d1f000a33c40fe8179189a1a4c118823f192a3434699832904461e1c3d686d1069d00060c58caf1a4604ec69283c100523434194834d0f521eac82a872d0ea20c04818859900020892014c18b1a4632bc69282ed1a3e0014678823104663134699802920621ca43d78034831700146788211195e34a42a8855306ea348c692832709f613b4034837b06a60ca46868231046631340c98d3305fa05e40c58a2086a700146788d25078234a41768d1f100e1cb43d4834f08761b440bc8d33047e3132193c2ed1a3e34a46358281000a33c4191c21100d10c462a8831905ff150437d42fd897e13dc2768827086d0bb61768c4d000a33c417e8319195e00a4117823d1a1a349469980510bd60bfc697841b06461cbc82a822506520c5469142ff80a200146788319195e00a425f904708220c5419183891a450bf6176800519e212fc69f82fd045e08f46868d251a66170436788271a6617ac6268051000a33c4697841b0c0e207c82a822506520c4c69142fd9a4a0bb46268caf0052001467884bf02f208bc11e8d0d1a6601442f585c10d9e0fcc6979047082244ca176c005047633c2111c5eb044508b615c87a0841b15042768588841317bc11641a98a8213b409681290b15062e25f818a81bb106c27e4059825207ca002cd25040a001468681ff1a5206a468f83cd04f601642fa82090ef61ddc3d6879b041a0bb406e8c95057e34ec17e822d898613042e98b3a81bb34a468f83cd097e03741938239069a31340ba8179195e331432882a500a5083668f822d192a017469483cd041908b607d8239189908362fa822d04720c9c626834d020205d40bc82ff18d508260d48d1f1a5209ec3918209041a172c69b40598352347c694827b040a016417ec2a700d1016602c8cc4841b12fc01c80311a5e08846354059841a313425f8059007e081a02cc20d189a06a468f8d2904f634cc1028d2f00b20946152806880b3001468680590352347c694827b0b8a08243bd87ad0076048c32d8caf04a210440428175006909460d48d1f1a5209ec2e282090efa1f2c0028d0d03fe130c260866708ba34ec69f85fb167908360d4820500c6092a0d4c0051a1a07fc26184c1041a34ec2fd8235189a094430e85bb0ba6176c2ee8d331a7e34bc36781a884a300146868237040a00146868235189a00ac1888d290caa1c8c17e877b20b21ee43d683c10986131469982511a5e0d4c69f86cf16be16746914353897e1782128c0051a1a083469d8235189a00ac69486550e461df439987cb1a6e106c803844d18d634c42b08c95009e0942188cd29079e0014686820d1a7608d462685fb03fe130c26084f709f213b4124861d0b76174c2ed85dd1a6634fc36d8d2f086e1b3c20d8be884a3164c32642498aa2150437e420d800a343411b86631a65062e208841b223634ba01ac6d107a60d4a002c005097e00d43be8733031617442e585cf0b8a34bc69b8d3f1a6608842158c6b189a00c402883fd00de01b42088179049232ba0c5c0350efa1ccc1068d2f0072062c63582510652348c10183110d26313402883ff0122001466281cb20e50c460c58c6b06ae0c440918cc48623331401a82510652348c2618327098a0c4469483550ef61ee41dd8d1f079a09ec1c043bb806a001412883291a46130c19384c5062234a41aa877b0f720eea1abc035041a34bc01c8c9500aa001412883291a46130c19384c5062234a41aa818b18d61df4399877b0f72313432c835701f6331468f83bb87ae0bdc132865c86af0eec1ab806c8cb312fc26280f3077601b465781751a8d09461288d2887ff03cc08a806f083234c2128c18b18d600d43bd87ad0eea41541e7834d02ea19446578c7702f231343498c9500aa448c10f8d33056e090468f418b998a0ffc102818b098a0c9401e84bf0cb1062e10283ff1a520a1c0c58d23062e32bc0d883cf04a1062e10c85530aa212fc26284f909f60be41a083750cde32bc01e815903163312337c4c5028e1a2a316c4bf098a00f432c43ff806a083469780390efa1ccc39e80050432313402883fd00de331462684191a620ff401c8205097e34a41438243026a017c0e98c9507da387a1fcc4bf07f10bf61558068841b1df4399820d18d618b425f82fd0cde313421483fe8cdf00c400284bf098a01441fe83bb00da32bc0ba815887fb03d41fe462d800a00fc0248c4d195e01440bc83bb06c20ff60808c95198a017c68f42fd841a31ac0188d3105fa00fc0248c4d195e014408183ba85fb34c4635877d0e660bf433c8d3285fb12fc21583fd189a1044028862c841b) (q (ReplayFast.packedGroup 6 0x6ca0d2c6bf0d4a45a2029c05318421c44612405388562fb4612856d00a6074c844841880a710ec57b8439146e014c6048aa102162e32029c439146e10ec57b842b02be30942b6894b1292148c677905d16262a8460d847f0336034c59186470d820e2c6a187450e162f4429c81a51846108c848819700a61a645da85b51b223fd221dcc250876308c292905b0e262fb221dc70b184910e64dd8bed08571c4c61244198e16308a085c4a501a2042c1ffd03311c50da61b483ff1e8a0a3471443ff85120a2c73843699d163d3c1438fd4814302841b443fd8d421be21fcc6ed21220f4e2a3837484cf24ec1e9826f04cd0f4e1e98f428013002400980c8857f3e2415f8ea487ef38046d081791ca10fce376837487b33e9c72a82751edd0f4e49d82691e5d099e7c182671f510f461f383e908ea01921e6c12b07bd0f1603487cf078a0f3413482831e510f3679982771e3d0f163e78b27051231820e4c1c900d10eee376862a876b2d0c89b8a288743425436e40e982be120c3f883db01de03a209ec5650c7d00e601c85d102790e262b786e90d3a1bea00fc00f003e056463b435797360eb461d4343868631f456a83a31619070e0e1835707122e6c61d8bd918422c14616864f07c615dc373819d0ad2035c21f846a871312ec24185670fe203bc5d48b0115f22ba45868575087e067437387d886af2a341ab8aac86ff28ec6118aa515f6120c1b8cdd717510dae1bd867686af2aa452a8ab503422afc373876b154615d467041c3942a29145208a39144a27b44fb8a4d0976159c2ba80d7087e06743738cf303850ce660a8b09184a125412f428595ae0a1473b826b1f150a1614082691c9907260e4828506ae09ac19c4357850a3e1c1408e48850b0a0c142826d1c7d0ade15b8f5686a7216c034434398fa2ba219fc49707da116212dc03b067e41f204fc25b076a027c0e6432f8ade1372196c61d2005006638b8b0e801b006400680c886431c4453d43078e1a29ea176c3ed092a2cda12fc15f0a260d7a12ac29f192d073e2d6906680af07640b38057039d081e809848283af0ebc0f183dc8357002417a821308c902060408844823b17a418e411984be10b412e81ab0ab5044e14581d681771a2429580bb07360e9c57140bb974e2b72045c30707e900fe4d5832d19fd009628481130642047428481210232095400780250176311c66e845119c646f401f8001046e08240458cc106d633a205dc4bf104e02ea012c11d0a120c8425f8827004a02ee65e827105160bb48de8ce2804b0474090811904aa012401280f3040e1cec05d8cab03623342103c207023a048408c8255004a12fc079903d0e62311c19783f70b460bc483d432f897e209c21c823719820cbc65e4255897e31441fc420781e6046408e84bf104e0004090820704a90cbe028806f1fd210442de83f684ab022c6238cbd19c6009c05b873f0e561382103c08b097e081c685803f001e00942088237041202dc39d87370e624114660825518b2014403742558c360b1412a4321823a0484284832119b90c9e2d086188643142408981210a820464219811d0b160bd46238cd90832113c5f2871d1815044e089811d18c50c061808b810e322e82180c7170e3a2e0a17fc52908650bf633a865f1df90ab60ce882b1ac90a66115834284fb01ac8c142198742061a102d04903d507ee16182cb1ec9053615280b5962201a2043c2a70f9e01a2017c52d214500160a681fb05ae0294197802f000a0f4413e4005805e00143358cba800b053417e81fb040a1c8c3bd87b9005e00141aa832104f900160028001005e07ec0a682fd040a1c8c311877d0e7a40ac1318087043203dc05a827d8cd6362210cc02f0cd6329a102c14d005e19ac68441fb829a09f2003c055000d05362a0814d0317154437e414d800a46ac000414b853201a201ac2010986130431185df0b7500be01a802f196900d60178d69029606c41e88035000a000415a91d7005e09941aa837f029a1eda0a5c14b03620a0401a82fd005e32743da873b029b40f48e28cf6829700bc6b44035805e35a401780351ada32d4002800105ae12fc14081b1078a084415a8067193a0f6407b898100a500d60028001040218a410c802f1ae232d46b48281036200d414c86711ae500d631482010986130415a911114b632741b382b7063e34542f18034805f00140008629040213e427d818b040a0ab41328281050a0ad410c814d2222097c1b38087196e361464f8d811ac6052c01781fb0276345c1a082b700aa088c19488f3000d0536002800103160ab413285530aa2053418a83712221086626184c10bde17642dd414d89f213ec0028001055a0994140814d04320d0c16b84ed07a61b646c68d7707b61b341958bae829b0c7c68b911106060532156c32303170014000862904020b5c0528301064a0ab417f818b0bf60912190c1b106fd0c0600280010c52080416b831b064a4444181814d05fe091213ec27d050233e217fc4c30982451a17ec031005e32b201fc4bf09ee13b41038d0b007e10e215ec4730965089625f8826800b0014135824d05ae0294128418b8986130459e414b8c5e187426184c103fe17ec2dd82150642176c68240358bf616ea002c21104d601a2000c00519e20c4400040298aa20bfa000c5510a821bf40028cf10002) (ReplayFast.packedGroup 6 0x6d220ccec306350966147841900d105ce4dc8ff7132d05b60b9816d0e420962071c51101c5067e0b08345033d108605790c11ff510562868d2c880b13cc2838c8087ff26dc1c389bc87df0b8417589b287c70d148648de4878b0e546b3438b82922cda1c0cea7211a3db20e3c487038d0a9e15383c486c719cc7d44357a35e021a097c147036204bc346430d9ec219b47b142fd82c20d140cf8ef715c906e60ce8379037106961ea87bd0ebe0692147c37d00d10816102905c834b310402941a3834606943898c3c834b1c640d1c03317fa1c2c5ff410b821611da02bcc711e0a0f8a019c057006626ec18640578066015c1478acd089a16045668053034a125427090ff0a5a43343528abb21ca01f40b18543218618bc28181d3015e12740e3846b03460cb406884750dae20a203ec1e300f906960b483af034a1252147c03300ae2b344dd8b0505fa074c147805286a717448b742fd8066078c4dd85cf00fb14b4872807d1abd0a3e5cd8357030d0866108898f22f20a9a0cbc1d91c55015e0198057137610ec5ec40578066065c0ec8053033a08640e9849f13760a3c373870b0e2230e44af89631c56015c5de8385014e1adc32482e30e1221644188abb221243fa147c49f015e30ec4b48967092a015c6e280eb014e051c03182e30b160cf210cc499032f065c019821913760d4a10cc033043226ec17e421980a60a3c0e9819700661c4410c89bb17350d4e3888bd885fb1134582428f8066078c0cb828f0f1e32fa147c9bb0e221c2c61c419797ba065c0e98053161208645cf41978066078c4dd8053173e30ec24d84950f1e216c5df8b5d01af02cc1bd8633049e0b7414787930f2a1ec43f1853306c500ce06b8ab101ae00cc45988b51dc2156a085c0cd01de238a06bc10b0066436401980530ada035c4fa8a49032e074c50982bb875a061a0e3c0af0ad210fc6b782ba832f42243858a4681af00cc085805301ae074c0cb8b090e163a545834197893e02bc0e38b9f1d2a0bf206bc56d03d216446f190891baa11fc1a9845d0702035c46f82fd0fde1dcc1f1819686a73de432386491729071e06883ff1909068e5ca83ef074e2ee20bdc3a7030d035e5848b9f0a563c1406b410b8066042c0f08dd1034600cc08581e11ba215b482e845d1baa11fc82d84f500a605ec0e980af038e0bf46548069018e027c1278e0c85fb1c2c5ce41c788ba10540e9806b015e15a45cf82e3021a1d1c3af84fd195201a20bdc05303c237442828381087e15d432b819d1baa15a40bd81c70dce191c46f8ce7199d071e21f857508fe2e7c32588df1c36339c3f487ed025a1ff43ee82fd0a6505ee0f080b306a5042e019856d02f6071c5118ae717aa0e2c67781d3179a042c5ba41c782f600cc2b68053038e27d451f8de303a6086450941c782f600cc2b680530716074c234840519de071c46988d51dc1071e58a847f0b321b9c1d28abf0eda1dbc3b987c10e922174210893f038e3b82210c51700d6460c33d866b09ce1082234c56d070233bc2d081d300a608645cf870b0aed117660a870b18250e2e2b690891bc60e062ce8c2e82f700cc2b6805302f6288c573815f201e074c84481a397b61c2c5ee417b806615b40bd89f5082a2924844838b03a505ee22f806502f600cc029856908ba074c0d186e7070211a44698ee088bb014c019856d03d242242c8845d032e2afc3b5875f0b960d4a22ecb09182a057c4768b9e880b01942de43ef95fe061c5ca43818dce11a40cb41a383462c220cbc70b160d05ee0cd819d15cd00ce186803308ba2912019c0330dda05ec0d383b106e6065c2e88494832f00cc0bd83b10dda069c1b985c10ba230e20bdc05302f611340cb84e10a2611ac24d8f00832f00cc0bd85d9092905ee0198053160a30ec2e08c390c322ef41d5817b03a6061c5cd417b98762ef489b876b0fba1dcc35b83ab0b8230e40af819b0af225844ae856906aa0f045cd864919ae065c61685370a721b94371817b1822125c28b83ef09d610142cf8abb0d4a1ee482c862f07ea1a5c22d832d1fba02cc1c04619806617661d784388ba32aec1ed86a70a9912d663c84b48a572e7c1f18c30806700cc186c52b155900ce186843b00650c36019845d00661744029830d0a260674352849903a612743b8853d073b051c19ccc9b00d10c3601985d100a60c34270844d073a1762186c43921ce0e142948711067100ce2e88bd90c3230ec8b58bbd073e126452281d300a602bc55d86a70d4a258c4af849f0c5618dc84a90e50a52363c608806b0066022c64d86e90d1e0c34693462b80d2031c1bd82e91c2639ac1eb8e528c332c1430c8bbd18761b9c0cb86491735186e2a185550df51866522896312be014c61d8abf0ed61d7c2e580690d4a2aec20f85e18c6e022a2ecc49b04bd174624a85cf8b8230e22e5c19d1a4117063858c3a8b4316845834415882a291a1c5c38b0de116f64a98ee08b431c2c584459d8e1630c22cccc1502162e7a2c9c3b307b506ce0d9858ba1a204322bbcc1302162e722adc70b155d14ae3888ab089fb067442b44e18e222efa26ec1ed07bd125638b8711187911ae3888b9e88bb1c44524436387360d8a21dc71117b9035e06b8d38885710ec215444f88fa0192226c711161110ee38a8c4288731a9486181a488571c745ff4419815a))) (q (q (ReplayFast.packedGroup 6 0x3ee21e3c647172d0f167a48e7504e23e221dec0d110c90ee6324864716fd0a661c286c305310ed678a82c51dd90ce610883388733341c30a43959b9e03d4753438fa31239c20cfc0ad033d0e1e108824486fb132c3f588de86f3109430a40538e32014a1a3c34714350ce608e8c9a83ef07dc3c5403f8d5e00fa175c3d1088d044e04481128243048488b42e580561b7a170c56709c901160228c8c851f048403c427da04a104a0d9c6a31df105b68128d928157026c055407384521be2029c07300a6068c854816d15be06cc5a2847f0ad6014c3578d531356051c1f582e51bd21d1c13e8cef051e0ce4170427d8e2609f20d2c713149d05b685482eb15be06cc35c816d00a606940ef89bd07fe25f44e98379068a15a41f783d50f7a1d7c8709082834b2b7c02981a506730de43898be285d705b4029871317890b963898c2a85c302bc0d9851b0ad6162423f8338851f1c4c61b427d80a6306452782eb093e09f20b6c05300e6068c38981b30a361d4c25f856d0af6014c1708379051e1abc6a9841f02ae26ac4b98be3060605b488642e185c2069638990a90366014c6a98147161e30ac2b48a4f034a2e92170c71300a60b941708c2a85cb014c1bc820b17c50b862b480530e2606cc5d290a9149e146c2b686af0416354c4d58be3028e0fac84187630e921f8417085891b8211fc0ef89e50842460c68180cd00d630dc8028c1882db2674376816d05c90ce63578d1a84b30bc4034421b87ce0fa4227420595be068a0d9c053036506961ca883280a7086c26a821b0eb2086c0d28073040a0df42b685251d2a014c1bc828f1236247455d86a504b1014e7ff81d30e262efc2978052840b086c2b681a500e60f04102805306fa066c3898399177e292460a8ff7068a145c3b584df0ebe051c6a786a506710df63898b0886df18dc84a42fd8e262c320d2c07305fa086c26a87591d2a431c0e98713177e29245ee82eb070e069210dc71304350d2e6a6841c834b06741bc8345034906de0e881b685fb1c4c318821b80e61c743438c3a836f1bb40d3879d030f15fc2b781a7097e1f1c8d980490d46147c185910d133a41446a590951bd616ea0a2c47700c901ce38981b705fa01cc0a2821b161e27945d28395030e30aa0a2c71305fa01cc5878145149d0bf617e81b700e60f042b690c706de1c4c5f18a4f13ca2e941bc81490a220554210834b01aa33bc61b436f8e2606dc03990c7149e0f8c1058bc485fb06dc282906b05f90d2e039856707822f8c52781551202306217ec1b700e60f048638713149e055461b817718310b662ba9126855b151c84d425588320c720dcc19b033a2baa0dbc07303670f04600415382a6085c18d4145829205120cfc0b313a105ce1458e1280e701cc0cf81b30e26440435d86bd0eb23a547ff8567036e220c0b989bf11021dac7f7875f00d212340dc41b785d609520d9cdd1078207ac35287591d2a1c4c17e419f80e61c4c74a87590c62431c0d983b481c71c4c16c40738e3a038c2b3819f0e261a941e08ba3161a06dc5f0837900e6430c07982ad03e2051c83141b792e225bc352852d07821e3c1de86d9219a1be435390950a8e187a0cfc0e30e261a9429683c112de2e8c4b882e101be278c36c86bd0d763fbc03482f706fa02b40638e5281c7038c389819e81c7038c1a587130e3a06da1a5c0e30e261a9416c871d161a0f141b7837d17861e445b042d98e3a2e8a071c0e305b21c4c0cf85670a221c745e18be121ce13342948c1707da30a2172c7791fe90b66389871d149a39ec5f040e38dda069c3ce80e30e26082c38e8bc2833f1c7452640e38e260c2c352871d174625c4526838f01c60d146149097033e1efc60b82d90a5201a46fe8fee84b318e42f842558ada1a9474a910121fe1af412a83790df60e0c49289230fa9095688086bb218e3a543ac868907820ee4352825900d22aec12a8fa484b31a9486190c71d2a1d6487f8b1508fe159c0568259033a13f43ae87610ec603bc3fa8749021a018c346814706962b8480e82e509c62eec2548bb71a5a2eca1a5c5671b5a184c57a89ff15f9096622e8aed0ed6066c3af834a836715b417586a503660de414786fb0df21ba412c41b38eb21a942b6852505d606cc55d86fb0c721ba412c83f1078e244c48885f087e306748828c4114790f1e3b0909701c6228444f85f084b318dc74a83c7145106ce74a87590d4a2c5423f82eb0ace01a40568259143a2eac0a48511099a06cc1f5806300d621145d9425980d202b474a86a50ada14942b382591142227c51484fd0ec61f8436c83f50d7a183c30987d514661bdc51e862f067d09660a480e3210209621e3c6391d2a1a9458a847f0a4a24944918bd31fea425439386d50c122f3a0dbc44d149905163a683c70336159c0db8761212e144441983cb21b901ce03991010f1e2f844f1896f12e22f0c1bc80df161a36b40a3840480e7440435d86bd0f1e14b474a814512de25c45e180731fde3fdc614819b00d221dc3b543b5937e26e473d897e85fb2c5423f856d0ace131c25d8631095e12b43448469033a0bf42bc83f1147a28742ab8a43076a10fc3b587cd0fba1b8486b845485fb27ec57e82fd15c111a6514874d15d911765768ff7175501ce4f1896f12e201cc586430b8dda0c2a226cb0d07e22f8221dc17d0206) (ReplayFast.packedGroup 6 0x1df439985a106ae3b8a022c23d008a0aac26a81f50482377c7dc823d008a0aac739817300d20bbc17880d905963c4c02f856b1f8a13941e580af16f90b2e0fa82411bbe0114739817300d20bbc178823d05560364789805f0ad60caa06cc0511d6a03d416585ef1aa2117c78980f5011207cc0f88175037a03641b042cb9d6a3f6c168832a82e708f402281f502e60aac26a8571026a3c4a0b9c265047a011415581f51ce609046ef82cb056a0d8c1c980ad064205cc02f856a87270cac2b5835187ae3c4a195c7d313610b2e11e82ab051603d416587d1135d0b2e26a8440808b09040fa8ddf00a208f47a3802b1f720b2c03482ef05e20a4c7c3832b1d6a0d447e880450242190c7ed87750bda0b141c943519e26017c7e283cb058226b42538b80865716547a342cb83ea3b0410fc1291e2507d6120823d043e01a417782f10cbe07d4155846900a201bc16584251e9201a42128fbb05e20bbc0bf877b0f5a3c5402f81f31f8e05d460083cb06561b1c1a844258bde1092165c23d055613542b8406f8556197c235806f03e607c40ba81bd05963d2474e8e230bde354404480f506c2117c06cc0d90e821cba165c175005605fc3be8733059501be2758edb02fe1df4399802b04e601ba235c67301fa3d0c2df859902ea07ca234c4d51bc107d632f8673043e01a417882ef048208f414981f50a5e014423581211e923eec0bf8f150eea017c82a84fd08d23f1a235c0510ce608f47c18fb51e8605fc3ba90550b32017c2358fc08a5f376c0908de083eb19cc0fa80510a6e011429785c11e823a74791802d0b2e1cbc1ab45c180a200ac0bf877d0e660d5a2dfc02b0cca05fa297ceed1d2e14bc76d45bd935a014c4c145379f063ac47a1852f8b2e1dd40bf41f59b7e36ac6e48ddb0b2e01143ba81f51bb113ae70980f51d2d03f607e8e6f01ea3ac207ec10301fa37e21abc1f302ea0b2e0388273882212e210fc23d043e0aac32f84d50c4d087e1328db304ca087c22e909d0ae1087e11e82410cbe13ac339827306ae04b41b183c105960b1c2978757043d13ae29b845d1bc10d8e13282f6856f0adc1b18fac820b041477842b1856213ac7d642a980a20aa2190c32114fd16867b186731ebd11de21686570f1a0ad423b459f9e2219b4789459d970a1c445c045999e1e19cc78942af85e60aba10fc0510656087c3c387ad069d164635e85ef0a96470404282468b1737246ef82791b4515fe2bf830c8aef15dc2c545278a4e35a22c5cfd50cbe3f5a2bfcb1d0cda3e1c1618eb48aef198c3368fda84e73dec7dc82731e6d11de2fc847682d705ac81f44a5894a18f22bad18b0ce619e47ea45718ae23f4c32f8fd08ae319a43398fda89170f5c24540f99bb6368c07c8daa8ad73f6c7b182cf1f890c1e1838f5e8a673f547c282791ce10b1e163853282273f547a281131ce1156e2df85c51e8d145e28b8fd4858f0b1c75082c11d490b1e16682c71ead14de6df8ddf04e63722299cead1eba0b0c7bf435786ae3f42297cf7f1e7e09cc7e2452b9cea38cc1628e3e876b13f402f83b48a373f5c1688eb285173ad46fc828b1d3912ae1458e6a88831104255828b1fb60b4475a44a389463d8a28bcf4504e63e121dac3b51dc513f628b84fd1eca0b047c445179efe3f1c1628f5c89fb0b3c1648f5689573d241688e9c894738cc1458f1c888339d41688df885570aac25143e39fa23d0c1458e6e85970f5c1f141fb83f63d947ab82cb1d4107ee22081fb058a3ada220cf8905a23a921abcf8304e63d0a183cfd305a23ac2169cf1d04e63d5a025c47309560c1c2b686fd0dd21be47d684df06ae178c27582d3003a22bc220804b1ca50d5e23983070ada1bf437683568883004422080c2860f2aec2558fad08e613f4183866d0ce63eac7d485ef16ce1e3428b44fd88e612ac0438fad09fa1e3228bc2331de113f62f784eb8cda3eaa1cac3951ca5139e07e8ea6895712ac15844e594f629fc38a8a7489c722fc38a88aa831306340c4850889c315c4270871b0e2a2ada270cab30e1e2ad226fc1fd0402021a255cabb0df211cc2f78ffd09be195c25582b689bf11cc2f7878d010e072410880c687fb080431483fc860f29f41838a7e88a311440614357810e18a41ab44d58bde1e32266c70b14fd114601d8242856f19d433f8fd0856319d433d8fd482d715fc0b542af87c601a2082c1051d4a0abc750410585620ada07fc1051bb603fc6d5404b88a611447d3804b1f51132e05381cb05650aa6013806e81f7001463940f781f6368c07b8daa83930aa40e4410189e211f207dc0fb020237e2263c1011bc112be35090950dba13c42ff44958da23ee215fcd8d1af6132465b42b3857e0acc1588eb6820b041407d8eb0890f04441ef447388e63eb432f8fae88e719d43358fda8233095c376811888d70b04234c32b043d1176314845c861f1a84187445d852643ba22ac2a31dad113e83c8826889b04b4213c2a1018d012e213804a888f129c24d8446826704cc25c44478942271a212c4731aa1106620c86470c9229e2210cb25181e125c60e441d892e27421e3c41d0c920f1a20ecc350c962e8a20cca7f0c962aaa209caa707da2a72202cafd16120fb457a43ff931a0fc60588aa687df014c5f88be902ee2fda1f1c5c71e2505ce78981731db50f567308f370516)) (q (ReplayFast.packedGroup 6 0x3c601580f10202009c1968b6702250406078802b02020a6c8d581048203040412280f1980200ac013861d05de03c2089c1130cfe19e47d541198faa1a3c7fa41139f5219ec7e74111980e108206ece331ce2368c06e8e6c820300ac196802681e30c9c32940d980a624ba043c3e707d2051201cc6230231009e01c810f004e0bd406c4027804e00ac8de821b0072188c10080870536009c01591bd052a00e40888113060d0366013802b237a086c01c862304023004043c6a7010d02366ce89c10e26278a009c0130119021e25783f48073009c01591ab007101563358e748073021c02a803901b207d40f24091875e097202ac0870056174c013862304023004048829501b2184c30581e50962046c02a40d9810e00ac0488027052a110c0f240918056174c62a8026810f00e4121406d8b6e033a01cc02b004e188c14a8738804f021c87f8039047e021c87f80390422009a02ac21b0faa1a8484a86fb0db2150c080402781b203cc01c823d010e01541e086c700d2089c07880911eb63ebc6e78e531f3e009c3d080510f0e1e243d6873300da05e476883131f3a0ca41a7422780aa00e411e818d87be04ac0f240d9810e184c01c823d02fd022635d80ce80ab021c87f808700aa0224309817f031a047c06c804e831b01540f2417f831a12e40bf421f80a61c4c38e8ab4826708f487f40878266043c043823f007103ee07d8d48821f043c7d786631f55043e335867b1fad02463358f8904d639d2043c21f02663004087808707be047c048421f826600e405b810f043e021c33584c71ce9021e09980870535087e015804303f70a8c83b41f582620f7a0b7ce051cda132473b40f1810e14ac13580f0826704cc0b741f1a036292a0b7c1fb05350486088804481ff0a7c17b4091831a05ba01cc09101fe053401c91d907bd043e082829a81e33d5c15c8f8881b303c40434091807203fc0a68089021e090a01cc0ff029a0244121824507b6048405384d3235a110c0c68038816f036405b41e582fe0636334867f1f5d05fe7d4816f8cd63f4a048c0ff029a02440444121820a13f404380f10996134c12140918122114207fc0ff05ea015207fc05502420bbc03483c501fe04cc3318669118612e430980fc81ff01a41e2802b03f60a6c353806901fe19a44614133876a0a6a090c17300a900e67af8f431fa63ac401c8fc8822719e43348fd6822312d407f85430aaa089a039c69900e503fe31d8621096903f67a28e7104e23e1207ccf3f1efe09c473540f78a62384a071c7171b150366388871713c902de0b789e08113041402740879eb63db41628fae80ab01541da804e81071a846f6405583f6013e071859c8063044402a402b806200ac02782330561013e027802b0062366c043407185660e0202ac05d0396324a027c02b08e5012e07f80551b9d00ae018802b1b36012a022c0fd01f100ae018802b045e0aaa015c045043e011401880c704ca0a747a38237046a0bbc7ea8ddf05ca00ac3be87330aee15d42b08eb504e6013c038817503e63c4a022c045010604a4157408382e6011602280310096022404185610ae902260968574810700c411a804505ee08bc13285750cda3d146ee8eb3005605fc027877d0e660d5c788404b8aee011611b803180620114025406f81ee0e52022c06f008a00c4158823f010e0f7c04a812321e501be037804500620f3401882b6808b0114018804b84fe1be42f181c909be11cc15886290bde1a7c06740458062137c600804508e60ac411f860b0c1e021c31480cf0b6e0ff2022c03101060adc08a80450062012c0298b6d020a1672041cc0100620ac48af82b680df00c462e80c680ab139c7d44045848600c6022830d008a00c42ba81350b3d00ee7c191931cdd00c6022806f00620bbc034803b0aee0ad48ae80130016015411d80830cda39cc75a8ddf01ea0cac16680d881073acc7388ddd01ea0cac1668fc307ae3c4202ac57706d219b43c68e730b221254892403b812a40840f2803b048d00c603780450aea15dc5b3857705ee0a44132845d0aea01540188fd51ce63d1c2f5855b23761dfc3dd8fb90da209cc30340318aee0bdc148826508ba15d43368eb31ce23d1404489dd00621df439e8733022637740908083016d0486229813308523f2a089c2731b2d01562bb85c906020ff42f381131faa39cc75a8f470ab601548b091ba822719b47598e711e8a01548b089dc810736046c18eb31ce2146c0898f1101ea3f3c0f981f11bba020c0b3818d096e11bc28485f70f1901be022812100dd03661a88fc480df01bc155823b008a036417780690a6615fc3368e731d6a377c07a832a81b301bc155823b008a15fc06c8e731d6a07d46ef40d9855608ec33680d91d6639c40fac0f50b7901be022812100dd079614e9042824315d4090857680df01140378eb502e6079414e80c683cb3e1c7ea85eb206e1e2c3dd82c30ab615d425c84110c0e1b1c180406f80de05ce17780c680df01bc14e82f681b319b46ee406f808a19b428b8f851d6616547a24045847a011403782f100d2128c0948ee280df011406c806f02e604842d04173808a3d8c32f8f6481b3011411e82ef02e501be12080451b863a840278f63047a03641b18069052601ba0b9c069018e128a06cc2411b863a84027823d1e3a00ac7b182d303ca) (ReplayFast.packedGroup 6 0x3cc0cb82ef013e01a401380ad06f60334075823b04b6382a0cbc01503b20f7a09bc1970b0202dc00a8acd032e076442d8581026e03320cbc197002a2b340ec852d01d60f7c87286a50d7608ec64b4197832e00520dbc7110e2e2f1209bc16d00d1033638880cc814f1c444df406785de164a00ac01500ce16040298563180204dc0468abb03a218bc83280af093a20343af87dd08b6116429d83eb036a46cc215406780ce0054040c5811801019e0e18067002a2aec31c8081085606dc6de80a68103014c0e886a50292071424d8b3707d602020e8c71117e5019e00a85811802005402980670d4a06dc21583f50c2604dc0a481c58e222fcc1768bea83870054029813680cf0054029806703860dec02987111795070e2c08026802b160400a41ab8aca2382087c481021d034e24280d2834f143467e402b869200aa0d2c0f30949064608a81fa831b0d0c0e1418783a2061a066c71717c5010610b832500820a92053c6a5071215bc28f8753192e07f42f840158322126401387170e22029c0d280cd02fe0054086c3b1231900562b184a7223e20543a5880f212e20343af82e30a2606345e28be302c2084417781d5002a1194031810d036205f20c6c563094e447c4088831102a1d2c40687dd0ebe0b8c87f8abb0c0218bc340864b031a14ec0ce81af08b62f4a0c6cabb21fe0cb4352861b04220bbc0d5818d067a31e460f417f816e220c4408abb0d4e18dc0f240cd814e1c4438b80270a26158c03482dd06f6069c253817f223e033440a874b05b601ac0fa8adf0762239401984f50a0e052487281c483eb2f8c8a18bce834f02dc4df86a51576430c1d881a70dda239430f9158834b1c4438b8027041645ac1d98be306f646345b140a78e22144c053829b136a1a9486184a707b6069429e82d702fe2dec06688e483cb27540d99095006643940a4852905da27320e2c4071855064624c856301c61c4435290ff1576227c4508a19038a25fc30d860107060cb431784a7036600cc2858a63102220c4340864b148628f463c80af019a06420eac21106aa06743458147067a30aa0e7c49b1479071650c82e312fd06ae0a38149064a1aa401941a5a31a2c820c6c0cd1b62330a0bfc563015a129c0c8417387620f6a0b6c37b004d05163888af2826f1c4451841218e2e24ca08dcbad00a62a0a03dc07b035501161c6804482330bf45774113890600ca084c2e308cd034e17480b101a610fc08483910e8a14d46b5410f87da1434201837c8203069451740ab956e1c4c54a40a185762e0a043c70b14b1020e5f5870b17d101b636087070389012e06a8b82808b0e941d18ace80630ee4412402b8d6a0cc2013c02b1802009c018823721fd00ae0258045005600c48de8027046e0bd417780690c6a031c0b6404b804e08bc018c027008a012c036823100623002036c04b1802020c013804500ba021c649806d0b26330a043c04b180201142438083809630040228027005601b40a6902b00ba42ac232406d8056009c1198635021d012e013804b00d900c61ed80ab07be00c40a6406d808a020c66187c3049600ac036832d02fd01b602280831986009c115824b00561a9c0ff832d010e188c81580cf00da0c3a043c14d022a0792041c227004d01be131814c808b009c0228235008a009c0508239021d012e11c90fe808b020c015804b084e00ac02580270c6a00ac3d1804500e20a6a025c0451802012c041802b05de02840908045010602da025c045010601bc05b4045810e020c015804500960a8417b404b8202021c02581128203021c022804b0106009c0ff802b107a0f942ee811a808b021c0418101008a0232080c0870096020c01381ff005604040a282f68203021c041806f0119021e08c8083004e089c04381730495021e01586a70f46020c01381ff0bea08dc30983db07be12e4043818d026e1874080418d814e0cb403841458c7218dc41e8d8f07ca0e8208cc02b004e020c87f86a703fe17d411b82330c260f6c0a686230eb612e404381190289012e0138239046e020c309808d0972012a09bc21b004e00ac2e985f5010607fc0808637018d046e0d982208107020c09b8027046e04a4096811a826f020c17a80a104360bc40348027046e08bc015813702db0f1433180fc826f0c9c0ff862322323002050c0270bf6166c01540838056009c22481cf01061e8c038818d009d020e01580270892073c0508083064e0972041c02b004e11240e780a1009e01c431c8623180207d40b681ff212a1a8488c8083218643ac11c8547026e07540f741f583fe188c31c875b023217d487f40a18056009c22481cf014205b62fa810e814300ac0138449039e028414d807107b61d6c0b6862303fe179418e416da35601c2050c02b004e11240e780a10b56188c31b81f50299028601586a7004e11241ef83db039e089c0a6863b0eb607fc353909503ba04642d685f50bfa08ac045816d0dba0efc37a813109da13bc23d80a0823342543508118839f07fc30e85fb017e073c2dd425d980207d40a686a718a907d60ff821b00e6177c11982310b761f5409c8621089e07d2113c23321fd07d63e486031579051603986a10115036606c88b682373c3c33c8f10820b111c20e863c81e3091412185ef19d5009e013802b065a43fc07841018b76425434c90eb03d9)))) (q (q (q (ReplayFast.packedGroup 6 0x15b4211863721261a7c34889bb00ee00cc0618a8514fa0844177869107b60e141bf849f00fe018c13e40c389b2097204fc12f0536006412d820a810f2b7c019802b039e02dc4dd90d9212625f44ca869105de03a2015c09f15be013401980c321b2424c348811d0056021c08987f90e0240443858ae0805713640af81f520160d2426684bd074e1db4177802a823b073c0c1816706e2044a061cca915be1c5c019809f02ea013409781ed0baa04741d883491bca1a440c9409f9952027c0f08acd0385027e139804d02f626ec06184d1013e1c2c11a417b809a04bc0bd801884e702dc4dd819684e306dc5e0425d949e285c51d89f9057625f20c1c70b132d00ae28c8803212e1e9c3698183005618048aa425b8e22096a0bdc7170e1605ea12dc70b0576309a10dc6a50ada084412a417b978630a40bd8ba282cf059c10d4255a14a325a089c6910d5e044a125cbdf033a326c0a3833d184d08e64c5801513c108d651e817b1431089e4c6801f13c501fe03f84bc829f00cc87a8040823b05cc26e404184220bbc1928143232204746a38041194a263a01ec325063a047419b8335066600f40a742218c163652101c3e707ca10c20b3c20313220ea40b3421b9372265c1d389b482870c940a1831c842f1c4452a420b985627945e2817b1749080e1d5816683ff18dc7fa90951bd5006600c902883f7033420b8bde83eb1c2c54340c3a09a27ba00dc7111311003e00d800f0186323a0f8c1e514e20e8c54341e583ca0e6c1d48a9083cb29cc1cf8a7e83af1c4424d8aa683ab27b438889f0839f26340e2c70b1315070e07181f0832f1c2c4bf4193a122322437c417f88161034259416793520eb44c9416389362a92097c12f156e1c44559412f8e2e1c2c55a409f8e1627ea03bc07708910206224811f024101361d790cb118241c402683db0aa6156414a8038803f0054040812f0032007c019850b0ac616042538a63101620340779013013e06dc25e829a825f02040668081003e00cc0b1858105363594077880b025d058e00a8081003104be2538a6280331c4400c40a9a1d63fb437c4089a1d60fd41c19094810300cc00f8081025e051c20380890a5a02a40cd850b06161a9487f90cd0f1e03ac861886702ce0e14253881b09fe02b40b18069120e3fba0b3c353219904be0bf8089803e02a4019812f080e160400a801f01e607b404080330d4a43fc55d83df01be186c1568383065a0f742a6838507e6366404485e9146a31b463c40a9802a007c0b38033015205fe29686a521fe0c94861823f0325059e00f80f3006600542c081ed01be02a60a384070e222bf2044c19b0a16057c04491068103005404086a521fe1e3c88080a9077e1aec3b383da810300cc28580810336007c0b3877102fd0226044825e82ff160400a801f01e607b401986a521fe2aec06f83dd0c360cb41c283bf1b32439c3cf84f10bd231b423e84a704be28d20b3c015028e04bc054c78f077e02a2097c147003e03cc00a858103da037e35290ff064a08f41ef40818102007c07980150b020efc35283dd03da43ac05486bb23320fd440083da815314b435290ff21ca0c7c1ed86bb13f9020600f8033002a160406f8149032e1c4425380a9166e05b404040df8f1e1c444fd408982921dac3b6875f212e10ea00fc01f0b02022405b409f86060ebc4268255045e0f6a044c01f013e00cc28587110112075c0db85810536005438b80191e02126c6154089802a00640cd8717149e2e940a49167036e434c89c8c2a803f005404f808901be066c86688c121fe0e0c35282ad157600cc2858711003e26e44ea863b02c6126c30f838506bd037e3888996811301f404f803301be459c0cd8711003e022409781630e22142c35290ff15760ab430d8383065a18ec30f838506be11fc247849b0942307c8958c0c825f142c50e8149227e2eda06fc03300fa005438889fb029243fc57e82ed0c262bd2053c20303fa095204fc09f019a029c019850b002a16043888aed1246066c87f8abb0d4a007c30d80731e0e037c097807d145104be00a8aed01522eac7808b7a81bf11fc24784a117ae44ac5e740a98d4a005457690a3087214a41c28bcf0942097a04fc19d0b0205b4044c0690066160438887170112007c05b82f3202e038c0a48c2b227202a200fc711003e14b480b88831102037a00fc7110b02007c0bf897e803f007c38880330a160bcc1ed8385013e14a409781491752097c0af80e90ed61db423f86912026425c36c82e102fa140c1f5806305fd04be45080dfa1fe2aec872838306dd027e17983db070a1c440198563013e05245d4825f22721284606409f85e60f6c1c287110a16073c51990ff14c61da43008557069502260198015161e265c46d8081202e2bf44fd849b0715020646e90ff07062aec5648637080a42542a54015802a027c0404015802a0224388809f00a624dc0c340158e22027c0298bff01be027c3888053094e158c2858583102a1d2c00a81670b022e141718027025e101c5f940df802a1c4404f8053127224dc06f89c481131c44044809f00a62f2a090c5af0b66194c1e84089813e014c04481210112065e35280ea826f35740134089813e16040138d5d013e00542c08c0121fe2aec88083830c6e1af404440eb8406438a04fc015159a07640b38581026e) (ReplayFast.packedGroup 6 0x4e55d90ff0ba6000c35290c3055a01a431d86230c3e004c010852d00fa031c58883d704820652010c0110d4a004c1928abb21fe174c001863b0c460fe418482ad0c3e03ac0d980691a8e2c441eb803c802700443528abb21fe174c001863b0c460fe4156861f00421bb407581b30066007c31790c3047e113c189868d00261c445534013847e0e142af850b0936160c405880d01de1f74009823d0a7643ec03740138b02075488380128043000c1d88b6e803b004437c86a70ada14942f840118912222c00840178ada33ba008c011002e1c2c4a84017803a253a008c5a70b5e00742dc85b70b66033c00880e700a622c2008c0650ada33bc00885b30042169c00b800300d2378c4dd863b0c6602140ac8559084601dc0f08de70b920484341888f08fe221406b8890803b122400e8065095a2c5200ec0e101be00744778892803b0384031801d01c6039e0d688aa81c7051c1f280530292136c496406390c2014c438401d81c2037c032857d002213041f38017003a018c04285290c26080c23f84a90a0205c42898583101e425c0be815b02c2142435f88a700a6241200ec0e10b6616dc2dc85af0b4e00740298839019e038406f806507ca0044010884b0812056449384611b5d007607080df00ca0f940088021003a005c45580e303e607ac4258525081223ac45288ad114e01ac1a28161030222ba071c0df00ca0f940088021003a005c071884b0812056445288af0ae622b2071c0e111561c7428040e180ee3b6424440df85be01dc0ed81d90a02005427140cd87ca468c0d940bd97de014c551400f801e160405e801f0f1e04ba05ed0a9001d029e00180c680f708ac648407580ea37cc1468e9e80eb0a241438dfa80df1604013800300d20cbc00f8033014e0752007c04d000601a42c0802700de01d46de916b0872439c3528abb21fe00cc1c284f10a52186c12b832d0abe004c0ea815f001e01ec823823f04663244189823d07be029c0958475180e447c27f880b03421f9c5398a8918e22a2a053c28501020fdc043c2691bfe13247214081850209d476584c91edd01ee001806902860c946a3814d07ae14c4705400f8b022aec87f832d0d4a186c001806903da003c1ef80df100246448c78db90626039c29884b5094e385203ac06f0b0204ba037c04d000601a42c0801f02da36f4066403d8a62382c07b401b83e20794540400380060bcc00d83db202e1a9405e8211067200f403d401b810e029c037801b0006405c52582f307b60e1442d81dd16162ea43b5901302261be461385690c6e25ac5d08057186608441e18c9b0286051c02080a5054a0d9c80f82630eb6002c12180f102620baa00dc00305e60f6c1c2885b03ba405c04380a700de03848b380190386020420b819b175201d43b581a30f661abc83c80eb07861b8400d40e180060bcc1ed838510b6077480b8087014e00640e180e1040a01d607486cd1d8d006e10880750035038600182f310b60f6c0ee83be810f029c037800305e6021c07086a51576126405e901707b603ac55186390c6e295401989ed11722a341c2867d212a1dac87290130a522a644ff81471935021e053806f117222dc04380e1825e029e00181e910b501be00182f30b02029c38b901710b60f6c0ee838500de007c35780bd01d606e40718019220e144c12f815f0a3a1dac3b6847f028e055c0a8875f212e47540be80a500c604e404080e1091e361a037c00305e60f6c1c2885b03ba405c2c080a700de02f4019801303aa057c3888a9103ae1e12037c00310b6077480b8717014e01ba05ec6af01d615bc55d91b30a3e18e41f285f0814f029c56f801e814f1c4445f88bd0e2e2adc043c6a515760c2c2f0406f93de295c5478a7d154a058c40c4067a0261d7c0da844b05c101060cd91731751006e17c830506ca02f466f400385de006c0018ca903b22aec31c86a501d60f6c0b981cb089206cc020402b834a041200dc00300363a543ac821a8037000c35280eb00ee02a40f68ca88027085c52c400f8036089a001c00f0026019c0018013025e005461f829b0c9200ac5ef86e7047209c41cf86b7195207640e1806f0e121fcc089406f987e09c435b8bdf073e1b9c324870910aa1d7c1254013800602dc0978019053632a40f690a9003e096c61f40038006003e2b689bb00560bbc8c682111952021c0f0800f0c6e01dc1df841f0025000e097806f0386000c00c80150056019c10885d502c20d240a7856f0d5e0952037c003003207646544003800615b44dd81bd005601dc177918d04220efc043841f001e18dc009cff504560914121860d00264354037409f9f3e1b447d5408780561bf43758816800700ac0de8ca90e2e105c05b829b01a235943b5876f20261d2417781ed215200cc287812f0ace029c03b802b016e009c1ed83bf083e021c2da8ff5000608ac1c3400382d2159c2fa85f30682043400186fb0d220c5c26781b11a0e31740d281068007000c2a8809e821b17cc2fa80030a82027e0c48c5c810f0f6c8548033025e159c01586f90d221ab42678147010e0e1c19981530431021e0b483990b561b0c2fa8c49102d01fe2b68dd520ba12ca015c10d010e2b7c019802b009a027c4dd856d2126108c348862f00fe295c4fc8afb015e127c28880c3829243dc73c407f809a2b7c0158087013e)) (q (ReplayFast.packedGroup 6 0x392c3318e46807b0f7c001803d0bbe05ec004823d05ea135c70d8663103900f6001800900790196032827504de38b2006c00104ea318a004c00300123b04091812507bd002600180090bbe06040bd8003030603840068ec105ea031c02180c90126025c0c48b6d016a02948b283df027e077423c80e120f200cc1c28085003e04ba042c0e120f20214348831501be0632042c6fb0aba04bc0e18175003100360018ec105ea031c02180c9012e06245b680b5030603c400690ff0d4a0f7c013844f0066064c309813f08f20f1c0888fe7043213247f0400980063b0406780090d4e009c0bd87a305ea080a004c0031d820024067821d0252021210ec0031d82002406790ab010d0026001821d0012119210ec00305ea3b02101c00307be04fc13386690cfe080a10cced304d23b3a101c93d04de3cd2060c6ed018107d67a58e7f050e3f120f9cfb904f239820cac849108235f451440fd99b232ac2648cec804311fc01090010055035601c8fd4804713ec27b84c5004501be74382751f2900e601c8e47051a3e5a01cc27704ea3a2a00bc0d70072000c00b806d80de0f5200bc0d505ae1b1c001862f030226ec06781950c0233940be8523002e188c82d806c801f03f40078275043906560ca8039000607cc7908e3d050e3dea0f9c003007206540f98663017e065a0f9c0fd04ea398a0cbcfbb04ea399a0cac0030ada0354650816fa12205c206ac00301aa035e00180cf1d8100e6001803901ae031c76040d78072000c06ac01304fe05340c0816f0c46035c2e9820280ef3a447ed82871ea500e606782d70d8e000c10c862f030226ec03b81e100721804672819502fa148c59c862300db2c4c23f80ed1d8201b438581f301aa065c4c640d5877a2c0c06a8ad883e737d46f9826f1bf1065e3858197132e27644ea8057136901b6363806d039f1c2c246406d88321a0441781cf01622a7c553806d14a500e600182191d8207cc650803883e7000c0f986d101f907ce00181f303e908761378e2883e7000c1438275105900e600182191d8215b42bd81f104221bec2a88003007207ca03fc621043901de00182191d8215b40c086c720ba370403f80bf19ca13c403b847d088a087630d81fb8bb6428203bc56d000615ec8de86d101fa01dc714826f03f502fe05f817a843707940014219800608640f2c56d03c9086600182179d820aaa108c2111d1e1b3473142118d961002105ce751c5a09ec72e42059c7a39441348e608407176c08b409f813e080c140827502421b447b5409f813e0e3c13591871f0906864c282050fa20684568420592ee1f4417d8a768407080c72882691c79080e0fd86d104d239620ffcec118e6149c4bb406f80de39941438f3a83f71b4472341f58da238a41378e4683e7000c03b828704ea1b4479041f193be3edc3658fbc83d71234739400f801e391a03ac075051507960d686fc82bb27fc0ae833e819b03348d941138402044a048c09100050646021819083c7031401f41db81c21bf20ecc54507a5075e00081d583aa09a413b8d5683ab35241368d8483972fa40298a9a80c336ac13b8da8804701840114175829201020b4c17502d2103a0dec47b08f213c48ab41138bde044a0ddc319047e0fda0dcc9c1002a261a0dbc49b093e27020abc1571ac22a4a0d9c17b00050546309869b043a0fd2034c15100d1030613280c0835b09941dd4011802201a209bc265026d02a605480688007000c03441a584ca11da01cc265007102461328090832b0994842419384ca06ea0c2c2650309062613286c8830709948d2400984ca00220c0c265064d04fe132813e82fb099439c40cb84ca032a0bdc265207505d6132842c82e70994173417184ca095a0b7c265045105b613285a882d7099415a416984ca45720b2c26520f5058e132878082c318dc034415f854601a20adc29f00d1055e13283768193099406441538c7201a20a8c6e90de60042073c1070db103168d186ab1355020618a83130101004631c80108183031406080e7012a0dca0a7c00300d212341f88226828709c40db85d4827304c472782691c7504c614082751ed104ae095811d823a0a041348d9e825704c41408275025504c61fb82691c7a05e46ff412b9ed605e476541219cb209d47b9411d9b4209d46e34087800601f40344081850a020462b816f04d63b342648f80810302040438164822718a406b4011802207fa054c011015102260088088821b00440b5410780224252045c011011504160088ee081ef00442f840f1802206ca075c0110791039e008872081c7004430840e180221f5206fc0112031035e00885ba8047004401140cf85ea031e0f483de816b078c5034085800601a4786807d825e05b40fd4077800601a413a82871e4e340401c406380c60f8a039cfcf051a3a12031c06305120a34713406f85120a347104045808a34f457940659e560a1c72540639e9a0a1c743402193ae0084247849313a100864eb89cf094e3072009c20103fa323c05a400f850e3c9a006c011001e000c35290ff157603ac03985d30366007c0198013192e08fc0458613047a188c685802100c600340dd862480c701bc38881d7028e104c59b4021802243fc00786a5000601cc0098c971576174c07581b3003e160411f86130066430c03e868d0056051c59b87110825) (ReplayFast.packedGroup 6 0x31ec0038c5e8027092411d815b03fa154c2a884f709f208f411785ff006a0dcc02f800f02523b02007c5530a9e028c01140078992322a002c22506460014189831909ee13b40038801002d001e003800f0002001418c85510a8246ac37f4007800a011c0fe84f709da001c00d81d7052e02540098115024e008c1198436803713dc276823d086e10c40938ec0800f13dc2768007047a005e11d8436800f0014189831903fa130c0038d7b1b1a35246b183e10b9a1a1400b823f0412038c1198c531b12185c68b81f70459005e27b84ed086e11542184007800a13dc2768007086e10c43168127052e383a003c005062607f42a9855109ee13e427d84ed047e214c1048233086646ac0c8800106ea09a46a08d5b1a22447464c835d05a22d92002c5530aa213dc27c84fb09da00a418a8005000e10dc80a8323002e006c5b6823d00020dd40eb8d451a8208cc309800908da0d741a08a27068e287a00dc0170646001400d8c6f001e0a3400091ab1aad006e00384ed09ee08f421b4017864613ec003901509da13dc21980051a9207fc09a8cd0800f0c8c0148315000a001c11d8d411a92178c0fe855309ee13e427d823f046234441a0911d02f6356c2ff803501be00041ae82c516c9001e0028323047635246ab81d7051a2db4637400580520c5416b8017000a000400d800703aa0c8a003c1fd0d2607e40af8269047e08c465b8d7b1b02358c64f8d17006e0f8409d808f000e088a00dc00500020b5c0078322800b005c00280290bc613dc27c8b6d0036320c01a814b047e08c40bd85fe8037130c27b84ed003610c40898661190d006e217867118fd005e00282d7002e2db407d91ab19060a0c191401789f6405427684f7086610dc00282d703fa005c63985270646075c0048209032201c40b98a10802f00041348322802713dc2768433047e10c2007c00f18e609a4637400f84ea09ac6a44009800600f4010800f00120f5c016801303d207840f3816d0302005c2ef817b01c208bc11e844f20ea0e5c3488033062a0db419d801b00a23e443318f8c80a3261413a824f0341005e001801700c9004e028800f000600b40b68003002604bc38880cd029d014617a8008805b00240078003005a009c1bd82f50006022456f8984805b003c00180b3015a00f40f4887300ca000c01e81e9039e003a009c19f154602c44c4400980aa0024010800f002643fc0168003004e0a0413a81210cc63dda016c00f004200f4004800303d20142009c0090042003c001814d0bbe060402a803d029a08cc001823f002603842279079006601fc040802d004e07a4032c105224900b60a68003050209d403281391eee3d542f6802c810302040a6407f80060534119823f0d8e40bc03f81bf004e0a0413a80651eee3d5436685ed050a00b418a813080ff000c385848d07fd019614082751ed501560048021029a177c0d94051813e4492016c003023a0f0419482530f0e1eb41a6834f02561b3418c8284801f003c0168133000600b4007807f02f607f4010803d00120214049823f0466184c71c8e5d1b4238c433482c50f42014472b87890e86041425c84b101e6047c22f8df7011e036a016c00f03fa01fc001818101c205ec010803d001201941eb844f0122009c042823319ca104411f811d040a024c71c8e5d07b238c416287a1005a1e0c14288050d9a17342eb86951c021a141898138805b024c11f82050632015418a802c8123000c1eb820520ea0c6418a8091047e08cc672841100aa00b4049c66b0126392a016c3d91c02393c6d08e31005a050402889ea812719ac1348e7480ab08fc18c81bb02560152048c003010b025c0484065801e07f403f8003030203840bd8021007a002403281e903c2079c83a844f0d220f6c1cb822f047a00cc18a808506da0cec04980bf0cc639f205fc2c902ce212400d8a1909b22b62049c1971cea3a041ac819480cb000c03f800f02f600840048065012e024c1178085017e3a0471b82c1053502fe3318e7d05920a6a04bc09704d239c43338e74812f392c3338e468127000c004806500fe05ec048ce590cc63972032c00f047a0f6a007c07f004200f400480030c5e024c1eb817b00ca025c38382f50302198c0078237017e3394048829b05920b3c717409183c2005c59c8090817f024c0018021001201fc0bd80650cc6003c33488c302da0bd430981050971025e07c8e4104de3892049c0090042053203fc5d30bbe00840048003001e198c05f8064804301fc04983db007a025c30d8623018e01fc04981dd03c20024001817d04220fd406491bd03021e3401084b5107d032655b8015187d031e01e807f03ba188c0048003019244948d590a10ba6176c06340c98126174203fc07f000615b40b780978c4607ec0014091986e2adc4f28c2b038e2c3a044c003003e067a03fc03d012207b431182010012000c0c091ab2142174c2ed807f01921e3404b80892249025e0018097234101fe31180032142176c2e991ab030200248de807f0d4e031c892878d096a008474486631d09031e0f88211050e066436686d11ea102463118091018d032608b8002818f428400140918c46176c2ef85a505ea0f6c048831d06ce325a04bc6630415024e00183b102e100f6001803d0c4642842ed91ab00060f7418e836702e1019603283c4810b))) (q (q (ReplayFast.packedGroup 6 0x14c00a81448023014c0068021002210ac388851f0d4646cc2b78937234603da008c021003a014c0068bfb0ade1484029801d001a00845fd80d9145a0044320800c805b468c8d940118052004456f8cca802315a43e381470d46147c02080b30df20e240084021801a1a940298021003a00b451680d900520034054802f0236014c60190ff218600c40a384910166159c0cd8b4080631a3411f8324805b00a4010801d00a6003424d850b0e2228c4352802f14023c040274021804200a600e805303a202f2010c149033615e400e8053001a00843b591390ebe404c0338c0301b206d44ff84830dce02cc5f38691178e14a437c830b002100860a4819b0af2014c0068ba9070a00843af901300ce23a40da89ff09061b841ad870501661a445e5893717d61bec37c85292166083c0084021975214442b3801d00a6203475e8c03075a2e0200ec00d0d4a00840fe801c804300342b6852521ce1a948498254801b00b4600803100a630142b6803d0202003431786f90dfa1a443768bc90052008401b803517ed00de0298505095a2bc45a28abf0346081c3b54029805a00f4080803100a630042b6800d0c5e1bf43768bc9033a1be43488bf11cf200da006c02d0062014c6028029007e00340578bf0807f00b401e8101180200c4029856d2092020c01a8bf70a0a12b45788b450b12068c278814917e2125c4ff80b90fe210f4085403588be00b401e81010062014c600856d20922fc41f781a30d72077c5788057170500a6016803d0202300401880530ada301401481a30d722d140238035004241240ef84ad17e2020c5788bf70ad219140cd913a806b00c40168053006a00fc5fb4035807a00c4600802d00a63014080802903462d1423f8045006a2fc2023d0e1180100fe01e8031180200b40298c05020200a40d180c50ada33bc01f40358ad2014c21f845b0fb61f9c02590da805315b402981490a22011c0e58cef20922fdc0148bf1001a10fc52880350d22067483a86ed1791011e0a4805302ba2fc2022c03100a600b46028649170500f6016803100a6301460090c715e215b4834800d01422fc2018c0ab005b1c2c38c8a970e161b1c6008719005a18145f581550ada33bc5fc843f2092271436586d10cf2198c33681c70ad202bc579845b218e1f6c3ef8a310fce425c3fa8463090613a40d190e122e100b638587190d8e30042b6802d20922a5c0aa8cef138a2fe45c28031021100d60a484bb0ad20cf473c875d0d220b643709074805b1c2c36381550e322a5c600856d0106125c01e804717fe328c1f6803520ea1bb45e58045005a008483481df095a28c45798fe30d9a23c2016c70b0e321b1c6008a9702aa020c0238bff006a41d43768bcb033a00b41ce8414808b163c85884ad14621e644e240358e321c2c0238bff007a1b1c0aa8083092e30042b68691035601142c790b1095a00d451840458e321c2c0238bff0d8e020c0aa8691027a404c42187f101de0fb46008ca3007a125c54b856d008a008483481df095a28c457985891fbe2b2c5d484f51ffa0a645d840458e161b1c0aa87190106011c5ff8691027a1fdc3eb81a709d21f843f880ef092e06ac1f68a970ad230042b680af00d62cc422b8a310c5e14ec856842315e62f2c02281c0808f1b1c0f18c00807b1b1c38c80830e162a5c0aa8569180215b45fc803d03461ae45a284b320d2077c5188af300ae2e1201ec403087e145424b83ed021e197c358402d8e161b1c0aa8633005a1a44600856d0e322a5c059803d138a127c02390ad15e6034c5fc8cef01062cc485481a2808f1c2c36381550e3200b401e89c5093e2a5c05986330d2228c428c86af01862ffa01ec70b0e322a5c05986330d221b1c600856d2092020c24b8b31006f1abc0d1402d8d8e30042b690750df21bac376802d04c242841c185df1e623b0422681290b1d00d603589c4805b1c2c38c86c7180241d43768bcb0dd61be4850815507062a5c1bd80b31ce100a64e1849317ed00967598ea100c22b6c757402383ea008c14682891c49008e2558f3e804300344e2401b8036008413c828d1ef5008671e827703e5006e7be8e6504ea3ee200bc41b1042208c3e28733163e02c4154401386f2091a007c17f0bfd0036005808d00160034389886f0209003600587130e16270a005c009000e000c55d86f90d221abc0e981c5016e15b4211870b12fa0dac4de4007937602dc002c0091575000625f8001006615040c5800502b6001c0d48362800f08ec0fe854909ee13e427d84ed045e084c07f80252356003a002cc0109f213b487240018492001c0028009000100160ad85df000a153c27b812d032205ec83f40018002001c124822f02b6154c27c84fb00520c541a0820d00163b0478483b701763352005c23b062236d402c40078002092411d83111b6a056c2a88541000e002c00686fb0a8213b42c4802703de055c352801509c1003600580070492056c09a8362800f1504000824902b613b42c68027167e0032000c23b062236d400080070016318c6558c4719a233340d88179079e27a2005c0090491001e000824904760c440ad84bf000a411c0fe85530aa2010c11780cb004602541ba831501f90006124815b0bbe05ec124815b0026002c0218185062209240ad84bf000a411c2a9855100020dd418a82bf04ea) (ReplayFast.packedGroup 5 0x8f41ee81e10006005c07680090002006c04d816880030f740f381e1002e02641098003042a03b41ed823d047631a41fd839702b200241178001001603ac2bd81fd0b0e01e4238801502ca026c2d585b1021a1b1436385770022007c32f828d1d19007e6f78e8b1f7e25ec76a40118cda198c6f88fe51d2200447b3401780120f6c11d823d07ba002c00b85850845005e001801b034a06f400b401b804219cc33c80d4802f2d144138435000627240f280208017000c01783db042a084c11e823b045e002c0b881e48017029c00180170012002c00a803916ce19e4010400b8006002c00a86730cda2d9c0394017814e00bc001800900363e3c00a865718d20fec00b800b058e162c3198025135e03d406e4017807219b4368801704ea0d6471a8dfb1b4e3a0c166841b16e100560018015001603543318e9104ea3e6a003c009005e00d407580310dda458c55d812f0df21a440178adf15760f6c1c2801f03920934019800300320a6c0a1819b224203a43b781c30f2e02d400382d516d630a201ac031005e1bb48b1823d04760bd456f90ff00121be43fd80330d220c641eb818f003204bc05b84d9038500c618a80090df100be0028086804f000c03e80030012108c37c916f03b20c5424582a68017000c01380cf005e002c4c68ec103d500be01380cf00063b0400182e91f5a39cc01780310476377a018c003015a009c1748fad019e040c07a8f131fa23ad40f083d7051e3f147ed870707fd00be155821b004d00b62b681da8053198c3368076804300ec037828d04ee391200ac66d0cbe005200bcdcd1c923e5c7c98f590023170c00840159d1a09e47cc4011883617ac00b8606801b087c0088711001a2a5a008ca93001b0034352801d002a0364006802f015200bc029801d002a0364006803502c2054c083801110762f9a008c01d00a60054006801102320364017802d17f600c401a8027035e18bc01480af0372029451681490042300c05c817713fe14e45fa87f104b203943d88851006e2f1c85b8b81023619241d488fa806f058406c8053180635fc045831d04a21ba466d82f9049a046c1cf8364806b2aec006402d8a3e46cc2b787c7005a01241fd86f900d21bea018c015003a00bc06c800d006214a455d816102a6039a018c053002a00745168149005200345f3887502b900be00e8053002a03640088119001a04dc5e3818717f600a405986330ad2008401787650fc60cfc22d8be70a76054402981b5145900be00e801500a6003401486330042300c41a83f50c022e0416e86490d010086008801d002a04640298029092e06dc2428be717ea186c84540158022)) (q (ReplayFast.packedGroup 3 0x70c1d483490191002e00080030012005476080110016005c03a400b80120054008802f0846150c00080030a8214fc0b2816b0136002c04e805d00b632cc2d185ab0b6201343628012802f02dc00c80d10535005600480030ada1bf40d680090002035c15540118002000c0048ec105560044110878d00520da4309802b0972018a008c5291b1e00ac031400f801209fa000c0a7000e004410a800107ae08bc11e81fd0ada37046ea905d09e613d4004802d0df21564211800f062a0af403d81cd077d00460048007000607940e4400b81363552000c001000e010c00581fd0182000a000c00b03fa000c10980c107b6) (ReplayFast.packedGroup 2 0x6000400e4003801a00060048001000e00045b680050012009a000c00900060bd40004009819e0002001c3db001e00241538095005e0d9c00181630635000600080030012085c00a8011005e002400080031d8201b400583b1159a008c026829b0286))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27293 : (runProg 6 (evenMask 217) (s27293,get4 s27293 0) p27293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h84 h87 h90 h92 h94 h102 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27293 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4956,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1784,Z5780,Z1784,Z1784⟩,⟨Z2628,Z6905,Z2628,Z2628⟩⟩,⟨⟨(R u84 Z186 84),(R Z4046 u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1109,(R Z5127 u78 78),Z1109,Z1109⟩,⟨Z2050,Z6084,Z2050,Z2050⟩,⟨(R u56 Z2863 56),Z7013,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z365,(R (R Z4418 u87 87) u127 127),Z365,Z365⟩,⟨(R Z1278 u26 26),Z5293,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2237 107),Z6330,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z7344 u16 16) u94 94),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z589,(R Z4753 u78 78),Z589,Z589⟩,⟨(R (R Z1541 u26 26) u62 62),(R Z5546 u87 87),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨Z2435,(R Z6582 u94 94),Z2435,Z2435⟩,⟨Z3498,(R Z7598 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z958 u20 20),Z5003,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1862,(R Z5823 u102 102),Z1862,Z1862⟩,⟨(R u113 Z2713 113),(R Z6936 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4120 u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1137,(R (R Z5166 u78 78) u102 102),Z1137,Z1137⟩,⟨(R u56 Z2066 56),(R Z6136 u94 94),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u126 Z2983 126),(R Z7086 u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z389,Z4544,Z389,Z389⟩,⟨(R (R u90 Z1357 90) u92 92),(R (R Z5430 u87 87) u127 127),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u107 Z2272 107),Z6404,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3318,(R Z7413 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u45 Z634 45),Z4806,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1586,(R Z5578 u87 87),Z1586,Z1586⟩,⟨(R u113 Z2506 113),Z6719,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3555,(R Z7647 u92 92),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1034 84),Z5037,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u45 Z1905 45),(R Z5918 u94 94),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u56 Z2790 56),Z6963,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R Z294 u78 78),Z4194,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1159,Z5213,Z1159,Z1159⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6238 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3041 107),(R Z7181 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u65 Z437 65),Z4600,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1410 u92 92),Z5468,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2314 109),Z6450,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3382,(R Z7454 u94 94),Z3382,Z3382⟩⟩,⟨⟨(R Z747 u16 16),Z4863,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1625,Z5699,Z1625,Z1625⟩,⟨(R u49 Z2524 49),Z6787,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3620,(R Z7770 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,(R Z3980 u78 78),Z139,Z139⟩,⟨Z1093,(R Z5092 u78 78),Z1093,Z1093⟩,⟨Z2006,Z6036,Z2006,Z2006⟩,⟨(R u56 Z2844 56),(R (R Z6992 u92 92) u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z330,Z4330,Z330,Z330⟩,⟨(R u56 Z1210 56),(R Z5257 u127 127),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u43 Z2212 43),(R Z6276 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3105,(R (R Z7310 u16 16) u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u43 Z522 43),Z4675,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1473,(R Z5502 u127 127),Z1473,Z1473⟩,⟨(R u45 Z2331 45),(R Z6496 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3454,(R Z7534 u94 94),Z3454,Z3454⟩⟩,⟨⟨Z813,Z4895,Z813,Z813⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5746 u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6853 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3675,Z7820,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z905 u20 20) u26 26),Z4960,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R u107 Z1815 107),(R Z5790 u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2662,Z6914,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z195 1),Z4062,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1113,(R (R Z5140 u78 78) u102 102),Z1113,Z1113⟩,⟨Z2054,Z6092,Z2054,Z2054⟩,⟨(R u49 Z2911 49),Z7024,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4488,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u90 Z1286 90),(R Z5302 u127 127),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2241 107),Z6338,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3237,(R (R Z7358 u16 16) u92 92),Z3237,Z3237⟩⟩,⟨⟨Z596,(R Z4763 u78 78),Z596,Z596⟩,⟨Z1574,(R Z5556 u87 87),Z1574,Z1574⟩,⟨(R Z2482 u128 128),(R Z6590 u94 94),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3505,(R Z7602 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z970 84),(R Z5011 u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1876,(R (R Z5831 u102 102) u127 127),Z1876,Z1876⟩,⟨(R u113 Z2720 113),Z6941,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z256,(R Z4148 u78 78),Z256,Z256⟩,⟨(R Z1145 u94 94),(R Z5173 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2080,Z6160,Z2080,Z2080⟩,⟨(R u90 Z2988 90),Z7120,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z393,(R Z4560 u102 102),Z393,Z393⟩,⟨Z1362,Z5447,Z1362,Z1362⟩,⟨(R u107 Z2276 107),(R Z6414 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3326,Z7419,Z3326,Z3326⟩⟩,⟨⟨(R u109 Z663 109),(R Z4814 u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1590,Z5660,Z1590,Z1590⟩,⟨(R u113 Z2510 113),Z6735,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3581,(R Z7654 u94 94),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1040 84) u92 92),(R Z5046 u127 127),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R Z1939 u102 102),(R Z5968 u16 16),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u56 Z2796 56),Z6967,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4216,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1163,(R Z5221 u127 127),Z1163,Z1163⟩,⟨Z2175,(R Z6248 u16 16),Z2175,Z2175⟩,⟨Z3056,(R Z7185 u16 16),Z3056,Z3056⟩⟩,⟨⟨Z472,(R Z4626 u102 102),Z472,Z472⟩,⟨Z1423,Z5478,Z1423,Z1423⟩,⟨(R u109 Z2318 109),(R Z6458 u94 94),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3395,(R Z7458 u94 94),Z3395,Z3395⟩⟩,⟨⟨Z752,Z4869,Z752,Z752⟩,⟨Z1630,Z5714,Z1630,Z1630⟩,⟨(R u49 Z2528 49),(R Z6809 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3637,(R Z7776 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z156,(R Z3996 u87 87),Z156,Z156⟩,⟨Z1097,(R Z5096 u78 78),Z1097,Z1097⟩,⟨Z2021,Z6048,Z2021,Z2021⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z6999 u92 92),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z348,Z4348,Z348,Z348⟩,⟨(R u56 Z1217 56),Z5263,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u43 Z2223 43),(R Z6282 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7321 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4692 u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1506,(R Z5527 u87 87),Z1506,Z1506⟩,⟨(R u45 Z2338 45),(R (R Z6534 u92 92) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3460,Z7567,Z3460,Z3460⟩⟩,⟨⟨Z823,(R Z4911 u78 78),Z823,Z823⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5758,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2576 49),Z6870,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 (R u84 Z920 84) 90),(R Z4969 u87 87),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1837,Z5802,Z1837,Z1837⟩,⟨(R u84 Z2670 84),(R (R Z6922 u16 16) u92 92),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z221 65),Z4080,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1122,(R (R Z5147 u78 78) u127 127),Z1122,Z1122⟩,⟨Z2058,Z6112,Z2058,Z2058⟩,⟨Z2946,Z7031,Z2946,Z2946⟩⟩,⟨⟨Z381,(R Z4510 u127 127),Z381,Z381⟩,⟨Z1306,(R Z5419 u87 87),Z1306,Z1306⟩,⟨(R u43 Z2246 43),Z6354,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 (R u56 Z3272 56) 64),(R (R Z7365 u16 16) u94 94),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4770 u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1578,(R (R Z5563 u87 87) u102 102),Z1578,Z1578⟩,⟨(R Z2486 u128 128),Z6620,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3521,Z7609,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1018 84),(R Z5020 u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1884,(R Z5842 u127 127),Z1884,Z1884⟩,⟨(R u56 Z2746 56),Z6947,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z263,(R Z4164 u78 78),Z263,Z263⟩,⟨Z1151,(R (R Z5182 u78 78) u127 127),Z1151,Z1151⟩,⟨(R (R Z2096 u102 102) u120 120),Z6186,(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨Z2999,(R Z7139 u94 94),Z2999,Z2999⟩⟩,⟨⟨Z397,Z4572,Z397,Z397⟩,⟨Z1385,Z5454,Z1385,Z1385⟩,⟨(R u45 Z2299 45),Z6426,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3353,Z7429,Z3353,Z3353⟩⟩,⟨⟨Z688,(R Z4821 u87 87),Z688,Z688⟩,⟨Z1601,(R Z5671 u127 127),Z1601,Z1601⟩,⟨(R u113 Z2515 113),Z6758,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3589,(R Z7658 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1063,(R Z5058 u78 78),Z1063,Z1063⟩,⟨Z1959,Z5984,Z1959,Z1959⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z6972 u92 92),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z308,Z4228,Z308,Z308⟩,⟨Z1167,(R (R Z5227 u87 87) u102 102),Z1167,Z1167⟩,⟨Z2179,(R (R Z6258 u16 16) u94 94),Z2179,Z2179⟩,⟨(R u64 Z3070 64),(R Z7229 u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4648 u102 102) u127 127),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1438 u20 20),(R (R Z5487 u102 102) u127 127),(R Z1438 u20 20),(R Z1438 u20 20)⟩,⟨(R u109 Z2323 109),Z6468,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3413,Z7481,Z3413,Z3413⟩⟩,⟨⟨Z774,(R Z4878 u102 102),Z774,Z774⟩,⟨(R u64 Z1640 64),(R Z5726 u102 102),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2532 49),Z6823,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3652,(R Z7783 u94 94),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4012,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1101,(R (R Z5103 u78 78) u87 87),Z1101,Z1101⟩,⟨Z2029,Z6056,Z2029,Z2029⟩,⟨(R u56 Z2853 56),(R Z7004 u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4368 u127 127),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u84 Z1239 84),Z5274,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u107 Z2228 107),Z6298,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3151 109),(R Z7327 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4708 u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1515 u94 94),(R Z5533 u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨Z2382,(R Z6550 u92 92),Z2382,Z2382⟩,⟨Z3465,Z7572,Z3465,Z3465⟩⟩,⟨⟨(R Z827 u78 78),(R (R Z4920 u78 78) u127 127),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1754,(R Z5765 u102 102),Z1754,Z1754⟩,⟨(R u113 Z2603 113),Z6878,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3771,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z936,(R (R Z4978 u87 87) u127 127),Z936,Z936⟩,⟨Z1850,(R Z5815 u127 127),Z1850,Z1850⟩,⟨(R u49 Z2688 49),(R Z6928 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z231 65),Z4100,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1128,(R Z5160 u78 78),Z1128,Z1128⟩,⟨Z2062,Z6122,Z2062,Z2062⟩,⟨(R u126 Z2973 126),(R Z7062 u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z385,Z4528,Z385,Z385⟩,⟨(R u90 Z1353 90),(R (R Z5423 u87 87) u102 102),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2252 43),(R Z6368 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u64 (R u56 Z3282 56) 64),(R Z7380 u16 16),(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩,⟨⟨Z618,(R Z4799 u87 87),Z618,Z618⟩,⟨Z1582,(R (R Z5571 u87 87) u127 127),Z1582,Z1582⟩,⟨(R u49 Z2496 49),Z6680,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3545,Z7624,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3843,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1025 84),(R Z5031 u102 102),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1888,Z5854,Z1888,Z1888⟩,⟨(R u126 Z2778 126),Z6959,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z272,(R Z4172 u78 78),Z272,Z272⟩,⟨Z1155,(R Z5208 u87 87),Z1155,Z1155⟩,⟨(R (R Z2101 u102 102) u120 120),Z6220,(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨Z3021,Z7149,Z3021,Z3021⟩⟩,⟨⟨Z402,(R Z4588 u127 127),Z402,Z402⟩,⟨Z1404,Z5464,Z1404,Z1404⟩,⟨(R u45 Z2309 45),Z6436,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3373,(R Z7448 u92 92),Z3373,Z3373⟩⟩,⟨⟨(R Z695 u16 16),(R Z4848 u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1621 u127 127),Z5687,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2520 113),(R Z6773 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3602,(R (R Z7737 u92 92) u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1076,(R (R Z5072 u78 78) u127 127),Z1076,Z1076⟩,⟨Z1966,Z6018,Z1966,Z1966⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),Z6977,(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z322,Z4244,Z322,Z322⟩,⟨Z1203,(R (R Z5234 u87 87) u127 127),Z1203,Z1203⟩,⟨Z2204,(R Z6266 u16 16),Z2204,Z2204⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7297 u16 16) u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z507 u78 78),Z4664,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1468,Z5494,Z1468,Z1468⟩,⟨(R u109 Z2327 109),Z6480,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3434,Z7497,Z3434,Z3434⟩⟩,⟨⟨Z809,(R Z4888 u127 127),Z809,Z809⟩,⟨(R (R Z1672 u92 92) u94 94),Z5738,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u113 Z2552 113),(R Z6849 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3665,(R Z7789 u94 94),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z178,Z4026,Z178,Z178⟩,⟨Z1105,(R (R Z5108 u78 78) u87 87),Z1105,Z1105⟩,⟨Z2046,Z6072,Z2046,Z2046⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7009,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z357,(R Z4388 u87 87),Z357,Z357⟩,⟨Z1254,(R Z5287 u102 102),Z1254,Z1254⟩,⟨(R u107 Z2233 107),(R Z6314 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R Z7333 u16 16) u92 92),(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩⟩,⟨⟨Z579,Z4736,Z579,Z579⟩,⟨Z1522,(R Z5539 u87 87),Z1522,Z1522⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6572 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3491,Z7576,Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4934,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1779 u102 102),(R Z5773 u127 127),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2613 113),(R Z6892 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4957,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1789 43),(R Z5782 u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u56 Z2640 56),Z6906,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4048 u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1110,(R Z5133 u78 78),Z1110,Z1110⟩,⟨Z2051,Z6086,Z2051,Z2051⟩,⟨Z2893,Z7018,Z2893,Z2893⟩⟩,⟨⟨Z366,(R (R Z4420 u87 87) u127 127),Z366,Z366⟩,⟨(R u90 Z1281 90),(R Z5297 u127 127),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2238 107),Z6332,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3213 64),(R (R (R Z7353 u16 16) u92 92) u94 94),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4754 u78 78) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1545 u26 26) u62 62),(R Z5548 u87 87),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R Z2457 u16 16),(R Z6584 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3500,(R Z7599 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z959 u20 20),Z5006,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1863,(R Z5825 u102 102),Z1863,Z1863⟩,⟨(R u113 Z2714 113),(R Z6937 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z244,(R Z4124 u78 78),Z244,Z244⟩,⟨Z1140,(R (R Z5167 u78 78) u102 102),Z1140,Z1140⟩,⟨Z2067,Z6140,Z2067,Z2067⟩,⟨(R u126 Z2984 126),Z7087,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z390,(R Z4550 u127 127),Z390,Z390⟩,⟨(R (R u90 Z1358 90) u94 94),Z5444,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2273 107),Z6406,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3320,(R Z7414 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u109 Z657 109),Z4808,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1587,(R (R Z5580 u87 87) u127 127),Z1587,Z1587⟩,⟨(R u113 Z2507 113),(R Z6722 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3557,(R Z7650 u92 92),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1036 84) u92 92),(R Z5041 u127 127),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1913,Z5956,Z1913,Z1913⟩,⟨(R u56 Z2792 56),Z6964,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4196,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1160,(R Z5214 u102 102),Z1160,Z1160⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6240 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3045 107),(R Z7182 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u65 Z440 65),Z4612,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1411 u92 92),Z5470,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2315 109),Z6452,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3388,(R Z7455 u94 94),Z3388,Z3388⟩⟩,⟨⟨(R Z748 u16 16),Z4865,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1626,(R Z5701 u127 127),Z1626,Z1626⟩,⟨(R u49 Z2525 49),(R Z6797 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3632,(R Z7771 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,Z3984,Z141,Z141⟩,⟨(R Z1094 u87 87),(R Z5093 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2017,(R Z6038 u16 16),Z2017,Z2017⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z6996 u92 92),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z333,Z4331,Z333,Z333⟩,⟨(R u56 Z1211 56),Z5258,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u43 Z2214 43),(R Z6278 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3117 45),(R (R Z7311 u16 16) u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u43 Z531 43),Z4676,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1490,(R Z5507 u127 127),Z1490,Z1490⟩,⟨(R u45 Z2333 45),(R Z6498 u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3455,(R Z7535 u94 94),Z3455,Z3455⟩⟩,⟨⟨Z820,(R Z4897 u127 127),Z820,Z820⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5751 u127 127),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2557 113),Z6857,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3677,Z7821,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z906 u20 20),Z4961,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u107 Z1818 107),(R Z5791 u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u84 Z2663 84),(R Z6917 u16 16),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u1 Z200 1),Z4064,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1114,(R Z5141 u78 78),Z1114,Z1114⟩,⟨(R u56 Z2055 56),Z6094,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u113 Z2928 113),Z7027,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4492,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u90 Z1287 90),Z5304,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2243 43),Z6340,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 (R u56 Z3269 56) 64),(R (R Z7360 u16 16) u92 92),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩,⟨⟨Z602,(R Z4765 u78 78),Z602,Z602⟩,⟨Z1575,(R (R Z5558 u87 87) u127 127),Z1575,Z1575⟩,⟨Z2483,(R Z6592 u94 94),Z2483,Z2483⟩,⟨Z3506,(R Z7603 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3817,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z971 84),Z5015,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1879,(R (R Z5836 u102 102) u127 127),Z1879,Z1879⟩,⟨(R u113 Z2725 113),Z6942,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z258,(R Z4152 u78 78),Z258,Z258⟩,⟨(R Z1146 u94 94),(R (R Z5177 u78 78) u127 127),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2082,(R Z6170 u16 16),Z2082,Z2082⟩,⟨(R u126 Z2989 126),(R Z7129 u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z394,Z4564,Z394,Z394⟩,⟨Z1365,Z5449,Z1365,Z1365⟩,⟨(R u107 Z2277 107),Z6418,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3328,Z7420,Z3328,Z3328⟩⟩,⟨⟨(R u109 Z664 109),(R Z4815 u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1591,(R Z5662 u127 127),Z1591,Z1591⟩,⟨(R u113 Z2511 113),(R Z6739 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3582,(R Z7655 u94 94),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1041 84) u92 92),Z5048,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1950,Z5972,Z1950,Z1950⟩,⟨(R u56 Z2797 56),Z6968,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4220,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1164,(R Z5223 u87 87),Z1164,Z1164⟩,⟨Z2176,(R Z6252 u16 16),Z2176,Z2176⟩,⟨(R u64 Z3063 64),Z7215,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4628 u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1432,(R Z5480 u127 127),Z1432,Z1432⟩,⟨(R u109 Z2320 109),(R Z6460 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3399,Z7464,Z3399,Z3399⟩⟩,⟨⟨Z758,Z4871,Z758,Z758⟩,⟨(R u64 Z1632 64),(R Z5716 u127 127),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2529 49),Z6812,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3639,(R Z7777 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z159,Z4004,Z159,Z159⟩,⟨Z1098,(R Z5097 u78 78),Z1098,Z1098⟩,⟨Z2022,Z6050,Z2022,Z2022⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z7001 u94 94),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R Z349 u87 87),Z4350,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u56 Z1221 56),Z5265,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u43 Z2225 43),(R Z6284 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7322 u16 16) u92 92),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u107 Z551 107),Z4698,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1507,(R Z5529 u87 87),Z1507,Z1507⟩,⟨(R u109 Z2356 109),(R (R Z6536 u92 92) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3462,(R Z7568 u92 92),Z3462,Z3462⟩⟩,⟨⟨(R Z824 u78 78),(R (R Z4913 u78 78) u102 102),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1731,(R Z5760 u127 127),Z1731,Z1731⟩,⟨(R u49 Z2579 49),Z6871,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 (R u84 Z923 84) 90),(R Z4973 u87 87),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1840,Z5804,Z1840,Z1840⟩,⟨(R u84 Z2674 84),(R (R Z6923 u16 16) u94 94),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u65 Z225 65),Z4084,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1124,(R Z5152 u78 78),Z1124,Z1124⟩,⟨(R u56 Z2059 56),Z6116,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2949,(R Z7037 u16 16),Z2949,Z2949⟩⟩,⟨⟨Z382,(R Z4512 u127 127),Z382,Z382⟩,⟨(R u90 Z1341 90),(R Z5420 u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2249 43),Z6356,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u64 (R u56 Z3273 56) 64),(R (R Z7366 u16 16) u94 94),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨(R Z615 u92 92),Z4772,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1579,(R (R (R Z5565 u87 87) u102 102) u127 127),Z1579,Z1579⟩,⟨(R u49 Z2490 49),Z6640,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3527,Z7614,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1019 84),(R Z5028 u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1885,Z5844,Z1885,Z1885⟩,⟨(R u56 Z2750 56),(R Z6950 u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z267,(R Z4166 u78 78),Z267,Z267⟩,⟨Z1152,(R Z5184 u78 78),Z1152,Z1152⟩,⟨(R (R Z2098 u102 102) u120 120),Z6188,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨(R u43 Z3005 43),(R Z7140 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z398,Z4578,Z398,Z398⟩,⟨Z1397,Z5459,Z1397,Z1397⟩,⟨(R u45 Z2300 45),Z6430,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3357,Z7430,Z3357,Z3357⟩⟩,⟨⟨(R Z692 u16 16),(R Z4823 u87 87),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1604,(R Z5679 u127 127),Z1604,Z1604⟩,⟨(R u113 Z2516 113),(R Z6766 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3591,Z7680,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1064,(R (R Z5065 u78 78) u102 102),Z1064,Z1064⟩,⟨Z1962,(R Z5994 u94 94),Z1962,Z1962⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z6973 u94 94),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z309,Z4230,Z309,Z309⟩,⟨Z1168,(R Z5228 u87 87),Z1168,Z1168⟩,⟨Z2201,(R (R Z6260 u16 16) u94 94),Z2201,Z2201⟩,⟨Z3076,Z7232,Z3076,Z3076⟩⟩,⟨⟨(R u90 Z499 90),Z4650,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R Z1439 u20 20) u26 26),Z5489,(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u109 Z2324 109),Z6472,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3418,Z7483,Z3418,Z3418⟩⟩,⟨⟨Z775,(R Z4880 u102 102),Z775,Z775⟩,⟨(R u64 Z1643 64),(R (R Z5731 u102 102) u127 127),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2549 113),Z6833,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3653,(R Z7784 u94 94),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z172,(R Z4018 u102 102),Z172,Z172⟩,⟨Z1102,(R (R Z5104 u78 78) u87 87),Z1102,Z1102⟩,⟨Z2032,(R Z6066 u94 94),Z2032,Z2032⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z7005 u94 94),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z353,(R Z4375 u87 87),Z353,Z353⟩,⟨Z1241,(R Z5276 u127 127),Z1241,Z1241⟩,⟨(R u107 Z2229 107),Z6300,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 Z3189 126),(R Z7328 u16 16),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4726 u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1516 u94 94),(R Z5535 u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6554 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3467,Z7573,Z3467,Z3467⟩⟩,⟨⟨(R Z829 u78 78),Z4922,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1755,(R (R Z5767 u102 102) u127 127),Z1755,Z1755⟩,⟨(R u113 Z2604 113),Z6886,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3773,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z953,Z4991,Z953,Z953⟩,⟨Z1853,(R Z5817 u102 102),Z1853,Z1853⟩,⟨(R u49 Z2694 49),(R Z6929 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4104,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1131,(R Z5162 u78 78),Z1131,Z1131⟩,⟨(R u56 Z2063 56),Z6124,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u90 Z2976 90),(R Z7065 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z386,Z4530,Z386,Z386⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R Z5424 u87 87),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u107 Z2269 107),Z6372,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u64 Z3283 64),(R Z7383 u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u45 Z622 45),Z4801,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1583,(R Z5572 u87 87),Z1583,Z1583⟩,⟨(R u49 Z2499 49),Z6692,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3546,Z7627,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3847,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1027 84),(R Z5033 u102 102),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1889,(R Z5856 u127 127),Z1889,Z1889⟩,⟨(R (R Z2783 u102 102) u120 120),Z6960,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z273,(R Z4180 u78 78),Z273,Z273⟩,⟨Z1156,Z5210,Z1156,Z1156⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6222,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3028 107),(R Z7175 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4592 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1407 u92 92),(R Z5465 u102 102),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2310 45),Z6438,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3375,(R Z7449 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R Z697 u16 16),(R Z4851 u102 102),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z5692 u127 127),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2521 113),(R Z6774 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3613,(R (R Z7738 u92 92) u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1089 u87 87),(R (R Z5088 u78 78) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1967,Z6020,Z1967,Z1967⟩,⟨(R (R Z2839 u87 87) u127 127),Z6978,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z323,(R Z4250 u127 127),Z323,Z323⟩,⟨Z1204,Z5247,Z1204,Z1204⟩,⟨Z2205,(R Z6269 u16 16),Z2205,Z2205⟩,⟨(R Z3102 u92 92),(R (R Z7298 u16 16) u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z512,(R Z4672 u127 127),Z512,Z512⟩,⟨Z1470,Z5496,Z1470,Z1470⟩,⟨(R u109 Z2328 109),Z6482,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3439,(R Z7503 u94 94),Z3439,Z3439⟩⟩,⟨⟨Z810,Z4889,Z810,Z810⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),Z5740,(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2553 113),(R Z6850 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3671,(R Z7791 u94 94),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4028,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1106,(R (R Z5110 u78 78) u87 87),Z1106,Z1106⟩,⟨Z2047,Z6074,Z2047,Z2047⟩,⟨(R u64 (R u56 Z2858 56) 64),Z7010,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z359,(R Z4402 u87 87),Z359,Z359⟩,⟨Z1273,(R Z5289 u102 102),Z1273,Z1273⟩,⟨(R u107 Z2234 107),(R Z6316 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R Z7334 u16 16) u94 94),(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4743 u102 102),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1527,(R (R Z5541 u87 87) u127 127),Z1527,Z1527⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6574 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3493,(R (R Z7588 u92 92) u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4936 u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1780 u102 102),Z5774,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2614 113),Z6897,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3738,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z883,(R Z4958 u102 102),Z883,Z883⟩,⟨(R u43 Z1792 43),(R Z5787 u127 127),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u56 Z2645 56),(R Z6908 u94 94),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z189,(R Z4052 u78 78),Z189,Z189⟩,⟨Z1111,(R Z5135 u78 78),Z1111,Z1111⟩,⟨(R u56 Z2052 56),Z6088,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u49 Z2902 49),Z7022,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z372,Z4476,Z372,Z372⟩,⟨(R u90 Z1283 90),Z5298,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2239 107),Z6334,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 Z3215 64),(R (R Z7356 u16 16) u92 92),(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4757 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1572,(R (R Z5550 u87 87) u127 127),Z1572,Z1572⟩,⟨Z2476,(R Z6586 u94 94),Z2476,Z2476⟩,⟨Z3501,(R Z7600 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3800,Z35,Z35⟩,⟨(R Z960 u20 20),Z5007,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1869,(R (R Z5827 u102 102) u127 127),Z1869,Z1869⟩,⟨(R u113 Z2718 113),Z6938,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z247,(R Z4142 u78 78),Z247,Z247⟩,⟨(R Z1142 u94 94),(R (R Z5169 u78 78) u102 102),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u56 Z2068 56),Z6156,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u126 (R u90 Z2985 90) 126),(R Z7098 u94 94),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨Z391,(R Z4552 u127 127),Z391,Z391⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z5445,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u107 Z2274 107),(R Z6410 u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3322,Z7417,Z3322,Z3322⟩⟩,⟨⟨(R u109 Z659 109),Z4810,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1588,(R (R Z5585 u87 87) u127 127),Z1588,Z1588⟩,⟨(R u113 Z2508 113),Z6725,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3572,(R Z7652 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1037 84) u92 92),Z5042,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R u109 Z1930 109),Z5960,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2793 56),Z6965,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4200 u87 87),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1161,Z5217,Z1161,Z1161⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6242 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3047 u127 127),(R Z7183 u16 16),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z455,(R Z4620 u127 127),Z455,Z455⟩,⟨Z1419,(R Z5472 u127 127),Z1419,Z1419⟩,⟨(R u109 Z2316 109),(R Z6454 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3392,(R Z7456 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R Z749 u16 16),(R Z4867 u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1627,(R Z5706 u127 127),Z1627,Z1627⟩,⟨(R u49 Z2526 49),Z6800,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3633,(R Z7772 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z146,Z3990,Z146,Z146⟩,⟨Z1095,(R (R Z5094 u78 78) u102 102),Z1095,Z1095⟩,⟨Z2018,(R Z6040 u16 16),Z2018,Z2018⟩,⟨(R u56 Z2846 56),(R Z6997 u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z335,Z4332,Z335,Z335⟩,⟨Z1215,Z5259,Z1215,Z1215⟩,⟨(R u43 Z2216 43),(R Z6280 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3119 45),(R Z7317 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u107 Z542 107),Z4684,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1492,(R Z5521 u87 87),Z1492,Z1492⟩,⟨(R u45 Z2334 45),(R Z6500 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3456,(R Z7536 u94 94),Z3456,Z3456⟩⟩,⟨⟨Z821,(R Z4902 u127 127),Z821,Z821⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5753 u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2558 113),Z6863,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3679,Z7827,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z907 u20 20) u26 26),Z4963,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u107 Z1827 107),(R (R Z5795 u102 102) u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u84 Z2664 84),(R Z6919 u16 16),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4068 u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1115,(R Z5143 u78 78),Z1115,Z1115⟩,⟨Z2056,Z6096,Z2056,Z2056⟩,⟨(R u113 Z2934 113),Z7028,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4496,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u90 Z1290 90),(R Z5306 u127 127),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u43 Z2244 43),Z6350,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 Z3270 64),(R (R Z7363 u16 16) u94 94),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z609,(R (R Z4767 u78 78) u127 127),Z609,Z609⟩,⟨Z1576,(R (R Z5560 u87 87) u102 102),Z1576,Z1576⟩,⟨(R Z2484 u128 128),(R Z6594 u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3517,Z7607,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z988 u87 87),Z5016,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1880,Z5838,Z1880,Z1880⟩,⟨(R u113 Z2726 113),Z6943,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z261,(R Z4156 u78 78),Z261,Z261⟩,⟨(R Z1147 u94 94),(R Z5178 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2084,Z6174,Z2084,Z2084⟩,⟨(R u126 (R u90 Z2990 90) 126),(R Z7137 u94 94),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨Z395,Z4568,Z395,Z395⟩,⟨Z1367,Z5451,Z1367,Z1367⟩,⟨(R u107 Z2278 107),Z6420,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3339,(R Z7425 u94 94),Z3339,Z3339⟩⟩,⟨⟨(R Z665 u78 78),(R Z4816 u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1592,Z5667,Z1592,Z1592⟩,⟨(R u113 Z2512 113),Z6742,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3585,(R Z7656 u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨Z1042,(R Z5050 u127 127),Z1042,Z1042⟩,⟨Z1955,Z5978,Z1955,Z1955⟩,⟨Z2802,Z6969,Z2802,Z2802⟩⟩,⟨⟨Z300,(R Z4224 u102 102),Z300,Z300⟩,⟨Z1165,(R Z5224 u87 87),Z1165,Z1165⟩,⟨Z2177,(R (R Z6254 u16 16) u92 92),Z2177,Z2177⟩,⟨(R u64 Z3065 64),(R Z7218 u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4632 u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1434 u20 20) u26 26),(R Z5483 u102 102),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u109 Z2321 109),Z6464,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3403,Z7475,Z3403,Z3403⟩⟩,⟨⟨Z772,(R Z4875 u127 127),Z772,Z772⟩,⟨Z1636,Z5719,Z1636,Z1636⟩,⟨(R u49 Z2530 49),Z6814,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3645,(R Z7778 u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4008,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1099,(R Z5099 u78 78),Z1099,Z1099⟩,⟨Z2026,Z6052,Z2026,Z2026⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z7002 u94 94),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R Z350 u87 87),Z4352,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1222 u20 20),(R Z5267 u127 127),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u107 Z2226 107),(R Z6286 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z7323 u16 16) u94 94),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u107 Z554 107),Z4700,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1513 u94 94),(R (R Z5531 u87 87) u127 127),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6538 u92 92),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3463,(R Z7569 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R Z825 u78 78),(R Z4916 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1742,(R Z5762 u102 102),Z1742,Z1742⟩,⟨(R u49 Z2588 49),Z6872,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 (R u84 Z924 84) 90),(R Z4974 u87 87),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1841,(R Z5806 u127 127),Z1841,Z1841⟩,⟨(R Z2675 u120 120),(R Z6926 u16 16),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4092 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1125,(R Z5154 u78 78),Z1125,Z1125⟩,⟨Z2060,Z6118,Z2060,Z2060⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R Z7058 u16 16) u92 92),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z383,Z4516,Z383,Z383⟩,⟨(R u90 Z1342 90),(R Z5421 u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2250 43),(R Z6362 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u64 Z3274 64),(R (R Z7367 u16 16) u94 94),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z616 u92 92),Z4781,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1580,(R Z5566 u87 87),Z1580,Z1580⟩,⟨(R u49 Z2491 49),Z6664,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3533,Z7619,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3831,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1021 84),(R Z5029 u102 102),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1886,(R Z5846 u127 127),Z1886,Z1886⟩,⟨(R Z2759 u62 62),Z6955,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z268,(R Z4168 u78 78),Z268,Z268⟩,⟨Z1153,(R (R Z5186 u78 78) u127 127),Z1153,Z1153⟩,⟨(R (R Z2099 u102 102) u120 120),(R Z6194 u92 92),(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨(R u43 Z3009 43),(R Z7141 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z399,Z4580,Z399,Z399⟩,⟨Z1398,Z5461,Z1398,Z1398⟩,⟨(R u45 Z2301 45),Z6432,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3359,Z7431,Z3359,Z3359⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4825 u87 87) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1610,(R Z5681 u102 102),Z1610,Z1610⟩,⟨(R u113 Z2517 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3598,(R (R Z7735 u92 92) u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3882,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1065,(R Z5068 u78 78),Z1065,Z1065⟩,⟨Z1964,Z6006,Z1964,Z1964⟩,⟨(R (R Z2836 u87 87) u120 120),Z6975,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z310,Z4232,Z310,Z310⟩,⟨Z1172,(R Z5230 u87 87),Z1172,Z1172⟩,⟨Z2202,(R Z6262 u16 16),Z2202,Z2202⟩,⟨(R Z3099 u128 128),Z7283,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u90 Z501 90),Z4652,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1466,Z5491,Z1466,Z1466⟩,⟨(R u109 Z2325 109),Z6476,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3432,Z7489,Z3432,Z3432⟩⟩,⟨⟨Z776,(R (R Z4882 u102 102) u127 127),Z776,Z776⟩,⟨(R Z1646 u16 16),Z5732,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2550 113),(R Z6842 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3654,(R Z7787 u94 94),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z4020 u102 102),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1103,(R (R Z5105 u78 78) u87 87),Z1103,Z1103⟩,⟨Z2043,(R Z6068 u94 94),Z2043,Z2043⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z7006 u94 94),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z354,(R Z4380 u87 87),Z354,Z354⟩,⟨(R u84 Z1244 84),(R Z5284 u127 127),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u107 Z2230 107),Z6304,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3201 126),(R Z7329 u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z565,(R Z4728 u127 127),Z565,Z565⟩,⟨(R Z1517 u94 94),(R Z5536 u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6560 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3488,Z7574,Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4931,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,Z5769,Z1756,Z1756⟩,⟨(R u113 Z2605 113),Z6888,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3774,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z954,(R Z5001 u127 127),Z954,Z954⟩,⟨Z1858,(R Z5818 u102 102),Z1858,Z1858⟩,⟨(R u113 Z2708 113),Z6933,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4112,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1133,(R (R Z5164 u78 78) u127 127),Z1133,Z1133⟩,⟨Z2064,(R Z6130 u92 92),Z2064,Z2064⟩,⟨(R u126 Z2978 126),(R Z7073 u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z387,Z4532,Z387,Z387⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R Z5426 u87 87),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u107 Z2270 107),Z6392,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u64 (R u56 Z3284 56) 64),(R Z7402 u94 94),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨(R u45 Z628 45),Z4803,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1584,(R Z5574 u87 87),Z1584,Z1584⟩,⟨(R u49 Z2503 49),Z6696,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3547,(R Z7634 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1028 84),(R (R Z5035 u102 102) u127 127),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1890,(R Z5861 u127 127),Z1890,Z1890⟩,⟨Z2787,(R Z6961 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z276,(R (R Z4186 u78 78) u127 127),Z276,Z276⟩,⟨Z1157,Z5211,Z1157,Z1157⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6234 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u107 Z3033 107),(R (R Z7178 u16 16) u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u1 Z423 1),Z4596,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1408 u92 92),Z5466,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2312 45),Z6440,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3378,(R Z7451 u92 92),Z3378,Z3378⟩⟩,⟨⟨Z724,Z4856,Z724,Z724⟩,⟨(R (R Z1623 u87 87) u127 127),Z5693,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨Z2522,(R Z6775 u16 16),Z2522,Z2522⟩,⟨Z3615,(R (R Z7739 u92 92) u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1090 u87 87),(R Z5090 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1969,Z6032,Z1969,Z1969⟩,⟨(R u56 Z2841 56),Z6979,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z326,(R Z4252 u127 127),Z326,Z326⟩,⟨(R u56 Z1205 56),Z5248,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2206,(R Z6270 u16 16),Z2206,Z2206⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7303 u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u43 Z516 43),Z4673,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1471,(R Z5498 u127 127),Z1471,Z1471⟩,⟨Z2329,Z6484,Z2329,Z2329⟩,⟨Z3451,(R Z7531 u94 94),Z3451,Z3451⟩⟩,⟨⟨Z811,Z4891,Z811,Z811⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R Z5742 u127 127),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2554 113),(R Z6851 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3672,(R Z7794 u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4032,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1107,(R (R Z5112 u78 78) u87 87),Z1107,Z1107⟩,⟨Z2048,Z6076,Z2048,Z2048⟩,⟨(R u56 Z2859 56),Z7011,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z360,(R Z4404 u87 87),Z360,Z360⟩,⟨(R Z1275 u26 26),(R (R Z5291 u102 102) u127 127),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2235 107),Z6320,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u126 (R Z3208 u94 94) 126) u128 128),(R Z7340 u16 16),(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4748,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1533,(R (R Z5543 u87 87) u102 102),Z1533,Z1533⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6576 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3495,(R Z7593 u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4952 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1781,Z5776,Z1781,Z1781⟩,⟨(R u113 Z2617 113),Z6898,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z904 u20 20) u26 26),Z4959,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1807,(R Z5789 u102 102),Z1807,Z1807⟩,⟨(R Z2652 u20 20),Z6911,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z194,Z4056,Z194,Z194⟩,⟨Z1112,(R (R Z5137 u78 78) u127 127),Z1112,Z1112⟩,⟨Z2053,Z6090,Z2053,Z2053⟩,⟨(R u49 Z2904 49),Z7023,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4484 u102 102),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u90 Z1284 90),Z5300,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2240 107),Z6336,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 Z3220 64),(R (R Z7357 u16 16) u92 92),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z592,(R Z4758 u78 78),Z592,Z592⟩,⟨Z1573,(R Z5554 u87 87),Z1573,Z1573⟩,⟨Z2479,(R Z6588 u94 94),Z2479,Z2479⟩,⟨Z3503,(R Z7601 u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z962,Z5009,Z962,Z962⟩,⟨Z1875,(R Z5829 u102 102),Z1875,Z1875⟩,⟨(R u113 Z2719 113),Z6940,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z249,(R Z4144 u78 78),Z249,Z249⟩,⟨(R Z1143 u94 94),(R (R (R Z5171 u78 78) u102 102) u127 127),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u56 Z2069 56),Z6158,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u90 Z2987 90),(R Z7109 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z392,Z4556,Z392,Z392⟩,⟨Z1360,(R Z5446 u102 102),Z1360,Z1360⟩,⟨(R u107 Z2275 107),(R Z6412 u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3325,Z7418,Z3325,Z3325⟩⟩,⟨⟨(R u109 Z660 109),(R Z4812 u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1589,Z5653,Z1589,Z1589⟩,⟨(R u113 Z2509 113),Z6727,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3575,(R Z7653 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1039 84) u92 92),Z5044,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u109 Z1931 109),(R Z5966 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2795 56),Z6966,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4212,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1162,Z5219,Z1162,Z1162⟩,⟨Z2155,(R Z6244 u16 16),Z2155,Z2155⟩,⟨Z3052,(R Z7184 u16 16),Z3052,Z3052⟩⟩,⟨⟨Z459,(R Z4624 u102 102),Z459,Z459⟩,⟨Z1420,Z5476,Z1420,Z1420⟩,⟨(R u109 Z2317 109),(R Z6456 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3393,(R Z7457 u94 94),Z3393,Z3393⟩⟩,⟨⟨Z750,(R Z4868 u102 102),Z750,Z750⟩,⟨(R u64 Z1629 64),Z5712,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2527 49),Z6806,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3635,(R Z7773 u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z150,Z3992,Z150,Z150⟩,⟨Z1096,(R Z5095 u78 78),Z1096,Z1096⟩,⟨Z2020,Z6044,Z2020,Z2020⟩,⟨(R u56 Z2847 56),(R Z6998 u92 92),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z347 u87 87),Z4346,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u56 Z1216 56),Z5262,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u43 Z2222 43),(R Z6281 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3121 45),(R Z7320 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4690 u127 127),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1503,(R Z5522 u87 87),Z1503,Z1503⟩,⟨(R u45 Z2336 45),Z6524,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3458,Z7561,Z3458,Z3458⟩⟩,⟨⟨Z822,(R Z4906 u78 78),Z822,Z822⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5756,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2575,Z6869,Z2575,Z2575⟩,⟨Z3680,Z7840,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z908 u26 26),(R Z4965 u127 127),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u107 Z1828 107),Z5797,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u84 Z2669 84),(R Z6920 u16 16),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u1 Z206 1),Z4076,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1119,(R Z5145 u78 78),Z1119,Z1119⟩,⟨(R u56 Z2057 56),(R Z6108 u16 16),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2942,Z7029,Z2942,Z2942⟩⟩,⟨⟨Z380,Z4504,Z380,Z380⟩,⟨Z1293,(R Z5311 u127 127),Z1293,Z1293⟩,⟨(R u43 Z2245 43),Z6352,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 Z3271 64),(R (R Z7364 u16 16) u94 94),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R Z612 u92 92),Z4769,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1577,(R (R Z5561 u87 87) u102 102),Z1577,Z1577⟩,⟨(R Z2485 u128 128),Z6616,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3519,Z7608,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1016 84),Z5018,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1882,Z5840,Z1882,Z1882⟩,⟨Z2734,Z6946,Z2734,Z2734⟩⟩,⟨⟨Z262,(R (R Z4160 u78 78) u102 102),Z262,Z262⟩,⟨Z1149,(R Z5180 u78 78),Z1149,Z1149⟩,⟨Z2093,Z6182,Z2093,Z2093⟩,⟨(R u126 (R u90 Z2991 90) 126),(R Z7138 u94 94),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨Z396,Z4570,Z396,Z396⟩,⟨Z1383,(R Z5453 u127 127),Z1383,Z1383⟩,⟨(R u45 Z2297 45),Z6422,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3351,Z7428,Z3351,Z3351⟩⟩,⟨⟨Z679,(R (R Z4818 u87 87) u102 102),Z679,Z679⟩,⟨Z1599,Z5669,Z1599,Z1599⟩,⟨(R u113 Z2513 113),Z6757,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3586,(R Z7657 u94 94),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1044,(R Z5055 u127 127),Z1044,Z1044⟩,⟨Z1956,Z5982,Z1956,Z1956⟩,⟨Z2807,Z6971,Z2807,Z2807⟩⟩,⟨⟨Z306,Z4227,Z306,Z306⟩,⟨Z1166,(R Z5225 u87 87),Z1166,Z1166⟩,⟨Z2178,(R (R Z6256 u16 16) u92 92),Z2178,Z2178⟩,⟨Z3067,Z7221,Z3067,Z3067⟩⟩,⟨⟨(R u90 Z488 90),(R Z4640 u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z5485 u102 102),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u109 Z2322 109),Z6466,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3412,Z7479,Z3412,Z3412⟩⟩,⟨⟨Z773,(R Z4876 u102 102),Z773,Z773⟩,⟨(R u64 Z1638 64),(R Z5724 u127 127),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2531 49),(R Z6820 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3647,(R Z7782 u94 94),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4010,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1100,(R (R Z5101 u78 78) u127 127),Z1100,Z1100⟩,⟨Z2028,Z6054,Z2028,Z2028⟩,⟨(R u56 Z2852 56),(R Z7003 u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4366 u127 127),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u84 Z1238 84),Z5272,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u107 Z2227 107),Z6296,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3150 109),(R Z7325 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4706 u127 127),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1514 u94 94),(R Z5532 u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6540 u92 92),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3464,Z7571,Z3464,Z3464⟩⟩,⟨⟨(R Z826 u78 78),(R Z4918 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1743,(R Z5763 u102 102),Z1743,Z1743⟩,⟨(R u113 Z2602 113),Z6874,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3765,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z926 90),(R Z4976 u87 87),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1847,(R Z5810 u127 127),Z1847,Z1847⟩,⟨Z2681,(R Z6927 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z227 65),Z4096,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1127,(R (R Z5156 u78 78) u127 127),Z1127,Z1127⟩,⟨(R u56 Z2061 56),Z6120,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R Z7059 u16 16) u94 94),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z384,(R Z4524 u102 102),Z384,Z384⟩,⟨(R u90 Z1343 90),(R Z5422 u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2251 43),(R Z6366 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u64 (R u56 Z3281 56) 64),(R (R Z7368 u16 16) u94 94),(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4783 u127 127),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1581,(R Z5567 u87 87),Z1581,Z1581⟩,⟨(R u49 Z2495 49),Z6676,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3540,Z7623,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3842,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1022 84),(R Z5030 u102 102),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1887,(R Z5851 u127 127),Z1887,Z1887⟩,⟨(R u126 Z2769 126),Z6956,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z270,(R Z4170 u78 78),Z270,Z270⟩,⟨Z1154,(R (R Z5191 u78 78) u127 127),Z1154,Z1154⟩,⟨(R Z2100 u120 120),(R Z6198 u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u43 Z3018 43),(R Z7142 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z400,(R Z4586 u127 127),Z400,Z400⟩,⟨Z1399,(R Z5463 u127 127),Z1399,Z1399⟩,⟨(R u45 Z2307 45),Z6434,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3372,(R (R Z7444 u92 92) u94 94),Z3372,Z3372⟩⟩,⟨⟨(R Z694 u16 16),Z4846,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1619 u87 87),(R (R Z5686 u102 102) u127 127),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2518 113),(R (R Z6770 u16 16) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3601,(R (R Z7736 u92 92) u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1067,(R Z5070 u78 78),Z1067,Z1067⟩,⟨Z1965,Z6016,Z1965,Z1965⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),Z6976,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z320,Z4236,Z320,Z320⟩,⟨Z1201,(R Z5232 u87 87),Z1201,Z1201⟩,⟨Z2203,(R Z6264 u16 16),Z2203,Z2203⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7294 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u90 Z505 90),Z4656,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1467,(R Z5493 u127 127),Z1467,Z1467⟩,⟨(R u109 Z2326 109),Z6478,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3433,(R Z7492 u94 94),Z3433,Z3433⟩⟩,⟨⟨Z808,Z4884,Z808,Z808⟩,⟨Z1659,(R Z5737 u127 127),Z1659,Z1659⟩,⟨(R u113 Z2551 113),(R Z6846 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3656,(R Z7788 u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4024,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1104,(R (R (R Z5107 u78 78) u87 87) u102 102),Z1104,Z1104⟩,⟨Z2044,Z6070,Z2044,Z2044⟩,⟨(R u56 Z2856 56),(R Z7007 u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z356,(R Z4384 u87 87),Z356,Z356⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5286 u102 102),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u107 Z2232 107),(R Z6310 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u126 Z3205 126) u128 128),(R Z7330 u16 16),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨Z573,(R Z4733 u78 78),Z573,Z573⟩,⟨Z1521,(R Z5537 u87 87),Z1521,Z1521⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6570 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3489,Z7575,Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4932,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1778 u102 102),Z5771,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2612 113),Z6889,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3793,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z957 u20 20),Z5002,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1859,(R (R Z5822 u102 102) u127 127),Z1859,Z1859⟩,⟨(R u113 Z2712 113),Z6934,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4118 u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1134,(R (R Z5165 u78 78) u102 102),Z1134,Z1134⟩,⟨(R u56 Z2065 56),(R Z6134 u94 94),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u126 (R u90 Z2979 90) 126),Z7078,(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z388,Z4536,Z388,Z388⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R Z5428 u87 87),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u107 Z2271 107),Z6402,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3317,Z7411,Z3317,Z3317⟩⟩,⟨⟨(R u45 Z631 45),(R Z4805 u102 102),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1585,(R (R Z5576 u87 87) u127 127),Z1585,Z1585⟩,⟨(R u49 Z2505 49),Z6718,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3553,(R (R Z7643 u92 92) u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3855,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1031 84),Z5036,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u45 Z1892 45),(R Z5867 u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2789 56),(R Z6962 u94 94),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z285,(R (R Z4188 u78 78) u127 127),Z285,Z285⟩,⟨Z1158,Z5212,Z1158,Z1158⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6236 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3035 107),(R (R Z7179 u16 16) u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z429,Z4598,Z429,Z429⟩,⟨(R Z1409 u92 92),Z5467,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2313 109),Z6442,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3380,(R Z7453 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R Z746 u16 16),(R Z4858 u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z5697 u127 127),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u49 Z2523 49),(R Z6784 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3616,(R Z7759 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3976,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1091 u87 87),(R Z5091 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1996,Z6034,Z1996,Z1996⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6980,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z328,Z4329,Z328,Z328⟩,⟨Z1209,Z5251,Z1209,Z1209⟩,⟨(R u43 Z2211 43),(R Z6272 u16 16),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7307 u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u43 Z519 43),Z4674,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1472,Z5500,Z1472,Z1472⟩,⟨(R u45 Z2330 45),Z6488,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3452,(R Z7533 u94 94),Z3452,Z3452⟩⟩,⟨⟨Z812,(R Z4893 u127 127),Z812,Z812⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),Z5744,(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2555 113),(R Z6852 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3674,Z7818,Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z185,Z4040,Z185,Z185⟩,⟨Z1108,(R (R (R Z5114 u78 78) u87 87) u127 127),Z1108,Z1108⟩,⟨Z2049,Z6082,Z2049,Z2049⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7012,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z363,(R Z4412 u87 87),Z363,Z363⟩,⟨(R Z1276 u26 26),Z5292,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2236 107),Z6328,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R Z3209 u94 94) 126),(R (R Z7343 u16 16) u92 92),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4750 u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1540 u26 26),(R Z5544 u87 87),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6580 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3496,(R Z7597 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4954,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1782 u102 102),(R Z5778 u127 127),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2626,Z6904,Z2626,Z2626⟩,Z3724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27293 ok27293)
