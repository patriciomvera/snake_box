import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s35667 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3482023) (lf 9002857874867945439268) (lf 90119)) (node (lf 59926403964941) (lf 918834384642424862) (lf 59926403964941) (lf 59926403964941)) (node (lf 125908377215173) (lf 139650460008506) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 6936804508817045258248) (lf 1990887) (lf 1990887))) (node (node (lf 1138699) (lf 3375433) (lf 7674728333653995716650) (lf 1138699)) (node (lf 105564995944616) (lf 100066832859176) (lf 105564995944616) (lf 105564995944616)) (node (lf 100344827939109294114947084) (lf 139651667968076) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608430249) (lf 828755793682972684) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1261056277933637652) (lf 10939121694) (lf 127555295051826) (lf 1261056277933637652)) (node (lf 9076626847213796245654) (lf 113261241024556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008921229322191048) (lf 950362884998135822) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507192058063) (lf 8781388847497343172622) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 31339370061863) (lf 1008916280780783688) (lf 129756331606096) (lf 31339370061863)) (node (lf 12953559227) (lf 7084387493895012302902) (lf 12953559227) (lf 12953559227)) (node (lf 15101272265) (lf 15973736558) (lf 15101272265) (lf 15101272265)) (node (lf 8523817079) (lf 9002803822876323872788) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 7158066364012550996100) (lf 3473689) (lf 6567806593440074252326) (lf 7158066364012550996100)) (node (lf 103915728511141) (lf 1080969471201902622) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490512007) (lf 113262583201856) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 127552476479496) (lf 7852564549) (lf 7852564549))) (node (node (lf 5301985295) (lf 3490135) (lf 9002812845468741419056) (lf 5301985295)) (node (lf 4094107699) (lf 8265042157312772997160) (lf 4094107699) (lf 4094107699)) (node (lf 100948774286038799349235726) (lf 136353669906516) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150666052578913616040) (lf 1062946276330831884) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1548437) (lf 1008913530189774888) (lf 9002947957855609290808) (lf 1548437)) (node (lf 8120639529) (lf 1008906378532012078) (lf 8120639529) (lf 8120639529)) (node (lf 102762974726248130400632852) (lf 950362886474530852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856716849) (lf 96766553096206) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 89462576903014139050622984) (lf 14228414548) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 34638576148511) (lf 9371846809433940754486) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056413) (lf 9126903816) (lf 2056413) (lf 2056413)) (node (lf 66528306077753) (lf 9002947938064399990804) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221798021) (lf 3227943) (lf 107763280150566) (lf 13221798021)) (node (lf 61027123601455) (lf 1144026463994478622) (lf 61027123601455) (lf 61027123601455)) (node (lf 110514274869385) (lf 9371864833728054919240) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 765693303332175884) (lf 7047274535) (lf 7047274535))) (node (node (lf 5435924489) (lf 3228009) (lf 7674728336952530599984) (lf 5435924489)) (node (lf 4093943829) (lf 136350717116456) (lf 4093943829) (lf 4093943829)) (node (lf 8781650092016033906830) (lf 950357387037261832) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722712141) (lf 12348489740) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1351843) (lf 139651063988270) (lf 107764756545596) (lf 1351843)) (node (lf 34638710399027) (lf 1080969471201902638) (lf 34638710399027) (lf 34638710399027)) (node (lf 974919) (lf 950373882396278832) (lf 974919) (lf 974919)) (node (lf 132507057660081) (lf 8781587005880947834894) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 128105521225897) (lf 17047249022) (lf 128105521225897) (lf 128105521225897)) (node (lf 139650796044470) (lf 8855301948771138011194) (lf 139650796044470) (lf 139650796044470)) (node (lf 15101305045) (lf 6493920521460625080328) (lf 15101305045) (lf 15101305045)) (node (lf 1121531562716496056) (lf 8560054952304818077732) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 7305658333200028598407) (lf 3506491) (lf 9002812842170206535722) (lf 7305658333200028598407)) (node (lf 35737416622121) (lf 1144046255204073502) (lf 35737416622121) (lf 35737416622121)) (node (lf 8560262142083443753096) (lf 139651399532616) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129454227529) (lf 882795691481792524) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 696341) (lf 3424633) (lf 6936804531906789441586) (lf 696341)) (node (lf 101717107957927) (lf 9371765739143089799212) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510223437) (lf 116010825220108) (lf 6510223437) (lf 6510223437)) (node (lf 1080994218401956012) (lf 1044949469739221004) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 88859811084653856798556166) (lf 1080971125435793466) (lf 127556100358206) (lf 88859811084653856798556166)) (node (lf 138001528610987) (lf 1117005965339246638) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023575) (lf 1062965523153518652) (lf 2023575) (lf 2023575)) (node (lf 9224480056519836713138) (lf 6494019607249497178132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 129205167038635) (lf 11543085086) (lf 129205167038635) (lf 129205167038635)) (node (lf 12953559217) (lf 8855364999165921312826) (lf 12953559217) (lf 12953559217)) (node (lf 1585320401457348696) (lf 8707628889501600137224) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884494345342271550) (lf 8707664933691781955620) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 104464611000356) (lf 1204357)) (node (lf 33538393350157) (lf 12214255646) (lf 33538393350157) (lf 33538393350157)) (node (lf 8412670172896167502018) (lf 8855337980866691924032) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 7674692286165279014920) (lf 1925315) (lf 1925315))) (node (node (lf 10403045515) (lf 3539273) (lf 8560226092389193351210) (lf 10403045515)) (node (lf 1466419) (lf 8264979106917989695528) (lf 1466419) (lf 1466419)) (node (lf 121510062301381) (lf 123159127523406) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835899593) (lf 1044928579017981964) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1269787) (lf 123158389325854) (lf 7010609525898806263864) (lf 1269787)) (node (lf 4362543159) (lf 116559775957036) (lf 4362543159) (lf 4362543159)) (node (lf 1080987069898653896) (lf 950356288330924052) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9372026984762366017742) (lf 8560036925811680657422) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 57728185999399) (lf 1144024269602144328) (lf 129757942218856) (lf 57728185999399)) (node (lf 1564735) (lf 8264979114614571089974) (lf 1564735) (lf 1564735)) (node (lf 1007709) (lf 738665108095467528) (lf 1007709) (lf 1007709)) (node (lf 8523800679) (lf 8707664924895688933396) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 2483101701) (lf 3408159) (lf 8560081975002093977638) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 918844280247222302) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8486430125394151096454) (lf 123158187999296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443580645) (lf 738668406630367244) (lf 16443580645) (lf 16443580645))) (node (node (lf 113259295359110) (lf 3408225) (lf 8560118009296671146032) (lf 113259295359110)) (node (lf 4094058533) (lf 9371846801737359360040) (lf 4094058533) (lf 4094058533)) (node (lf 114912858300615) (lf 136354475212896) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449960491) (lf 828760191729549324) (lf 7449960491) (lf 7449960491))) (node (node (lf 120958896783508) (lf 107213926809644) (lf 8781713129760258621496) (lf 120958896783508)) (node (lf 8120639529) (lf 864793387331960878) (lf 8120639529) (lf 8120639529)) (node (lf 119311307415701) (lf 14161313828) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129454063665) (lf 7674674275065304383502) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 128104447402149) (lf 1117015865977405536) (lf 128104447402149) (lf 128104447402149)) (node (lf 69823216705567) (lf 113261912113206) (lf 69823216705567) (lf 69823216705567)) (node (lf 1826971) (lf 6493893499862860808200) (lf 1826971) (lf 1826971)) (node (lf 13872496543862660726840) (lf 9003074038853966594068) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 2617319431) (lf 3195179) (lf 6567833617236861780010) (lf 2617319431)) (node (lf 61026049810471) (lf 13825064990) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455598217) (lf 9371873840927309676616) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 846758097832804364) (lf 16577798375) (lf 16577798375))) (node (node (lf 1225023082331226120) (lf 3244397) (lf 8560226095687728234544) (lf 1225023082331226120)) (node (lf 11363716799950966112276) (lf 900814488306303020) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 62127843434573) (lf 1062965519663857672) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016382146554406048989228) (lf 1044938474622779404) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1351717) (lf 1008913531129298998) (lf 9002947960054632546364) (lf 1351717)) (node (lf 94905178124558541550665754) (lf 918844280247222318) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777875) (lf 14161412144) (lf 1777875) (lf 1777875)) (node (lf 8892402629997261095088) (lf 8781713106670514438158) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 8560081976655523119240) (lf 900812289282998302) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 11806208975238779568176) (lf 7527172404258653405242) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1810645) (lf 7231862342004387381256) (lf 1810645) (lf 1810645)) (node (lf 8523833451) (lf 93469494558756) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 73733) (lf 3408193) (lf 7674674290458467172394) (lf 73733)) (node (lf 7583703087) (lf 774711497971826728) (lf 7583703087) (lf 7583703087)) (node (lf 13758980235) (lf 113263388508236) (lf 13758980235) (lf 13758980235)) (node (lf 66527500509225) (lf 1071946878649925644) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1237015) (lf 3539321) (lf 9002839868166017318962) (lf 1237015)) (node (lf 105015777091735) (lf 9150422824656682041388) (lf 105015777091735) (lf 105015777091735)) (node (lf 7583965257) (lf 116011227922444) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574799) (lf 1062977062656868364) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 127004935774343) (lf 1144021520219095098) (lf 9002947964452679057476) (lf 127004935774343)) (node (lf 9224227824150620029098) (lf 14227767342) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 5973385289) (lf 14161510460) (lf 5973385289) (lf 5973385289)) (node (lf 7852679253) (lf 7010528441314304147476) (lf 7852679253) (lf 7852679253))) (node (node (lf 8633913990596238000266) (lf 105557411610654) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 581699) (lf 8265096210403906191418) (lf 581699) (lf 581699)) (node (lf 15101272273) (lf 7010555456314998652936) (lf 15101272273) (lf 15101272273)) (node (lf 140204310388927) (lf 6936804524210208047140) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1204359) (lf 3440913) (lf 8707800041680603316260) (lf 1204359)) (node (lf 59927477723173) (lf 1008908577555300382) (lf 59927477723173) (lf 59927477723173)) (node (lf 8412670172895966150788) (lf 7600977398250670227520) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 7231979435594699227144) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624500363) (lf 3457359) (lf 127554758180906) (lf 13624500363)) (node (lf 133603213631667) (lf 7527136365566029725736) (lf 133603213631667) (lf 133603213631667)) (node (lf 8707854109071898132676) (lf 136353267253326) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803241) (lf 11408850956) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1269907) (lf 286750) (lf 9002857885863061717048) (lf 1269907)) (node (lf 4362543159) (lf 9372026947921477763116) (lf 4362543159) (lf 4362543159)) (node (lf 1745107) (lf 1044951121959649300) (lf 1745107) (lf 1745107)) (node (lf 1144046262788341966) (lf 8781415869095107444750) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 57727649128485) (lf 13691805772) (lf 134156257230956) (lf 57727649128485)) (node (lf 69823350956091) (lf 7527136373262611120182) (lf 69823350956091) (lf 69823350956091)) (node (lf 679963) (lf 828737101985054728) (lf 679963) (lf 679963)) (node (lf 16712130791) (lf 8707691946493453205524) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 7674674288259443916838) (lf 4630618117)) (node (lf 1062952877965025444) (lf 1080973869248479262) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 44535120437257) (lf 136352327729216) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 846754799297871884) (lf 15906676933) (lf 15906676933))) (node (node (lf 113259295359110) (lf 3514795) (lf 101166881374256) (lf 113259295359110)) (node (lf 7852154917) (lf 9150512894450206359592) (lf 7852154917) (lf 7852154917)) (node (lf 114912858267791) (lf 9372063014101892137072) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906726059) (lf 1062947375842476044) (lf 15906726059) (lf 15906726059))) (node (node (lf 10551960982613777367054) (lf 107214866432046) (lf 134152767569976) (lf 10551960982613777367054)) (node (lf 136902151184553) (lf 1008908577555300398) (lf 136902151184553) (lf 136902151184553)) (node (lf 9003002018649834406084) (lf 1062965521677123622) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107241) (lf 8707709957593427836942) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 128104447402121) (lf 15033983072) (lf 128104447402121) (lf 128104447402121)) (node (lf 69823216607263) (lf 9150593966940080570422) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056395) (lf 7010402333927667777544) (lf 2056395) (lf 2056395)) (node (lf 136905641238745) (lf 7674593222366639472676) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 10134560903) (lf 3457327) (lf 7674638261661448142890) (lf 10134560903)) (node (lf 61027123585063) (lf 14227767326) (lf 61027123585063) (lf 61027123585063)) (node (lf 119311039013001) (lf 9371900862525073948744) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911047) (lf 1098959680723648524) (lf 16040911047) (lf 16040911047))) (node (node (lf 82814444134824463330082835) (lf 3342703) (lf 8707908134668730171440) (lf 82814444134824463330082835)) (node (lf 31339772796967) (lf 1008900880973807660) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436465225) (lf 122605478772748) (lf 5436465225) (lf 5436465225)) (node (lf 130307900154029) (lf 12616957964) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 774711505958748292) (lf 13087719478) (lf 129754989428796) (lf 774711505958748292)) (node (lf 138001528627387) (lf 13422362670) (lf 138001528627387) (lf 138001528627387)) (node (lf 1777815) (lf 1062965522482430002) (lf 1777815) (lf 1777815)) (node (lf 1990771) (lf 6272631656766815633428) (lf 1990771) (lf 1990771))) (node (node (lf 1400875) (lf 1144006672784883742) (lf 1400875) (lf 1400875)) (node (lf 1441187619047669808) (lf 9150485882748046737466) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1040479) (lf 6936723444023752441864) (lf 1040479) (lf 1040479)) (node (lf 17114816699) (lf 7674638258362913259556) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4899282953) (lf 3522881) (lf 7231970447087142141994) (lf 4899282953)) (node (lf 7583703085) (lf 900812289283047464) (lf 7583703085) (lf 7583703085)) (node (lf 8634004080183119200394) (lf 116561923440716) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751456828358694338600) (lf 792724797103849484) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12282159251) (lf 3359103) (lf 8707709977384637136946) (lf 12282159251)) (node (lf 105015642841255) (lf 7527172396562072010796) (lf 105015642841255) (lf 105015642841255)) (node (lf 132505178595533) (lf 129756532932620) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826438324271) (lf 15972810764) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1035920284480454790) (lf 954870336271843392) (lf 9003074065242245660740) (lf 1035920284480454790)) (node (lf 9224227823600260169882) (lf 15033172014) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8120967257) (lf 14161576004) (lf 8120967257) (lf 8120967257)) (node (lf 136905641205973) (lf 9002776801278559600660) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 33538393350187) (lf 116553870065694) (lf 33538393350187) (lf 33538393350187)) (node (lf 1613893) (lf 9150593969139103825978) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 8707655911099364409352) (lf 876647) (lf 876647)) (node (lf 1148553160883421374) (lf 8781478931584518651940) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1335435) (lf 3391763) (lf 9003074047650059616292) (lf 1335435)) (node (lf 130304007577771) (lf 900825483422728222) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302181895) (lf 9371864829330008408128) (lf 5302181895) (lf 5302181895)) (node (lf 7047258149) (lf 8707745983091911983112) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887797121270128132100) (lf 3473749) (lf 6789203556619568693296) (lf 9887797121270128132100)) (node (lf 1089973376620322978) (lf 105564391079976) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1062970472097464516) (lf 123159530176596) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9150666052579048063144) (lf 855780690384781324) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 12550627467) (lf 139648916504606) (lf 107764488110136) (lf 12550627467)) (node (lf 4362543145) (lf 837769590141796398) (lf 4362543145) (lf 4362543145)) (node (lf 1744981) (lf 1004396186398179364) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 7231916388498450808846) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31339370061833) (lf 1008922877850550356) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738356146207) (lf 9371810780636921724982) (lf 35738356146207) (lf 35738356146207)) (node (lf 104576584825608356753915930) (lf 936823494652559368) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783975) (lf 9002857866071852417044) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074084997) (lf 3309861) (lf 8560136018197622521894) (lf 11074084997)) (node (lf 34637904994343) (lf 927853678659469342) (lf 34637904994343) (lf 34637904994343)) (node (lf 99135164195684672269221896) (lf 8265060189303468556360) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 1062927584632881164) (lf 15369543845) (lf 15369543845))) (node (node (lf 3288457225) (lf 3228003) (lf 8707709976285125509168) (lf 3288457225)) (node (lf 7852236857) (lf 8855446054063609479208) (lf 7852236857) (lf 7852236857)) (node (lf 8781650092566125297862) (lf 122604673400840) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846250155) (lf 936849882931986444) (lf 16846250155) (lf 16846250155))) (node (node (lf 303139) (lf 131954482479150) (lf 104466221613116) (lf 303139)) (node (lf 136351858475176) (lf 1144016568389681198) (lf 136351858475176) (lf 136351858475176)) (node (lf 729159) (lf 14966669354) (lf 729159) (lf 729159)) (node (lf 132507192074417) (lf 7674728318260832927758) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 101716168319113) (lf 1144046259834699888) (lf 101716168319113) (lf 101716168319113)) (node (lf 140200551866551) (lf 136351656640566) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810525) (lf 8781289765007005958152) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933528) (lf 6789167521225479897124) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 96768432144426) (lf 11208351879)) (node (lf 1450033) (lf 15033171998) (lf 1450033) (lf 1450033)) (node (lf 7969930299079227113608) (lf 131954818023496) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266164902) (lf 801730896981164044) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013756563) (lf 3506545) (lf 9003074054247129382960) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 7379517379178834346028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53331750395977) (lf 122606955347980) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307497500845) (lf 936856480001851404) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1026915284114751620) (lf 900822190994817082) (lf 8560172060188781084734) (lf 1026915284114751620)) (node (lf 138001394393259) (lf 1117004865827602478) (lf 138001394393259) (lf 138001394393259)) (node (lf 2023647) (lf 1062965522885083192) (lf 2023647) (lf 2023647)) (node (lf 16443662515) (lf 6936714443421567451156) (lf 16443662515) (lf 16443662515))) (node (node (lf 90068884532267570048622626) (lf 927836086473162782) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12953575609) (lf 8855355991966666555450) (lf 12953575609) (lf 12953575609)) (node (lf 2089183) (lf 6936741458422261956616) (lf 2089183) (lf 2089183)) (node (lf 2089087) (lf 9002803831672416895012) (lf 2089087) (lf 2089087)))) (node (node (node (lf 900812293645844612) (lf 3227973) (lf 8781496949281563050026) (lf 900812293645844612)) (node (lf 106114751766697) (lf 11274666024) (lf 106114751766697) (lf 106114751766697)) (node (lf 59928820162573) (lf 131955086458956) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789404873) (lf 1044926379994693644) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3825393673) (lf 3473791) (lf 104465550524466) (lf 3825393673)) (node (lf 135802505322663) (lf 9371846803936382615596) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709085556937) (lf 1728524) (lf 123709085556937) (lf 123709085556937)) (node (lf 110620845065368920025317422) (lf 6936714440123032567822) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 26940786663461) (lf 13087801408) (lf 8707908152260916215888) (lf 26940786663461)) (node (lf 4094124077) (lf 1144046255204073518) (lf 4094124077) (lf 4094124077)) (node (lf 991321) (lf 15571083368) (lf 991321) (lf 991321)) (node (lf 1117027414004498644) (lf 6936768486617095995412) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 24741897609229) (lf 376862) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681115943859833552900) (lf 131953878499386) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 8560090965708674318344) (lf 1990885) (lf 1990885)) (node (lf 3252619) (lf 7674692301558441803812) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 103365099356196) (lf 77978150488493595035746308)) (node (lf 33538393350181) (lf 927841584031383582) (lf 33538393350181) (lf 33538393350181)) (node (lf 117111478853765) (lf 7527172407557188288576) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 101164197019656) (lf 1892547) (lf 1892547))) (node (node (lf 1006739467) (lf 3408201) (lf 8560172049193664806954) (lf 1006739467)) (node (lf 131953275011240) (lf 7379535391378320605224) (lf 131953275011240) (lf 131953275011240)) (node (lf 114912724082885) (lf 8265096221399022469198) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803301) (lf 846770192460890124) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10330573028832359645192) (lf 13086605342) (lf 9003074055346641010738) (lf 10330573028832359645192)) (node (lf 9076653869361651826838) (lf 9371873825534146887724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1080978823360118984) (lf 1004417075643023374) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 140203907735759) (lf 90169483231246) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 26940786663433) (lf 1080973874818842696) (lf 130855843250256) (lf 26940786663433)) (node (lf 12685107373) (lf 7379535399074901999670) (lf 12685107373) (lf 12685107373)) (node (lf 16711950553) (lf 16376291444) (lf 16711950553) (lf 16711950553)) (node (lf 8121147495) (lf 96766955749396) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1089541) (lf 3490073) (lf 8707628905994274553894) (lf 1089541)) (node (lf 130304007577765) (lf 1116998268757737502) (lf 130304007577765) (lf 130304007577765)) (node (lf 15503843527) (lf 9371873836529263165504) (lf 15503843527) (lf 15503843527)) (node (lf 7852564517) (lf 129751499767816) (lf 7852564517) (lf 7852564517))) (node (node (lf 25840603750411) (lf 3539291) (lf 97868346441776) (lf 25840603750411)) (node (lf 3825623077) (lf 8855337967672552390696) (lf 3825623077) (lf 3825623077)) (node (lf 100949364644900102929465358) (lf 139652204838996) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1925227) (lf 1071953475719790604) (lf 1925227) (lf 1925227))) (node (node (lf 1810581) (lf 1080971124227833896) (lf 114361557975096) (lf 1810581)) (node (lf 991289) (lf 1116992771199516718) (lf 991289) (lf 991289)) (node (lf 102762974708232082422267924) (lf 1004406082002976804) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129722695761) (lf 7231925395697705566222) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 97318121824421) (lf 14227767363) (lf 97318121824421) (lf 97318121824421)) (node (lf 69823216705591) (lf 8265060179407863906358) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810587) (lf 6051171642093026263048) (lf 1810587) (lf 1810587)) (node (lf 13872496543863466164312) (lf 114359142055956) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 882795696851320965) (lf 3326247) (lf 114360350015526) (lf 882795696851320965)) (node (lf 61026184060943) (lf 954876376337989662) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455614601) (lf 8855365006862502707272) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927751) (lf 792714901499052044) (lf 7449927751) (lf 7449927751))) (node (node (lf 5436219405) (lf 3309929) (lf 8560172052492199690288) (lf 5436219405)) (node (lf 7852236837) (lf 139649252048936) (lf 7852236837) (lf 7852236837)) (node (lf 1712209) (lf 1004400582565707784) (lf 1712209) (lf 1712209)) (node (lf 62129722466349) (lf 855787287454646284) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1368227) (lf 878304194132918326) (lf 8560226102284798001212) (lf 1368227)) (node (lf 34638710399019) (lf 1116998268757737518) (lf 34638710399019) (lf 34638710399019)) (node (lf 581655) (lf 1004417077924724784) (lf 581655) (lf 581655)) (node (lf 132506789224625) (lf 114358739402766) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 128104984289417) (lf 92362064068638) (lf 128104984289417) (lf 128104984289417)) (node (lf 1581121) (lf 9150449853951027707962) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 8707529810309797806088) (lf 15101305037) (lf 15101305037)) (node (lf 1121530463204868280) (lf 8707628904894762926116) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1122313) (lf 3244349) (lf 97867943788586) (lf 1122313)) (node (lf 3288719401) (lf 16643981342) (lf 3288719401) (lf 3288719401)) (node (lf 5302231115) (lf 8265069198701746569292) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642313) (lf 936838887815544844) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14295408787) (lf 3449251) (lf 7010591508201761865778) (lf 14295408787)) (node (lf 101717107957911) (lf 7379535393577343860780) (lf 101717107957911) (lf 101717107957911)) (node (lf 7583965261) (lf 122607894986764) (lf 7583965261) (lf 7583965261)) (node (lf 1067481769849749676) (lf 1062963868517138444) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 88859811120682653817520134) (lf 12483584058) (lf 129755123646526) (lf 88859811120682653817520134)) (node (lf 102816351084699) (lf 13825065006) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076798002143725928598) (lf 1062972120223285308) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2007157) (lf 6567806583544469602324) (lf 2007157) (lf 2007157))) (node (node (lf 837764100167843978) (lf 1144008871808172062) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12953526449) (lf 9150512904345811009594) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457315920) (lf 93467615510536) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 115457101795695841518534718) (lf 8781451909986754379812) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 7674728330355460833316) (lf 1335429)) (node (lf 59927477755949) (lf 1144014369366392862) (lf 59927477755949) (lf 59927477755949)) (node (lf 7822338331541218279556) (lf 9150485886046581620800) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 8560136001704948105224) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3391821) (lf 8707800044979138199594) (lf 11476787339)) (node (lf 3959873587) (lf 102265856147496) (lf 3959873587) (lf 3959873587)) (node (lf 130306155323589) (lf 9150666037728258162766) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835899561) (lf 1062942977795899404) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2080595987) (lf 131952334995486) (lf 7674692312553558081592) (lf 2080595987)) (node (lf 3825655849) (lf 8855446056262632734764) (lf 3825655849) (lf 3825655849)) (node (lf 696403) (lf 950360686377500692) (lf 696403) (lf 696403)) (node (lf 1144046262788374758) (lf 7010528438015769264142) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 57727112241161) (lf 1080976073842098252) (lf 130857453863016) (lf 57727112241161)) (node (lf 35738356244535) (lf 102266795671606) (lf 35738356244535) (lf 35738356244535)) (node (lf 761883) (lf 765686706262343688) (lf 761883) (lf 761883)) (node (lf 8523800631) (lf 9002812830075578630164) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 8707655927592038826022) (lf 4630585349)) (node (lf 1062946280693907620) (lf 927851479636181022) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1646665) (lf 9150666030031676768320) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 765690004797243404) (lf 15638241477) (lf 15638241477))) (node (node (lf 113259295359110) (lf 3440993) (lf 8707691961886615994416) (lf 113259295359110)) (node (lf 4094058517) (lf 7600977385056530694184) (lf 4094058517) (lf 4094058517)) (node (lf 131405666967755) (lf 9372063005305799114848) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040960235) (lf 846774590507466764) (lf 16040960235) (lf 16040960235))) (node (node (lf 10551960965571011592206) (lf 11544059948) (lf 9003074058645175894072) (lf 10551960965571011592206)) (node (lf 106115288719529) (lf 900822184887795758) (lf 106115288719529) (lf 106115288719529)) (node (lf 134704738771093) (lf 14966620196) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577312605488510795824) (lf 101164599672846) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 101716705222823) (lf 15033172003) (lf 101716705222823) (lf 101716705222823)) (node (lf 34638307647519) (lf 9371873831031705026614) (lf 34638307647519) (lf 34638307647519)) (node (lf 1728715) (lf 6567680476157833232392) (lf 1728715) (lf 1728715)) (node (lf 13872496542763149099064) (lf 129752305074196) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 4764803079) (lf 3244331) (lf 6789194546121779052586) (lf 4764803079)) (node (lf 61027123585067) (lf 1144027563506122782) (lf 61027123585067) (lf 61027123585067)) (node (lf 128107668906181) (lf 8855392028460266979400) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 882786895388639244) (lf 15638257863) (lf 15638257863))) (node (node (lf 1225023082331209736) (lf 3309933) (lf 8707800048277673082928) (lf 1225023082331209736)) (node (lf 11363716797751540088852) (lf 918828887084220460) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 5436465229) (lf 1071972718918615048) (lf 5436465229) (lf 5436465229)) (node (lf 13429720636300764741676) (lf 1062952873400696844) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 88255274378863047984037892) (lf 1080963977066709046) (lf 114361826410556) (lf 88255274378863047984037892)) (node (lf 94905178124558541550600218) (lf 927851479636181038) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827033) (lf 14966718512) (lf 1827033) (lf 1827033)) (node (lf 1085498367919390896) (lf 129751902421006) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 8560118005452542083208) (lf 927833887449874462) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 11806208975238779568176) (lf 7600959380553625829434) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1810637) (lf 8560027915313891016712) (lf 1810637) (lf 1810637)) (node (lf 8523833403) (lf 6567833613938326896676) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 335881) (lf 3440961) (lf 8707691958588081111082) (lf 335881)) (node (lf 3288703017) (lf 94569274638376) (lf 3288703017) (lf 3288703017)) (node (lf 15772278987) (lf 9371873843126332932172) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205487820872) (lf 1098968476816801804) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 253975) (lf 3187075) (lf 101167015591986) (lf 253975)) (node (lf 135802505339063) (lf 102266124582956) (lf 135802505339063) (lf 135802505339063)) (node (lf 7584096337) (lf 122608297689100) (lf 7584096337) (lf 7584096337)) (node (lf 69826572574767) (lf 15570108428) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 127005875298439) (lf 900827140743299136) (lf 114362363281476) (lf 127005875298439)) (node (lf 9224227824150620029082) (lf 1144030862041055278) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901717) (lf 14966816828) (lf 8120901717) (lf 8120901717)) (node (lf 8121131109) (lf 7231889370199221420052) (lf 8121131109) (lf 8121131109))) (node (node (lf 1053944578863022218) (lf 109955994992670) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1614019) (lf 8855392020763685584954) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764496) (lf 7231916385199915925512) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1148555360443678942) (lf 7010591500505180471332) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1335431) (lf 3457297) (lf 9002947946860493013028) (lf 1335431)) (node (lf 59926403915789) (lf 1080966172666970142) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630279) (lf 8855355995265201438784) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 8560145008904202862600) (lf 7315726437) (lf 7315726437))) (node (node (lf 909820593553129611) (lf 3490127) (lf 9003074050948594499626) (lf 909820593553129611)) (node (lf 133602945163411) (lf 7600923341861002149928) (lf 133602945163411) (lf 133602945163411)) (node (lf 990906280989769924) (lf 9372062995410194464846) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132506789159081) (lf 801737494051029004) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1269899) (lf 1335326) (lf 103366441533496) (lf 1269899)) (node (lf 66524816023607) (lf 136350985551916) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728707) (lf 1044957719029415956) (lf 1728707) (lf 1728707)) (node (lf 1144045712696983758) (lf 6789194530728616263694) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 31338833158153) (lf 1144026468625399884) (lf 134156391448686) (lf 31338833158153)) (node (lf 35738356211759) (lf 7600923349557583544374) (lf 35738356211759) (lf 35738356211759)) (node (lf 1007691) (lf 846751500762972168) (lf 1007691) (lf 1007691)) (node (lf 16712130743) (lf 9002839851673342902292) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630683653) (lf 3178789) (lf 101166210285606) (lf 4630683653)) (node (lf 26941189349415) (lf 1117002666804314142) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729259970569) (lf 9372062987713613070400) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 855761998686830604) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739465) (lf 3539297) (lf 7231970450385677025328) (lf 1006739465)) (node (lf 7852154901) (lf 113260972589096) (lf 7852154901) (lf 7852154901)) (node (lf 131405666967695) (lf 139654083887216) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846282987) (lf 1098976173398310924) (lf 16846282987) (lf 16846282987))) (node (node (lf 86441664369572064459407374) (lf 105564055535662) (lf 8560145037491505184828) (lf 86441664369572064459407374)) (node (lf 105565532897448) (lf 1080966172666970158) (lf 105565532897448) (lf 105565532897448)) (node (lf 8117540287063797563540) (lf 1004399485335765034) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107217) (lf 103363622961166) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 101716705222821) (lf 1117024662070427760) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115691405495) (lf 123157516910646) (lf 106115691405495) (lf 106115691405495)) (node (lf 1663131) (lf 7674485120582419595272) (lf 1663131) (lf 1663131)) (node (lf 136905641238713) (lf 8560036937906308562980) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 11208302727) (lf 3391797) (lf 8560081977201117233194) (lf 11208302727)) (node (lf 61026049777679) (lf 1144030862041055262) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035209) (lf 123158724870216) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 9932275724) (lf 16040911015) (lf 16040911015))) (node (node (lf 10134659219) (lf 3375473) (lf 8781695110963702595632) (lf 10134659219)) (node (lf 34638441930791) (lf 11543101484) (lf 34638441930791) (lf 34638441930791)) (node (lf 62128917192783) (lf 116009482878988) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057823949) (lf 1062953972912341004) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1026915284316102818) (lf 1144021519950659638) (lf 130854501072956) (lf 1026915284316102818)) (node (lf 103916399648939) (lf 1144024264971190318) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728711) (lf 1062972119552196658) (lf 1728711) (lf 1728711)) (node (lf 7852679219) (lf 6493992585651732906004) (lf 7852679219) (lf 7852679219))) (node (node (lf 32438747504683) (lf 94561087356958) (lf 32438747504683) (lf 32438747504683)) (node (lf 1441187618913452080) (lf 109963645616186) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 778271) (lf 8560036922513145774088) (lf 778271) (lf 778271)) (node (lf 16846315707) (lf 8560081973902582349860) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 110512261111943) (lf 3547567) (lf 7674692304856976687146) (lf 110512261111943)) (node (lf 4362477609) (lf 927833887449923624) (lf 4362477609) (lf 4362477609)) (node (lf 1679437) (lf 8855446073854818779212) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487591464) (lf 846767993437601804) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 12282159239) (lf 3383707) (lf 8781496953679609561138) (lf 12282159239)) (node (lf 105015642841239) (lf 7600959372857044434988) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085573321) (lf 129757338238988) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826438291503) (lf 16375513100) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8486322021408760414342) (lf 1008913531800387648) (lf 129755526299716) (lf 8486322021408760414342)) (node (lf 1548349) (lf 1144037459110920238) (lf 1548349) (lf 1548349)) (node (lf 794713) (lf 14966980688) (lf 794713) (lf 794713)) (node (lf 1117027414004498644) (lf 93468420816916) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 26941055131661) (lf 123151745138718) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734412161093) (lf 123157785346106) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 96766150443016) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9408965512754617893054) (lf 9002839860469435924516) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1597579) (lf 3375385) (lf 129753378816036) (lf 1597579)) (node (lf 103915460059301) (lf 918839882200645662) (lf 103915460059301) (lf 103915460059301)) (node (lf 98531217785703672605851654) (lf 7822347334334842257472) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852630117) (lf 107761266884616) (lf 7852630117) (lf 7852630117))) (node (node (lf 1171471) (lf 3539285) (lf 7231925414389403238448) (lf 1171471)) (node (lf 1089971177395601554) (lf 7527172394363048755240) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1062970472298815684) (lf 9371954912317672259668) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 8855486620552901755048) (lf 882802288551657484) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1269909) (lf 878301994170105896) (lf 8560226100085774745656) (lf 1269909)) (node (lf 532537) (lf 864791188308672558) (lf 532537) (lf 532537)) (node (lf 64327135043605) (lf 950356289404665892) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 7674638246268285353998) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 57728186064937) (lf 1080980471888609364) (lf 57728186064937) (lf 57728186064937)) (node (lf 69823350956079) (lf 7527172402059630149686) (lf 69823350956079) (lf 69823350956079)) (node (lf 1827037) (lf 1044909887320064008) (lf 1827037) (lf 1827037)) (node (lf 17114783927) (lf 103364025614356) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13221568645) (lf 3326245) (lf 8781496947082539794470) (lf 13221568645)) (node (lf 26941189316623) (lf 1008918473160097822) (lf 26941189316623) (lf 26941189316623)) (node (lf 99135754527527676485877768) (lf 8855355999663247949896) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9003074085041038983332) (lf 1071934784021839884) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5435940873) (lf 3309923) (lf 9002857881465015205936) (lf 5435940873)) (node (lf 3825508373) (lf 123156577386536) (lf 3825508373) (lf 3825508373)) (node (lf 8191291231262545068174) (lf 950340894362599432) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15772246187) (lf 1062950674377408524) (lf 15772246187) (lf 15772246187))) (node (node (lf 319523) (lf 1335342) (lf 7674728343549600366652) (lf 319523)) (node (lf 1116998273120780456) (lf 900825483422728238) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 974937) (lf 1004400585250062384) (lf 974937) (lf 974937)) (node (lf 132507191877809) (lf 107761669537806) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 128105521160357) (lf 16644333688) (lf 128105521160357) (lf 128105521160357)) (node (lf 105565935583414) (lf 139650191573046) (lf 105565935583414) (lf 105565935583414)) (node (lf 6510321749) (lf 9002650693891923230728) (lf 6510321749) (lf 6510321749)) (node (lf 1121531563521933496) (lf 6936741473815424745508) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 13355835527) (lf 3506487) (lf 6789203553321033809962) (lf 13355835527)) (node (lf 35737416622125) (lf 1144037459110920222) (lf 35737416622125) (lf 35737416622125)) (node (lf 8560226109437932765320) (lf 9372026963314640552008) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 828752495148040204) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 3252619) (lf 129754184122416) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 8264961094718503436332) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 62127843418185) (lf 116010288283660) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080994218402152652) (lf 1062957271447273484) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1368103) (lf 900827140340645946) (lf 107764890763326) (lf 1368103)) (node (lf 105015911276715) (lf 13690830894) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826967) (lf 1062972119954849848) (lf 1826967) (lf 1826967)) (node (lf 16846348531) (lf 8707601874500905631764) (lf 16846348531) (lf 16846348531))) (node (node (lf 90068884478223274941366282) (lf 954857684640038942) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12953575601) (lf 112162668904506) (lf 12953575601) (lf 12953575601)) (node (lf 1843297) (lf 7231889363602151653384) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529118) (lf 96768029491236) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 900812293645844612) (lf 3293509) (lf 9002857878166480322602) (lf 900812293645844612)) (node (lf 132503030833321) (lf 1144006672784932904) (lf 132503030833321) (lf 132503030833321)) (node (lf 59929625468997) (lf 9372026965513663807564) (lf 59929625468997) (lf 59929625468997)) (node (lf 132506789404841) (lf 11140382732) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3825377289) (lf 3506559) (lf 7674728338052042227762) (lf 3825377289)) (node (lf 7010591510958326464662) (lf 8855355984270085161004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132505178579145) (lf 1826828) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735787) (lf 7231862345302922264590) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 31338833174565) (lf 1144019869408149568) (lf 8781695128555888640080) (lf 31338833174565)) (node (lf 4362575917) (lf 16643981358) (lf 4362575917) (lf 4362575917)) (node (lf 15101272277) (lf 1099008065611399276) (lf 15101272277) (lf 15101272277)) (node (lf 134706416615636) (lf 7231916391796985692180) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 59926403964965) (lf 139646432821278) (lf 59926403964965) (lf 59926403964965)) (node (lf 117111747322053) (lf 9372026955618059157562) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 8707664918298619166728) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 8560136017098110894116) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 1106053) (lf 3547567) (lf 8707718976887310499876) (lf 1106053)) (node (lf 26941055082509) (lf 954863182198259742) (lf 26941055082509) (lf 26941055082509)) (node (lf 125908377247941) (lf 7600959383852160712768) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 7010609499510527197192) (lf 1892515) (lf 1892515))) (node (node (lf 2885787659) (lf 3424585) (lf 8707746001783609655338) (lf 2885787659)) (node (lf 131954281685164) (lf 7527109343968265453608) (lf 131954281685164) (lf 131954281685164)) (node (lf 130306155323595) (lf 116562057658446) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789388489) (lf 882798990016725004) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1261056277933637640) (lf 100066497314846) (lf 129754318340146) (lf 1261056277933637640)) (node (lf 9076653868811560468630) (lf 8265096202707324796972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1080987069898670284) (lf 1071972719321268238) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 140203773485263) (lf 7010510423617259749390) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 57727649128487) (lf 13423108168) (lf 134154378182736) (lf 57727649128487)) (node (lf 12953559213) (lf 7600896327959819272246) (lf 12953559213) (lf 12953559213)) (node (lf 16711885001) (lf 639585914816921608) (lf 16711885001) (lf 16711885001)) (node (lf 8121147447) (lf 6789203541226405904404) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 872488965) (lf 3522841) (lf 93469628776486) (lf 872488965)) (node (lf 130304812884133) (lf 12885426206) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893165191) (lf 9150539929242110165056) (lf 13893165191) (lf 13893165191)) (node (lf 6778560549) (lf 130851011411976) (lf 6778560549) (lf 6778560549))) (node (node (lf 43433863667727) (lf 3318163) (lf 6936804530807277813808) (lf 43433863667727)) (node (lf 3825623061) (lf 9150485872852442087464) (lf 3825623061) (lf 3825623061)) (node (lf 100949364644900102929432590) (lf 9150666047623862812768) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976939) (lf 1098975073886666764) (lf 7449976939) (lf 7449976939))) (node (node (lf 1810621) (lf 13087604776) (lf 8707908139066776682552) (lf 1810621)) (node (lf 4362543145) (lf 12214255662) (lf 4362543145) (lf 4362543145)) (node (lf 134705007239381) (lf 1062965521542905892) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129722695729) (lf 8560090969007209201678) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101716168335525) (lf 14228676692) (lf 101716168335525) (lf 101716168335525)) (node (lf 34638576082975) (lf 112162400469046) (lf 34638576082975) (lf 34638576082975)) (node (lf 1827019) (lf 6124958618387998687240) (lf 1827019) (lf 1827019)) (node (lf 13872496543863466164280) (lf 8707908119275567382548) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1105927) (lf 3424553) (lf 127554489745446) (lf 1105927)) (node (lf 34637770743847) (lf 1008919572671741982) (lf 34637770743847) (lf 34637770743847)) (node (lf 119311039013061) (lf 9150512912042392404040) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927719) (lf 801722100888010764) (lf 7449927719) (lf 7449927719))) (node (node (lf 5436219401) (lf 3342697) (lf 8707746005082144538672) (lf 5436219401)) (node (lf 7852236821) (lf 819749693805674540) (lf 7852236821) (lf 7852236821)) (node (lf 44535523156041) (lf 950362884595482632) (lf 44535523156041) (lf 44535523156041)) (node (lf 13429734148749317144652) (lf 882808885621522444) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1400995) (lf 900827140072210486) (lf 8707800054874742849596) (lf 1400995)) (node (lf 33539064487979) (lf 12885426222) (lf 33539064487979) (lf 33539064487979)) (node (lf 974871) (lf 1071979318672736304) (lf 974871) (lf 974871)) (node (lf 1085498367919587536) (lf 8781695092272004923406) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 128105521160329) (lf 837761893560287262) (lf 128105521160329) (lf 128105521160329)) (node (lf 35738356228145) (lf 105565599039546) (lf 35738356228145) (lf 35738356228145)) (node (lf 1843421) (lf 6125057697579801018376) (lf 1843421) (lf 1843421)) (node (lf 2056315) (lf 8781415881189735350308) (lf 2056315) (lf 2056315)))) (node (node (node (lf 73735) (lf 3350935) (lf 6936804527508742930474) (lf 73735)) (node (lf 4362477615) (lf 1144050653250650142) (lf 4362477615) (lf 4362477615)) (node (lf 13893214411) (lf 8855365009061525962828) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642281) (lf 1044925280483049484) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14295408773) (lf 3473785) (lf 8707691962986127622194) (lf 14295408773)) (node (lf 135802102669491) (lf 8264979109117012951084) (lf 135802102669491) (lf 135802102669491)) (node (lf 62128917192777) (lf 116011093688332) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080994217999302828) (lf 1071971067906097164) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 100616656707719) (lf 13087752250) (lf 130854635290686) (lf 100616656707719)) (node (lf 138001260109995) (lf 1144027563506122798) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777753) (lf 1071972722408276028) (lf 1777753) (lf 1777753)) (node (lf 66528306159701) (lf 6789167512429386874900) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1053944578930204834) (lf 100059182383134) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 869299194305118384) (lf 113262180548666) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101305049) (lf 6567833598545164107784) (lf 15101305049) (lf 15101305049)) (node (lf 140204578889919) (lf 9002812838871671652388) (lf 140204578889919) (lf 140204578889919))))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 8560172045895129923620) (lf 1597573)) (node (lf 59926672416781) (lf 864793387331960862) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412634141899923931268) (lf 109964048269376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 8781496930589865377800) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 3359055) (lf 114360618450986) (lf 13624270987)) (node (lf 7717969971) (lf 9371783751342576058408) (lf 7717969971) (lf 7717969971)) (node (lf 130306960662733) (lf 131955220676686) (lf 130306960662733) (lf 130306960662733)) (node (lf 128108474212521) (lf 1071950177184858124) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2080595979) (lf 131954482479134) (lf 8707709980683172020280) (lf 2080595979)) (node (lf 466999) (lf 123156845821996) (lf 466999) (lf 466999)) (node (lf 680003) (lf 950367283447365652) (lf 680003) (lf 680003)) (node (lf 1080995317913796814) (lf 7674611224670521081870) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 31339370061861) (lf 1117004870861127756) (lf 134155988795496) (lf 31339370061861)) (node (lf 35738356244527) (lf 9371783759039157452854) (lf 35738356244527) (lf 35738356244527)) (node (lf 680011) (lf 792708304429219848) (lf 680011) (lf 680011)) (node (lf 16712130803) (lf 97866467393556) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1409392645) (lf 3473695) (lf 96768163708966) (lf 1409392645)) (node (lf 1062952877965025450) (lf 954873077803057182) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 57729259986953) (lf 131954281152576) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 792711602964119564) (lf 15638241445) (lf 15638241445))) (node (node (lf 13825597578) (lf 3473761) (lf 8781478938181588418608) (lf 13825597578)) (node (lf 7852236851) (lf 9150503887250951602216) (lf 7852236851) (lf 7852236851)) (node (lf 114912858300559) (lf 139653010145376) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846266603) (lf 882803388063301644) (lf 16846266603) (lf 16846266603))) (node (node (lf 10551960982613777399830) (lf 13087637548) (lf 129754720993336) (lf 10551960982613777399830)) (node (lf 136902151184567) (lf 927843783054671918) (lf 136902151184567) (lf 136902151184567)) (node (lf 134705007206549) (lf 950362886608748582) (lf 134705007206549) (lf 134705007206549)) (node (lf 13577312605488242360368) (lf 7010609502809062080526) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 97318121824393) (lf 15033720928) (lf 97318121824393) (lf 97318121824393)) (node (lf 69823216672815) (lf 116560447045686) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056403) (lf 6789041405042750504968) (lf 2056403) (lf 2056403)) (node (lf 136905775554793) (lf 134150351650836) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 2617368583) (lf 3309867) (lf 6936768498711723900970) (lf 2617368583)) (node (lf 61026049810447) (lf 1008922871206674462) (lf 61026049810447) (lf 61026049810447)) (node (lf 119310502109321) (lf 9150539933640156676168) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 1044916484389896204) (lf 15638257831) (lf 15638257831))) (node (node (lf 1204243) (lf 3342701) (lf 8781587024572645507120) (lf 1204243)) (node (lf 11363716799950965997588) (lf 927836086473179180) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 53331750412361) (lf 14161084424) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057873101) (lf 1071960072789655564) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 95119098552453) (lf 1080971125167358006) (lf 127555966140476) (lf 95119098552453)) (node (lf 105016045559987) (lf 1080973869248479278) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777863) (lf 950362887414054962) (lf 1777863) (lf 1777863)) (node (lf 1085498367650955440) (lf 130851414065166) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 8560118009301034123400) (lf 1008898681950502942) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1441187619047702584) (lf 8265042167208377647162) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 794719) (lf 90169080578056) (lf 794719) (lf 794719)) (node (lf 17114816755) (lf 6789194542823244169252) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 598025) (lf 3473729) (lf 9002839863767970807850) (lf 598025)) (node (lf 4362477613) (lf 837761893560336424) (lf 4362477613) (lf 4362477613)) (node (lf 13893197963) (lf 8265096220299510841420) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205487820840) (lf 11006148620) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 450583) (lf 3219847) (lf 7010609522600271380530) (lf 450583)) (node (lf 101717107859607) (lf 9371783753541599313964) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912858317001) (lf 116011630624780) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856700463) (lf 1099008059235991564) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 819747502366670982) (lf 918841539252813888) (lf 8707908145663846449220) (lf 819747502366670982)) (node (lf 9224227824150619963546) (lf 1080987063388209198) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 729173) (lf 14966833214) (lf 729173) (lf 729173)) (node (lf 8121131093) (lf 8560054943508725055508) (lf 8121131093) (lf 8121131093))) (node (node (lf 1417261) (lf 112155286683678) (lf 1417261) (lf 1417261)) (node (lf 1630403) (lf 116560715481146) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 7674638242969750470664) (lf 843877) (lf 843877)) (node (lf 1148555360443547838) (lf 7674674287159932289060) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1597575) (lf 3490065) (lf 114360215797796) (lf 1597575)) (node (lf 59927477723149) (lf 12482723870) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302198343) (lf 9150503900445091135552) (lf 5302198343) (lf 5302198343)) (node (lf 7852597349) (lf 104462731952136) (lf 7852597349) (lf 7852597349))) (node (node (lf 5167489035) (lf 3539279) (lf 129753781469226) (lf 5167489035)) (node (lf 133603213598867) (lf 8855301938875533361192) (lf 133603213598867) (lf 133603213598867)) (node (lf 1062963875027697860) (lf 139651802185806) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136904835670185) (lf 828759092217905164) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1532059) (lf 548894) (lf 9002866893062316474424) (lf 1532059)) (node (lf 3825655849) (lf 9372062976718496792620) (lf 3825655849) (lf 3825655849)) (node (lf 1990867) (lf 1062965520469164052) (lf 1990867) (lf 1990867)) (node (lf 1974385) (lf 6936768483318561112078) (lf 1974385) (lf 1974385))) (node (node (lf 57728185999397) (lf 13825761358) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738356211743) (lf 9150449851752004452406) (lf 35738356211743) (lf 35738356211743)) (node (lf 614427) (lf 855758700151930888) (lf 614427) (lf 614427)) (node (lf 17114783987) (lf 101165002326036) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630814725) (lf 3195173) (lf 7010609516003201613862) (lf 4630814725)) (node (lf 26941189349391) (lf 13422362654) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729796874249) (lf 139650862661696) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 936826793187459084) (lf 16443547845) (lf 16443547845))) (node (node (lf 3288457229) (lf 3162467) (lf 7674692308155511570480) (lf 3288457229)) (node (lf 4094107685) (lf 9371873823335123632168) (lf 4094107685) (lf 4094107685)) (node (lf 113813078204559) (lf 139654620758136) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943819) (lf 11945787404) (lf 16040943819) (lf 16040943819))) (node (node (lf 1843393) (lf 107215269134382) (lf 8707718990081450033212) (lf 1843393)) (node (lf 1116998273120780456) (lf 1116994970222805038) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9003002018649834406036) (lf 950362886877184042) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107185) (lf 8781505941087655018510) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 97318121808009) (lf 16107462768) (lf 97318121808009) (lf 97318121808009)) (node (lf 140200686117051) (lf 9371954895824997842998) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056347) (lf 8559928836122088685576) (lf 2056347) (lf 2056347)) (node (lf 136905641107641) (lf 6494019616045590200356) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 13355786375) (lf 3359031) (lf 8707655929791062081578) (lf 13355786375)) (node (lf 61027123585039) (lf 1080987063388209182) (lf 61027123585039) (lf 61027123585039)) (node (lf 128107668906121) (lf 9371954905720602493000) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781927) (lf 765702099425329164) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013707411) (lf 3457393) (lf 127555160834096) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 1144008871808188460) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510223439) (lf 122606552645644) (lf 6510223439) (lf 6510223439)) (node (lf 132507057823917) (lf 1071961172301299724) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 8412490009117514285188) (lf 864793393975787578) (lf 134153036005436) (lf 8412490009117514285188)) (node (lf 103916399648923) (lf 927853678659469358) (lf 103916399648923) (lf 103916399648923)) (node (lf 2023635) (lf 950362887816708152) (lf 2023635) (lf 2023635)) (node (lf 16577896691) (lf 6567779561946705330196) (lf 16577896691) (lf 16577896691))) (node (node (lf 25841543503883) (lf 819749693805658142) (lf 25841543503883) (lf 25841543503883)) (node (lf 12953575613) (lf 9371846811632964010042) (lf 12953575613) (lf 12953575613)) (node (lf 1843423) (lf 91268592222216) (lf 1843423) (lf 1843423)) (node (lf 16846250171) (lf 8707655926492527198244) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 92368171745412) (lf 3178821) (lf 8560136020396645777450) (lf 92368171745412)) (node (lf 7583703081) (lf 1008898681950552104) (lf 7583703081) (lf 7583703081)) (node (lf 59928820162629) (lf 123158993305676) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751488355205353373736) (lf 855775192826560524) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 100065692762246) (lf 3408255) (lf 9002857882564526833714) (lf 100065692762246)) (node (lf 135802505322675) (lf 8855337969871575646252) (lf 135802505322675) (lf 135802505322675)) (node (lf 132505178595529) (lf 130856044576780) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826438094895) (lf 6493920524759159963662) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1035927981061849222) (lf 1080971125838446656) (lf 130855037943876) (lf 1035927981061849222)) (node (lf 4362575931) (lf 1117024657037197358) (lf 4362575931) (lf 4362575931)) (node (lf 8120901705) (lf 1062977069569114216) (lf 8120901705) (lf 8120901705)) (node (lf 136355885498596) (lf 6567833605142233874452) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 59926672416811) (lf 131948911902750) (lf 59926672416811) (lf 59926672416811)) (node (lf 97926681079912863791333380) (lf 9371954898024021098554) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 6936777487219280986120) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 101166076067876) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335443) (lf 3408153) (lf 130852890460196) (lf 1335443)) (node (lf 130303739125925) (lf 927847081589604382) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893181639) (lf 8855365002464456196160) (lf 13893181639) (lf 13893181639)) (node (lf 7315693637) (lf 114358336749576) (lf 7315693637) (lf 7315693637))) (node (node (lf 3154370575) (lf 3359063) (lf 8560090987698906873904) (lf 3154370575)) (node (lf 1089973376418857106) (lf 7600959370658021179432) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1695823) (lf 131955623329876) (lf 1695823) (lf 1695823)) (node (lf 9150634525732254580904) (lf 936845484885409804) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1548443) (lf 878304193193394216) (lf 8707800052675719594040) (lf 1548443)) (node (lf 8120705081) (lf 918834384642424878) (lf 8120705081) (lf 8120705081)) (node (lf 102762974726248130400632900) (lf 1004399484933111844) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913489) (lf 8560081961807954444302) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 57727649128457) (lf 1117009268907638868) (lf 57727649128457) (lf 57727649128457)) (node (lf 69823350956063) (lf 9150485880549023481910) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810643) (lf 1062924286097981448) (lf 1810643) (lf 1810643)) (node (lf 16577781943) (lf 104463537258516) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074183301) (lf 3162407) (lf 103365233573926) (lf 11074183301)) (node (lf 61026184060967) (lf 1117004865827602462) (lf 61026184060967) (lf 61026184060967)) (node (lf 99135754527527676485861384) (lf 9150503904843137646664) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892455) (lf 9529573388) (lf 1892455) (lf 1892455))) (node (node (lf 5436219407) (lf 3178857) (lf 103365904662576) (lf 5436219407)) (node (lf 7852204069) (lf 9371954888128416448552) (lf 7852204069) (lf 7852204069)) (node (lf 8781650092566125297806) (lf 1004384089891045384) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224444023324234301610) (lf 1071957873766367244) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 352291) (lf 1597486) (lf 8560172059089269456956) (lf 352291)) (node (lf 136352328261800) (lf 918839882200645678) (lf 136352328261800) (lf 136352328261800)) (node (lf 729111) (lf 950360688256548912) (lf 729111) (lf 729111)) (node (lf 132507057856721) (lf 8560226076996030562318) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 128104447385737) (lf 16644595832) (lf 128104447385737) (lf 128104447385737)) (node (lf 139650863194298) (lf 7527136375461634375738) (lf 139650863194298) (lf 139650863194298)) (node (lf 6510321741) (lf 78074452492296) (lf 6510321741) (lf 6510321741)) (node (lf 1121531563521802424) (lf 7231889378995314442276) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 11208417415) (lf 3359035) (lf 7010564482205951082538) (lf 11208417415)) (node (lf 3288719405) (lf 1117024657037197342) (lf 3288719405) (lf 3288719405)) (node (lf 8560262138234951729288) (lf 136352864600136) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642343) (lf 846766893925957644) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5704425491) (lf 3375481) (lf 130853695766576) (lf 5704425491)) (node (lf 93696104730989123407757334) (lf 9150404810258172526636) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5436448841) (lf 122607358050316) (lf 5436448841) (lf 5436448841)) (node (lf 1080994218402152620) (lf 1098986069003108364) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 30239724216359) (lf 918841538850160698) (lf 8560226103384309628990) (lf 30239724216359)) (node (lf 138001528610995) (lf 1144026463994478638) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023623) (lf 14161477688) (lf 2023623) (lf 2023623)) (node (lf 16577880243) (lf 9002749779680795328532) (lf 16577880243) (lf 16577880243))) (node (node (lf 90068884532266470469812234) (lf 1008900880973791262) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 106115557171377) (lf 9371864826031473524794) (lf 106115557171377) (lf 106115557171377)) (node (lf 12986944728738600517712) (lf 7674611221371986198536) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902398014) (lf 6789203550022498926628) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 109962438189190) (lf 3342661) (lf 103365502009386) (lf 109962438189190)) (node (lf 132504104607917) (lf 6863008542915004121128) (lf 132504104607917) (lf 132504104607917)) (node (lf 59928551661581) (lf 136353133035596) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835915977) (lf 792726996127137804) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1261038683465875464) (lf 3539327) (lf 114361155321906) (lf 1261038683465875464)) (node (lf 9076653869361651925158) (lf 112161729380396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132506252353741) (lf 950349690858405902) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192090831) (lf 8560027918612425900046) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 22542605918217) (lf 1144021520621748288) (lf 127557308317776) (lf 22542605918217)) (node (lf 1423172670715281452) (lf 1144050653250650158) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 14564368585) (lf 15839420524) (lf 14564368585) (lf 14564368585)) (node (lf 136355885383892) (lf 8560081965106489327636) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 33538124898317) (lf 837769590141796382) (lf 33538124898317) (lf 33538124898317)) (node (lf 125907840344261) (lf 136351925076026) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 8781451894593591590920) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 8707709969688055742500) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 1138821) (lf 3178765) (lf 9002866882067200196644) (lf 1138821)) (node (lf 59926672416805) (lf 1008906378532012062) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111747289221) (lf 7822320312737077985344) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 7231970428395444469768) (lf 1990891) (lf 1990891))) (node (node (lf 2885804043) (lf 3457353) (lf 107763548586026) (lf 2885804043)) (node (lf 131954281685160) (lf 7600896320263237877800) (lf 131954281685160) (lf 131954281685160)) (node (lf 130305886871749) (lf 8855446074954330406990) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789388457) (lf 936842186350477324) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1261056277933621256) (lf 107214597963806) (lf 134152364916786) (lf 1261056277933621256)) (node (lf 1515577) (lf 8855392013067104190508) (lf 1515577) (lf 1515577)) (node (lf 1080987069898670280) (lf 14161133582) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 140203773452495) (lf 7674593210272011567118) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 31338833174537) (lf 13423370312) (lf 8781713156148537688168) (lf 31338833174537)) (node (lf 105565801365676) (lf 7822257256844736544822) (lf 105565801365676) (lf 105565801365676)) (node (lf 761931) (lf 666607512983797768) (lf 761931) (lf 761931)) (node (lf 8523800691) (lf 6936777493816350752788) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 1409359877) (lf 3359007) (lf 7674638259462424887334) (lf 1409359877)) (node (lf 846773498580123812) (lf 1144019866924613662) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 15503777927) (lf 116561118134336) (lf 15503777927) (lf 15503777927)) (node (lf 15906709733) (lf 134149546344456) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597698182) (lf 3375457) (lf 7674674293757002055728) (lf 9597698182)) (node (lf 7852204083) (lf 109962437656616) (lf 7852204083) (lf 7852204083)) (node (lf 100949364644899552838074382) (lf 131956428636256) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315742763) (lf 11811553292) (lf 7315742763) (lf 7315742763))) (node (node (lf 14832607381) (lf 1144021519011135528) (lf 127555697705016) (lf 14832607381)) (node (lf 8120705081) (lf 1144014369366392878) (lf 8120705081) (lf 8120705081)) (node (lf 134704738771141) (lf 1062972118612672548) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129722499121) (lf 6936804512115580141582) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 92919941079177) (lf 1080987068958376032) (lf 92919941079177) (lf 92919941079177)) (node (lf 69823216705583) (lf 9371864823832450269238) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056415) (lf 6272532570977943535624) (lf 2056415) (lf 2056415)) (node (lf 13872496543863466033208) (lf 127553281785876) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1006706695) (lf 3162411) (lf 129753513033766) (lf 1006706695)) (node (lf 25841409253391) (lf 1117005965339246622) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035269) (lf 113263120072776) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 828743699054886924) (lf 16040927463) (lf 16040927463))) (node (node (lf 1225023082331226124) (lf 3178861) (lf 107763951239216) (lf 1225023082331226124)) (node (lf 7852040213) (lf 864785690750468140) (lf 7852040213) (lf 7852040213)) (node (lf 53331750412365) (lf 1004417075240370184) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429734148749317144620) (lf 936852081955274764) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1466531) (lf 918841538581725238) (lf 8781587031169715273788) (lf 1466531)) (node (lf 34638576115755) (lf 1144019866924613678) (lf 34638576115755) (lf 34638576115755)) (node (lf 103367511432038938879508502) (lf 1098994319367241776) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085498367919587504) (lf 127552879132686) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 6789194545579406164104) (lf 864783491727163422) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 35738222010417) (lf 9371810782835944980538) (lf 35738222010417) (lf 35738222010417)) (node (lf 14832804045) (lf 6493992579054663139336) (lf 14832804045) (lf 14832804045)) (node (lf 8523833459) (lf 9002776810074652622884) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 4899020807) (lf 3375425) (lf 7010591503803715354666) (lf 4899020807)) (node (lf 62126769446959) (lf 17046683678) (lf 62126769446959) (lf 62126769446959)) (node (lf 15772262603) (lf 9150512914241415659596) (lf 15772262603) (lf 15772262603)) (node (lf 62129453998121) (lf 1062939679260966924) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 116558232961156) (lf 3506553) (lf 8781478939281100046386) (lf 116558232961156)) (node (lf 105015777091751) (lf 8855274919476792344620) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510223433) (lf 122608163454988) (lf 6510223433) (lf 6510223433)) (node (lf 1957999) (lf 13959299084) (lf 1957999) (lf 1957999))) (node (node (lf 127005875314855) (lf 1144016570873266234) (lf 134153170223166) (lf 127005875314855)) (node (lf 7010609527555859234970) (lf 1117009263874179118) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510288981) (lf 1098994320172548156) (lf 6510288981) (lf 6510288981)) (node (lf 8121131123) (lf 6936741465019331723284) (lf 8121131123) (lf 8121131123))) (node (node (lf 1053936882281627786) (lf 102258474074142) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 565315) (lf 9371873833230728282170) (lf 565315) (lf 565315)) (node (lf 15101305041) (lf 6936768480020026228744) (lf 15101305041) (lf 15101305041)) (node (lf 140204578824383) (lf 97867541135396) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1138823) (lf 3375377) (lf 8560226089090658467876) (lf 1138823)) (node (lf 33538124849165) (lf 918836583665713182) (lf 33538124849165) (lf 33538124849165)) (node (lf 8412670170696942895236) (lf 9371846814931498893376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 103363220307976) (lf 1990819) (lf 1990819))) (node (node (lf 11476885643) (lf 3440975) (lf 8707908131370195288106) (lf 11476885643)) (node (lf 102816619585683) (lf 7379562412976084877352) (lf 102816619585683) (lf 102816619585683)) (node (lf 130306960629957) (lf 9372026966613175435342) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905372803273) (lf 1098971775351734284) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3959676955) (lf 136352529055774) (lf 8781496956978144444472) (lf 3959676955)) (node (lf 8120639543) (lf 131952938975276) (lf 8120639543) (lf 8120639543)) (node (lf 679955) (lf 1004410478975811604) (lf 679955) (lf 679955)) (node (lf 1144046262788374734) (lf 8560054940210190172174) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 26940786647049) (lf 13691543628) (lf 130857722298476) (lf 26940786647049)) (node (lf 35738356244511) (lf 7379562420672666271798) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007699) (lf 801715503818178568) (lf 1007699) (lf 1007699)) (node (lf 17114800375) (lf 6936804515414115024916) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 6936804525309719674918) (lf 2483134469)) (node (lf 1062952877763674276) (lf 1008916274136809502) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57729796874309) (lf 9372026958916594040896) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 828740400519954444) (lf 16443613413) (lf 16443613413))) (node (node (lf 13825597574) (lf 3490145) (lf 9002839867066505691184) (lf 13825597574)) (node (lf 3422855189) (lf 112161460944936) (lf 3422855189) (lf 3422855189)) (node (lf 131405666967751) (lf 136355548954736) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906726091) (lf 1044932977064558604) (lf 15906726091) (lf 15906726091))) (node (node (lf 10551960982613777399822) (lf 102265520603182) (lf 130854232637496) (lf 10551960982613777399822)) (node (lf 136901614297257) (lf 954865381221548078) (lf 136901614297257) (lf 136901614297257)) (node (lf 134704470204565) (lf 950367284655325222) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312604388730732592) (lf 7231970431693979353102) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 128104984289447) (lf 15033172035) (lf 128104984289447) (lf 128104984289447)) (node (lf 69823216672799) (lf 9371900852629469298742) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728667) (lf 6936615357632695353352) (lf 1728667) (lf 1728667)) (node (lf 136905775554745) (lf 6494001601647080685604) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 9597689991) (lf 3326251) (lf 7231916403891613597738) (lf 9597689991)) (node (lf 34637770711055) (lf 1117009263874179102) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595131529) (lf 116561655005256) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 1062930883167813644) (lf 16577847527) (lf 16577847527))) (node (node (lf 3422724115) (lf 3162479) (lf 114361021104176) (lf 3422724115)) (node (lf 1499191) (lf 954857684640055340) (lf 1499191) (lf 1499191)) (node (lf 62127843434569) (lf 116008409006092) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057873069) (lf 1098981670956531724) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 125905692598437) (lf 12215148598) (lf 9003074060844199149628) (lf 125905692598437)) (node (lf 105016045559979) (lf 1117002666804314158) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023641) (lf 950367285460631602) (lf 2023641) (lf 2023641)) (node (lf 1085497268139327664) (lf 134149948997646) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 8560118009301034107016) (lf 11274616862) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1441187619047702576) (lf 8855337977568157040698) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 778319) (lf 6494001586253917896712) (lf 778319) (lf 778319)) (node (lf 17114816747) (lf 6936768495413189017636) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4899282953) (lf 3506497) (lf 101166478721066) (lf 4899282953)) (node (lf 62126769446957) (lf 864783491727212584) (lf 62126769446957) (lf 62126769446957)) (node (lf 15772246155) (lf 9150539935839179931724) (lf 15772246155) (lf 15772246155)) (node (lf 108807456308923179341512744) (lf 765703198936973324) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3691241495) (lf 3416479) (lf 7674692309255023198258) (lf 3691241495)) (node (lf 135802102669479) (lf 105564659515436) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085573325) (lf 127557509644300) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438324303) (lf 15838576652) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1035927981128999074) (lf 954868679756505152) (lf 9003056050843736145988) (lf 1035927981128999074)) (node (lf 9224218816401005428890) (lf 1117015860944044078) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510288969) (lf 1062965523690389572) (lf 6510288969) (lf 6510288969)) (node (lf 136905641320661) (lf 8707628896098669903892) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 26941055131685) (lf 113254932529182) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663171) (lf 9371900854828492554298) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 8560081958509419560968) (lf 876645) (lf 876645)) (node (lf 1148555359906676926) (lf 8707691955289546227748) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1204363) (lf 3522833) (lf 127554355527716) (lf 1204363)) (node (lf 97318390292645) (lf 1144016568389681182) (lf 97318390292645) (lf 97318390292645)) (node (lf 6912811079) (lf 112163071557696) (lf 6912811079) (lf 6912811079)) (node (lf 7047258181) (lf 7674728314962298044424) (lf 7047258181) (lf 7047258181))) (node (node (lf 5167751181) (lf 3391829) (lf 134151828045866) (lf 5167751181)) (node (lf 837769598262853778) (lf 9150449844055423057960) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1062970472298815690) (lf 9150593983432754987092) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9150666052579048063176) (lf 846773490995822604) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12550627475) (lf 1597470) (lf 104465953177656) (lf 12550627475)) (node (lf 8120639543) (lf 139649520484396) (lf 8120639543) (lf 8120639543)) (node (lf 1728659) (lf 14161182740) (lf 1728659) (lf 1728659)) (node (lf 62129856946281) (lf 7010555459613533536270) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 57727112224777) (lf 13826023502) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823350956087) (lf 105565330604086) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007643) (lf 882780298318807048) (lf 1007643) (lf 1007643)) (node (lf 16577880247) (lf 8707709960891962720276) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10000343173) (lf 3227941) (lf 7674692302657953431590) (lf 10000343173)) (node (lf 61026184060971) (lf 1144024264971190302) (lf 61026184060971) (lf 61026184060971)) (node (lf 99135754527527676485877828) (lf 7600977402648716738632) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 1044913185854963724) (lf 16443547813) (lf 16443547813))) (node (node (lf 5435940877) (lf 3195235) (lf 8560136023695180660784) (lf 5435940877)) (node (lf 4094107669) (lf 116559507521576) (lf 4094107669) (lf 4094107669)) (node (lf 131405532717199) (lf 116007603634184) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943787) (lf 846777889042399244) (lf 16040943787) (lf 16040943787))) (node (node (lf 1835200) (lf 123158389325870) (lf 9002866895261339729980) (lf 1835200)) (node (lf 136352328261814) (lf 12482723886) (lf 136352328261814) (lf 136352328261814)) (node (lf 9003002017000365523092) (lf 14161362986) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074449) (lf 104463134605326) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 128104984289445) (lf 16107724912) (lf 128104984289445) (lf 128104984289445)) (node (lf 140200686117047) (lf 131953610063926) (lf 140200686117047) (lf 140200686117047)) (node (lf 9224371956932425629850) (lf 8707502788712033533960) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136904835801273) (lf 6567806592340562624548) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 10134610055) (lf 3408183) (lf 9002803834970951778346) (lf 10134610055)) (node (lf 91277957943850287122169870) (lf 1117015860944044062) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560262142083443769540) (lf 9150666034429723279432) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 792723697592205324) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013723795) (lf 3482023) (lf 8781713125362212110384) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 6863008545114027376684) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7583965263) (lf 116009617113100) (lf 7583965263) (lf 7583965263)) (node (lf 132507057627309) (lf 12751192076) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1026913085091496068) (lf 878307492936286266) (lf 7674728344649111994430) (lf 1026913085091496068)) (node (lf 103916399583387) (lf 1008918473160097838) (lf 103916399583387) (lf 103916399583387)) (node (lf 1728663) (lf 950367285863284792) (lf 1728663) (lf 1728663)) (node (lf 16846332147) (lf 6789140490831622602772) (lf 16846332147) (lf 16846332147))) (node (node (lf 58827026571307) (lf 900814488306286622) (lf 58827026571307) (lf 58827026571307)) (node (lf 106115691389105) (lf 8265060181606887161914) (lf 106115691389105) (lf 106115691389105)) (node (lf 1827023) (lf 6567806576947399835656) (lf 1827023) (lf 1827023)) (node (lf 1144052310303654074) (lf 8781442902787499622436) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 109960357789828) (lf 3195205) (lf 8707709972986590625834) (lf 109960357789828)) (node (lf 7583834161) (lf 1080956277062221864) (lf 7583834161) (lf 7583834161)) (node (lf 44535388872717) (lf 9371954907919625748556) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803303) (lf 936839987327189004) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1543675913) (lf 3441023) (lf 103366038880306) (lf 1543675913)) (node (lf 105015642742935) (lf 109962706092076) (lf 105015642742935) (lf 105015642742935)) (node (lf 132506252353743) (lf 134154579509260) (lf 132506252353743) (lf 132506252353743)) (node (lf 110621361578709332567834670) (lf 6493992582353198022670) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1384489) (lf 12886237248) (lf 134153572876356) (lf 1384489)) (node (lf 35738222026797) (lf 16107044910) (lf 35738222026797) (lf 35738222026797)) (node (lf 729161) (lf 15570985064) (lf 729161) (lf 729161)) (node (lf 136355885498580) (lf 6789194534027151147028) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 33538124898341) (lf 136347495284766) (lf 33538124898341) (lf 33538124898341)) (node (lf 97926681115941660810297348) (lf 9150666026733141884986) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 7231925392399170682888) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 7010609514903689986084) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597587) (lf 3424537) (lf 134151425392676) (lf 1597587)) (node (lf 130304812884139) (lf 954868679756480542) (lf 130304812884139) (lf 130304812884139)) (node (lf 15503794375) (lf 9150512907644345892928) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 8707908112678497615880) (lf 7315693605) (lf 7315693605))) (node (node (lf 5301854223) (lf 3424599) (lf 8707664940288851722288) (lf 5301854223)) (node (lf 8929061901273685835922) (lf 7822320299542938452008) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 100949364644900102929465414) (lf 9372026969911710318676) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150666052579047833768) (lf 1044931877552914444) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12684845205) (lf 900827139132686376) (lf 8781587028970692018232) (lf 12684845205)) (node (lf 466985) (lf 927841584031383598) (lf 466985) (lf 466985)) (node (lf 102762089264516544363790356) (lf 950360687451242532) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913457) (lf 8781442890692871716878) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 57728185999369) (lf 14227767331) (lf 57728185999369) (lf 57728185999369)) (node (lf 34638576148527) (lf 109963377180726) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810635) (lf 1071931485486940168) (lf 1810635) (lf 1810635)) (node (lf 2039929) (lf 8707745989688981749780) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221666949) (lf 3211559) (lf 104464745218086) (lf 13221666949)) (node (lf 34637904994319) (lf 13690830878) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912455614661) (lf 112163608428616) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449944167) (lf 738671705165299724) (lf 7449944167) (lf 7449944167))) (node (node (lf 3288440841) (lf 3211625) (lf 104465416306736) (lf 3288440841)) (node (lf 7852204053) (lf 131952670539816) (lf 7852204053) (lf 7852204053)) (node (lf 8781650092566125265038) (lf 950349690455752712) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941613) (lf 1098979471933243404) (lf 1941613) (lf 1941613))) (node (node (lf 417827) (lf 139648916504622) (lf 8707746011679214305340) (lf 417827)) (node (lf 1531963) (lf 927847081589604398) (lf 1531963) (lf 1531963)) (node (lf 778263) (lf 1004403883784994864) (lf 778263) (lf 778263)) (node (lf 132507057856689) (lf 8707800029585975410702) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 101716705222793) (lf 17046986878) (lf 101716705222793) (lf 101716705222793)) (node (lf 139650863194294) (lf 7600923351756606799930) (lf 139650863194294) (lf 139650863194294)) (node (lf 6241820749) (lf 6272559592575707807752) (lf 6241820749) (lf 6241820749)) (node (lf 9187586568371679461560) (lf 7674611236765148987428) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 8707664936990316838954) (lf 13356032135)) (node (lf 62125695688749) (lf 16107044894) (lf 62125695688749) (lf 62125695688749)) (node (lf 8560262142083443769480) (lf 9372062992111659581512) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642341) (lf 855774093314916364) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 172037) (lf 3408249) (lf 134152230699056) (lf 172037)) (node (lf 105015777091763) (lf 100067101294636) (lf 105015777091763) (lf 105015777091763)) (node (lf 62128917192781) (lf 116010422517772) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855504637150434525356) (lf 13153894412) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 88858040197222780681601030) (lf 1080966176089964602) (lf 114361960628286) (lf 88858040197222780681601030)) (node (lf 105015911211163) (lf 1008919572671741998) (lf 105015911211163) (lf 105015911211163)) (node (lf 1630359) (lf 950367286131720252) (lf 1630359) (lf 1630359)) (node (lf 16846315699) (lf 90169885884436) (lf 16846315699) (lf 16846315699))) (node (node (lf 102815948431499) (lf 1080958476085461022) (lf 102815948431499) (lf 102815948431499)) (node (lf 12953559225) (lf 7822347331036307374138) (lf 12953559225) (lf 12953559225)) (node (lf 12986944728738600517712) (lf 8560054936911655288840) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544365527102) (lf 6936777502612443775012) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 109962438189188) (lf 3342663) (lf 104465013653546) (lf 109962438189188)) (node (lf 132504104607913) (lf 8264961092519480180776) (lf 132504104607913) (lf 132504104607913)) (node (lf 100344237589254090412032012) (lf 9372062994310682837068) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835915945) (lf 801734195516096524) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1261056275651919880) (lf 107213926793246) (lf 8781695112063214223410) (lf 1261056275651919880)) (node (lf 9076653869361651925142) (lf 8265069181109560524844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132506252353737) (lf 950357387439915022) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735783) (lf 8707601871202370748430) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 57727112241189) (lf 954873085252239432) (lf 8781713142954398154832) (lf 57727112241189)) (node (lf 106115557187757) (lf 17046683694) (lf 106115557187757) (lf 106115557187757)) (node (lf 16711885013) (lf 15973638254) (lf 16711885013) (lf 16711885013)) (node (lf 2023543) (lf 8707655917696434176020) (lf 2023543) (lf 2023543))) (node (node (lf 59927477723179) (lf 864791188308672542) (lf 59927477723179) (lf 59927477723179)) (node (lf 112713432342661) (lf 9372062984415078187066) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 97865662087176) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 8781496945983028166692) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p35667 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x196c18387c0a5f7099c1e852f98f8218a43bd52f7851643b297ac6fb0dfe1842979c6eb0fbd4bc618682d8a58b174496252ef91e6229a976c82702594b162f088a711e6209c47892c4912f0c6c44b52c98ada142c96452eb915e4ba6458886e912f142c2b680eb01c2040440d881d11e623bc4138897025a162c29052e78b0a1a3c3e052e591e623c2971c5d10f160e5c3ee52e1820a0adc07f52df8ba21e2c1d787dca5bb19f43e052db8ae6178296cc7dd25af23c447992d590ce0f32969c41d08bd4b468e98520a59f174c1c7810f02590b2614582c8a59b10f4441c89711de220a965c50b0ace14848e991a2a593148408092c7912e23bc40e52c5825a15143ee52c38fa21e3c2ec83b50fd94b0632387eaa57f1e3c2ec86770c221f3c37d87eaa57b027c06452bb8a221dc43598610a57322c441752b78f4e4ad645788b111cd4ace1e692b1904e4abe4798866a55b15fc3de414b806a052a955c57d0b9214ca954c5c707f614ca8e2c3270af2041232bc46d2389195632b86550ac54a1635b870a91b71f443cd87ec85df050c46d82ef0ac6195c94248db828605bc19a879111b54a9e303860b01b20a72952c8e7104722c4411525d8c9a4972951c62f0dc5023e04785b6a543191c0e5529f8b0a158a90dc6530d6e486c0ba529d8d62079294dc6070db94a6639f86270c9a06bc34c5297828e0bc432681af02dd4a56355822ea5271aa4126808703b54a4632681af24794a3e02b8562910f15342a78886a51b191c385528b810e091c0ed52898f264a1e2c286950f7d4a1602f8170a507022c0f35281908e20ca93fc1470eb20a6a93ec1470ebe0a6a43dc8a510f549ee41e8832a4f3051c2fc829aa4ef107c22f52758d4e1b2a939c6490c2149c61eb8286a4d31c5c934526f88420082936c085013149ae1f3851b07ed46663549198a4d31a9436352678e2a1b6a932c7150d31498e2be8562a4c318a434d51d98e621a6a46dc6570ac51f0e01f91d88f771eec2a787c29183236c460525f8d561b7208bc119022e008292ec05902e9496e47988dca4b3212c3fc91f8a4af181c38547f58fea000a3fbc7f70005495631986dca4a718fc38f866ca4a3236c464524f87ce188428d83f8a33705048cd524d891e121c2db4825820a20164028824a49716c424b41578282055a924c5f3118e23ac45a41578c5a055a923c633248b05040ab524380b6158a208c3eb0821490602f8562a47f191c34d523d80b205c28fec63702a705040a948cd828247f23ffc7ff119920f6475883c8dcb021423e86e503b921060a080410c72055a3fcc7f9108148ee35381d8a4731b6c91bc6ad0d5e16da91ac1270b6d48ce308802102d61844010879d246303cc1814159828218dc3ac815900120a6a917c7590ee948b641f884991da212290ec1a3028248b40aa85f50bee4872916c005000e05c42ff81e6a4571ac40f352298282001c0ac5227822a0daa563c14102b129a6563827f14d148964238806a4470fac0208639081948861f580410c72103a90fc1410c5a054a423c8eb108d48760b8921b801e079a24dc5510605125624d859f092948661f584110042172c2348496a42f00440735215a3aa04a2909c0991196202e452880aa42315f4907c5c90a694836404920b91b621e2904c7590539481e0428201013105460a08150a40b0504020863902a9480e464883791b620da900c6bb012207a28ffc0d50eb20d4c14e51fd8c6e1d6414e800902b122e63fc88b90be547ee35b81e68dcb1b2442388eb118d1b8637085f70dc947e609e804d048e05828fbc80f23eb23cc41340af8a8e20ac471889e815b02b400780ae8ef31d643bc51f3a3e647d461d84cb188547d627184d7186d47ce27484dd09a231928c9d193231947c6024864102c1464e8c88717232547be18d8c0aa3db1a5c0db8627045d47ae08991e9812216da8f3c54b0a9202248f2c08d0b6d478e04586b103d547863c087a9159f0f4447088e310d5221e2ea85e90fd616c425c480381c22b3a400c8e511ce20044018887104610ec2a181028d43235c443469f8d4217d434f51df8baa14442bd8562a3bb06140bc8dcaa3b7175427784650975471e2eb91c699d71adc3864ce999d233ac2b151258d72079a854d0a90e521c9c89250a9a1521c8c85544618faa1f4c308445b88c2153422d51d987d614bc31a8410a3af050431c81588d671ad435985b6a3ab04440898020a3a722a433ac8ef112d19ce33a85ed0ce54746231847ea39f05040a181ca8fcb17642b187e50b6d224e4018892a39b16042ea84f3238a167c2f5453f8a8a14fc3ee51cb8bae107423284ed097547262ea84f3238f107425f51c5883a175427984baa3871f443f751c18baa13e42e185eaa37f119424851bd8fa21d7c14e47118d6e07aa387c7110bfe1c3a8ddc5d30af203ac1938131237304148dbc82711e6206a8dac79b077946ce3ee91b1905e22c447d51af83c6079c08a86b906d31aec2db435786ae023c0f4436786d216d41b351ad8c521a5a8d5c28b05b146a614583750591469e2bc91a5862e1e9a8d1c5cd0ace16ec2f04b9586360c345ca51a181de04b28cfc5cd09d615cc2f1519d8b7a173427085dd8ae617728cdc03d02b1466609e824b068607628cbc0d50535465609c814a9cc3398401780291b2d398673080251b91) (ReplayFast.packedGroup 6 0x76a0eec13d03b9076609e81d887eb0f9c1fa43f787ce0fda1fcc3e707f1148e28585228943173c25045218a16148228ec50b0a391f762e887dc8267174c099412b8ba604aa098c5d302611f7e2e887de8fb717443ed47e38ba21f8a253c5cf094d12962e784a4893f173c24f44a38b9e128a3fec8b10ff920564588814903323b440c47f791da1fda43bc8ed10ed20d647688349027235c409454791c6151a422c8e31089222e47188e081a323bc068486591de222a429c8ef10a52176479885c8837219420d48a390ca2342450c865118921f6432887c8be723ac2f947f591d61fd244fc8eb119d17ce45a85f290ff22ec2f94819916e17ca2ccc8a30b31151e44f85468ffb22842a3441b90fe106a068c81901a1000e3fe8002a78b1e049acc7cb021e4d629e1c64102c704ec0b153c181de04b62e9812ca77f15cc2efc5cd0bbd4ef600b829ca7771d6406b82e3053514c62be85c70a611f862e887e0a34f1e148d352c18bb24b02984c14726114aae28892aaa49f00cc927525d82864972949c13d25254a0e0a29282a5130cbc944523d828648f28f1c14523c51de631b8778a413051c90453b98ca633aa892c1452249470e2ec91c2a37b051c8de4711828a1c42204c3eb0811103e1f5840e8ec314543b04357828a0d5a0aac14102a905ce0a1817282eb050c0ba41e3828a078a2f5c5d50bd505c60a1817082df050c0b7416d828605b229bc5110a6d14ce288853288e30fbc238440b87d6102a206c3eb081912ee2eb84ba88530fb421441eb828a07aa0f2c14503c907a60a281e883cf05140f344bd8bae12f225cc5d7097112fe2eb84be8983175c26047f38bb21fca3f5c5d90fd51fbe2ec87ee853b051c14e429f828e0a7a14dc14705350a5e0a382968533051c14c5197828e465a3f6c5d90fd91fc62ec87f0a62f1e5498b529182864a42900c1452401487610b921ca38316048e053b78b8a4d329dac03b09254ece00380a8a76316ec96453af81c204029d6c41f0ac54eae095859509414ea607685dd8ae61734082932b0bb94e9e2b993a323454e962328496a747209445953a180d603f2960c79925814e160709384a7070afc1638fe8a4a309d43964879a4a221e299bc5d5266d4b6e316869a915f057481e481f8b9a4b6c45788ab1162238c473881f0af20ca40388669270517862e685e0a73f174c075812ca73b1394396539ba65204129ccc0db26294e5e43383ce910b238c4425395a65603f29c9d37302094e4629d882ea7074e0c08253618ba21f2c9b048f191e6174447887dca71f4ad43d4538d8f9617441d1878b0fb94b16962853d0a7646ca9c5c5710f960ea496253898f0a1ea2440c88d1101147e285851ea70f4dd41e953858eda4b22566c09f15994d7e2e9935ea70715143d45381911a203a452c78f0f791fee00188a50ff54cce2e99332a3f705148fd537f81d604029bec06b020946862e983af23414dee2e983ab23414c7620e931c90e71a84410481790e6205a9bcc06b1be548ae9948810911b23cc44648d38ba21e044694107828a48aa07ec1070a7a03f29b3c3ad26cd234e375872d0fc24b94469537790aa219a9bac10126e74ca443545318a2214c2954c51125514dc6459936f90e20f4a9b6c3970799235646b88d4a6d715442b087bc8cef1e4433b87b8a6d3219c1e8536782ba0b729b2c4f5238d214646b8850a567174c95952cf871e03ac1e692b1259d4c462e98265013a4c441e75359875246ce2e891b285fb15e417e52d9a6b21e9a417c5d125b1209e2e683b1013a209c09888f3105e229c45885e111f616243ee48db8bb2236a9a8c4650b6d4d2e9a887a6a67715c49a54827904e23c409685970fb90bf608092a50f4d0bee17d856105f91e8e99d87a2a36746cc09653638b42168c1b548db8772236a9b0c78107224b629afc12d26bb4ac41e8535b896602b29acc67511bd48462889210a6af0b641a4885710bf23bc42f525ba4b60b6242ac8f310a94b4628585bb23461db4968525ba4b621529aac415113b23cc44e8546a6a71e543cc8610a6a30b1408052eba5d60f42907c511241d4d3e2cb92dea69b175427f85810bd521c64398870a697468c45788b111ce4d263b687a691f323e4448c8d7112146ae0368104861f1e1418791aaa68f15d433187a8a68b038407f52f38ba20ec49795343857e03fa9a0c5150b6d4cfe326869aa67b145c28880e6a677150421d53398f261ef299bc5c309fa17aa99ac06d01fd4bfe433886f11e622c441388af25fe04b2999d2db01d622cc096883190e620c2998c2c31fcd4cbe41582d910b3238c42c532d82024cae455932991c6207a993c791264b1e3430853238b8a4c52959d2b302594c86433886f11e622c441388af025a162c2f0531f855a23cc42a82d8a5af0e5c96b92e2a55f4abc478531d8e0612e298dc0ed07424c6a976c5cd021e177c45388f301d60e9497652efa5de209a98dc5730b9a043c983812ca6331f3c3e68610a62f14543e68760a5d320bc97483ce8a6b14442e38534a62b144429a453187f614c2989c5cd25b54c4643792b9025d4c3e31386dca61b1444298530b916222ba984c0d5052d4c1e8db8100a60b03ac96753038842158a03fcdf300fb01f4002807ea6031f441c352bf89ce1772341c683257d4766323862723b14bfe29e85e0a5fb)) (q (ReplayFast.packedGroup 6 0x541c56d8ad915ae16ec2738ac4aa0f2bbc96180eb15d651ec41594eba65253aaa82c5bb0bbd540e38184b8a9fb53f456f54ff8f1e2c1458494ff13ba277c2dd92e713aa0f6426a87f10e062762a80c7030fe153fe56f80eb0b0a4b0c3c794fd25ce1f04573869528f629ac415806b062a4e6aa7ec0eb060e0cc4535806b020a206ca7dd1f528f62baaa7cd2ef23454e9e5778135274d4f5e03693d6a74f4e9c58652f9865a1e6c97c88a4a9ef09a404e80c8958b23cc56254f58c8e4c62a77c06d0cc6508a9d3d3a7160a53baa79c32d29e31fb43f888a50f821f3c3e686470c521842a77cb0929de2782a21c3a7288553be8d194ed91564ca407594eb81c203fca74c06d15ed4fb697291f523422bb408793eca9cf1f343bd54e58756538e04e8130a9c34c643f549d5860e0cc44ea8a6aa9bf0e8408788a723ea4f02a6ec6bb0122079aa6dc3232261536642d88592572535e47b91a0a58b043c1d487cb258953563c087a6883723cc56a40038836000aa69c3890262534604e8ac4a99f1aac30854bfa56a469a9d3cb0915de2c149d38b0d0b76468c45488ab13c219d499480eb09d603849e58521020203fc5898763063e52fc53554cd95d623cc56954c9800e5322a65c7d106d5531e03594c70652239c4118104a993172c90a54c7865219943d554c581060262a3ac09f28ea128aa61c6950f81530609581090251275603585dd263a03ac4ea54bf80c603eca3893c8a97b0edc98c87eca8d7043ca3554bb88ce50be2e58492960b15b42b98b04a74f2c249d383e30f3e1ddc3b690df04ea29ac19594bb15b61e14076942ea97713ac9e553a796260cc4535832d060e2c2456f8b0d01da01ac9d354b980d64c72a5bc87d107552d634887baa9671c1c3828610a96318c420654af8852158a9f4c0ef27d152b604f9402a957013c055547da8fa04aaa54d1f5025d46b631491ad294f18043ba54a5813a3c82a51c469093152863ab8774a93f1f443f9549d883a12e2a4dc7030fd552663c68760a92f16cc24b5495813e04baa49c415279952462078631092d523e02c8174a8971054a2551bf89e246faa46c78f0f81522e97785dea493492436554898f1e1faaa43c2910ec152163458610a90718e420854818f0a4ceaa3fc891115951f62a184a0a8f70e8408793c0a8f31ba4a3bc4a50946150ca3ac595025551ce20e8504a8e30fc428f546f87420c3aa36c6470e194b361f985bf259a147a96cd2d90a4151ae1d4939e820703b41868102a8d31d7c8cb546781d6027c07f941ba652506aa04c4f52811519620a809f28c6506a9edd3db0a41518e442843aa8c34e6ca0d545f87e2036c29954138aee1d8c29b83f1087a504c21c545d8a860412a2dc5b1093151660b3879d0cb1515e3c987c0a8ab00ec03b54538afa1dc4200930ca8a31a54345840ca7d3043c9f4544f809e01daa26c0eb2897027c91d54498fa21fb29f9c1150fa24fcaa23c7ed0fd60e24373813109465116448882ca607015c98152c981c24b229e5c57301c24f2aa21c6eb0fbd510632d843aa87f0c8c080943d8a8a1e9aa1dc65b08b950e601d8494a86f4b1c07e5435911a4b9424f94338b261f6aa18c5970fb94d3e8fa92e523434d3c8d0542f86461db407082fca85b1844a15c46b0dfa12e2a14d3ff22d5509e3c087daa84b0d942db5423a80a4a949c45421806e01da95dc57b2575507e3e885b6910710f4441851ca83b022c8fd541b9056223c91d5419a80a505e95291a68feb1fd441954158b8a4fe29a2c56d2689504e2a187a1020950469a987eaa81f1afc395540d8f021f729ccc7632731502e35984b708e14e2618b9388a813107425d51d188c6474405984a0a80f11a4249540581da0c5c0825403882a1282a00c66d1033206445f53ff8076102a3d1c6630f454ff631786dca7f7119c2db529d81e64a729fcc5830bd54fde8fa88a70bc14fd68d191d3a3a614729e5c5bb27954fce3f584ab0b6d4fc628f86751152177a46cc89311b14fbe2b985e2a793161434a93c908b94fb61d0812ca7d718d4206477d88ca12e23bbc77d0bf21dda9f4c7cb074246ca9f3c59509414f2e2ef88a90cea4f2a9f2c5df23a614829f1c6b30e194f863fd887ea7bf1e6c3f653dd8c5610329edd2c701fd48c60b29230a7af0c8c0824437911610dc9eb83f10ec614da9d7c0eb275d4f669ec8104a3af01048eb53d9a6524f529ebc6630f554f5645585e2a7a704ac9e8d1f5279f229c2f14437910a222c33184370a821ea29e6c463093d4f2e3b68520a79315743df53c7807e10329d5c6eb075a1f829d4c6bf092d4e2e963851ea70712142db536d8c5610229b3c7930f7d4c8620e8456a63b0c549d4407b80f64bfe01b803b0a654bb602a8562a597101498652bf8c5e18c43dc855d08ad4aee2e085eaa53b03c4010528b88ce1b7290cc03f243149a63b792baa3db47b434f523b8b9e4eaa372c61d0dc9486e2e69320a3e3173497f48018aee20028d7c145235d4776087938aa3531e2c9b348f38ae64bb2477c5bb2595225e2e9889691db0c4c9b648eb861246a2471c2c52705238627a931c91af173495f414b8c4a052a468c61324d1233e0a2929c918b04ec94548bb828a486a45bc18323b922d60c591f0916304f491d412f8ba604ba0afc13b02bd178e2e685e282c304ec0b041db827a) (q (ReplayFast.packedGroup 6 0xcc49d885bb0ace0cac18380e1177203b4a8b53b1826a0cc49d88ca8a82f52dc1fa42c9874203bc164810f10b64ae409953b1826a296409a832b19320c1c5d980e101d61db42bc941702014d5610282131efd4c7e2598504a5a3118c2514baf8ec60bf2570c2c901a251ea42bd3530fd91ff62d887ee8feb4c7c40d452389ba4612187c5cf26a90b2e0318458859303bca374103822211c42db40d1a572216a051cae10265012e09a832b2a7e012c5d6857901b64b445d9404baa7e15e45d780db060e54340258c9926362fb2025c30702ee142c07785d30f0a4ec44d589af17e61db4145810f07420c3c42b885b10a619d4068882325721ff45b882c90596148c08181330146052c015804b0fe94ec607793b0aa1b2944a868a58aa8f03bc98393c0a8cf1054a3355458f9e1fcaaa1cea503f2415aaa0c837101154fe198832b175e036c1838bfd177204d4654931b14c554f63c28781177554dea9b953f2a7a41341078e7caa7f07bc10282031d0554f60fb81f91d2d54dea9b8fcf1cae07f47da5537aa6e39541048fbaaa7707bc103820320ed54e60fb81fb217154de0f981f11cb954d60f782051d1d54ce06980f4aa6342ec75281fd20ad485e0029216aa5f00f4a96c637158d54aea9583b1074e27f2a95c9e507522c62a94d52907460ebc4f3552987560e7c1d68a16aa4f001c00b80e6aa4b03ac983939eaa4701b42ee546780da519aa8fc5890bc154762df8520aa33192c3248562aa2716ec29042c986f20b2226dc4db2599325e2b98c96a9d713b42495331a9d6544c99890f6aa270ab41589002a9d7407ca759154aa1b03b49d8c76d2761495692a85dea65b4cb48ce548181da040299dcbad2a3a29425d7d5192a1a0e0406d833106560c1c1f183d9026a1ddca8d951f1de6437c5d794812a4616ec99d87852a25548e6569521875e2eca5d7cbaf193215c43d388e72616030c2f1551f8eda52045d6951d875e328aa8dd13922ce1db41569481175e2eb465180ed29b20b62a8cd50d07020cc419583e307b21ddca8c8ed72272459c85f82c3017e40240dc8e14aa332ee465a83af14c5545e080932b0bc14b663b685bf25b154561f9851e975f1e043c28baeaa2715ac5dd876d0f024b62a88c7a7256b4ad42ef550f8f021e145da550d87020cac1da87d127ea465ca85c75d0fd954262bc888b26521ea42a28100a9032944504948114b1541e3ae9196a9ff1d648cb54fd800e079aa76c58b0b1246caa75c2a9220d534e0f08610a9a303b417e54cd883a13d422f54bf872a03bc90d83cca7eb0454a6553eda97e1782201c40301ca4aaa9edc54d0bd527564ea8456a74f1ffc364533987e63b7a98ec0ad13af02744eb52f9815a0eac04e8f36a57f0cb43c992e6a4ab23c44534b118766235a587c5850d1e115a585c3fd0da61242583d1b728f52c1613483a5217d2c06003807695ff0cb499c4af58dd61f82579c2690dd61cb2576c08b00412b9e1d983e495cb09a40644ae38d62495220dcaef026a106a570d44509492b6e2cf85ea95b30c8c99d4ad781fe4b8408282a506912b56194937c95a34d3c4534ac985b2277e42a881a93bb13c425e49d98b7a138447949d580761042401c3ef0b6d106e582841b10062c344f080eb162e2c4c3c0882715a5200e20d8aef274e200c3cd8aef076e275458589dd11b61fc4572870315fe2b44056809f13af0e9479b49d5961227842dd879b076e2c3c46d87f10e062c0426a94cc91af0cac13f83e4900727845868803161203ac2dd8af715be2c4c273806d062e1772401cb05161a2c242ec8b0f10062bac56f947b23ea229ca8284e109aa2bf4580846511c1200e1c08115076a1f448e187ed06da0dac37d879503ce005c14d441b93c22c2457793a7160a275c4ec89d5161a03ac2dd8b0f1006106c4ef8af311ad277e9628ae2883716ec57c8aed09ce106a401c0eb065a0e041d983e504b209fc535807d00d62b544ef84e711ae22ac4599329102e03fc064809d1005277e4ef8ac895ab2be456a84e711ae0274566c8b3102e03224efc3b11c2927564f08b09161a03ac57785bb15ee139c03688d713aa229c45991f5102e277c9f68ae1258a2b5a4efc0eb15de0e044ef8acd29a60f92566c25929a203224efc0eb29ca2b4a4ecc9d715de4e9c4ec832d0f264b9c5838b0b13be1e4c19685bb159a4b9c58892c515cd2b363c9832d0b0a0e041d987c125ce0f9434a828293b70ec4a7149d993c22c244eb8b05161a03ac2c293a715de16ec587868f13b2130c4ed94fd25ce1eec2ae876308ae0fc49fa49db8d1e16141c0811513b64b9c3dd855d0ec6115c22f86350076018c20893db158b172c534c0db0251276e347858507b20f8c198874d0e9e1aac95f86e313b61ee433b855d0f1a115c22f83eb07fe1844009807493b71dec3ab875906d527663478aef0b7603ac2c289d52a0a4b9c3dd88a7115215743b191f50cea14741f8845d08ae018c27a8adf27da2bbc1c080eb15de4c74a728a6907ca0e24566813093af2bbc58293a70f1e2b141db87f10dce2b6456d89dd13b6275c4ef85bb09ce235c38188a713b2274c44684150142129256dcb090f1e1fc45868af509ce135456d4af5a9da5412579d4eb11552b6e57a870315e52b663c783b70fda1f342c292f8958b2bbc58293a729fe27845848aef2586) (ReplayFast.packedGroup 6 0x1db44d2559f8afe5562a65c381022a0ed4a6555978af61704986517b8eea4c328bcc7d70b6d26762b4857513393f4e8bc90c90e3645ea7d9d5791f260a8c7ae4dd38e1613026e2c1b502a9250637686e9128122de2de9596831f37147e988b71f66063c6e9559dab3e5672b2bc10f2cab0ea4b29c7dd2ca31514096564f84fe1a440e6564d80d617720a4c1492b1a0844acd435f86be16dab25d5a9045152561d49494ac933a5475d81f51d0140a61f783ed2a053f4e6e28def1fa605f48144b0f87d60fb4587510f8afe43ce2e48532a1cf15fc2994fff84321b7a7f8c0f50ac53f8e7f18fff1fe20aa48874fff85460a847ff4fe39fc6439c15a90f292e32b1c13c924492db25b41f98970ac8f0c9caa74ad98f022b62b22d5bb0db61ab43f5532189ea4c82b21c5c10a655906297840ea90b19fca4254f18b061e3ca785635a7a204c2999c5890b2e4cca49dc93b127a1842691c1e303ca001cb1a4cf381422922673cd2319ce33541088cf2ac7f051c0a2836eac7b1d8430848b5827622d2b1dc8df0cd958e61e892af0fc158de0a281e90c120082b1ac5f702a958ce69f820d1ab558c6326816eac5f175409b4d399a9633ec0f98d38ac5b043c9cf4d638c5a06f401c815482e706c40b94d239a46084c1078d62ac570e445074d239a4608546935605ac0a289ab14c3a9170105ce326805302e5589e35381daac4b57ecb1283b1074e2832b12c5d9144e0e945e356238dd22d8ab10c6f51919587e329816eac2b01640b655fbabf65852b0ec3b1178d586e04f8b3eac331a943645617873a0ebc58d56158bb2585459c839d13cd58562ec838f072227eab09c05302e15846029816cac1f014cb06c64d02e14fa63c593e8ac170e741cb839113f958261d783a31419581e2ec8b2913d20ea45a355e9809257a2b02c3a1178d580e2fb81eaac0306b4affc0530ca605c2afec5d9077957ee2ec839b2bf30e641c68a16abef01240b155f58bae17643874d038bae031468155f38d52076aaf8c71f2bdf18fc33755ed809a094caf455eb849257a253dca6d14f60ea44e155e98c8a0582af3c7152b7557963688610abc747e49169292abc3022c3884d03815a340aa82c5672a09577e26a85e2abbb15043ee55db8cde57664508842abaf1c5438755d5874a043cae242d7856e0aec80042d585ae151416a55d380524652ae8c6b104324a0aae7c61f2b9a480c364533b8c7e186499d95cd805e4652ae5d223081a00ec0e755c98892488aae3c0850466076a7c2d5c71f0a0b047ee55c785560aa47ab55c5813e13549e8812eab871bd43ef55c1882a133425055bf8dda134c25155bd85760a947e555bb8d561b6aadcc701084612e2adbc5c708ca13c43698405092156d6227862b0076103aad9c6270c5e1ee2ad8c56f0bc550d62b78415099a1bd42f19435114d510e3e59442ab5f14e42a185df25de04b2ad6c5cb025156ae74b8fcf042642e2ad4c23103c9569e01d862b089e103288dd11d214e1c9488d55a58d6218cc10e86de9b9f23544564dc788561a5a6e2cdc7032206140ce8dc49b8f371c0cb817f1b9d5606ad295a72179371eac08dc6ab4f3f6c1078ea6ab4b569480182051da1569610182091cd9568e38185010e9d5686ad08fc91d22083c83e55a1ab4207f40fb8e6cab43563c801559fab3e3fe40fc8ec6ab3f07f40fb8e62ab3b41cc743820f1f7d5636ace958d1d0607ec72e558d84025632acececb1ffa07e483b559bab3607f41078fc2ab373a2c0fb8e66ab3308048a255978ae2137ca8840898112029aacac013002a4d4a83fc34520fd4f962b393e4ab27205c459559189de17aaac7ced103f241f2ac6c2131f75562e0258338ab130a2c875558783e63aa2851d0a321620a9c15282a321be3e0ca978fdaa03339ac80c820d1fb156167ed8e6d041a406a95ad2b50f51560e35b81e4ab03062c7d7557f8ae219949c785e0aafb06d40a8557b8c66466aabcd5792af63f9415f8f54aaf70af415d8f8aaaf343a47c282c71fb955deabb8e5903de3a4aabbc1f903e63f2a7dbce7f209208147db55758c66054aa47c653291d55ce25195718b0e177aab7c0db2a4555b63f787f10f324c62ab5c5bd0bbd55a62de84df0bbd559e2b984e700da178c9959404aacb22ac8ce55638e9e12cc3a35561807a14daaafc03d008214caaaec6030c121c32aadc5f70e1955662e4930caaaf0e2437391c2a9db03bc3c28571075e5346a768ad195a217829ccc88b26524e62954c57d0a624aa43b180db29a1555609d813f05b5554e2be94ccaaa315e4331806d020a21cc21e554f8af20402a77c57929dd4e662bc9399234d127e2c9849ea7334e6408054d18f0a5342aa6c62f0ee9542e14c875f2a15552e3ba86350a65552613490beaa7f11b401055238afa4aa2a8dc1e70d6e1ac43a5546986da51a41b3550da6a61fc2a7cc4e72a4551be27a87030e994ec686780bf1dcd4cee33788df914220ea2dcd4f92781148630c919524f60582025d46f276215e4025876d0b760384290867511be226c402943e80970f641988777026a51bc2bc93b100960cac18383df0b724ceca8d45b9975a29445708bed022a1f449fa87ed0f2a0a6c00880170b7254345b480a70756027479645b98b7204a2a8bc06d1c395436076878526971784455888b26524d2aa37c3311942)))) (q (q (ReplayFast.packedGroup 6 0x10cc44e85910b1a1434287937b025611fc04182b30fee0b6c41f88b4ad9753945a84b85a33a22ac44591a70ec60b3c3cf92112b1615c418b919d11564ca49bf888b234e229c8fa947b28de0e045c2546f858a444aa08c8e128de16c4235868528214fb61da91c2a4ab16f49f64b2f95aa2a2a46bcb2f2d62235c2b885bd064628d426c85df1156222c99492550f4e5a862b885bd09b2177c4559329110a5a8292ac57124a95a86502806d0b92504a95bc2c1202949562a291aaa3a715c42de91d2a3a33184a358bd2965f5ac4597919d11564ca407588d70ae20c8c08291d1256e5aa4036919d114e47d42b885bd09c231843c092552d415aa608a85c9289b0e0409452b7a33a22ac99480eb0ae2041445391f511b601b45e98b5123bb0e94b1651d1a33a22ac99480eb0ae20c8c082969f00da313a597c8d701d616f427083230bba280e0368b9e91af235c501879f140a484495583eb08022cbc3b183230ae2299c8ce8781256d2cbe5978774940b5b4c5284a03864615c42de84e1233a4f2c45388a911562814446886511164ca42be921125561d8c1f887a70f4a15142a0865b020a018ca6691d114052e16b4f8bec91af2e1446b857d24224aac1f584010ec615c43cf80eb233a229c45591f5111a222c9948323020a1e9c3d280630a821e0432d94cd0eea2cbc64a84e128992cbe3cb860f0c0252f2479c381022a0eccb5b48d781d6467445391f511ae0e04191938517da58b41d28b6891af46744559329114e4b948fa8b8523ba235c3c0946b2d520ec456c8b2e91af03ac2de84e115aa0c8c9c288f3076e235c55b51dd81d647748ce88a725ca1e04b5483b115b22da28eec8db06464e146514b85adaa4aac20092110b7a15c42f088a723ea1e7c5c283810eea52848ee87552d961fb25c2c57d24221d8c2de85710bc2229c8fa96d7170a58b41d28b24adaf1724b6b4b8581d616f42b885e111564ca444588a7111a47d419184e1020a1e9c3d280630a82196ca66944d17095b5e08a8128adab2eb4b69c4e127955b461db83e4ad9f1b3c30855a3ab461d1a5b5c5d9076a1f448e196bb0b6e1bec381847091e72fbc4798b6aad9b0ec459b51dd971628248ee8bbaad970e24b1689fd16325b2607594e2ad8f0ed41f251d38eda474a4a6c5710bc222ac4459329287d252e4a5894d004151ce22e947308b55ac6b588c2ca34b1e148d256c587e645aa8e9c4d907e6474c2ef56c38c6e1dd2b60c7f30b6212f4260841d0a115516add95450db55afe06d96bd86464dfab5dc5d90fa247a41b656b980da2a8ab4fc3232d3d5ad61da9448ad63297c65385710f3e03ac8ce88a7115647d442a93292d622edc191969f26fe041464e80db2d6a17241c08115076601b462c857d25564c5420096b7a9421dd4148836aad6b2fe4b59d62d074a2ddab58c0eb0f0a0c5ca76947b19662fe41c083b527ea0a2416c83ab16ed5abe9118536ad5b1384ab556ab81d6036ca6056a9a6661f72b53d32b262549561d8809d24aa5a962cb812ead47235443656a19656582e0759358971b0e541c78b8cab9f582cae78a16ad3f4b642a29384ad3b099c3c086eb073658e2b4dc6ed25a15a660028007014d4b4e2c084f325a54d7604e839926ba04c2b4bc27304da29aab4ac463013e04aca2284a0a6ef0f449bb82d8ad170dd4967568981d61e041ce968b23ea4b94b44569386f609b41e95691873a4acc2cb882ea5bf03b408095471036165c97292dead1f043c1c7935ead170c9c433968b07994e162df9384ad1b038c0728020ad170c9c2bc88dd10361e9c162964691e31e041ce83d126be219c2cb88f0ad130e74b43d40d0b2e4e7a8e2c38f01d658b48db91c4ad0b1b0c5fc56838af20c9c3d456818cf61a1c98c567f9faa54ac82a567d8eda309ab3dc1e90bee2b1ab3cc3ed0a26158a081c0170a2e040ab3bc6c30e55010e0dd8447008559d688c912d08fa3b02b39cea50a36390ab38d671041a07cc8425671a18a0804827566f822611b4049566d9c9e38fc1038e42acd7051c0a18300a177155428a829d06013de685990bb0a363de2ae7c38f2b9d4d2622f84590c561042483d08d21fa0d148a548d98ad64d223d5d2d111b21cb23d2c7a50a761eaa482c905120e0082b34c913122e0082b27c79b0f2a0a6a96cc57901c24b62a8ac5bf2a29573e1c583911415446e10995cea15342a488d4ad58af22b5226dc56909b550662bc9418a84715e4a11540b8b3e502a966c56925994c461cc9310ac4b0cc4b274fff8d623ffa681c0b91a0558261cb9608ac2f0ec4b0b5607ac4a581aae3c1f32b8d54e601b8074a7571e2c9d553e58b764f9216bc2bf05ad54ae0f79538992f15e464b54e581de5392a94d52b0fb254a29c4c579271150162bc9404ac8318d4b20562f87c658baac8c5c32b2155f601c957caccf022c0f154078b96501a452c583114923862ec88e0829704e40a556658432233a8ffc14723fd598e3ae86070c021c343af87f2a7e3159c2dd93f0ac8715ecb2156578f960e44a06486189fe1c3224fc6e9093e1f7a1a4c34910c2217c95c88f52cad54fe25f84bd084a54fab30c7990f2a4c6497a87eea4c71444931540b811a502a572c06d15c945ee1f5860d0bf617248bd55c188c65702b2fd08b219607c48a2565d8ae615b44cc565b925a264436189b6acb3) (ReplayFast.packedGroup 6 0x1e6c3f55713874a2d1ab87c0eb0af217145e2810f06465a7c613857b0f4a30349a68c2d09c65544610809f2d2a04ac2a0882b2652222c08087a701b61d8c99155518b8a4a923d2c0eb0af201b426e81050f4a206c61691f5111a512c95d84f718411e96aa887a507e21d8cacb52a589e617aa3d2c57900da198c08292a50f4947a68f491aeadcb189c34b56db8b425b92b43d44525a11e663cc87f2a78316cc0944ac9872a03acb7f8ac907992c1619193c095931e140758b05058a0ab4564954e960b1e1407591a7160a5b6a9e0d3c101d62dc49aec26526b9551e8fa92e52d0d4f0616d8c28a65f03acaa393c105564cbab7fc7850af2219c435885511164ca416c91a705660402b7ec7112e0e044c2db56e58b6a04a2a53c5f5294d498e94e92629f0b3e147f490e1055e3e3aa6cc5fb0c1a1dd2a6bc5ab0981520e3b68c9ca5f317d4b7251798c1a18241f79178a4bb17ec3018696a4b7071c92e81ce9ba7180c1f6860907de374a880c2ab22012f361f98bcca34308643704b058556496a4d7c04f014d0b6e09a82da9357112422381cf11bb0104a41486388161024911803b0c56073a42bc7330fd5208601e92448f0753641d782d886fb1e9c46e91f525ca50c49cf42db85b65a7c64c42db826a208416d83c300ce5c3c97c837d07b20c1c0758579135a26c408a971101b6038c080881b100a47d497288e929ae46842fc86070fa6215c656437d81d615e44d589af067e0f0c3b5876706465bf4889912d058a0df4360810110c6201445c88e90cba1e0c3d4482185b604541e180672e1e4be4b8880db01c61afc1e180672e1e1c5423994c10dc215e407583230202138c40d8821100a47d497288d511d2535c582825907b60864395911716e2092c83754d787b2468465688db05364fd28d0c78123421ea45d986652dfd2c1638a94c107ca535c1d9829a85b70b6c1f183db17e60c8c88b83a516e1163606a829c85b716341e180672e1e4be45f982db07b22c145b842db97e611cc19196fd161a0b6c3b192ab04615c462e481288b1b0f0c03384730b19535e88982ad21d5163638a858d17e6535c16dc0db05b55c3e38a8473070a0f7cb7d8b0d06465bf297cc13525f1234e33188d2ae1b54bc9119596ae1705b40b7805d0ca95bae2bd932327d6590ab69c44925fe1032b54c6c304e2025c75052f9a5f20c1cb5480db0786019c2bc80eb298e5b6c55d878506562eca97cd2f9022a0e04b5480e301ca036c1e180670b9214444d8857901d60c8cb6983b52dd6531c17e8abb0efe1e149188bb2ada70c8c07596d319594be697c96a8ae131c6c88f5707812207aa931c42124c55c1635881e8ae0705040a28226add30aa47f956a9ad525ba2b80c147051e48cab74d6e90786019c5f9857901d62b84a638bb32dff0cac55d54d78f3e2fcca6b8ae1076e2ecab7dc3850dc12fd65fa83a907422ed25facbf5075e2e22b74c5c90b1a0f0c03396fb0f3e26c44d68bf30af203ac1918ae1298e5ba45d98abb2db20edc3cd92312dfa2c341c296ff029a4852b7fc279070a592ab7ec6c322595bee38a84730f3e5b5419196e9a4225ba2b7cc2ab21d55bde331917cadeb153c2a8830091a709a446956edadda18c42db87d50db54f7622393dcade715e407594c6ade3035417f5129822a1f441b6511da15644a4390911caddf027413480c6addb18c435786daadd74fd4b5d814700415ba638a84730a12138c89056e78d621b6ab72c5ff0db55b8e35881eaadc300f407356df8a9e154417f442d8aa2153c180966b08595b763ab87d6adb703ac17e56d98bee181c3ba56d7813e1282b6ad4c12a995b4e3c082fcad971d5c3eb85f729415af60278074ad630edc9ef56af84461b82b50d11105823fca078c2fb060603c414e42f385ea0bcc2b1556b8f361fc2aa5c54b0b6d538e3ac96c2a9af1724a7186db0f9e535aa71c62f0c6214daa6bd4c10eea56ec907854f0fe553062fc86070db55046191932c898f131cab552df8c662b1a5b5c3af25bd019e0338b6b0ae2036c8ce88ab26525af298ec1df06d92dae03396b108e64be41c08115263a5ad42aa812316d54c7698e8066a6f747d4a71531d995a4c1e06d832301d615e4080881b23ea276c5b852f981b62fcc16dc0eb0af22dc419183a505b54b6631b924485b74c1cb1641d383a60ea41d88b3083a70b6c5fa406780ce074c52c4b85873e27ca0e9c1d300ce5ac45c285cca557172492ad2112d5d2e165c283b527da1c0c97c8b70970b0c5c2bc80ef0f0a32b41d792df29b22c1c16c888b0566469a583c82b29ad2816381941091af235c55d48f5905623ce9948ad491af2c1c56a45cd95c22fca0e9c06703a62962200c5c90b6d074e03396b11766074c1db879b11b61fc45f98703263a2dc20e9c58d03a60c8c656878125b203ac2bc879f193217242008c5300da041440d91f5298202745b8458d995a2fcc287c7812c15074e1c2837307022c346568bf30f96043c1d4940d11ea217c1a581d316e114362eb841d24c513662e4847faa96483a200d21125561004479442d82ca008216dc3a516e5019e46b806705b64674455888b234e5a8451a42db8ae22814908876324a9019e46b8b850ae20c5c8ce88ab26524dfca0280271116469c9c4878501de229c42a9555115221948fa85bd0b9a5b2c26c8067085a)) (q (ReplayFast.packedGroup 6 0xcac191938526fe2fb406d92ab11c501961e18bd8800722ac994888b114e21542b895670f0a4e2418b9405113a1974aaa806500d20fa40014c65a7520f0c2b885db27ae043cbe1806718ca135404f80eb27a55f0e2b884eb0bc6229c8fa91dd021e03acb59d77302554f5e1e185db2f862f660338bd8a7535acc9d4857109d6178c45391f523ba043c455932901d604ac04d809f16c6472c9eb8b508f4701b43d1540f88ca13b4be084970dce503abe3c09d0dda51da9d4c57109d6178c45988172f864ea459b97c517a55aaeb5580fe97072caca728b82a75311942b884eb0bc622b446a85cb09da5f043738b3704d24ea439557c381d615c427585e3114e22348fa97c2af8b027457257c397ca2cdc3769474ad7f172c36c82310c7212629dad3b502515aceb5984c309aa139cb5f8be1179e1194bd897a317d55afe646846501d65afc8fa88a723463164bd88c9cad7f043c09591dd01365afab59cbf90ae2178c45391f52d655f0623284ed29395efe232870726815ef603680c8ad7f472c5a6547d813e1354075857128fa04ac63d882b23ea55c499488a7082a541462d8c9f2d7e548aab8c82d23ea2244453957109415eee2eb95b926815ee6183937ea8ff1fac3f686e707122c2c097858b0b2a177ca3f84a2a8fb13542de85df114e47d4446947caf6f56dcb8751bf89e21194adc85d7083a50ac9a086d307fa46fa9a0c61108c24d02aabc4d5013e555c58588a70256162c2ef5557813e47d444681312aae51d2bdac79b076e1fc2a3ec463013e51f2a80c79b2a022d8a3fec703140a23841ed87fcaf63172cbd857b38b96130c26a84e7192a318423297b187f6124abd7cb0b29795eb645393bea97b043cba65029aa061574814949a961720b48fa8891114e55ca4cac3b70f361fc438186ff0fda16c42d084c309aa265c4ca84e7297a2c2c62357ab81c22fb2814c4f10b621c0c25e95032b72238481487f100b60f6c053874b0e9a006436996810d395ea65708be4aa0711942789502a7834f0424957a781d64e161919384af4b0f0c0338c78acc359843f657a38b7603843b6894caf4318c4208579f822a58fabcec1511082039429b579b80c60732b20c03f2c815e660b28060912f1db444b56a789ca178a9ced52526fe162cb5353158cc64e72299c53327d64c52bcbc03d02a150362b8886710de4b94985940c96330e5458c4b8d873a2e32396cdcf0e595e560a3814506cd5e4e01e92d8af230e6497d578f85b6305abc6c415098a10e2bc5c6310c5e4c32bc4c895106204aabc3c6310db95e165e283a51689303e60783b116755e0e2ff86dc86af1ac41ab53b58b9616cc9da91d4af03182c36e577f8d7e5924100820d20955df607591b902554a3e02d928eaef72ef49e28c18aef30e9459e577784ca2b4ab95cbd32e562f6aa06d51f28195246a488492ae470994b915775a3ee0322bb9c09f16c55dc613280c8aedf139c0654b1987322c62bb6c54f241d542606d9508aed709dc1e75769821e5252bb3c26d079d5d969b983d280b30164053576381d20c0a974d2e902595c6eb8d870309ee167c2d084b90aba1faaa49c4c529255d6645397592365508690b9420aec3154c2db575f864e5492baec327259d5d6e08a85b6a4c7100c931968caeb3162c2f057538eee16c42d094a1080a5d4ababc3872eab1b5c24b57538c5e1242a88c5712a2152a6a548866a6df0e641ca8b2491d34dbc4745751911a51d2a1ec53d28795d3e1c78399166d5d36075812a9127224c437574b84e60f42b14c3af2c5115ae1f9856b0b7e1472ba4cae116615d1eba085b696bf2db43818b5eae8b3a9c6f980b31e412e3e04f8463171d5d0e1c18128a93f1e6c1dc949e9f3b18c42044c99a1f23e741579008960b1db464c42db85b61e94582426f84de59da952c58125492e3e0989445171d2b3e56787a6ae831f44b5d836d2e7f1aec238573d84ee0f4ab87c4610b6d52b618e87a6971f132c2504ac989ba118ca5647a58f4a2e3c564832701d64d745924ac9864e2b225c7d70f11b62e3ab9dc0eb26ba2ddab9cc66327115cde1718562a64715ec99157358b0210742798458971f1e94b448b8f0f4949be1f6926eae3f027c64a554f84de0dec1e94b8f864e03acb8f47a58f4a5c3caa7879f0eee59f446d833729b51e96b878b8f0f4a553c2399735064617142c080eb172e4e6441594e516895cd62e281150fa2175428885b70b021e6c1dc95510fe65aec1b686b708e15a7e40780c8968f0eac5a3554f86462e3cb8780eb2e62036caa7881b2d3e30d2b99c1df04595cc608a85c502511e9619187a52e1e5cc43cf87772cfa236c19b91308f4b1e946065731864603ac2bc8c0d186a01b4082969f10352e3eb878b8f0e2a0e0c23986e115de5cbe361972d812e3bba5c7c5c5171e4d34616569faa8e0ec45a24b8f86465c3cb9780eb2e5a5a7c3c28b8f0f4a309a5c7c8db171d5cbe19180eb186a1e04b96d72d0ec659f42bd8121241d5cb62bc87a711ce208c082806d18195ca63c0969093ab13cc20e858113aa4b4ab90c09d10262b92b87d70f2e425ca2b95c3f317d95ca6193972781d65c969ae8b36ae4709dc5bb5721864e5a2ab8fd35d16fd5c7643583d086fb0c9c2bc8781073a0df2240c4e3012e1b0c240571b8e0613dcb8cc8870bd55c5e97a87eaae2b) (q (ReplayFast.packedGroup 6 0x4b76183857f0a2214bc3b8876f2a5e5f4c40185b708ce4ff4308899f0f224b72321c5731406190c99580fea467200c2db846908ce48cab55c52f2d555f4606f97d0afa735ac15a8d2aafa303ac657919f114e2dec8fa89daaf9f0d3418157cd93b62da2be5c62f0ef551362e581150bb6513409b57c98ae64f6456257c381663b42bdbc06d15515ece44691f5014a04ac2ca95beaf5f0fbc1f58498ae030a44b804c8b89d6322a9a1d343020955fe08a85cb0bb604dc1c097b32f5e1194278957f2c3604a424b86d30dae55ecbdd81452f2a24ac1ed9536af5f02b464a8b632f5e02741d883b31e6d5ece2b980eb0b961274056809f09aa178c7a188a72d1e13ec8fa806d18c2276c5a84f1b9c6a02fc78d57af992a53445d457a9996a53445dc57a580da2a92bb6c5170a2a0a6a95bd2b722955d9e2ec87d11006125c24986312681127e3f08541093d52fe2b98311297d5b0640d932923ea22acb60576187020ed49fa81150b96465c09451a987e2147218ac31523515d665858130ae8716ec65056a780d65a9a999c3b10dd64ccc3ef88fb2e234c2c95c96c1a626162c9cf54d18ae603ac1d7878b29a146ce3c591b28a6b15fc29a56aba7fa1262b53c31502095a3e07588ab2652229c8fa96aaacef15cc07588ab2652229c8fa806b2d5555fe3ea86fd2afd586e00a801b07da029c25d53e7911a47d404f8131025e150c9f355c581d604c2abfc5d708ca13c4bb0877caaaf036c9085547a66603ac2b887812a8e5d62aaac0b31c295426b6d885697030e945c053f78b7a4fdc8ee55018732099404e8f16a9db0274b0d547d84c60322a3cc313072a0f42a3ac46901254f5e36b8497092a119cb83822f045a09ec420425b86ee096a401c51310054f160fe9058a55303ac193968e84b7096c1e7523b8e0627728dfc26d018d2cee8d185e309d6327258cd1a319452b162758c589347027459d49a18ca21c324cfc499092a1194283499586f22f123fec46509791dae19192a88ecf13ac2f146ef822a5d0a321d6a7173d14762dd851c88330e3c58c43e988ca5d84260410b86ee5d9a06fc00300cf176c09b400380061ff406f85db07861c5403380eb0f0215c44138b5a81bf1ff406f810a821b1a4c22b410b81d61e042b893d681bf000c3fe93c507020eccbca80eb0f02037c08683e9021504362b8879f22f615f419193d9130d042e08a85cb01d615c4a08832327b22ebc9bf8995188d037e3fe8003278a04542e597a301d61e042b889a11346267c4d2832327b2313c8df8c8509aa027c2f188a7115647d4446888b26522b14095923b0f4e4dfc32186ef021a042c20c876b0ece037c9f049dd88ca27729e2c0eb0f0215c441393c5166d504628885d708ca13c4adc97b6a6a3175c9a8494da22644b40ff906e8ffb1ff42ed83c300061c540338c810ffa03ac2b8894d11560c8cbd1932927b24dfc651956f18c125368d185e32f66328a3fec94d0006176c1e1871500ce1ff4075857106464f64a08811507020ed4b5a93ed27ea1e543738703232e555cad68c68a8230c8c5ed8b8b17a65e8c9548bec8ffb043c19f85710f3e1ff4814941107425714bd454119752575459249d784fa5b1a3fec571174a559c3fe4995a65213549ea47fd821e26444c78ba5187e0e843fe95c518d1253600185db07861c54033857111b61e6c1db87f10dce1c0c056894d166e02744eb85e3132a2f6a4ebc0eb114e22ac8fa888d26522b1456a8a8706460cac795494d876e1e6c3f88703015a275c2b88b5b076e1e6c3f886e72a02265404f97ae800750444a6800298f7108c32c494d81d61e042b8882716ed000e07585db0786504403380030ae231ec19197a3193e4f6462d85312a4651bc3b180db191e25342c5947ca8df119427697b0a7b3139c03693d8a87f027ca3c425784d202741d886eb04ad5046001857128221724a1f81150702467c4559329064629a49bf43e9870204541f4543f8b9215c48cf88a7115647d4445932928de1e04191843726fe50fc3d3546fa33e229c8fa91a7a34e3002a1fc0db0ec648448e84bafaa4614c406d8bae886f15c433196a709ca22aca848436a823000c07585712f46328c3c0882716d14f5ea76882716494f4ea728b7e98cb172c63253a98dce1caa8d3d46b23ba2dfa632c5b309312f662ae8060965f21dc45f4ac589aa51d22e9c09f28ed000e0018115070215c42ed80eb0ba65e948cf88ab11162b1459791a7174a5e8c5d685c90252036ca084b2f958a176c00185d32f4a467c455932907020ed43e885710f3e1d8c191937f01b651bcac5976d0fd9174e00185d3158a2edcab3831718b24aa464e91a3114e47d4a728b76958b236c00145d3a33e22ac9948381022a15c41918ac526fd0196194957e8007000c0878c652752176c075806528f64774b16812b0712026cbd284eb233e22ac456932911aa2c9456a879b2d821b9c53c8b5b0656174c5698385113b09e41f245d384e259da032d1f5114e46748cf8c788007176c9d480650ae2467c45388a9115647d4432888b2652000c03480eb025604242c5859517b612045758385270a50fc5f683e981b65c42001c00300d3027459b4003a75231942ed80650ec62f6c2de919f11564ca40758b2f1152219445391f5093a15c42e9812b0b221654086810b0902000c5758b8b070a) (ReplayFast.packedGroup 6 0x277427584e718b527762b985e3114e47d432191a6887b2ba44539471233e3162203c413080e190c21e89dd18012c663ac877a93bb2c6432189dd09d62fac8d188a7127e2cca4eec5731632176c09b83c30c86178c453893f13ba472c2768b2707c20e1420d96671dce433c0f9908c964f472c04d84ed083a15cc2c285cb2d1e59dc031845f0d2a29b24eec64313b92c66321946f13ba29f627584d517c127762b985e3114e47d4446893f166650fc596493f876232c221ec57301d610f43218413127e4fbc455932917a601b4bd580fe887b190c20984071802190c49f93ef114e4d3c8fa85db026e03ac4ed843d171524fe27584e7179d10f63c9832d0ae603ac4559329110a15fc32185cb0f82196c595806d087a03fc1f880db21cd104e20385db026e104c453893f13ba2f5495f91a3175a4fa458c49dd927e104c45394712346206c2ed8137080e313ca38857f297a4fa45cf80eb0ae60cb43c987c10d222a9c18f937c927f104c45391a3080e176c09b8643127e2f5495f8bef29a22e1a49fd47117a5104e20385db026e47d449f89dd15d24774a3d8413257e2c9a209c413234651c46284413a8f6477408788ab110a03ac2b9917902561194278809b09762d4c593854d0aba104c273806d065a51043e049dd927e101c2ed81370c86277427d868f161e161453e84652b72472cbe09321299a1bf41fe83ff2d7a26bc1988019264a4b9a53eca7d23462f7c2b995de94fb13ec2ed8a7d026d2bfe0568f4294fb47d40758a7d269e539459c4a7d8ae622ac99488a90cea2bfc1838331065a04140358a7c95ff161434792e70f7615743c9876308ae46a45c349dd8c8624fc4ee84f108ca172c5e984932922139c036803b1c39277658a888d23ea03ac5e9944b17c924fe8fa85db026e101c5ea8b35021e2ba48ee947b262624fc04d974c927f56dc23284f12b7215fc4ee86fd2c3624fc59386110ede2bfaa5ed47118c14c4e8fa8ae922f3043c0758bffae3e04aa5eac57f09f61a3c1fd952308b6115c2ae80550f820cc4a9c4b35880e190c59a84f122f22f542738bff28e12f568fa8bd501d6276c595517989e2119428885cb0242047429a9351092e1b34b6e4bffa29622ac99480eb0ae645e45ff8bd4a2f303ac8a588ab265247d44ed8b2b17ff01b49704b358c862c545f280eb111a47d4a2591d0962b13542738bca95d3043c97291f50f965952203c0df080e5d0c59a8b14880f037c321840715d23244a378b35114e51c48cf8c56966b037c32191f517fa4774a358b7c95d313549f788a723ea5ec45fe44078c86037c203974315d22c56453931295d347d45fe91dd258a2df2203cb3501be51bc20391f5114e51c462e4407966a51bc27884650bb604dc32185cb01be2c542738ae907c2433c9d88ee70926387405a840700ee013c7a14b1598be51ac5e84ae981be190c59a946f0a2213c423285d70b964fbc455932915d216d48bc8b1501b6039407184970d9a1b5c3eb860f0ebe2ffca5e809b2a7e560c4834bffaf1203ac2b980fe962b16d4ad64ae98a22119427885cb26a2044c2498497080e1b3436b81e925be5674574946b16292cd632180df192213549f788a723ea5ec45ff93c916695ec604f94bcaf1301b45e85761873a1ba491956d78bb25efa5b0c09f013a2d82b52c653250946ce07791b2996347d4b528cb0a8a7027c26a94530bc6162c2c38539025e5114b6b57598a7a5942b52c09d2d49598e2c593beaca3027cbc484a296470e541cc8b22ac2f09dca5255b1835e0a1aabfc4152ae1547e36b8498a8e3139cad8545389aa4efc9f388a6a89b04541c195aca81f13549f34b47ac2e2d1c5cc53e581c24f929e4c57301d60ec49e44b9786360c345cb53c98dea0294bac52ddacc6465a96bc29129094a2634887c08c87190c2ed8137076a236ca2487952ec148ce8fa92e50fbe1f842cb9650a43718dc3bd453f873a219c437921b25ca4c2ca8f853e9cbb0c2496b4cb1a5ca47d41d8853f13b5328e1068e5c99271e443e04abf813e02b4799497181aa5b82321d44d01b655fc2e580df0c8625c42b980eb1966467c45388a9115619d4994937f01fe0c3418f806d17762b0c63092890ec6544c5bf8ca32f6651bc64a497181b615cc0758cb109d6467c45388ab115a4ca446a80ff00da317c5be82692f66503c6494643a89a55fc55f923329a2176c09b812101b615cc0758b3b114e22a445591f50cea4ca49bf8307063e5f34a89876305720af43dd8643200618b41d9803d12e20f92945c62d2335190e2b98b3b11564ca407f8063115219d45d686430b7651c2321ca812792190a919d57f2fa12afe2ed81370242036c2b980eb0b960394071928b2fa215fc55f8101273a4ca41c488ab2f2a178c26197c92f62514c1fd853107de11a4233876f0c2249bc33e8456957f5f442bf80e301ca1444a68812101b615cc07581150b960c1c18f97d50a5e1dc43b792330b62124c26185e3115a235496e83b30f260f943e082790cb62afc5798a78a4670c1cb1f92dd076648cc1f2836d042e5f4a96ed4d101d62edc592919f25de276a945d4d10bb604dc06d857301d6172cbe892dd02024ca445585e309865f24a2983fb2f624a2c24a52dd8242036c07581150b96176cbea92dd0b621f54b5552ddac7e4b72beac57f0a622bfc321c643176d))))) (q (q (q (ReplayFast.packedGroup 6 0x521e00880170155463e38f8725231d51fe23e911a98db293416d8c6ca56b15c495a40c7ab26031aa3bd247045a054281fd0bf207e06140c1817922c238549659008a8a7514c86a871d219d514e390871f22f9512e3ac8298a883172c23284f12ea950fe3098641086a1c8c33754338c2e22d41fa8877107d502e0df8074a477022c0f54ca3a476328a9f9c7d10bb25d1a888c53d0a8610ea07cc5770a8603e421d50e9a2223f9487a82b521d144469f99001054644429f9c2a12dd14f462b885e2a733223497284a2a6fb15e4a56534b876e1e6c2bf94f2a68717142f546ad8d621ab41b65325897212f421280a6a6271dec8738774a607086c1a98c8b053a005cb3d52cb8072055a937c1912b9949a6026823b02c13d5e7ab82b31fe548ee91d9269040608147655269a4763a8410795aaa477084410982071d2d328e91d8ca31cae0854ad54ca38416328a91dcfd51cce08247fe51a98caa52ba8d3c3c3063a2e5216ec78b05b945e635c81e4a0533eb489882bb203d3e4e28885150ef52bd61cd8af495cb13a45724f8f89c2522ca7247f38f361fca251c4a509461504a194cb191b61e6c0f586b90fd502be05787dd11ee23ec2a392b90b2204ca057c5970b1e02bc09948f98dea0e6c13296388b0f13542e988a72cc6161a3f1c131025e150c2a285950b2e129c47c87e2993f1f443f54c8f87ce20fc43b87f7012a0fd2645c009000e0d4c10d81e90c0e0a72621c0250c2611f45ffc43307e92fbe1ad871097bf087496f4b3b9f1e3e4c1618f56966b1ac49414ac5821e0e3c097430986120f22534c6890cfa4c622e9c88d23ea174a2c3d3bf0bc6161cbac449b813e47d444693e707121fc43739476882713549f388a728a5100e0098019014d0ff620385db026e2cd43c780eb0ae6100c23284130936472cbe084ed28de161404d87072c360ff43f68389167604c21fec5d90b5a4c0c0538019280e0ff498c449b8bb604dc2038b350806104c24d84e71589126e2b9849b14d20e245ef4a698ae6178c2038403166a1e3c3f887070fda126c07585730b96229c45591f5265247745348b8316a22da4036934327c92e0e3b88bee94d31f3c3e6893a8937176c09b8407166a100c20980eb0ae6190c2e5849b07120edc1ea8bff0bbe229c45591f526524e7c5c1810900da29a407f4bff81d6162c0968b3717f22f4cb90882c8937176c09b8407166a100c209878f0bb2190c2e587ed0fe216d43e687cf0e0e126c2dd896312ca2fb4934931917df15fc9654bdfa7a258b25ead58b066d2e3618d968a970f1324b4d4b1f971a573a58ac5b32815159e2b395128a3b159c28e4b0b8f2e521a53ec5692a2926d6afd96068d771aecb83499f8ae64d2a4c2c3172731257e2bc94c692b3175c9f948838ad2220a372c13d0dc9126e9df88b3102e03ac32185cb0bb6126c4c289590c22257c313862b133d257e2e587bb0c5e18d44cf495992be2564be2892e930b0c1c19894f92c9a2a0a24dc96112b65f1449844138f1e540c91d8703293615341f684250fe21f3405383d900321a0c3e04403880e2cd43c785db026e15cc0758403093620ac99484130b0a26144da83b707b21f0434a8ab32d4e2ea24dac5850f1e15cc3f887ed0f9a1f3c38685f50cfa1f043dc830726fe55bc3bd49858b0a1e3c04f84d5161651fc37387cd0f9e1fc41ec87c10d1219f449d86ed136a26dc98c4413893620b440984030ae6104c4c28c8d188e5f145b14413813e13542098b0b18b21bb45a8449b8806101c59a878f0bb604dc075864309361e3c53e8b868937043c8ee947b2c5a04ac1c4809f0fe21fb43e7849a930b13ac2738c4289372c7c386832d0c8e194c24d87c08a6b5e1c2494403880e176c09b8b3517aa100c26a84e7188d100e32185730bb604dc2038b3517aa2c545ef810f23ea229c41593291052217c07585df0b12100c2bf8535130a2d8c62383a517d701b456b49858f1e027c2098b0b130a261c37386830fe20f64a464bdf97ca104c5e94b158bb604dc2038b3517aa1e3c0758643162a043c8ee96b297ab1e3c2c292e709f62f5434783e307b21ee43a787ed0c5e539a58acb15170f2f94075809f025604c42c58389277e1fc445386e72ea12cd62b980eb080e176c09b8b35021e2e1c5ef946f239640a404d812b167747d44538b3a97bf2cd406f8bdf17d62fbc26a8c8a97df47d4453882d11224efc2c38caf1922027cadf8b7a97d7037c59a8bdf23ea229c4159329170e15cc07584fb17d6177c26a8c9097d715ccba189bb05952f7e08780eb17bd2e1e59a84070bb604dc06f8beb20522e1c5f7882d1026317465797c516f52fbe8ee8b7a97d7043c0758bdf192215cc2098c5c97bf2d840954b8789d6139c62b4b358c86037c5fe4b3384e20322593c31f2c9927761d4810f013e1354a4a95af2ae1100e8fa88a70806139c20995051909100e6238403189d14d62bf85730ede1e3429a87bd01b65ee2201c4d52a090b2e1fd84032a4615f4a0380db01c649bc16580fe887b15043f1441389ce027cabf44078826101c21e89dd021e03ac5938b33233e229c8fa812b013e026c8e591dd16c92cce64f91a3114e47d4095809b013e472c6474b2781d6043ca378cb3233e229c8fa8bfe93bb1f2c1d48ae9114e514cb88919f11f61f7c37397c1191910f62098407087a) (ReplayFast.packedGroup 6 0x223437484d7093d4dee2b9939d01c22c2407596c101b646ac57b952315fa4674453937b15a5128e1ce86e90946027c3f1541b8c7e578a9d7c31b286d4cd618d93aea48315dc99a51a98aee519a813c4152f652b9604f84d1082a03aca0d91aa826703ac04e8ae502653fb62bb806d28c915762ae878d28593ec692091a886d30da41b841b18362583a0bdc17b214e40c40bc8fec82f705ec7e881811f6105ee0bd818d204d0c560768314a65f0c3499742ff853a0bfac10c0372d792b968fb8ae4a9f753ec4534f8f8b7a3e3a5ffc02b17fd607e00a801f01ea59e2c0ec3b70605606e2bf87c0a70301b420a80a109a203249c084a4afbf5f7c8d558198f1e161453487c0a9eb1e3cacd94f50fd9605e2ec961f2e1616b4a445815806e039ac09c03f081560469638a7cb01f03b48d5543781c250da997c3af0f1603b43e5828b265d60360ad82dcb01715ccc04c0ed2d4d50462e3941081a303b418a80d113b5601e27a949c910701bc44154b989c252e2441c5bf110552a6a5483c88ba7027c2e9969eaf3b01ac087977caae747f4bce55258ae601ac13184d5014203244078813111a22b4ab952f787164bda9abc56d2a494cbe087932f26ad601631387310db9600e30b842f0e3a0fd4597866a8dbf1aac39a86deabb34c9405648bd8c7e19bc45e883d049222d28fcc641031619bcaec91f88df3227c37c55db83161904219802b0c3a50cc45a86c32bb549ae0f68150806700cc935580183da475a0b1c0490c82062c0b155618b8e5582bffc1ed00720542bfec1ed2af95fee0288074a67f06bc99f4dc580723712bfcc03b29615fde303862f070e1dec2e48115246d5fd63dc87930f1a0a6abf9c6070ef55fc631b81ed0afe2b1c2e4955eafdf5b6437157ed83661eeabf5c63323364aaa339cb2f0ce55fa630386e28a4f466ca96877b2626149caaf57e7885601dabf2c75f05395f8e0df807cafc301b419384e90cc60f4443588852652444688891aaadff03b4b7f498581da2612befd373079154961c7810f2a49128e41888fd105a224404f86e909455f762c084f315b65272bedc5850f260cbca6154b7a96e052abecc53b020955860209560afaf24fc40794f68b27105426884a4894f164c25357d584ca0f3aa06d40d07a150963c7944886c70d8ca1256478f721ef4a428332a87b0c9ca1e9646a8274dcc07e4a8d8d2a2a3207fc273019103e6a0980db01fa03fc3d080f8afa7546434d53bf818e4efabe8c38928915f361e492b126095dbe036976eaf934b74ad65525863623c607095248d6b03ac19388f088e31ad4238571da6525c7240ac81510dd5efe2fa86470ef61ee2546c58508bd2746259870e938b27141d283a713a127164e283b115195ee60a3814305f52ffe30b8bfeaa7f191435482492a7d231641e884723f217c446257b3873a03ac5c757ab9e723cf28bace25231610cc8ba50818f021f8279ccdb308663ce2805d081086637723ccc433201505be0b7961f0f3148ce37592332f215e2606f82da8db7189c36d5787a2a641f4124903c87d3175c2e583e8af075db48cb875f0b6d096e1c6825aa72b4e542f057598546440aba8c38305095d361ba8a14ae43145414e43cb87962e1ab4bc26916892dd6615826916852a561328b7491270b6c615426bad2e2bbc135827115290f2e44983caae2359644de49fd94c61db4528441988325c444fe838d13c95c461c5839313cd5c1e168927aa41b483404c56e984023ed2b6ec5f52f0559f6b3e8c30ad67520c65756a18eda2da258dcb2913d20e8458d49a18ac61acc4d0552b8d6612ac23848d98f02236294fc11506c247a27fec06d23893f3e46d91792b061faa34cc69b0d321e4c94f4fbb9f7654eca95904c9f773f3c7fe81f51f755a6e889900302f640f259dd1550f424532471cb3b11c65a82b47c2c31fb95a2e15690e8a1c3438415382bd1fbd43867f482b121c159ee0db921eacef008408b931c910713741f9888281471054268809f0145573e39b95ce804f009c30a84330a360fdc5978670a4f700a4afb927b232943d60d990f4acc70884abe5655806e06fcb5e42ef85de5c2ab1cc3530539581e30f82132b994f3611e86f88fb7223497293cd0a821f6aafdc32d0f260bfa1a4c7cb021e0ea41a444a78a82129aaefd5b30dbd48ce9198866a7f74fec30854f981d653e2ae7c6830f9a52228f8c515296514fe433853f23e24b94a18c53b286156fe07683170201034e06980e6ab6f0e749199396ab5f170497f96eaab57189c3dd5259a4b22312acdc78f0fe1564e315840e85df0bb417750f58442054a800c6a703b93f9626085029f173f9487a959305860aa47c54fe5ab363f9480082b31fbd3f9615582c51fc9566e7aa8f59055a3d72ac9d0f51f0e0ac47cc50f5858e0b0415790f4ab1b003c0038074ab175634acd821503fe3952abfc71b2c3155c638c9618aadf210c427953f82c200040ed548186225202a9cc70326a65382a8ac5810bd546ae2bb91aaaa27229c9729442a86f50dc53e54f9821e4ba2a79c39d127e09949b447838f161e0aa73c2df052d531ea6382bb055e43aaa63cf9505463e32a5ed49528e61422a57d4af297a3d7c1558fe6a97b0b041548f8ca95f400c7cd82af21ed52b67078433228152562c285830a111eb631487ad0ee9522e13982751681)) (q (ReplayFast.packedGroup 6 0x42e37a83ad1e69019e08580670257037c48b406780ce26c2086c10d0cc619a4491410d9306199448f4067826a019a051d07320a2080c7df406780ce042c0518979132e043448b8137013e2b1441888fd2cae043c1c785cf07d60fb42c0812b13721e6c2bc91c501d65d7c03180db08b2590c26184f91336262c28585bf08c616643e29446825709dc954410d80ce042c4bc8997021a04ac5708bb68257027c56291f510ce09dca3c8950821b003400f801b002a2414033890d12f2028c085810d07160c4c21b886b11164ca41f583ed121216049c4812b280910de13b83d0821b042c2b88979132e13542f188a723ea0c9c9828067136e042c2b88979132e134c2f188b310e2240c1c692fa80cf019c05189b107d600341f680150b02043427f89a68257018ca1d410b825626f2051c12b137a18342fd80a3025625e40858437136e1dcc92e89870cc65c448c64437936e04ac4de85c9064e26c421b89868147261c08580a312f1131e80d8eef03f24252051c12b132e164c4ce8917260a20b440980eb021e0e3c268806d013e028c8e2946501921c7c4d9410b92f204ac4cb801b002a042c4c380a90b262674006801500ee0fac266890f098e134403680eb013e13f479c9464899b0c9c5728916898f10544c6890f098a129212dc06d1c1d042e4c388150216265c2b784c7114e2234c1e95c08217264440a8997099a15bc4bc850711fe178c459887104b6042c1c7890291ff265c2b789292baa23fa49bd07d217a07d48a848158256265c4bc84d113520c9c0368937071a09940509771102a0f424d3c07508b125ce2bc83292f39246eb21952f2b2d164e2bd917a8a0f172c1f583ef2a3d04361f583ed0b0213fc08644a5821e03acb4a412bb06204ac4bc429f814251f2095c33f094a2774095859312e6246c3c7800d002a01dc4cb84d50c12183400f801b0c0607ac4d3829f02ea5894283870d0fe20f5448349a786621e3c306801f076e0bfa48dc78f0bb259e4006801500ee265c306801f003617eca6180ab12360cb43da829f127a49140508da31b560ac46dd491b8c0600540b88609003607ac306801f303a0a7c49e80a11b4e36b46d28dab05a20924a92891a92e7003400a859300ee27744cb812b09aa1e3c30185fb0aa225cc4d387c124a21a6c39b8e1d298701b4035891ea4a327743c78973134e15443e086090c061a4438649a7802a007c19680f48b2727743c785d90b0a59e42c98973803e0054bda80f48b2727743c785d90b0a59e42c9955c92431614490412b93ba1294c188997025625ca490c3312985164e2c283eb001a0fb4973868f06625fec22e412b8f1e17640068603002a2424087809f01d604ac41593290b261b9cbda87f11292607c1c485650b0a24dc0ba96a700ee260409989212c4a269a2c9c90901d6043c04f812b105a23544489579065a164c4c08585257e5f6c3e089a71242196c26b9250aaf32424075810f1292607c1d08585014626027d9c06d130d10f604f87cb09ae10f24eec4a51362265c4e089dd0b7a2644203983693bb15cc006801f003600544ee96689eaf3eccabc82a705623d5a0a4c1492b1560f6050893cad1f43a4c1d968f21c160ee87482b921c160e61f78513246b047c91a5837801a007c00d80152cd140b60cc818720591296c18813512f110f641888fd105a224437483a9087a1292587c4ff161d60d62c19336b06702cc7075831971a245ac17c3eb07de172c24852cb8fa2480e2ea85c5022a200a7f9c79324053eceabc8fb3054a0abc7f952038baa160cb3c46c7837a4b2a2d3c5ad0b4e158a2efc6a50c3e1b1c90195d2818f031c2ef582d87020d9ac15c323259160a61c78bfab04f08848fe579187322992b8ec5c30bd53fb60758fec8ab315642aa8125023a48dab67c6d52d9d00ce30a843300655bfe2c187b8ad4718dc58c569d842e3712b0fc1b925b1571e35395c6ac1f02d479954fb844659eaa74d2d90f71220674a8e5b03de3a02250c41507e6118cbc68881094150b6035806d14e14e5e42a92f0a6f740f4b0f915285ab0a2c16a5373a71a23dc42c83a30f164bc29a5d29f06dd2c4e0768b12a5135a8c395524986265bfa58bc3d126e646aa589c06d0aee0c44b8e8104961b03ac9a7831127392c2619388e781d64d72472c06d0cc613a49a388e511ce1a84411911095fb01b49d74af787e6431a575c793065e4a224f0c7930d220cbc3e0441b864e5a72165c2cb272e2c32165c2cb15de4dec20d492b86365e4220dd42d16250b2e2ed89e108362bacb078b1325862c5c92489e101d615cc495881b114e46748d185e328e22bf458484c305962bda20dd4e908362c5a56fc3b70f360cb4c0c87ec883753ec56f89e1078624b449580df08364d2c58954e993c2043c075857312564b14574946b0f960ea42de85bb1036229c4148afd1612178c42f84c3059653a456b54fb93c24e5c586813701be53441fe8b13162e2bf496194fb23396096144878505b1608e42c92f181da0a2c978560f961a50b606f89e0a73b206c8d5537ba72e2c3418d939d0f1e4dec1c4944915d60e34569539d86362b4c58b9397161a0e6c9bdd37b13c14e5e4f080eb026a2bbc569831b26b94da61cb934f06224da2944c5832511492649f8ad28f932ba49cb44a389ae128a3e3c72b0f8e1f24924449fa5ca) (q (ReplayFast.packedGroup 6 0x16b4b8a935b0bd507660ec85f10c8e0f6c14380ad03ba17940db8285045e17b4b728947026d2c562a89343026d07760ec935b0be107661ed81d9067e0eec14381c12522248a0ecc5e507b60a1c0e18177050a07b494881dd162a34b469a81d919892c560ee86e70be317941ed8287036e0a141178627015a17c458a85d72472171409b4b159c8a17941ed8287036e0a1411785f10c4e02b42eb85cb0da24d4442483ed0846016c053801926824c641de484987b62c5425c45f187b616d408a8f0483bb3cd41ed83bb059e17947238287036e070c0bb828503da4a44117862703ba4d6c32385ed0d2e04dc2c08f0a8bdb505409b41dda0f2383481d8ecd010a212441f95f70bda17c4ae9928103b93cd61ed82850bca0a1c0db822f015a175c0e08e45026e04542e28f350c8e1aac785870b0a92507a79acd650b6e0d747f14f0b8c4e4d6c6d685ea9c8b17947239291015a16c423284ad08da12dc053804507b60a1c0e081c302ee0a14722833f1e0b0eecb8a83bc83b31aa412481d9245a57a2722c1ed1c8a3c147858dd12bd63762785cf0b1ce63a0c12495e89e173c2c06090729e17021458d80c1206d212641a88492ba617bc0ee4e45907e3914782d1471c1a03047664e45909239146e88dd90d520762722c83502962124ae985ef0c4639140ee81d9010a39ca722d07b20e21f0c83282bb1ecd076612481d88bcb391c1ed8287036e07040e18177050a07b494880ad043217947828e450d7612dc1ad8f0b221a0a8c8784f0b8c3e3ce4b038f35106611e441e8f0a9e7339cc6c98ecd1d6e3aac32297069e6b187cb038833107620f43ff8f0b2ae23f8a785d147206e442c70490ef0c8a0b44afb4e4581164c945f78e451a9a0a8c6aa4f058bca022c053805700b60f6c05685d7095a04dc2f48d6906be158c3f4d1b50775179604583db015a167c2f293250bce04da2f2c59d0116029c02b805b07b602b42eb8647250a1fa42b185e5026d391e1ed8287036e400a722c5d7096e0d7caf04dd382be48b44584dbb87b604da6d6c5c32b752c6e3548249163536ae3c9878f077d2e0e3548249010a2c6eaf4922d03b52c56277813686bf0d841af4b0f8f2e49ca585d6731d3522064408b0b1f9a07cc7dc4b0b840a07e48254ae3813a5dca4eec39d246526e6132893f013a5a7a4d9c003135713dca0a4939802a006c053895c926b24e44ba8269126924e613b8265127126a621983f6934f1cec98f453f873a14fa4cfc419163526760159432932f15dc9ec4815806a20524c9c21b1a4526362bc95be9317022c4d740b18aee02c24c4c5bd2971260e2bd95ae92fb1e6c7e7496d840a49ba491c5171245247e00d891e8dcb080437243f98c4a0fe24b4c21d15c525963c796fe92c31aacc0247ad8eaa1eb248ec3ef123925766e9800292b716ac58a49578072587a1abc21f06ad254e048973e92a3171c5c1494b8e0a5b5a3d1c5750f45251e2c09550928b0c8c4cf49438b3e5d024a0c6b72df924c62bc975e925b135cbe347ab8ae64cb20e2c4c90f55010e0e280428f0703bc3c149299356218a493c1192d75248e2ab90ba923f0064a6446e58d4e1b9248ed61b0005243e2b9937e921b0e74b1443f9806a0fe2484c5f50c021e4433f981b0ef524163e98b0a92073d840fc8e4291ff172c2e48410902b1894a0b814a86ab187c8ca40d986aa036490447099fde083472d46698e3244ba2e7c5f72fe516667238e51054e39122c3c61f2ba5134e7388ea304a638b21becfaf1fae094c77b4313885610a20aec61903ee065c8cc92812ba5042e35487de814b171cb554067a2fa460438b91828007029448b8067026a000c4d840b189a2519a052c979014a26c4052891700ce0b6c48b831324061f44033879f0b2602c448b8067125a270413686b481630e0c08a800d003e596407395ad06fa264a052c12b00cd01c637a839b0fc1019e48b84d300e2019c05880a5259625f2058c4d30b8a029426989bd0b0617ac261810b132e01c404f8015003602a426989bd07d602c4c1a8b0f12d625b479d410b80e226f4269899707d6006c00a964301b602a404f80b1161e46a44b540b18fb2265c304860312ea1c243748f4c814b04d4269406780e2134c033813512ad01c626989bd00ce265c0588ff301d2042c0ae89690b0e2584c1a8b0f15d625744ad8931123a10542628577014a0c9403894608b0f1e4c04f84d704ee126c40780c900d601b448e97db12b5057608589bd09a602c44cb85870e2a05744e0458791b626e45878aeb1312249c1928ae4821726f42698997021626dc58798351322409c4c3410b8946265a058c9bd09a6019c4cb800d003e006c00a80b11286042c4a5815d0946254a0aec9bd0c12180c3c7870d193d042e08592cb12a5042ec1a8947161e409c4a240b1927a00543018175003602c41ca83c3137a134c2c185d5132e1824052810b077607ac7828f0b04923cd4389878f303d042e4cb80a5072a0f0c26992cb002a180c0ba801b0162134c4cb86090e260efc0858f351e0a250411e824902ba480c4dc8f171e16249c13d912489a7134c4d8450ba7325eb2269c9bd00ce265c26986e7132e161c48b44d389aa182430686030bf6245c4b284cd13824f2449d44cd8f1e327a21bc61728010e2e2c2845c8627019c4b242038b8e439a07fc06b01fd) (ReplayFast.packedGroup 6 0x2b402c83db011a0424143408d8ad60504046805926b602b425894590b4e0f6c33c83bd0bca4c6233cc56b0282023402c935b015a12c4a2c85a707b611842f2c14f02120a122d3c0150036029a2b5c0ad00b212c4046856b0bca136c0e582f705f2169a2f2c05907b617a409b456b80b25a641ed80ad009e04dc27980768a47327c1dd44db85d20bac2d343518e0a5a64073410989ee04da02cc3db0712026c02c813725761714a0a85eb0b0204245118c25181603ac098882b26520384920410987b604dc2e285eb0b0215942a492bb00b25a6405685d701360d44b8d8523096e1f9c2db81092922136c07585e500da15aa2f2cc03270a301a2b5c3232ef9136e50f8a191442286c036866301c2136a1a8c3db00b228941ed83bf077a04dc2e285eb0b024aec02c8c35168a303407589db10564ca48d5830706a1076695c95c480b30f6c05681d900b204dc291c5c52e3101661ed8059026d11d614d836e885b172ca48405987b602b40ec8703050e05dc14287e7096e247404687052d32175c95d85c5282a039c2f591e70a9216044d780590b6e047408a94910776102c2f281cb085a1de4111868508ea15ac291831d0cf210bc8f74685a25a448c8939119206644c47ca87230c82520c0138e028bcb539c0d994ae83b30f6c1de83bf03b204dc95d85c50bd60d462a8854f022a1c14b4c80e706a2479c02c8301069a04a21a8d69906ba0d4418085e500b110462088edf22d611e48b946799c4203048be44b58bae154c25a85b68bdb072c143456ba2d63b7c0608e1a8a473b0476882b91de511d6891914b05724612208c411230211dc777441188ea11f477341d987b604dc2e285eb0b020f6ca0a83bd25760efc16f87052d3207641428287070606cc07387771f1507661ed85c50bd615342a49415257602340ec80ac866b137470b41d9877a04541df82df060e1c14b4c85d70712026c0738777067a09ec0d9929f03b21d1425b85b706a23e2a0ecc2590e6a12e43be85b106de0dcc1e4886910d621b433a888b102607642088c6f066a3132208cc7d15fa31720ecc4110eda2364640856b03b11046208833518e11046516968918a10cd626e97bc83b32d4c4738a36811b02b40ec87430e7e023423281dd8b96125a046c3db03b21d0c2f680ad07b607643a187390e7e0c6433c81dd05025a640ab808d0cb61c143428411066a0e0c1dd83bd2e2a16c48de98070a450cd605683db03b21d0c39c873f063219e40ee969902ae1c140738f8b05ae0b7c19a468587b60a0439f87430cb617e4342862b0a460a741c1835b045d0b5e471894705ae3d6415e8f988a471af442488830a460fcc51a45238a4628b2441d7891105221e60683f3184d220e62e8ca111062b02424d17122d211e476e46bd93fa5e2462e8ca1158213741f9806f21f60acc96646798d7a1dda18cd2bb026d023642480ad07b6076439f87430e720c6434786790d0a1ddc046431987b602b40ec873f0e861ce40ee82812d32055c424870507060c6426683b9193e1ddc19a964f0be317c487090e886330f6c05681d90e7e1d0c39c81dd0cb609641c48318909302b41ed81d9077a5c6c09b43198d7a0c6460b46bd83b21d0c1ed85ec86332abc63e8c81187e0c642ba91e083bb2474348867b0d0e1ddc04683bb077a5c542d8968100324c92046c91d011a029c992801308d60772046c0190116023423086bd03bb54e43088905077d07661ed828503b20e0c0ee47058022005c05341dd87b60eec1de81370e0a15242ce81dc8e0b02b41ed8287038207643828137077a0eec0db85d7023a048409285b70fce1f3c3e6888700b65f742f580a70962006400d82f3290a46b47ab47e59ee6378c07d906e8e0b0f6c1de80ad0b3e16ac2d9846d096e391405341d987b60a1c0db81c1050a4a4405687e50e0a07641dd8849045e189c1de83bb0236048c09b8887161e16b4b8a4b0f8bae564491c48498236048c2eb808b03d61aec35c89230b6d07663f2811b024607641ed828703820a1494880ad0bae2c541df8849028a022c1b0835b03c2029c40180570602347c587484987b62c5438287e5050e06dc1429699015a08bc3138e47026e046c091933d07b60a1c0db8285045e189c2eb85b7247213bc424891d264a108c00c84609c8f0f6c1df811b2d3202b41f785b108da11ac25a979f06de4a7458780d5026e477c0734b158fca046c1ed8287036e0a1405683b90fa22c54117836f1c8e119423586da9c8f046c09185d72f052c5604580a707b602b43f2812302361c1458a85ab1c8b016c09b4d1f836e070431485f1ad165a3a02dc05700b6221c2f84b158bae1f442db8555193d1c163f2811b024607641ed8287036e070414280ad0bae4d6c25b8647123a2c5470687e70e0a16dcbcf93410c4e18a4117808b17de60ecb4782a91a3d3836385928525292c569ad891d015a12dc3f2811b02460f6c14381b703820a142eb83bb077a1fa4af08b150fce08bcb3585b70c4e47c23f2c7e51a6b16bc2ce81288fcb0f6c09b83db050e070414292912d3202b42e285e5014e015c3f2854f0b06160469a83bb077a0c044438bef0c8e47b269ac5c507b61bbc142494791c60b5c15a82b91eb91f96b4c85c50bca029c02b805b07b60a1405685d70ac61bbc3f445f18fca12b42f545e5801e006400d921483bb)))) (q (q (ReplayFast.packedGroup 6 0x588a883c9530b6d11d6aaf847525b24952832d4b707f13f9e7079003032e45327f0ced122a2080483e4fd5a0ca091c7934f8b8282051c7c54f779eee42bc15990989f9715cc9ca4fc386462e52401c0030bae200a051c0a31f9607dc7e14fcb9faa3fe2200cfcb1f1a081c2004fcb85460a9c80c499f933e43ac7f382bd220d3e3672c8fcb041a3f827aecf8d05423d727c6d0f7056e3e324cfc99f1fea0ac48984fb7aaee3eda9e8d3b127a14f662a6854f0cb14f1674190bd278a3a9a829d0531d3e07f485b507b83e6082483a4e839d0641f41048e909fab028c0f88fd09f8741cc0f790b49f770fb41f784b900053ed67dd907b1f6a07c41058fc29f6b3f540ff8fb4a0f73eeca9d82112cfd41de35b8712a0db12e4830d41d29ba12ea82dd4fd02a93a3e18695889703001c96c4a5b8e96191c3a741d39702074c4f983a714b53a2ea988e8b1d9e07cc83d4e8b841207c47474e8383e621260f88ed08d7b1af47418e8b03e62122745ce8320ee08247454e83841608340fa8e828ec3183c3cb802105261d827eed0991fba081c8724b8183a628422f3c5e71701358e01c8d632a5a1eea7b8c1f31eea3e041538f7682a300e40d381509ecb08348244f639ec63d9483682b320b53d8e7b18f71054a41827b1c2bf054e3d8a9e8cf6f1ec208347205057a0ae3a3c1069092a7930afc76053bd83ea3bb29d8d3b103e608047bf53b19c8607d4727528da33617e42c6522983ca078c2fb92289fc74b7c33c4685a5de322c56346798d0a19e27edcfe303520bec4668fda9fc71e4c3dd87c1119a1544afd4fdb8f264dac1814fcd83de08147484fc7a7623f6a6adc6ab0e624a325c0cb811ab6084cb744d5b9cae07ec73e4d539cd607cc7e34d3b9f9a34ec66a4d3fa98e3f8c7af4d3b9a76081c6a982a31ab534ee69f82a31a753f36b198fcd1a4f349c1068d1c9f9b0a8c1098d52855f3f349de8f77055e42629dec2bb05463dd27e6cfcd2b7a3d4a9d8d05903f23a9a9c4d0db26ef084c753532d9cda3f6c0f98fc89a7b083469e53058576335297dc7091f994bd61068feea05340a497a82bd057e3d7a97acf95058e3fd2977c5f70bf24ef40f452cda14641bc0f98ec0835306a490f52cba762387295cc259018a02e478d529584b2561410382051ddd4a061f090daa4fb04541b6412f874a04ba939c06d13912b362758acd233d49be298869ea4d313ac39740ab809e563405552578c02495a92ec36724fa0db2928c9cf14f20ec45614abd94ea27341d88abc825f0274087812f25de4f4217fc2ff27bd29ee3c787ec938b271453d5233a5860ce2916c78b304620aa901c5c70afe4c328f8c5c7294547b6453919c9703179c7ea905503f23a8243cc26507264dda365c61d22e221e4365499f85460a9c80f441983ce53740f281190b6d0e7e20c899f17020e7c1d58a0c97032e044ff4add864e0c4456e51e7a3ce47b485082a31fb147b615e82a71f95479e8578fcd056242628f0c331290a1eea8e2d597278e4c8a8dad765020946a62bb88852652517421c5199809e12cc8b4517b8e2e58628b8c61d00620fd28b4c08b0155451e8a3839b073a27aa8a3cb53073228da892cc49013e28da88cc4b30a0543ee30c8197232943c6354824903b543be042817d03f22c6a874cc4d0971439e2bf840ea1c305145f7963ca177171c9a850b98afe158a855c5c7274941e617485629beb18b40db869a9bb3015c05342258c6608948cd4c978ada325a1a3ce051bb20d1c6fa504da7fa1b7431985f085ff1f343e8879b01e25ed43298171002203cc17f504b85ae16342f8503ba27241f4122903c9fe744e47f990f6a06f1c8c89650338f9a1f3c97a950c9fe70d1c83e4fe39fea0a947f34f35af263cd27ebc16706050c1632a83049f7f15fc7df4fcf87da000c2d3870309813efe7dc87710f713ee6315862926193ebe0598ec29f331e3c2c188a50c521f027aec2a51f352a2653f828b15113d5e2bd847e9e771dc49914f39a91e40f279ac8410c6e4c4a0abc03d02ad3c2e1cc838d14290936123824d20753b761398a788a6b14d43704ecb8a2e5c8210fc21f119d399e68a8d7b0a3635ba70bc71b0d4a11f436448a3830a385a1a7c21b069e560a427c7332b751bde3548e550e3e18fc42788a30ded395611b95f29c8f1454288921a9c8b06ec0ab4e178c8249a26ddc03b2f41349630c817f0c8219ba68fc42b00f931363238c4c98df014ca054c5188565f8a4cec4331339313628a85130c4e533a61dc735162b1aac3864b0f8e861f02516c6290ee9251e28a8517069a0a72471c04d049e057a46cc5492a95220e2e38496909307c4765477983da07d48cd8e408d7b1af43bc8e7d03fe3a5a3bcc2150402413235ecea120aa07f485c4685aefe59240f9906a8cf35dfc85545e78bce081410681f31f85179e2f28e6703de3a2a2f2c1f5040e39522b5c205041a349223ad2232f264c32200c2bd2eb10d4621a933a811b18bc7c940898bea17dc385405b89ce13ac61d40598e0a02b42eb83db00b24d6c256808d077e0eec3e88c9f0aaa1e5402d8089014e16dc045812508e9016e1ed813707b602341df805926b60eec64f8555015a179c08a805a811b023405685d700b212b46dd85e707b64d6c78284f7050a0454200838306a204a2200c5112eb504262888400811b) (ReplayFast.packedGroup 6 0x5e2463b850f17ad2fa65f482db2d752fa6639826916ad295652a826913e52f361198235046e3ce25bbc6b10d762b7e04781ea957f4a9c2db49ed873e59fa034c9ed00d204d452c49ed80d227b46174a0f8dc2533c8a849ed826a329c4d689b118ea0b6c2718ca922961e3c284949515be24845b88bb31576605c457425b84b62e8a444c50518c6135c8a5425b87420c5cb724133979a2fa2034cc2f026601a452f95c313da04dc89c827709c65dac85e914b10d601642f4888b26523ccc12d8a63064e222488989cf037e5f0c707425b84ee42f489c83bb0f1e0a1c19797db0f8228d40e1825a93db283c55f838d13d92afe13b90bd026e171489c80591e662afc51e95f92d1e4a94b354abfa27209dc85e83bb026e160c3c78287065e5f6c3e096e90386383a034c06917f2043c9888b7680d35d3c89c8abf04ee42f402c80691e652afe13b94f88267289409b8abf05b630b4bc28132980747cc281914a826717146018c0d178a043c0998b44980744e42c092a50bd6000c261897718622f14610878f01d6043c231809f288e59447998a6900b2453438f90bc957f2ef4bbc810f182604dc2e28abf180604cc59e4abfa54a2afc6084c2fadae5d525e0d62b148129865308bc1305230babaac3bd22725d549ba8a24aeab4dd4ba08c34add301b45144bddadd230641c78bdc94c32884530839114252f061ce83a917815d061d4839d17895ba61ce83a917795b5e09a96d72dd242f4653973f9da2030c05a80bf22963ccc7078509263e114c8a9871f22995a6e88990032d36064cb008e0eadd30964b7457219da208b485e80b5017e3ccc4c58e0ea99f329ca678c74a44b489472a56d7877a5b5a94dc5f925355c6635c87d6a21b07b41424fe99d6e3fa4109910cae0f14b491b52f5840a4bd2b7fc5f92fd15bf661686c3182d5ba60e99460adcf09a41d59460adcb444c1ec9138a63b045c0108461263946ce1d791b2adaf074c89c56bb994a09a45b756ab80da01ac54748ed88c223b2573c37f15cd5a9e13e83e4ab7f0284adf569f8d8e383a7ebc79d1fad274e4e9839b13c53ce68a98f391e6559ceb398a0896bf027404f8b5e9e2b379c0598f1491d3001c474526f8ec649bab4ac1e10e2559fe1dd913896f309dc1328b78a91702dcbbe48e988d252423d3c8e90f4d0986130948aa9a759fc41648eda9a60db21cbc397249223b2b47cbc92eba28a25baca9516e94f3632293cca4f705f493d552b8b5654aa4a1c5b3128545ee309917a8bcb08342f249a98c2e26a2a1fc79b303945c60c5943ea1f700a487d496d88fa45c24adc61912d9247e007891e8dff16944ad45758dfe1bec38180030c2103e62ba80f8991f009464740af8ba202ba3d1c4e90f455a2e1cd9790917b062c45e455d8f221572478c56d11e154ae2cf952aa07f05dc81f568389d25f124a1c5ab1285129626584a48a4f18dc29356818c5e5fbaafcc2772fc13fb62688fec93eb09dc4fa55f380c603f2af2d5f314cd4dd69ba95f916fd27969b789e4860b57943ce8304acff2244adf5679816a36f2b39c39313f159ae4f680a11471598652f9689196559668eb891aa8070284a01565796c259264fb80a1148d591603684d1019558f65c68a62ac53219cb11c31b2e7958861928aacac3f42fc05a8f36ab7f118cadf561b98ba548c63e47c984ee1f22a0fc3ed07de507a9f1d35127c54ba61c792e8ac330fec24a55f3971a3002af5c2e92fa5579623083690c21575697293aba75627e26d6c78f0b0656cc6d655c39e1627e2ae0c0eb06364acaadfc4c5280527964f28397072627eaa61d4c305953b761328edcab7b58845bb4ba180d601b45548aeb1741552e03583250209254628889510b8e4fee23093faa6eb0e6caa54bfb905e0f342a2853b26e92f9e5fd8b390dda2f9aad7c5112f1648e2ac5c4bb000515a691b86dc894315a426284a0a9fb170ca7e558987e64502abcc6e72b6d55de1a582370fbd1f261ce87c8aabb24fc59252af83f63bba253c39b2fa901c61cd86f500e2129cae14267a7564abc133555189de1df2aa5c391166d541ea838562a4c31ef493087c093cb282c1cd89e4aa771b64af2553987e628ca54ac27715290f1689c83c5222554c62e1951f89de4e92a40c3112eca5202343c27b0d0d544e31f98029f9f0fbc7e751cf8026002c03b91ce879f18041e7550da63252224fac26513e92b3e96085ad2a310f3e303870c84cf099c1c983ce8d0f1b54343874e90f309942bc8327072603b43c283d110f22b3c435932905665202a7ec4fd2ea9539e03684d101912c4e1cb8b12a73721ac2a2939aa9bf41948b548898cca2b542a29682904b209444454638a82518aa67c6c30595532613e8a04a98f3a9c71e80bd1dcd530e3618c9ca973204c06554b78f1e56ccb2253a1863e4e82a47d3293011520e2d885b306d5277ec0489df062951f63dd878d0ef52cce2748b32887b10f4bb454678c8e1f02a32d699289d40ce8199660a8c342f41ed913891a713a4469545da9be1d9a29ecae9114e1d9c29e853b26b151662d085b1092550ee13893bea86718b431b87bea83f1304001406595aa15140325417aa26467a8dcd1b92b8950161928b16a7bf08c4113978b2dcd4e564a9835ea5b30bdc17c8fb09f7317042bd91ad1f72471292ad255192a1bb45bf52558dd6)) (q (ReplayFast.packedGroup 6 0x23448a9428f850a07b40bb9141115e400c0a58833107a238c4f9415f826a5e5460185c5022a520c147812902be3cccb4c84ad2576039a0afcc0308da0fbc167828503da026c1ae816502be5a34c094047826a0a140f682cf03a6444c2e28115067e35a46b580591e660d7417c804686bb268c50c4187821604d41278135050a07b416781d3030d011e2db835f06ba41f487b80470546400a023c1ed02ee06d40d182231c1e40f48a88047048e374a17cc28503da300c02c81651e660b3c0e985c51ad235ac0af9223141e4534a2a8e0f039610d417c82f7229617a42548562941f18ac9e3812882bf0a140bb9141115e400c0af89f3a07a56c40d68132915f06d40db813282bf07b40a58833107a057a129c31d23dd057e026825302bd059616781d3222605dc002804501e60594212903d00c2070c0da914d20064f0c41f88350296450415e93eb22a9093e034810b049e17144a188af13db4a944e6c0ad06923cca4a1c3bf22722d1c4ff89e9075a289a457cc0300d2042c2e281151ad235ac3e885b7115e1e263e88788915f08e419b8fc32225093e2e281151ad235ac19487d10b6e093c9528943272a0dbc0c18889a9121a544b28471002e49fa127c5c51ad235ac08a83290fa216dc601824f0f131fbca2484ab0a9e17aa127cc0306520f0c2e28d69049d094e12991530956096a194c3c3077e279489c424f830608e6a0a8dab12b1060e1e1818283a706fc0d981c10356383c801914d207a1864320927a830f0c6c889418386362d0a0b7d5d11e65042e034810b026e061c11c816f11b60ecc89c83e5065a074c1d881ce82df061c11c818322720f94127833102dd093e0cc83ab039f2d5c16d8b6e8307061c11c90bd07120f64b72824f02de1a440c18bcd20fa027479980ad1316558c04581cf043a041a0b7c7890d1e16140b78f332d3202b4b5e94cc849f0c340cc4239a17a27cc13189cd162227cc85e824f227208fc11c82411e71093e5038389061a5b9211dcf33095a452a0c3c13704b209fc1f194610f12444c0c3823b11b64afc55e824f04ab0ec40e9424f8652295a11dc8af07620eac5da92c30331061e18f8a74830312cc675410b80d204dc507810b217a29545f492c303020cc41f283b3030e3ccc11d8bcd20fa262c92d821d2e4108eeb9f8b6c830f42f40c3823b179a090c81e907d2d4a454a0c3c3312226060e1868b2083034b0c85e8a550f1216140b78f332d325af4707818122720f9455e832d0306585481e418187120eccb729615205a2ae453a96e714fd05be96190bd02de44e41f2832d049d05be6b48d6b07120eccb72970b207a08ec0c08a748217042c5078d6b04b209e41f194610f12444c20e816f2d325af47078889157a061c0cf903d252245320b7c3db07c6444c12c9461141e09e4799816f063e2af2127c9ed04aa093c9bd49ed93e654845b9416f91b61f440b7903d049e0b4c5904889822a5ad49f687d10a9e4d6c37f810926911e2603e8e0f00d62a8212dd2a7229504cea56914c821714148a5810b18e6132c643410b8a0a452c271888880d301a408581370b8a4d344f682cf145e1e24099825b282a2bac27b807d1c1e01b40358ba115362a745228a8284b704dc4f68a2f0f12096c0994a45ac161504bd94a3b81d60b6c19397291901096e1de913917ba0e741cc82db16f904ce2e2934d02662bac12d41338b8a4d3407594f9182a2f0c605813309ba13dc8a547898b8a4d3460983bd22722f0451d84f70f1128ee9a6914709ba452a517c9ed026e17149a6971b015a3ccc1a4878914562bac03e8e0f013a50b2515c09d013e2d8416d8b548f131e24575807d1c1e218e03592728f1302b47999649064e444c3c480a113d601b4707807d037e42f405a8ed08f1327bc515826500da42f4bf18e0e869353b450e80a113d104ce60a8c0b0266307a12dc07d2d56383a0e9cc7705b632aa0cccba305b62ec2099c4150949042e12d8069148a28bc09a879f0e2a074c89c83c1257e0cb4889946107b606640bb89e10d2215fc8a6886322820d24085813286932d5c61c809d295a5194799410b821e185c1f38a3b06921f2c09f946b2c1620a441887870f12217c47e940102160d2a51dcc9b07e63152517c1351476074c89c83c1257e0cb4517911328c20f6c0cc84dd13c2452c2bf89291499291609a825b03a629645eb810f28c230bcb168cab16de20a441887cb10be23f4abb425b826a01a412d8a450e2a54748e780ad0a023ccc8a591e10d2209fc5af874ca3c301f405d8e0ea39f3f3c3c787032936566c3e687cf07120f641ed94612dca066434891cf23c25234ad1857f2f95066603e8e0f03322a860368aa0aa3b1e3c97392bf0d1e161449083d907c64534c0b950b217a40f487b818515112916034825b148a28ec3c788af0d220cc4490827f291a568c517857f1f3a2936ac48a4c84b704d40348a5917ae547412d8ca8aa3b1c54bda8703015a2d7c799425b85b6096a522d7b50e0627cc52280ad2a3922be4e6806b1c1e273450389f32c2222baa8ec0a11e652fde5c68bf6a5d3043c97454f985b65deaa67ca3d2a72293a609ca27141a0ef44f483a722712d0e19b91129127224c6094b3d967a0b6c5a153119e664a9e05b8ed097e303842b6951c97af2f5c16d8bf0a3e7290452983f3146d318eb00903c985f) (q (ReplayFast.packedGroup 6 0x8e60b28235849a42f20b2c23902ca5fe48a082391da2093c0b28741229608d439f914d02de00c42178617016e0fd4799887d2ba20be4406907d200607e404c4165849e1c5411c8ed1008e176c8a8826122961cec28091530d4a0be4801821304d6450401d93eb00fa513ca2a827b04fe06fc0b28aef222652d456e42f9836a01f2135ced128fe05dc03e4261846a130c02382610e8a02dc27384d51e6630dc02c8703169244e462083b1145109860e1807c849f08e476880470bb614248a5823500b508e67688e0f0472093c8a8874103a5093e38a8e0f0182452c3a1873b22a64534707824f2282488c8018fe70426177a127c6a50c2611f4621887b11961b12120c1ed0dc105be042808302de41f211dc0c11c1d08e67078ed1008e176c28481d2846b11e423b91512ff245020cec47908fa452c0c9c4492281061e8a990ef2079060e70790031fce05f4313933f2079042e8a991991e6501a616993c2808f042c02385c500d2060c9a681870326093c85e4193826a0a020c3c10b008e17140348183269a01f47078187047242f20c3c1ed0b8a4d3403e8e0f0e2a061c3a087350e7e088c8a59153229a3b448018fe706a1061e13e85c5269a01f438a833f22a2061c11a907d033a383c8018fe703261d0c8899415067908d670782171fce3b443a181d38182452a0c3d1510b8a4d3403e8e0f0e2a0cfc0c3907d045e06769118ed10dca45020c3d15103da17149a68115042e400c76881290c3e161c41c883b10f61ffc0c3914d18864504c0992bb0e760be20c3d1510e861ce4507914b082255c48a9418383060a0c85e813504d5060e2e28115030642f40e9907d04c2061c182807d1c1e35a46b592370db65bb48a694ad033a29c41348aa2830f171411d8187254a02b479982350481061e11d807d030e383a130c1d3030608b2120c27714ed08ee1e1826083a7060c85e85c503a60c1411d824122710c162e2813513d9090603e8e0f01720314a168f332296090488c9152847735a46b5939506be4a9403e8e0f0172031411d41d3830642f40e9824f80fa09367078239817e3b420e9c5c5022a35a46b592a5272a27d489c815f073a2de20c3c2772d71060e09a8286808f042c03480470b8a074c0c18187026a273457784f70bd61534a1582390dc618ccac04239926e41843a541878306074c2e2934d022a35a46b58187253e46bc89c824d047204a4ac0970d2a4d061e0c181d3217a3a0cbbb418383a642f40c1813506ba27320c1c1d3217a17149a681151ad235ac0c19139078a09341948aeb030e1b54b5b9155238a27f4132839d2d422df20c3d139217a171408a833f1ad235ac8a8824f0bd213dc0568f33047e061c0019795022a077c4a985b70fa60d94118814d029e4a74182424f95d65e5495d891d0d0e296c3bb890511d90936b8d815e83070f0c0f690bd0b8a4d340bb8d691ad6093436a86cf06c241f40c183bf1da2093c2f484f70e661cf496c80ad22a6453481e941b1e65060e46d8fcf0fa25e7c9a98857282a060a1b0c5c51ad235ac9ca835d89ee0a3e768824f8186452a126cd691ad608b42e2811506c2077c0f09395100613dc95d94150bd61a1c3a58a5b0a9e1ddc87041d38b8a4d3408a827b04fe093c0e9824d22a21d0435686e32576505431784a8849b2bbc126825ba0fa0804768424d95de35a46b591af01163b447998213049a0d72127c27b0b8a4d3408a81d32272093c8a887410e6a1cfc35686e32296470c8a68631228e10bc8a0424fa2720454127907d06da1f448a3823903f60932127d1391ad235ac8d78927228e3b4411c8213049b400c91188ae84732b4c1cc89d283a709ec2e2934d0e2a0cfc6b48d6b00b24a7c799907d03a645443a0825a83a7074c0fd9003036a06dc0d192231c1e453481e94ad0c2647e20e9c08702ee2b4c8008247109640f441b81af034606b48a690031c1e184cae94187a0fa07b435f88b10452212c0d281bb03721fe481e914d116a383a0afc7d12e8d011e0858135008e42f4034810b0b8a057c95280ad1e660d244fa818711b65f6c51d8a94830f171495280ad1e660d244fa81151ad235ac19487d10b6e254c1b788891455057e02390bd126a01a408585c5022a35a46b58c0302be061c12697950472074c2c18793065e1ef43e086290cfe11842db836b08d64b5a126c8db180624d42e281151ad235ac1c4824f0b0650543c9832f0f7a1f04314867f049a3ccc20184ad2e1d093631481151ad235ac14785b706be1f54230907d0e16050c1268932851f04546b5846b08da54ac8a986db0486454438d8b40849f2dd40e98a1913d228844698a26830f236c85e8b7913ea0c6cb449113065e2dd20afcc03008e42f4034810b0b8a04546b48d6b030e250c3e885b70f12057c0e9823993d209a451041d3912609a459e4187980601a408585c5022a35a46b583290fa216dc3c4818302bf171411c40478216171409a818713da061c034810b026a0a140f6824f059e074c46d85c5022a35a46b5804722725e540af85b70fa61f541478f330b4e5a64a2788d1229a238ca5689a3981e2862471d11324464fac80182bd22a92346a428fb9235a12a6b3e9154851f300c14281ed059e074c46d81151ad235ac04d835d02ca0a3c9118a0f28aa5bb4801914d1c1e072c8a890fb02ce20ec38587ff05f3) (ReplayFast.packedGroup 6 0x14e11a817322a63b4402990bc82e701140b08633046a00e40238ed109164504018848d090a42f42398d691ad605cc83e821d02aa06e4126835f2cce583a0b9c085244a02620b0c045008e56048018ed1091645040188235217a11cc0b9914d02c2256a0b9c045008e5604768848b228200c411a90bd08e6114c0b981619072202c1944045a17a0114147410b90824502022d1510336453430990bd0e4a042c11a804708e63b44106804522a60be481e81850c8205e483e8053a332583a022d151008e08d4085819b1da206c485e820d229a1c9423986a50c7e45ec463883d108e227c029903d030a08f4451953f279a0584799907d093a01148b440538072014c0d38078836308d485e826b0325066e08586c704690646229819a821742f4085828e82f31a9c11993a72add042e8a890bd2006081c02384731da208c4017810b207a06c48a687250322256c88d88390d4a1a9c405915320fa026404091fa821700bc85e82070c3e08d4023847302f20d54419883b108e1ffcae3810a836306c411a410b816a55fc085907c84c3472c386424f86be599a04ad4ad17fe2cbc04a424da17a0f141f28aee84772cd47414237888e488a0cdc737049d061e173913882db5af4799405b89c2016a04ac7172bdd011e768809502da45040cd8631030e11248a5804706c20982023c16d2282066c3188ed12006011c0f681f920fa1ac4371404782da45040c395a7229a3b4404a84492296066c01d804704c21864768802f02de08dc4048837232a06540bf911318de40f211bc4e10131061e7688e0f049a05b48a081870336088c8eb41879da2383c0cd824d20063b4470782370182061c8a54237a006383c0fc907d2ba206760598f32833705b48a0809508563b448a8819b089200ecad3819d229608dc13081b5108100b604286a71f361b240169212846f45348a8914b0e463b448018213046e40f411d82310e9e2bea11dc0b71e6606b4b5e423782fe349446f9606833745447688e0f049a05b48a08ed1012a066c31c804111fe383c21580470bb635a46b582372296111c8a686132f863ccc4d391530e2e08e483e88bd207a068c4204239842e022c8d7423784763b420cdce0f049a400c1098e0f0856011c2ed823b2296111c8a68fe701663ccc4d391530e2e4cea0b6c0951da208e40b68039060a42f4135915106a2025411c842b02da0c1476890bd04d645442218453229a185c261803107ce011c2ed845120fa04f4042835d0b7a02d479982ed22a61c7c11b86a90c7e395437b884b1182482c45c95f10cd60fdc3c3819b0eca5442228c03917bd110e14790bc84d710ac0ce861d12da083443d80c306ba02d4465914b010a3ccc135907c860b05b411c830522a2105e319836184463712182c16d047202542158ed1033a0c148a58453229a5ff44b6887b1196187402385db06ba45ec0419153134e3cca182c30503da08046e2907d0bee4a0c05b8f32860b25b443d88cb0c3a0d74ab880850106454c83e8f33042e50720b6c2391da2025421580470bb6400c312830522a205b485e80c32296114c8a6895b032220ec45080b52be23ccc8a982ed8e664c7a0b6ced1012a08e41829151200605b40fc907d2ba23ccc05b914b0e8246820b6ced1012a08e4182915102de400c312842b008e176c1ae847722961d04221845308a214148a691a120fa0d848a9863f082e35a46b5804f08d605dc0ca817f222640f491e816d05da1952235c6a91ad235ac0a58833107a211ca9f81db207a092c0d6923d2c2a44e417b8654882f454c354862502723b4401883e71e661304949859f0b66212c094920b1172036c1fb876911dd0d864d396011e6640f40bf88c51066052a1aec031241a0fd2182d003006210ac0ce896d042621f440680990102020c4d78f3284d7114c8cc914d22f6454a11cced11c1e093404a823904d60c143a096ae860b088c182426b8472383c7688031012a10ac8a8861d08fa25b443d887d1186203413581ed040241f490e903d060a0d748a6818b0c8202cc3378f330e2e50748a9435d8e8606dc141430587e259ec22d426b808e176c05980991e660304042914b20fa269c02c921d042e454c89c903d04a22b2a11cce0f1da20254215900304724544060914b0e8209040c3c16f008e176c0c3914d21f620cc42380b31e66269cae8915320fa016435491390496076a0c3c741008e176c3138fff20fa02cc2828f3309664a440c34239a006383c23e8213102a3f9c0be903d02cb02cc9488f32812b3b440b290bd047202548a0803b04d5025611c8165217a3b44182809486a307b496f4305807209ae05a818da89e3cca04ac30504d63b4411c8165217a56040b988331072211c40580c322961ccc8a980b51e660d4404a8e5503190d460188329816a3ccc04c8085031b262c83e4173a006052c4ad8177031a05e48a69113207a189c0b9864d0d3a0b843d9933084d73b4411c816504d6452c1828329217a011c2ed85012c1e00e40279563037a01e2194c30504d63b440b2823900c6011c801823122a211f485e820d15e215bc38a914b0c3a176c28080b528e2127479988ab0966558c44291530cb61a9470b843b2236231c20b82630df10c16135914b008e176c28442f9834e57fa127c647049d09ae768816504c3030c85e424f837a4b6a126c0bf2179)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x488424c410baaa21534ac840dd8f260cca022c0a9008a490a066c5550b5a1faa055c26d12e9020632c94e080f3027c250404d809a364c05a8dae808f175c04584b1008e37642928562809b02e405f8e30808f175c256835f2475011602b80a8806b10ac281402588561032000c045009a000401282230e6a18cc92f4025809a0114000804708e6400c012817700f2383cb00903d02fe45348ec842b08a6113c8a59141010200d431283f520fa21f44068ed1013307e40bc4079a0061aac39a806302fa3f9c0c1903d0c8e4a441304025a00600040268045008e11cc0128e0f00f2452c040907d1da200bc0fc8179101220dc8ca814b0c3245048a681c3089e4762040c001008a5744988407980020134022804708e635a46b5848b091a4504768802d20fa07e40bc9541029500b635587350432233c20c87d101121b72012c02522960304768402580c6400c000804708e6122c8a08ed10c4a009483e81f902f25504ae9402580023b4402295d130663cca000c045008e11cc8a88025229a184c768800100f205dc0408e0f0132452c24a87230c724814b4e882103da00b483e4099809a01140408e0f2c0240f4000807902ee011c8a88ed108e61cec04c80ab1e6641f404182470402589c426880b240e00c40c9807c80f300040238045009a4544012914d1da2184c23980811c1e58040da8039207a1904066914b092a1c8c31c92052d3a07b483e86a724b21b2479988c9009e230403c842b0cdd0336b00903d036a1cec04c8f33015641f4353820124b102ae10b8282813312cc05540819da2074c768819d26b60132000c025229a0134022900300023f9c0bf8c628003011c022804d22a200948a68ed1005e084c2399607106620e441e880b013200040418f3326b6452c0608e0f2c02013ca1c8059207a502c89c93c305a6444a012d151009a011402387390c8e3b4406680811bea0584022804d02ee18b409c907d0c8e1ce46fa842b008e11cc01292071012482c4b6810a81030334022804d2d3605dc39c8080819b011c022804d1da2191c39c9151019a400c31681b71bea04e483e80dd02c3383c0c8844f092903760238473004a037440492068273085c35b905a81bb10ac905896d01824504223914a819b011c022804d1da2191c39c915108e6084c01796071072202c0bc809920fa020c6758f33096642ac8a58495018256d47074095838202061f18286809b01140238473012a013420b8e0f01024534066903d1da202cc79995d12f0e26748a0848b03a503360228095009a105c707822303463b44060817322950206022809529f6013604a8045200602040268f332ba2563a026d00301ba45340b0903d02fe04e404a9153008a011c239804d2bda20fc43b8ed102de00bcc1980b72296122c8a083e707f203343fb4161a0060204ac7900302c2025402295d11e663b44c1981ad02e602dc8a541738e820a0a06ec08120060374ac74081a006011c2398173229a1864040907d030a40f40bf8ed1030f05e4aa095cc830b02540c28e0f22a61aa40b08045008e11cc0d68a6b032a444c768816f02f2201c423929303b63ccc12581872c290616023847321f620e440581848103400c0b98161012a400c8a68619008a011c23981071da2003c0038081005e02644048837232a3f9c0ca940b222505ce8018161012a011439f80dd02e605dc1414173a0fa454c53581c3035e383c81e90ef1da1037602280950e7e400c0b086b1261d033628c80cd01ba60547cd4161812a454c022804708e607b410c86d71da241f40b786a902f220244038837108e076c949978704963ccc89c9291229a1864ae68177032a49c48894095808a058404a81ed2afa45440b69002812b05840f6915322a205cc12d8e0f22a201140238473243a40f40c6914d0c26062c04a8ed10362066c0ce41b18912074a0cdc0451ad235ac11c418dacf601120b9d00322a205840b6c2131da102567078095228105868a99151008a011c2398161229a45ec46388c9108e482c0b9818d1c1e05b481e819b20fa43c40428ed0833706d4b4e82170c6e18e48aa9141249e5e5c7cd416d807206d490e907d252605b20c6c17322a6011c239917b1196202c464920b1182231c41e80451ad235ac5ff9141031a40f40c59171116a57b48a5978704a23ccc2418489042e093c89c418d808a011c239921d20fa3b440428025013105ce0b99152830b3b440bcc02f24d905ce023847322f6232441b900321f6383c465880b1182231c41e87170d4a05cc81e817f1a4a57b40a5842b1e664504027945482e7400c87d8e0f008a011c23981ad2c223b44017911b0132065404191131e660b84b2a94ae82c345440b0969f008a3b448a9804708e600940b981b7042e487a0b0d15122a60114023847320063b44017816102e741f40428099100e211c94996271e664a44bc34161808e01148a881611c1e3b440e181791e6602dc0b941798386013c8b497c100f905ce8a5845300f905962e591ae82c3400c30f91531da205940b0903c82cb01140be95d3106620f4af495ed04a23ccc02c913882c30594022405383da2582022c4431da242f4b07804500a607b411d90bc80a701140b082350072011c768848b228200c485e847302e6454c0c8914d0c2e014c83e808501320d74404842b0ff20be481e88a30319) (ReplayFast.packedGroup 6 0x170c20281210f9a3d5a3c4c0eb063601b42bb93932e791b6e0368577064e25d2202c5d5257615ec08e81210212120c879425386e64704129838313fe28d2129d1c103ca094c20282770e2a0e1c46d833710f510168e089f518c107968e087890db607946048a21135e307457287f71fda0c1c615865b0b0652320f2c6db080a0792449cae525fa3fb2202d1c1282a13bc46941e58baa224c44b857b023a04848799323090610140f248978f121b6c44984ef238222bc45183270eee5acc8988ef3066e0cf43cd889700da389c25894ab037e3d3c05a90de915f236c3bb96b3066e469c89848938db61e248e0971d257604842a7889700da224c4518327257622bc3bb8ef31c4e44c48c280c300fa06fc86f48938706224c507489798ae28c462588972fa224da36dd3370aca048427e92bb0f125c6cc1a91c10db6269c07589d300da27cc4638c1f183603843b6982b1f46394c2c5948a93a703ac6058c05180e027c070876d30560c8c7d18e530b160304bbe49a7943a286450f84d1134d1b6e8e08789306a13f499b854f2e360dcc5078a2b145e01b436d825913a612c4a5594c7148b02d40618f42945f094c96788e7165528ae3c4983509fa5c6c8e093370a9e283c95d85c3063628d40369757070e1ddc4fe85b108d21b5c71391310fd61c4403e81bf037208aa507c8db066e469c0568ec1224602dc79549f3813e134470e8f43096252aa36dc06d10761b6c5f1809f09a2126c4f949ff98ba5d745e9493798964d5c5e747898f1250542779835238230b4469ca5f18b2243464647898f1232bcb308c2c91832c7c4604789824213f48e088d30f1230d41b9873d19691e2609084fd257627fc036893709fa4aec1b9873d0f12298a4ffd1c113e9234e95d837307060b2c4698a67186a32d4630826d00da1b6a469c9f500da234c49bc9371449234e18d88d293eb303451a968918b927ce40794e693db30c461087f71449274e70e8da1018637ca4e6c2690dda4e02439c87301f926beac8854d23b613bc95d85c308ca47044d4d6992921269e0708fa2931701b42748e1c92eb13a4b9e88e50cc6518c435496da8aa124a4b0c05523b5256e414885f15ad250ebeb8b44926f03ac61885790646309cb3e8777305603842c58e5129163e82449c4ef0b8a224a464d7b123ee2322486c31b15c901e65318c5d18fa324403c8ca09127047444948df8fb2237c18d887c91bf1f2c1c888de91df298452f8bf9021e5702471d63d17f9237e18d882e91a7234c1ce80eb2566165c41748d394a25a4c070941291a3014402a91de91973f8c440482fa7220f349cd882e9193135c95e48c78646307a462c09f13fd230646096051731230e4618c348f630ea43d848c3ae822892460c90d11812006274866300da20049a348c1ac1227fa45ec0b31d71224e2ea84652a3e14d43558893246d22ee274806d050a37b245cc31b301d22c61ac9106915f1d8c99196b28faf17fc30087d691472fdc52e489f83da0e1a449c5530ef91f6e44992cf07221f2c51f8a49079a1ba43ed8866912728545f2839d2ec24b52444d44313f121f613b83d310ce47d450a80eb073a128cadb95c5162e2f94373809b23924742175c2eb20f121ee14290b0909b0c9c331806d09d24442425c79f13fa2944070943c8f4f0c742bc879f10965d7452f89fd14a2038413b93870a8a1e9a425cbf9142a2fb4075827701c24e1a41dc0eb25d120ce23494fc8ff35e3c51247f786462b923d8c3a713d11e266508769873a0c6c07095c10b2e2fea3b2c0bd0186361239ec31d0e7a299cbae8c008e7b4d84b448a148e6f030471646f9944a582c5e246f780d65e92372c06d1b651b6e2bc832701d646d2364c39923751aa63548db48d8b302c26e8c148d5336940bf8da28d331a647a080c11c751a6605d80b31dc9169e2d38e87017638aa2d3c0b301823c32176c2ed0b4d19ce2fa86728d0f03849f846738bfe1b8a015c02b135119ae244950c8cab14543e687ed0c3f17643f381828bbf035c14b45a7a2863824219913a8b0f00e4922456f80aa115a2b0c5cb278114961f683ef2b151406ae8941f0d6205149a98c9f2cc912c60078b00895b172c9da44a99c923b1428d8ece81034d4c04044a180160074073449d8ae64cba244c62f2b5511e67fd8ec903f241d202fc05f2c610d863aa96c280bf1934b06805f06c1074e0f681e683031cdc0c0404d809a074a23ac56117b111ae219867317fd114e83995991d8d114621585088303191c0c0444380a24bb21fcc06f18190fde2d0924a87eb1684a2d43c58b46525a1b0c05d0d310ca6316923e860b0af48a442f98c720104922827b158d0bbe0368a9a85db0bb489e84351c0d0bb621784311c150b4e7ea902e851f09ac7ef82a51eb109ae15182bb1f0d098632086190cda237cae6425b82121dea128cf311c62084c77c424f84263b0a126c5110afe0bbc3e0424ba38645e43f7424795c627e20cbc619032e58ec87d417d82fa40e211ec511217108ee8a28ff904263b1a11cc6b728d908d6a618c70846715ec23a41e5a94204220e9cf151d2d06c63d88562833b1dbc956419b92a64e5456f4195aa4e1c420c9c6010c9e5efa0c8c1ed03c9063648f944d03d5061648487ba83070d7c4a0417992fa22ea0b9c6470c5a1a720b7c32f28ad058694e83008273)) (q (ReplayFast.packedGroup 6 0x1366231849b288e219c3e8974f079111ee6388c690ada126c40d9334879731c49ab8bda863b171495280f703ca0dcc52f8a3f149209dc18d824d04a70e0c4fc8f0b01420f2a126c1e500f2160c51f80f714be1714013811d0f1e17540fdc47b059503de2e2802700f24d340fd85832e3603da0fdc0272e36000c2e2934d00f20484a0a84c30b061e3c0f285d506e607ec2888fbf21e64c8cb75898324461dbc00280070016002434185752e2e011481987c1099a4c041c483070ed209341298ae31dba52a41e4810f10ce126c5f24253949227e443189cf01421aa20fdc1e5004e50542e2934d2e36130c2c1878f06360c74402825303f6224c6424253989e15b4129431d947e31a44498c3e80f301e42e2802703ca175428892bb0af6047409084d90c02181c3ca87cd0fd616dc255952b000e21842994079863a30c403c831d004e150c46d8383066e2e541428b752161150e5318bfd26ae328218ec0790eee009c0f2854311b60e0c19b86e1063a59f47e18aef2dfa44aa18ec7770bb60c743e488288a8701e40f28543182e2894bd38c268a870dcc3d340798b8a009c0f2971b269a01e43bb8543066e1f6cb3e887a8fb71ddc2ed87db10530c740f28c710eda44c22a1c0272e361ddc0f288db015a150cb3e8896904b27b46064543ae3617149a68543100a03ac9c28c850fee313a402ca350ff32bf452845438a8628fa3edd1a70f931ddc16d89fd22610c2618494e4887b3a9c21e90da8e7b0e3cbe6407998ba01b403c46f9ab06092a36dd28907a5150e61f8c7d182e3ff45ed4027826a009a252d36d1f3a1d3a23dc28504e21c5404b96a919b648dcaef44059ae235f423e8cf8872f027c9f3880f012e46fa137c577104a5e320fdc577072d03de5128c0d18422b944498793172d009e202802704de50540f280f703f60e0c61a86f9118628945e284a50a8a14ec3e58ae92c5a043c279881b1052303442f8bea83f72bbc37096fd2e5903de01380f703f60e0caf241fb83ca1b84165972f196503de013826f282a07941b980f7098623bc46f806d063621f43ed87c909e628d207bc5830b8a048408e941503ca0e0c07b85112c863cecb2c96d303ca1b842ea82cb012e3bbc7368da10d8607ec0368e9118b213cc45840f783ca0e0c37081210596025c7298eef01c2530a013c47b186a5794137941509ee17149a68121023a07942ea8383004e1444b2c88b101ee278c57c890d1605009e013826e88f711ec137941509ee150c252c6f9144a30845e285410949150e137941509ee17149a68121023a07942ea838315de025c67c88b11d22150cb2c89832dd639b4002800703de07ec05497450e823bba2a1cc270db6303223dc26f0b8a4d3409081e508f6150c99196432dd61dbc9118009053a1cf23c4d6791b411da691189e10d2209ec0e480f52b961ebc7d8473da6ea0ef464c454384de160c1b985428d8b386c6d0847d1c45150e35087cb0a8639744f08bad0636280ca1b8b9e8a872e342a146a197a62bf45f6454390c628d49d78a5088f7505427b85c5024204740f285d50706009c288965911620b2c07bc09704da3f1c7368e910e824aba013c79f09ee4d340f285d50596025c1368cf91ca63a9c45887410e861cec7488eef1dd63bc40fd863f1cda55f49118da11dbe03ec03580f700da11ec01392c9189d10f623e90c6880b07942028c712576130c1b98c17190228fc18d839d01d64acc1e6859710ce20bc9f3806d18d213cc61f440586e6079460b8c810ed228fa1cbc5bf01c20fcc9c5933484df04d40f2826f087a0e5c6198bc30f9610143628c0b00da150c2bb81211446590ca3583a907e220ac418888511fa577421c4543887a0e5c1378405181601b40f286c5182a30942b683f301c229f444c889b0d42201421c8543268910162e2934d254a30ac2028c1e872f10f41cb46db95de025c03683f31b424ffc76f443d887a09bc471443d84de0dcc39e442dab2e4c8c1f880db10e65e32137c26f186209bc1cbc1e50bb61fe2137c1e504de17141c1839718fa324416592a506365a4c136809718ba21b403684dd29710e5e1b985db03ca28ec1cb8a6684df07941b98383085a10f465a82cb09460c6c137954e887b09dc2ed82cb063a0f4c51d8a6704df21b446a84d70dd209bc51f442d870607941b9842d0b8a0b2c6578c7d04da025c9a6831b07a6317443688132c8910b61c185c503ca176c1b982cb063a09b41e9886d102628ec1cb8c811966025c9a6964518c10e5e3c0837307060b2c136831d07a621ac994888b072e4df43b18a090b8a241442581211ead10165e18c33087a288a184d2b10611079609a81e484a7311c627849b01c2206c9bf41e5880a160ca0a84ef04a607948e08c0d0f121e3c2168893184110b650e89cd13d1101612981e523821b6c03684e9085a1e2420287772cfa389c25894ab112f0d247a7487b97aa3f0c898442d8b864704277846525763874249803b08591e260f282530db613a40368a25128630d236dd1c11819094e12981e50db60dcc3c4941509de29244e689f88db7094c0f286db0f1e505427784c304ee47041b9887b1076225c5e5849b2c51225e13b8715070602b414296171e42027c5a5487ba38228d236dd41509de470451a8c610946311a129c25303ca0dcc36d89af0f12291c4e689f6880b) (q (ReplayFast.packedGroup 6 0x2aea2e6c5cd100b5e8c52845cd81d65e8c55b8c9d15aa4cac8cf412f825e2ee409a85cc8f8f298c9f48cb48b9b04bc531807f025e03b45ea830719522ff498d947b01b620ac8fa9329114e46ac8ce961a825f04d42e68a0900fe17345db8bb3171613ac0978b248b9b04d43e38a590f8e01fc2e647db81da235c5f947c797aa17243e38a5f0b17467ca7788ab0b1628d23e3c5c900fe2b845fc919f29de22ac2c58bd28b73043c1d0945d0b7232721d2c7c7140e0e9459047c787422e123d5d22d28f5108e11681eb170256a21d1d07f21f10ce62b88665271e1d9a12ac2552719098ea3580eb11e90956a4788f680cb467c995806483b3206c1d1878b272d073e20f84230a0501fe09a807e8233046400b87c680ff01fc0ec81cf076a0ecc12a41cf80fe07640e792c3065a095655d80d114b1073e03f81d9157601fc52c833911b601fc13185cb06fe4d8c17081cf07c6095481f426380fe076455d807f14b201fc0ec83e316e201ac131809d0dde036c3d58f2081a32dc45d980d119590c5652c8c7505b632a203fc315065a208c4fc8a6311b6299c3c081d9139e0dfc183806b04c62014bd187db1492294403f8a3f0b7a13847e582c52a2101fe0ec946f07c601fa411c315065a0764183864311b603ac2b98823158229e45618781104d208e07588230feb1fd463e482381d61fd456a8c8116b60ec4b60431583b20c1c18a8a09150203ac3218ba50feb16f43fa431583b2234c44c89f9139e299c18a885b1046602a44cc6430ae62264a6885bd1901234e0ec9232916f24fc8f647f589c2593219cc1d906711eae6f998211f05139600d800f000e005c469447f87c643520ecc13503b10eb62e483b529965124b2780e308fd076619884e503b2298c1988ca906560cc4bd441d98656139418387ab14b20c1c025832b09ca0dfc0ec87ab2a7a282453380ed075a28fc2de894500010eb648b8913022a50444fc83d9015a29241d680a11e6d076619881d914c60764198832b09ca5ea465441d980960cac27283070fea29645048a5f14ce4eac52f857111ee23ec445930b03b25354ab487630a6228fa3fac32b09ca0c1c3d5c0df0cbf0b6ca87811506fe32b463a8bb3075e56b406d87f52dc91396195804b06620dfc1da979509ca3f3c81994cb0b9251242fc919708fd139619888ef14c623bc52c804b06561f4408a837f076a532c183865f14121e140768a5f147e16f445b84e50ec628d490880db0f5523be1da827906560cc44778937194a2ec45b783ab2a9124de198804b065615cc3e883b506fe532c08a865f12132ee45bd8f8f18f923be3e883b50656012c1bf80df05b6532c08a8c750cbf197cbe447f581da26343fa82fc91c70a6c2f848df96ba0eac5d348d3af2a59da463cae11775230e5d293f7164922c61d283a1164922be49f8b369147083485a472d8e5a178244dc37f2d4d22662f088a723ea226456893d2913355745dd450b94ce27e42858a48912f244c48b84e709aa28d45028a48911309f4b68487d94be2224533487b89d650ea439c27510e5142e050850a90e709a4537486f8e2e4332430cda11d82067c775485f8f224eb223fc54f0f2a11fa425c06b04ea2b3241dc06315991f1e0ef925c8cbf144485d450b89aa1bd4285465d95e61bac134865f0cba1f1ca1344e589ca198c95a482f8daa592a063c4e1018d20a659d9112900b1bd4a9247db87c642f21cbc4cb072d09860bf8260830b19fc0c245e5841a17923eac027222508ce2e0823284d70ad413547c981e65e623c6c5a52a5506763c6819c8f631adc87047a783da4b32200c25908011de61968fda86d31f541b445e58ef2179217fc3b705fd1e8e04697f68ec318343b046cb88fa1b2a3b4d5351aa51b861ba92f68d5317047ab46a1804e42f2341c909294d162e2be89848b131cac35f82308aeb4954ade8cb28a8746a4455453f8dea4e02129c39d04a514ceac2929526ee4a0226cd2952712561224dcfc71f9a4cb223dc6530e990f2e26184d509ce50ac624438387221ec218ec2051c81094e433853f23ea4b942c585892ca508ae7bf90c50a3643620fdc5cb27c503e603680f8818f16f404b80c683cb1d8caab41d994be2824b9c8a3481ef07cc84a407989d201b44458885265203e43d14027826a009a023c0a113e1009e0f2802703b207ec60b8c0d144a309c03680eb01c260449a2402780f20794a0a80f703b2140c2c18027296e1714090878f0a223efc87993232dd625641f592230ede002c1c394b32912566ca8685b10f9e108c260804700b208aa0fdc25303b203dc2e2802700f204743c7858303ca17541b9831d079609dc41d86a1070607ea1e5cc5915fa327218ec0eb18f230fc1e582770636236c9b797de84a707940ec8805147d07662e2802700f20794a0a84c301ee4a940ec878f182e28946168c2101d6027c23194470fa22f1408796510dda2d12126c1bf0f8107662e292a501ee009c03c8121282a130c2c1878f03ca17541b9831d21e6111c21f87c1047a0c1c074824d15c65c8c1298b6307320f240ec886e84a7126c26c886716b60e641e4424d804e01e43c785830f820c1c07b81e506e6297c51f8a49049a09dc129431d863a171495280f7004e01e4090941509861e3c0f2837301d602b4571972308f60c6c26c8c8501c24d5c77a975117c9) (ReplayFast.packedGroup 6 0x2c1403f94da84ab14c4a6c819d8a221e6c2ec85cb0a620feca919263023611a48f885b70f9a55320ccc07f111106162f088a7025e4b14457412f99022dfc9fb8c0081a304d40684101a36e4902068c0d102022ecc5048407174a1c0c5dd40d1830a29641c2830d030a040465683af2dca03bc3c5812f00fe2dc406894e5157620ac13c932910b246ac16c82dd18a60aac0ad86952f3603f20c2c199020204bc186807f070a0674b53838904fa299c076857313f20f044ef89cf0d22061412a8a3f09c216f48ce85dd114e018c42a980d2c49095636b9441045a5a543a3419d94ce297c8cf95d5114d0666080838500fe06641e096a70ae65344410945d1965066644c810182022ecc080807f025e4b0c52c8bf316e20274186828b1e5643ac3828296820304bc961825500fe04bc0cc83852586067414c8573061a0404875828b142a2cdc1d596c0820303b418691132df204020ccc12f2586066412ac5730cca0ff45044199825e09540cc85730bc222ac994980901da1e3c1868101235603846278921156d098eba28789017202fc71e425580fe04bc3c792c304aa4c241fe8e8f1429095603f83852b5a5b6c08887ed052e0e2424e412f84aa32a409782550f5504e609c95ac825f09546548255025e0eb44dd89bd1772298c5fe830d01da15cc1d0945d132e104c6578c5d2992324212ac2631766098c52c80ed062e0954131950f025e17346568baf269e4e74629426385fa04bc2e480df2ace28d42be876b130a559451f425584c62ecc1318a5904c60b6c09780ed062e17241c2807f061609f4b6383e507125d2412a809d10563cac9948985015a46ac2be9441187d0c2e097826301da0c5c3c285cd194e2ebc4728c5284c7098c17ec0df1411098e09780df0ae217242c5956714be28d413e857d112e26149ea4255ac5a098c09841398dae0f12097c12f192e04e46548c97025e04e412a8a590646197a09cc29f2e861784454867505fa04e42bc42fdae86178445486752f5227f451e8bf1149d04e6a26864301b627f42b38a4e825f04e41ed812f2a1609e403f82fd05aa445c87c830b15110bf609c827d025e0bf209cc139062a04bc64b829f0332178445391f517fa2dec8ee8a62827304bc1c2807f0b9616e417e86d7046208b49eb86bb09f604e22dccca9160a1ddc19190af1d7e02fca0c8bb285fb325c14f8bfd177216e4531429f81be2012097c11529960a7c1da87c7192e1f6c0978ca901da2c143c2831705fa038463647db83321784455888b0fb6242453147db81be27f48d28a088f8f5db43e885cb289a4d4496e47abaf52298a381c8b71649199650488c317150c8663e8a6317fa4fdc5bd430b86420c2c5d8457997fa1f1c5dc453b8be24c2416b45078cfe324a24ecf5d2dca5be47ca447fa8fa1f021b5cd831ae2146c68b429587da0fac22b41198232118408b802106d60a5447643a5af2a053c0a6931c86ff4b1c920432d89f65862195c07f15cd0a7e1bf829e85ab0e9450883a516620eac5c441a180d60c7c9d090a50582068214fc07f13ad098e598809d142107661bf83b50fa213920ccc5bd0b7631c2097c199140d01fe0ec807f04c60cb41988135025e2a0454589cf15761274561412f84c604d419881d9025e01fc16a8aaf1516273c55d89d914f1098e0ec807f04c60a7c195813504ab095450a88231411095623f82550a0e32a223fc5db04aa11fc65a849d177111fe075953d26b2231a14fcac11516273c56183a92a8e0a7a131c12f04fa0e1403f847f0a76245c489826307b240ca29dc135065601fc29d8ca90a0e2fca29dc12f04fa0e1403f83d901be26f44dd8263206511fe0ec89cf1582037c14fc1351575098e2fb814f105d09566008bf329a22e2a0ecc07f060e0954196813504c60a7c23f8a591412299c0ec980a88ff11fc5d98cad17ea1eaa23fc0eb00d615cc082881b23ea51aca3d8bba853f209c5c54263860e01fc12a832d026a0a7c0758263021e22c4035939f10564ca442c81050a7615cc9788bb284c72fcc3328b8a84ab0c1c09a825514c632a407583fd0fe9095609a8177025e09f438a838500fe0c1c1318a1514b215e414f8a670f0209545048ad914a2079451f86d7046208b44208c6523e211fa14fc06b026a2964097827d05aa225c51f8989233a282445997b5102e27e4381829f1491098e09a817701be2fcc13189730fb632b45af97b51765079603585bd09c2207c7e5951103ca28d2283cae1176511fe23f95ac85ab0f6413e838500fe141c36b9703045a40cc35d96be825f0b54097807f026a0cc4196830715762a0454589cf01da043c1d0931b28f623c406d882b23ea2adc99488a7235646745539523155d209e50a8bf30ccb262419cc3fd17b50b560978135065a01fc18383d907c60b545db8bb3104e282216ac307067203b442d82d50cca296216ac30728f60e84415903f10b2056c16a485b8cca2fca413c0eb0cc9208e9b98a66904328545f994d118010ce652f8ca717f20e84b60980a825f04d419c812f0656298c6548caf158203ac18386658ae601ac9d1919e8b9b296416d8c7488ff0cacb018820867304d42e6812f06560c1c19c8a59194e2aec16d80eb0cca09d423f8c748673037c52f89cf233e0ce4455854511e511fe23f926f12bd1736097832b0b9a2c1452c8ca72de6)))) (q (q (ReplayFast.packedGroup 6 0x26c566884b00c651cc34a892486b326c4142856d0ece22b446a84eb07d649a4395865b0dce3eeca0f94bd013620ea142c9b10ae61d9c455932902920fac4bc89a5221e0c6c06d890f306d079e00183eb07de172ca7540ab829225e44db8585130e15fc2c282770156003400a807700da13a40f394951c39079e1d786bf136213a4036827700060fbc1f691a3159a22b404d88d527521302055c00307de0fb44bf899900da13a48cf8acd115a026c46a84c10a4a1b9c284872b0d7e0eba052c14912f2079c0138373014a052416580ab0006175c28983ed050a2664b2e80e1063652041e99387129221ac07487932652158c07e858500da2602142c0a503ce0dcc0a482cb01560d64142899a86b3079c1b9919f116621c4b1142858b7615b418d93710bc1079e30485fb0dba182400d81e70596052414286bc814b05241f5800d0c1217ec36e910f2b3e2b1c1d586090bf61b7416580030bae0fbc1c39839014a0d64b2d84c687431d0439a8fba8293016c165800d0c12007c00d85fb002a0e841db963707c20eb47e786dd158e05221d6c3e107590ede1d092c307020eb602d83eb001a0fbc30485fb075a05541d586e30dba172c3a084928743016c304801b0742079c02d82cb001a17ec56385e6875f172cbd743a180b6000c30483ed003617ec00a86e30dba540c05383a0875b09fc49c43ab8c12006c0f3822e874b1af4116c22d059502ae13880aa8743000c4ae84f10a490e1649e893500b60974165422f845e0524165432d865a279c59c839d16510cb619683992c390cb650b839b14190cae084952686431f4408a85d926964fd218ac0b9018a58d20e6c33703990c2e129839d079901c64168831112223f403842ff9fd60b0c88a42fd86222daa16ed1b10fc50ade26a857327324f3a14fc06d28e2139c2a1427984b209e413e4299a8a643748c5872923050a2e14590c921a21c64869428b85161c8c38e90d6851721bc865427d9fa61c84393918684f31c7c394917e84eb09d405a80bd1d7109d679480c31c5d09ae1358e29042a3bfa135c211041e38e212bc1f11c82146c7424255841207f47b0851b209d0796233849683b3083c0fe8fc88343085486d415f863e49420adc20120b104be02d828281a3002400f80d502c101fe7c2826b056e0a847aa40798f22519a032d7752b89016e09a805b01a2244448a8a5900ca298c1c2807f00f2299c2b9812f0e2a4afcb538a3507120ecc273806d28e228544fc88a711561f2c97288850fbe1f7437986f10a8a15043c38997087610e418f8436825f034402d806514c6296452f919f11564ca41c2807914ce27e4a0b8a15025e09e44e793a101b603840af8a50825f297c8cf88ad11aa13ac134838500f2299c375872b0d7e505c50a8115076622ac99488450f26245c489807f025e28fc2de815b139e16240a6814f034257ec7eb829111d90686b99929c825f04541c28079025e51320cec57f13c106162a292e082b709d40d08b2702b65d8a097c07f07665ee43c982690dd61cac35f822d046207840ef803d253a0c0cafd96a501aa0a44b808d4501ce17d44a8405b80b62dc4068838500f232b41d8818518a604bc13e832b17e624fc08787cb23ba206c075857700da256a097c05b01a22dc41c28079195a0ec404e812e830b016c5b8838501a201946548079195a0ec404e92bf025f329cae2883111fa20b4428944325e6095c5f987c503a203e61d9927c80b70194068857300b603e409783fd0fb207640c2853d15d216f44538c7928e24afc61f419987525b32097c7d901a20ecc03f889b0c861e4c0758385127204bc2de919d09c222dc4559329164e29e413c819916d217240af80e301ca06720ccd34527ca01b43b1928716a104be63c933316b503e607c8bfd258a14f41d485bd195e104c63e9441192103e63218c7d116e2dea02dc05b01f206642b983fd025d0666068879301d601fc1d986431136320465985bd233a138459388a711662b0c8fa888d102e09e45bf892d29ee5a0c64a806318c21614943841d0d2a2a34a3987c302be24a202dc57300ca32d41fe832101a20e140cc8caf233e0ff463e88ad11aa22cc40b84eb03da527c02d8b7b0dce328413496ef2d06038439593f10d821b2a0eccbdb116e2cda0cec57f2f721e4c9ef9433248a48c401083a503be4be4116415f8b921bba07cc0d1070a01e603f83b707ca09e417f405b8b9214441c280d103320edc3cd85d900fe04543e881d9293e057c08488030e0e1e3403c80f3246250fc286961300b61bdc70e40798b9201fc1db97b903b25a34377406580ca01e42e68a59195a143c5f99307289901e606880650b9a172c4d68a5913621e7c1c28199194e03e40ce8c5300da01e4274881129ee2dc207cc28b00cb0c8c06f80d12f4629442e48255147e46744559329110a222c45392e509c216f40328a670f0215c40f294d50f52273c3b1865b04f20a7c07c8a350a16484414c9552853f21f41958a1484ab037c0328a670f0211cc14f82550dae51041968a49146a50d44fc425594ce244448a857103da297c3b384eb114e22b44fc92e511aa1972032c0d104aa0edc1c2807f01be066452f8a3f0b7a019444e89ce84ab034406f83850332297c2e585710ece22ac27580df12261e7c9e58a5100f2095451a429981b657ca145c79f0eee) (ReplayFast.packedGroup 6 0x81469943ab9ea207cc71f43a980065b7436e860b0d5654321d3cfc5041e3a320b6c16d200639b410a901a82db0e9c0b69150874f08441078eee870f40441078ee286e7016c914432b86560dcc15285e51ec10dce7b28e7e86574ec40fa8201054a3a4a11ac67901e20a941c841798c0e5b64887877a82a30e1c0a890e5056644aa0a8c387057e0a9488140f1a13e3ac40f9905e801b0034b7d80f107be44b402d838102423eac15f82a52322233488240f187c20f7c1ea800d2df6016c16583810242049419583a7061a0dccb5897b50f361f34078852702a205e495587e5046a4ec2195c3e107be0f54006805b05960e041d3832b061a1de41b9432b80b60b2c1ef83e1074e0c8c1c0832b023a049409083d5001a475cb7d83a903ea083467d8cf91d22394c90082350b6e5b2c95543a9887a42fc51e83a918fd0e9e760820d21610e861528eb087234ec47b743879f523e241538f90870b3e3484f82051d610dce5db86c317490d769aa966c852b58cc6714213852a084c86c820505290d6691a8d2719a90036b7d800c846b016c070823486575a145ed430b9f1a3d7c152870885a7346c2b58cd2852b3bb41038ea4850b479c2008fdd25ea3afc1588e5a84bb561c84c42298f464a8a0a1c7692a863f62095c0032c8e0066095831b003208a44b1814306e6244ca5f894f11b60c2c4df41438286258c114cb8d1225050e00c81431226183c30586050bfa190c4c788b71275050e03f89be803300644d640f5865e0a1a03fc7d12f3d00660138141028e52bc12e807f0fa216d401382292576130c2bd85c5025617640a281410c0a17f40098285045e096435f87412b5e13e4277848b0852565ca50878f047a03a4a9980192f7255ac18386e701ea0cac4b140f5ae9a1b6c4854019802618142148019015209743e88027045215ec09581450286136c18d80f52e9a0b4c48040f586360cac9ae892e80ff009c114857b257617142ec8145028201fc08d8285021208bc24287412b5d01fe01382292576183c00e80130d52590c3c78a7b29120a548ef807f05d203d203fc141028e01fa14ac605002612bc21f842884bb0974095407f80fe3e12147c741045d08a630785fd045104ae095897684bb244c4df828f135a009c12e825905290cae18d83750e790a5618d8141028e0f4404180db295d0a3e4d68027025605140a3838906ce0a3c4bd8967071e2462147c145028e26b4013838906ce04ac1478955074e24ca147c145028e009c1c4836707360e4449742858242079a12ec9ad004e079a114c77b09423e2a03fc141028e01fc14741e7828a0504b819537059505261148fb5059504ae095805b059605140a0849a82570f8402d82cb028a051c0a4836703ce04ac0a2814706ce24bc0a281432075079e1bc8962829304d402d82cb02920de44d68963076a0ecc48989bf29a2253a0a4c05b059605140a08147200643dca9b82a307ae444a095c05b05960de40a281471fe5043690091790656078a041c86b2652219c97291f5273e50c49bf40778bea556a00fc003028a2bb200dd575074900561078fc080070054001801b0b2626c200ac12b03cd00361f080828007000c00f800d002a171495280770bf6180c086801b0d2e26dc12e806d1c4205244de425d8006007c2e292a5130d043600f800309ee247200fc01f12f224f4086800307d60fbc1f6825d134a2644132828509821494a04873b15ee261a142c01b1362269412e91a3115219d4086899109c209941c2809b277e5c444d883590a3a11f414a425d9362079c08689a5136e264426f93ca83cf006c4de410d821a24f4001944105960974001810d09e260bc00d971106b1043630485fb075e1b74239801b03ce0a144de860d003617ec3b986030d2e007c8c68ef3021a05dc4db83eb22ee185c0f6866312d60d7440a8277010a407c86f8217212d0e162dd89a486b3006c30685fb0ee60e8486f4295803618342fd87732321007e00f89b0850b006cb8841498cc6261a00fc01f134a006c4de805b000618242fd81490dc6264414284f523a6261a142c3eb0821052600184f11239007e00f89c1134a006c4de805b0596000c30485fb0dba26dc14284eb2a0a22b446a8149305e13b44c3866315e624f2142c6090bf61b7414a401f934a016c16586090bf6007c36e8285052b025c1d78990850b269400f89b700b618242fd86dd0b76006c4de82cb000609c42759505115a23540a4982f09da261c98a86e7283e026c43d414980b618242fd86dd2cb63bba00fc7d900b60b2c00183eb07de007c4708991130e025c99c40a587121fb43cd839e8107016c29982ca8037020c4d889b30035020e2ed8149026d007e00183ed2a06270200dc0830b8a24e4001878f070a24f4a0a84c30a2625641f580a52e6a05244bc800d003e006c00a8fb31e1659a404e8064815710bc70940a58b06000c006801500ea01dc27986950529020e4db82850ada26c42758767115a235405286bf0156020c39581e70dce507c04d8fb3159902ae0a48934814b05241d78935010726c4142856d0ece22cc40b85bb09d602940f68359070e1b9c39686130156032c064809b01061494284842b07560d7434343ab88fa1a1a055c9b109d60a142b685bb070e1b9c396865b01560fac031806d28e6261a1c3c9b101560fac7dd941f0a12)) (q (ReplayFast.packedGroup 6 0x181c3a887591d2604fc15280cf1d2a06ec0d28e9f1ce2208c024864103a639f435381d527c120be29385c92435209e0dc97fe9047255cc008d8d2bb63a6a262c4c522d50c8e2558470863f0c7c19148098d36125a23bc3ef08ed1eae13885c30856119427787ab12da013c4b048078e2232c2336c63708fd11de72c82a71cd5052e23b951280f71e7c30c87150ede14dc31e885f084e19b403d88bf106a052c730919489c331c427084cb19051f8e05e80b71b191cde05d87e2818b3c6c06287368e3f26d46b645ef80b6200a04cc5d905be0ba498b8acf0a8500be017809883b7360438f8d788133021404c8809100e20dc42391950bde076a246c48d270520863ac9312903f459c80482b121f1091612295da900b5f3c1804803804e04da3facfb702860acc1588f528fcb600424c41e982f207a2309c6130c82062c33747e3a5723c6c0598e9c8e5f187493a45e38e5e373c2f1428ba0ae43641008ea484fb412407882011d2509e614582790e4a09f211ec54104791f7e30684948fb73ad472982b31de51f2ebc585cc8a17045428546858afe56ba0f6c1ed0d0904360f6810c8f8f07b4b7f43a983da0ea21c3c1ed070d006e0f6801a864307b4190422983da08a2211c1ed2ae50b2e21182ca827304e416544e589ca0b2a02dc05b059519ce0f686728df307b437c47b183da5b723d5c1ed11751ea60f688ca8f4720cc165424b83da092a3c6c1ed253505960f68164831b0634165478983da59622a8c5510595150e2a182ca8ad307b42b4410783da041a3c3d4fd05951de60f6906c8ed707b4977476783da246a39ec1ed25151cb60f6928c8e5707b43bc470983da48a220cc1ed083106a60f681a88e0707b46b146f783da4c3a379ce0d059514d60f685348de307b482646ef83da5c1229bc53705951b8e0f697968dbf07b490f452783da149a36ec1ed2fd51b660f696808daf07b495146d583da1b7a368c1ed2cf51b3e0f691fc8d9707b44be46c183da45e235ed44105951a6e0f694dc8d2f07b4a96468783da4ff233ad44d059519ae37782ca8ccb07b48f4465f83da55ea32ec1ed119d190e0f6941c8c2307b48fd460f83da428a306c1ed2ae918260f6951a8c0b07b4a97460383da466a2fec1ed250517ee0f692048bdb07b490045e783da23320acc1ed02b1179636882ca8447088c165414d829a0b2a2f0c1ed158d088611082ca843b0874165421b84360b2a10bc2170595086610c82ca83c30784165415383da054a0aac1ed02a90a060f68280850707b414141e383da078a2eec6cf059509ee13d82ca8baf1b5c16545cd83da1b8a0f4c1ed03d108c611882ca8b771b64165414f829e0b2a2dcc6d50595089e11382ca8b2707b436e458b83da46ba0efc1df05950c261c983088af30de45fc456d8a821efa198c331009607b400083790af215b22c4c4a905563d840fe8e428af359645f980df142915c61558e40887707b421d456d86f22ff2254c4a91d2607c473f44a9841207f482442579c1e378c0fe8da0845715b4115820904163b6c776851b1c9d095674582551ef212a40f98f670a3641c2115c22b042a2c2a12ac25504ae2c2a2b6cf79095208347cb913f0a36453a2b3c05b0ace0b2a2b5c6b70879159e1ae8f5e8007000c335408180060202256c00309591576001956c82c3000c0b0455b800654322a8c00311d9151600193fa8a87000ca9d454180064c9a29ec0030f6114ee00190328a6f000cb67453380066062298c0030ab9149600194f48a3b000cae74513800629a2287c0031295143600193408a17000cbdd450980065c02278c0032d1913b6001929c89bf000ca4244d5800653c208bc003022d131e00194b28983000c9a944af80064c62250c0032429127600191d488c3000c230443d80061842010c00300410e1e2fe9780847708ec1c38211042a398a109c213203110ee691801a86330b0c8984119823214ec16b85f1232e1f4c2ad80d501ce0454084831929ba08ba21cc211042a396a08cc53b05ae17c406a91970fa6039c2e4855b022a04242a8955900b6046424185eb026d0c1621c83051ff110e615a82b92025104e70e88bd1e510466001801905ae17c48cb85f90c0214ec18c87d30ab603540738115021208bc1ad811900a20174118805b0aa25564206895308264f7427a85ec8827000c18c82d70be2465c2fc853b0fa6156c06a80e7022a042411789530aa2556420680190c020d6c08c80510462172402d84130abe117c8e387391c1a04dca788fc308720bfc21d936f2ce510ee60b8c310f4a289221cceb7221602dc79343198006006429d82d70be203548cb87d301ce1724209855b022a04242a895590c0e18042fc855f0aae4934a5884390dc6530418c822706b6254c08c936509ea0144398845e86331d0418c44398c0e17e402d86e2886f10ac34d44138006156c2ab8057022e4794010440787065c4c51342ff85fe0ae415a900686470c8c18d8a9688030234b8397ca863b0c747b043d387a6335212ecf6304ba0eda10fc381043d0fbe1f78ebf05623aa21f7c2a3057a3aca1f6d0971ee6146c84343eb9a6e35240f98cf887af171c101954d0a6d0f4e0f98d1c87834c1466843ab9f6e0abc44082a3054a0eaa12ec2bf056609721dbcf710b310ed67658abe8767194c61d43afa28e268a1d6ccd91a32) (q (ReplayFast.packedGroup 6 0x3e7446e98130816102411780070cd6580a118cca3046111ae4a98362864328fca798b5a85bb0efca34428d89ee26ac2e28071051a17aa09cc27326f101c68e0807109fa11942e192bb0bd615344d491da80e3091c05685c309fa04e40388b63269a3d0c2688b50827304e42e184fd192a4d347a184d118c101c60388247306a04d45128c3118421e041d886f505ba1f82038d83502720c84123837114c62dec64880eb00e2276a1b8c37108d65a244fc446b8f020c9c47c437196c62c245244247894a091a190cb7f14ce2c2465a4165874a197ca9b41398b8660d427e80272e364d3499b92bb0a9211ac09c816508f60c844fc8b510fee2d8a190c027094a2bfc19086c9146a13445244321864e09b41e1806d146a03ac1cc95c5105647d442c886707920dc446d8321304a280a252cae319e511ee235802709fa170c9a692bb02720594136971b306a595c5318c5d16f632441cc806d09a20192235c13508d505962eb816504f64884118446bb06a170c9a6971b10490e4601382d72c861dda0b2c5d7092904e699b85810af6153c09a983509fa009c0b286bd0f0e175c3d181390b62119c24a803f2c824884ac9840f045e1d142fa81eb0e26236c3f6833b17de17c20b2d3370af616042a481350b8613f401385d5050223a41c881652a6d0fe6326847a87ab10bc21a8ddb03ee37221d0c7550ee90e462fd87de86ef0d94b8c4371904a0ddc50a8bfd17ca1fdc5e9427584ea3a5478980b7214d0cd66068c17110e2a641fc83348657031470e83710655020e2e283a10d76175427b808301160d5c1c8866a85df0bbc5be43a189ee020c04585c5004e5764af0811502520e4605392bb242d0d5e34d858b0aa61de2041c4f701061a6c25d854d26850cae3f18da88107020c2a684f72685020e27b84bb0b3e020c2f542ef93f60b6c640408389ee12ec2cf93f923b65c6c146808306560d5c1cd82ee86af176c64082db14cd0caeb4582efa2be3cdc05b8ed6851b15ec2c0828d16b22d3c5b3806d09ba0fcca148e1c851b0f0c4fc87a516b5020e1c480272e3613dc8ed84bb097e167c9fc85810af61b9c2d9828d04b21cd413d812901b6604c2088c8101060c9cb10408387a2020c51f428d871215ec2c084a505de239c1468265218e0f448f9886725ca4202177c327051a0994a52428da99e099486340c58e6e031211ac86305de0b6cbd241e99552272435a8aa483af1bbc10e419d9dc6082c74e4125897e12f42a68ada822f070c14340f1822e0dba067c6050c6e1a5c36798010072075c0f48f93046a149c90d875701e206740678dc3197a04941ea419d8f3e05dc7bf819d0f8e1c5434884730721033e30281d70a4e5a8c90d8607019e0c1c34b8007051a1a1c195428d8a4e486cb5181d7019e18141ab847305190d5e0f486cf0d221c54078879f03ae05dcc00860506ae3e7c2358fa486af07a436786910e2a03c4293921b0eae08d431b8f930f3e05dcc00860506ae11ac6878e4b03e604947b5435781e2149c90d8757046a18dc7c986050742344c09240f18a4e486c30396a303ae033c34b8007054a0d5c34381d301e10d5e30286cf3002075c0f485272d46486c06782a506ae183c30e828d8f8e02fc146461d8d9e033c0f486913002149cb5182a506ae1e7c0bb861c8c1f1e7c0bb909f213606743e387150d2211cc235909c86af149cb51869700720d5c6f24527afe207a21abc2350c6e3e4c0eb869700725a8c90d8dfb1986363c3ab81f31bae04961ab81250b6d08d60f4879f019e1b3c0bb86970072008c00398010c0a18dc2cf88210a4e08d40ce87c70d2211cc242860f054a187470e8de51bf237dc6c7951303e637f43088dd68c3b0a9423987150c3a4274235909a8c3b1c5423980bf1d5e11ac756460f8d9e1a5c01c81e90c0a600411a819d0d22167c29387c7090a11cc38a879f02ee001c3a6861107220e841ea846b1ed607cc72543d59b7e07cc6c343a19eda07cc72643919efa37042358f7a86e308a495c8e1c846b167c31b8605300220840eb80cf060e1a6c11a41e9819e1814a7183711f8607a4183860f04fa07cc7b982a520c50dc6c0086050eee43cca7180cf060e0f54b6f432b83a608d2146c3a11c9d075e0eb8697000e0dc20ebc6bf019e181431b832b0c0a1d64c0081d684fb3ad41528e52819f1a5c00398010c0a18dc0bc81d30c0a60040eb8759019d075e90d910f2d85075645a88431142190430b8433133a5aa4337411dabb639ea07bccb7197216da067c11d01ee075413e815b023a60040ea967107ce04fc367861d0376069434b8039004618141c890551be240ac86880cf010a10cc02486410c2e1a9c3fd8c8f051a22d40eb887e81ef07d410680f683eb3a440fa8eee8ea30f7c30e41e98d2e001cc0086050c6e0e040f4461d8d2e001c08e867906e36004302863702f2074a0bacce11a7a3562092c6053002067434b8039000a05d4367411d823a04942938757300218dc30288210d2e001c08383d506e2227c1ef87a687ab009c1ea813684534ae43b2419d8c3a09043c682032f9505d62cd85cb0db208a43e386732c4a5f2c0ce81748d4f1b3c0bb8697007260040ea8df1218a40ac86880492786185c2198c8e8ad7191c2b5461dadb21a1a0eac697007236343028e430046001c36798011d360f9c750861d105e) (ReplayFast.packedGroup 6 0x52c02d80150cba0e040838017000e03e435885cd0c5e039c16b414b87c604f600a805b027a0e0432e41438d621734319862f05ae177c07385f10a22187209ec0f9024f560402d40f9802a1ac42c7805a802b049c00a83c70286016c30296db01f2052c254813d0ae2016c0a580150286049c1e386052db603e41048588829704f4093907c827b049c02d813d109204f40938015078e050c02d86052db603e42c48e9681f3016c2f380f902b104f6093805b002a07f40f990bc827704ec09e813f2041050e02d8015024e059400a812700b63a2c1e386dd11ba0954638809700b61594025856d05720afc7244127802a016c1c087c7024e18cc11280cf0c1a178436e800900960a7412e8f63076e050c0f990a1054a42ba0a1c25d0db23afa093c05b002a052c0a1812702420554163831c82ab016c0ec8f508297016c00a81550f8e10240a5811f0801049e02d812703e605c43e38381002a050c0f78fb70b1a0a747a98009057e0f7c3d441ef802a016c09381f3051204843fa412782e2016c00a81550f8e0e0466981ef024e047c2c6923708120f7c1f741ef802a395c02d814b1c7e1da40ecc2bf07be22020b8c05b0f8e0e0400a81f903de05c40a58903058e3a920b8ccdb02aa049c08f858d246e3edc20482b11d4905561d683d303f207bc66e414b80b61f1cbe585c9081210b43178381001a005498983df0ab20eac973829d0012103200ac3e100b60f8c1ed80150ce6090413f95a10e821cfc39a81410c66105c2fd859102aa14ec22d96db000a5a6493e81710dae052c43089c482973b546ca8e75049250b200ac28307c604d4000805b03fa090439a827f0e7e1d0400a85cd0d5e07642fd859102aa1b74003932507d900560fe820f0c6618c43538fbd074e0054ace803102950a0e1ed805b0c5e0a0c08a86ad0b990a0e02d83db0c5e1b5423b8135000207f41f1870305061cfc3a081d9082e17ec2c881550bce19cc2e6845b000a001cb4c86af02e24c9417d86f908520b54a9483cb0b4e3772381c05b07b600041f187030bce5682381c62f0daa11dc0fe95a10c0a068c17d86f92a52025c46f8a408df33da483382a520b91bbe2548eaa8db309742cc82a51d6507c60f88e6e8c17182c74644399d1210e476441f19ce207c4739460b8c163a8a36bc5a71b15182e0f88ecc88ef157430585cc87df11dc1f78e5a8d8334a469585b68d4f3fd480f87a1202d177e16b80d50be10e9e1d381fd03ee39a2270cdcb03ee377a1f6d08d07da1382171c7b70ac60b8c2ef46559e223c3c38e8f0c8c3b1ac41bb84188c234014769820f2269183e67593b92541174634d856b0fc9167e77181fd21151646319803d02a911e623c8e89042a423a23cc1ff03fa3ba2135c26b1fd1005623c801503fa16422cbd71f149602844fd459183ee3992125c24b0df21fb43088555124d0a3e14783c68b1f18cc2e6456d9d023a540f88eb6887307c474f426b88723aec1078fee83c707fc77741d983b2016a047c69b0d82023c0f14015802a3a22128c26b04a1054e9358153001249e22b5c107000e2f7a0d0d0bd03423a9a2b2c01b078d154636f860d0e8d148e29187f0856f1bd415b45478f1e17142c193f90a3a1f0229fc78f0a76566c2fb95b30c6e1cec252452786224baa27ec1e302261c2432e8ce70b8a0434094413981d60e741e8935f10ce21ac2cb92e526525f643ee40ef81de04e2017c1f9005d061e0fc8186898b00642b641798bee05e2068c01701a112f6a3b83c6894b56a40a44229898608a2198c0bb0fc50626198805a80d30624034447b904e1c0a1bbc75f06ed086e0a2856a83db07b410d442d8db217ba204c6d70bdd0f1ea9b82268787051c3ac843c86e315dc2164321803248620fdd5f503f50c3e3ca865485fb5e542a842ab8e56016a146c3f3098907a6a6995c4815f07a405785c5269a28d40368577051a26ac5758a4914121e2c0768311020a206c972830f0b1e4b8a146c1e90b8a4d3451a8071147e1fe40f48a63257613dc1b841e98b8a4d3403885db03d20a3462e8c7d00da13744dc8b7a851b0c9c16d832083d307a405785c5269a01c44d58aeb17522e7c8138ba4846b2f4416d8bc883d317149a6807103d2159429c85eb09ee2c3461f97b3188d07a6077878b06220bf43c182ab2d2104e609c85910b1e46ca09cc5d10f16151c58340af815e273c2e2934d015e218c0f4847b00fa01c409c82351452132c70e873b1c4a1bd44f54235815e09cc0f4847b0a7e27e2057c39d03d211ec04f95c523ea219c05783252e9502be1ce81e908f617149a680710bb608d42c180af154d08d604f839d046a46ec5529027155907a62e2934d00fa01c401385db09ee26ac2f5856507860e74075828d046a383c70e81e9078e02f48dc41e98fb21ad40f484dd15590a3619294f305190f0e2e2934d10c626ac1e180710bb61024136828109f9102627b92bb135617149a6807d078601c401384091c36533c193833d1c0511ee2e2934d00e2176c23d84bd04e60c942938a4888f729242e293f90b0602b49a684a504b203ac1ce847b169650145394527873a03ac35a8b17188913f603e8139046a37ca25ec9cb15620b6c55544a58b8a4d3403e8139156502be2bb80eb1126105404f877f015d11ee132839b07860274a798f371e420c1c6d58b0e8813))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec3e084d5015a05f428184850c3e000c33f807d04c505f600c84d50b061e3c3e085d92382144c4a981832911050e2c181490f1e025400c802702861f040be87cd0f9e137cbc996da82fb05240a185830f1e1f0403d948925822c520a4c07b0b4236b4a444143812a255c3d98099043a04ac2c1801900f617ac0a1876f2abe52dc79a85430916121419781a5040604d400c878f015a05220b8c17102025d34512410181d60404ae24171981a05561ba8bd282931764071811b0b6e024c3e88021084e19643f3839f048e36c471980bf1e2d050e2c1809501321e3cad9801900f652dcbe585e50c021c342ad412b8b0602543c795b31f2502662c1878f2b6601ec1d44095914a259400c807b0f1e160c01385d90286025404c81bb0cfe1a2c1978525095e156c0a484df02aa145498b829705c6004400b84290a7a564409541498d6e1aac0a441558032259404c867f0d16156c29288a50376025403d8583004e137c38693172b220d6c095d4b70291026604a814312ca01ec3c78583013252240be923f2586236c2fb85f90255026604a814312ca01ec01387d10f9e05542c185a10f9e1f442da85ad012a050c4528965003201ec01385d907b205c41ec85d9296e189c2b48099077505f603d8027291248fc8ec83290bee12920b8c4a5077618b4af54155ab36476419484a4812b22944b2807b0129052e58b8bca828722944b2801900f61a2434a852524e21e3c03d89650d1219f400c85130a4a156c0a18583238252dc01383a4828733ac29e808b0cad01ee2e2941500e25c6c01385d9003214744b2807b0fa2509408a88db099a02b437d810324fe0dbc9ca8e47048e02366808cff055233f203dc0270b8a00642a38583282a14744b281350a7e0eec4f082e7011a13f40a181d1269a01f41c4971b015a1d8c18384c300e21c543cf807b04b21ceca448cb10f8a136cb6d800f01b610a431e814b048e0554b55837500da2f4a0aacd851b4636941308db4829701f40a58155079221a442982cd02e237440bf8e0a82e3065c0be415580fa02b41a496ab1b5d052e0a5886707920d244e38a93152207a4547414b90ba22340a58a83150a2a1cadf8a6c82970d2c2ca810f13862724a0189ca80f7009c2e280190a8e160ca0a851d12ca04d429f83bb13c20b9c16f808d09fa050c9a6807d05d25c6c05680710f1e176411885dd2b66215c3998f9301021f34b6d97cb0f86013403e818f015a052c154807b21fe37e484e8f25048650b20a5c07d015a3734a1696ab04ca0df20a1c21d042e3cd430382ca811b50543c78027011a12f41d283c7007a5422046c5c5282a006428e8965004e1cec3a094890f9a3cd411740438d6e1d1a018c00d0a22488402180310a2216ac2ce8499080a31c2021c0430b5e16740a181288087010c112808d1aba345c15f8d82806300c40a5808d0a220034910836a829700c40a1c65f044500c628885172dc234d40a180310086144400692210a2a145c2aa8557044258e44a3829b1a6e0c0c10081a319da333c367851b19ed050e0188511001a48840b296a31ccd00c66be85ab0b3a144400692210932010c2d785ad0296068c90e8d3702aa0dbc0a181710062357c6a782a11aad00c690e80311a6d05c6288800d244206a20aac2210dc6609c10081ee8297052c09085ab0b3a14440069221093216bc2d68171042e34dc1b78155035333b46728cdf068a5caa0aac5ad0b5e085c1b78d370aaa155c02183010a22003491080311abe05546ab4031806211f40fc4171829615542ab8043060216ac2ce8511001a488424c81710352076430282d1048a08541538d66848b1444006922119da2e941f98b9e83f3481c40687ff0e5d052e2ce85af029616ac2ce8511001a488424c81f9044234d20fcc0430aaa155c18086d103f2038468541f9861a07e40708511001a48846868d11197611f42198b9a83f3038466741d999c208546aa41a99a9a085466f41719a5a085466b404383661444006922102e2010c11098272cc61b8c36f81a903b207e42d785ad0b56145428b85530aaa155c2ce854919da07bc07b8cef2c720d3414d82e11a6e33a41228cd683b3144400692210a2a145c6b781d91992399c6ba829b05c210cc698818b153d07e602181b3044249ac00390f50bee08040e98d3683531b8c28a8517053a264c0ec81ef040234da0b8c60d0445050e0a18d6104023392006c00d02e260042f74175ae465a5c6164171801a010428888dd0b5e145c07395ac82ab353c697834505a22e2a0a1c1ff03fa33c2006c15502ca003401c81710d2e0d44413817504ba07e466782bf19ed010e0b28d34801b15242a9845d0c5a11640b28155028616bc2aa85570b3a04a40b885e10dbe06a402186930d2a003414181751f8620144914283ab4a0faa12ec1751a2a0afc6bd41f98d7e08340ba8d09057e351a0f7cccf19ee0acc66f41d99a2a35ec1598d5082e316742d781650bde04a20b2c5110a2e5b820aac5110a2e5b842a9854902aa117422c874302b31b440db805b050d05562d7859d0297598c0944143828604f427d85ab0aa616742a4849906a200e422e86d112d20faa0a1c5af0bde56b401e85af267a56b209ec5ab0b3a124a07cc1b70f81005602d8241027a00540a5805b0cba0e0408380070e6a4fb435880f90b921f2c2a5814281f3) (ReplayFast.packedGroup 6 0x94200dc009004e5602004c583026a009c3c4980108f6002436f86e30c1a1b3c1068747003608ac321804280131e242c180030d2208e40d9823d0cee00242fb86330e9e1d1c27b8712808701341bd8c268013160c3488789047206cc11e87b9034a05dcc0080710f3e04d400c80270c0617842a080090d465fd402186b11d16047412a813b0c2a31c404b81ef03e21bbc136875312de08fc355860a847f191440c92528087010c1d2423d8f1201c401385cf0d2e18dc2e6800703a60e9211cc69108fe18dca5a420d85021b440d9866d041908b63178210844f0bfc7fb9137057a4422112c7770b0611fa110c5cf03a508463588592834300ac0d041ff88a6167c10a81ff1d0d08360db97ec84171e6470e420781663d0a102c379029502ae0558e1d22ae10cc8ae40ab8156384421a9158815710c4055420384123672100c20b042a36320f6d05103fe42d208ec43920f6414a019c0cf023a07b4067867900664f420fccddb0402365a046c6170119028605082b683eb3b8c77087171dc900ce15f803283df3a4c75282b31c8507b61a981ec83d304542e58544839f3b2c10981d50b1a1d7c91a81cf057a0a520eac1d525f60afc0f48f528067415c1458033277907667e1827482a3054442041d5858e0d720a8c695244104760a8811d041a07647bb413f83de0aba08ec1d50b3103d62e584988057096494a80f503ea3bbc015820b1de23b44321834f019e38f476b98011de6080c0fc823f1dbe17842fc862d26063bac75a82a71d82209c0d2811d1b4103d612c820d041207cc8a89095019e464409f803d191603d209fc20d0412454412c80cf232207cc84a85e10bf24c0c88282a7225a209c05f8e2280574a5412c81f51dde1c6c352820b1da2033cc008ef31dbe186c1f3820302ee07e42f085f90c5a4c0c7758eb50c7e04fc15387531d8250042f981b90eda21d40158da083f300f40fc4203a4d61b8c0fccc8b0fb507be1858205040e3aec151838483d359b41068f5a83b3076415f82a5214107667c082a71ee907560ea8eb3054a3afa0eac2bf05663aa20c5c1bb0dbd00ce0f9820d0065054e1f0889e811b10cc320808d0ce100ce849803302423dba019d801210a188415f82b320d6417c4138de103aa1b7c0a9908f059e0b84019902310ea19040c5883d2bed07560bb81bb034a06cc847902320aa10cc32081d5011a097c33741cf85a60d620e4c3bf29fe489a0d4c0190ede1dc411e84270879066e1c487f3073d065e311862522dd06561968407071a0e0c177418f80d65eda0c1d015041e3b9a0c0c7930b061f020bec03900fa01d427f85810add05d62ef88e282e30dec4ca4155a25a085476041498c22052410a82111cbd05261278ff68257083c67c40dd8f7203743dd40f5a20a0acc7d540998b92108a04ac843114220fc43b843317fe1b0c309408d917e21dc04b8bfe80f706cc0e0863a80f346443d09188800704d40018095003201ec3c78583004e1714a0a80792b220264952808d1f321f0426a8f9300b204ac38384ab0c3e37d4117408d80f202340ba818e811b160c3c7800300f601e407a833301f202642e29415004e148c3c7935b050e0204197815514f60eec4ac976d011a05240598cc5197e0aa466041558fa205f20a5cb37013a285203cc09500f601e40a58155029601ec03b4155879e1dea0a5c079012a1e3c3f88c9f29121f343e7877b0bea06041dd40e9918a2e4a03cc5c50b06000c00c807b0f1e3efc03c855b031e060a03cc5830bb2009c03d8019012a17143c78003050e03e40cb80791f7e17fc328823d27760cbc0bb910d282a4d6c288851901d2052c53d8195033614bc239824702aa3cbc77d82a91e4505568328f0282971f44b6d8711001e54ca074c5830bb2009c03d8019012a17143c78003050e03e40cb80791f7e17fc328823d277603a41978307010250549ad86e70986096411786bf296e122c24291c12c86036c08d81090fa21f9c1cf814b069205c4796414b873e06a40a58375068e3ebc796414b873e05540e4814a82ab055436d41c9912627344f341a9976e1b845098be111262f3a0cbcb1519d608ba0cac5d90fce0eec08a836f0cea4e520c7c07b00060a1c197878f0a45060e28382868303000c00c807b050e1c341978f990ab505f611781952db505d604a80190f1e17047df876f098d03e60d980f88293339466982a919bd02060e1824c800717140018027010208c2095d4890b62006403d878f0b063e643e085330ab6192c7f240818b0617ac0018095003201ec3c780270c6e04ac3e081492912156c2d885b50f9a1f3c3bd8f35034a02040e784990a5e56b20a4c0950b0618dc2f580030032009c0a484c709560c3c1d24149812a160c3c7812b0f82255c0a1c0ad04c504ae04a86370256160c2f58003003201ec0138525028619fc2ad83a5047212ac30f4143812a18dc00c87b30b0617ac001807b0f1e009c79a86cf045a18042ad9261047206048e6412b9a9204d403d81748007000c04cc58300f65644a5b40038b0601ec01380990286089ca5b91c1000604d4095807d0666236c8f182628257160c0a485eb00f6025409580270132050c11394b7090a470400187b3065e04d403d817d2b3650949dc8711096207220bec5d906be0eea001c0270132050c113812b0b0605242f5878f0032)) (q (ReplayFast.packedGroup 6 0xd6c1b282050bfa02343a0827f03a61a6cac686c10442083c0c18e3d017603da046c05b000200542e5812f06b60d9412586b10bfa045402587b10dee1a1c94283e90d3602340f94069818e01a407d805b04fe1ec400083870912118410883db06f104be025822b00b501a609780690096016c118821f09120842097c12f00d301a4063c001040a012c02d80c706b634fc0b6899e818f012c11840698002012c02d8069018e005424486cd0e7e00642a087c10afe2c6469f952703a60742090c145045503ee02d804b023d031e00092c30096016c13583db02be052204cc1a504a21c5c16840799dde3d2c0598e22809704d402540698f761cfc090404b80d2012c04c805a8097068402d97fd0442600413f80fb00f2197c0254069834200040fe921d00b6045406383e32ffa0884368980100d103ee0d0805b2ffa0884c0080fa83fb07441ed837912e20d1a0e8c3db305903ee0d9827f00b601e40e881fd04ae3b0407d8e52805700ac176438d80561582113c02b044d0a3e015828e83db00ac0f64175805605d20ffc02b03fd0e160159730839300ac0e443838056489a0a4c02b029109ae015826a849700ac12542dd80560b72078c02b01e10e0601595ac86fb00ac3784133805604ca1bcc02b24f9095e015825680ff00ac03f423b805608ea08cc02b02310c16015830483cf00ac0f343738056412a1b7c02b22510db601584e486d700ac414404d805601321b3c02b09590d7601593f2831b00ac0c642fd80560bf21acc02b29050d4e01584bc86a300ac379434f80563fca1a6c02b0749028e01580a2869700aca57434980565e7a1a3c02b2db50ce601592b6865300acbca431d805658fa18bc02b120d0c3e015965e861b00ac998430b8056247a180c02b26c50bfe01584a085df00ac67242e9805634b2173c02b1d910b8e015913285c300ac81a42d7805642ca16ac02b1ac90b4e0158ecc85a300ac8a942cf80563482166c02b1fed08be015822e859700ac6b542bf80563e6a15dc02b21d90ade0158cc4856700ac6b44129805604a2158c02b06d90abe0158e04855700ac70542a7805642da152c02b1b250a860158de6852b00ac718428b80560dba142c02b06cd0a0e015907c84fb00ac6d7426d80564292130c02b1d6d097e0158e0084bb00ac884425b80563b4212ac02b22950946015914c849f00ac889424d8056383a122c02b22a9090e0158f32847f00ac85e420580560f920d0c02b00b6000408a81a1018f00ac02d80150cbe56b2000c02b018e016c000818986f22fca096c02b2789031e0158001048a031c1fe8014818f016c1bc8245025a136419c805b04b215cc10280c6825b00ac02d837901d615cc00c8243087606241f280df07122ff41fe8bdb0b7a467445388a9115647d4a078865265204b45f292e10b2a01b42408bd3047e15e2121c3730486037c1ed830d17fa0aac5c54245942a00ac02d8379000108261008df0833b0824015819d11463b1a0cec215033908260d290cb04123b8a121c02b00b60f8c4a641f380561eec41481f2819f00ac0678fe0847f4b9c3478585264213d429886350f7508f68059088847300ac8a1908903ee403a118c02b078d08ae01595a0833f044ca3a4163884e158c02e865882ab00ac63295ac824f00acac085d6812b00ac093408d8056568435885350d82083c67d8cf9091901a602d815500d2218410a819f1c4501e602d8177036e068c0d9808d02aa01a602d8079042a3b7c7758da11cf6012404a806907b63b5a03cce2300f203ec3028faa811b016c00a863308e6084401582571d22421c837902504562ffc0468875107a0c5c0b1422ba12207f477542218056000210fc02b0461084e0159002841b00ac81e41f3805602b4b2b8f3283df01b40358a35188e30fc5538399072e09ea0f1c02b096201f413d81b50b1608ba0eac42b2c81073e31483c2834b00ac8a84191805656020b6c02b0c0a56020adc0190879054e1488bd4811f168c2d78115011d04863dd86910dbe047e015816c819f012c84a82151d21012e0fe81e280670684015c803041a200c02d802b060e0f743a8804a8057200c02d802b07c2033a015c02b07c2200a015c1211006016c019802b0cbe047c0f79096823f0484401805b039e07540f9811e824306440d2880300b604841ee804b8056056c025860c82430694779812102a506460d288031de6064473683dd057a3b020d2c1a5100608361f08190834b200c02d81a50c0a1b3c2f380cf036609f476041f1886642420f7c1f321bd07560e78f8303e6054a0e7c1a5006641bc15f82bd054e3dcc7e4872d20c501e6711917323123bbc82380790119012e00a95610095067e0cf9188832300cc24d85ee82b70d440154153a792394a09fc1b90b0d047e15f90b0805700cc01590db02b63a9a08ec11d2316462438d90d4821b482464c40338bde069401940d9800e0882019c1531006087c01983810bda03641ef87bb03de073c14240d987be043406783810bda47fca25876b0eb203642b386cb2e32096c14a82bb1a4e0f02086c0cf070204fc69d811f021900ce01983812db20642019c12107be00cc0ea821283df1cf401941a58702200a09dc5cb0ba104768c790db0e2e1c9486e4043807a3912013c68b0c75006e19781808013006c00480271356505405682470e82) (q (ReplayFast.packedGroup 6 0xbb60008c2285bf000459f42d980022efa165c00114390b260008c20858f000461642c5800230c2160c001182d0afe0008bbc8567000419e4289800230d2125c001077908ce0008b44844b000459441fd800228320f1c00113d107660008a24839b00041df417380022f1a0abc0011789054e092807d09ee054c3a7405d8002014402e81cc82a7055c27b8071269a054c0ec821704f608cc08a81730cd5076627b815702a601c49a69223006217543b38115070a19940b9c9710515054e2d8815282af01c40ab934d244600c4092807d09ee17549a680d927f25c6c03885db03c605f20abc12500fa13dc3a7412589ee4fe49a6812502ae06f40db832a82af18b434e81730c9612fa0a9d3db0975049627b812500e21bfc37e862d0282054c28595e082a701f4092873906990496092808b00fa13dc2ea8357042e1d2a092d34d0c5a13dc9fc807d069a06dc34e95b90b66055c094407d8b8a01f439884f70bd6153425c846d0b664aec09280a7242e04a209bd15b0862457a03ec001026e16cc2d884f70b8a17ac2a6942b0a925054038807d25a64aec7ce80d92e3617542ed817d063a07f41bc8359083208643a68701096e14dc148815303b107f600085db00e213dcb8d807d25a6036495d8f9d282a05f41df81fd0eee24120fec1370b6216cc2ed807109ee5c6c03e92d301b24aec7ce941502fa0c742e285eb0a9a50ac2a485d503fa106429b82190e020fe49ec41fd80020efc18e854d28560a2c17882df044a03647ce802b0a6e0dec0fe42258e024f620fec0011f3a10f431981cb06690656000828b05620a441df413789ee17142f5854d28565054038807d25a64aec7ce80d92e36176c25c84bb0e6a100c09b82310c66142c0bec001077a065405541378c8657842dc850a82571ddc3b0412180020cda03ec4f700e204ac2dc92bb13aa0484258807d04f61d34118871128420e12090c12b0b7201c427b92bb1b76050420b874d0e0214dc00084f7007201c495d89d5282a05f4a2781b904ea048411289051f8504ae27b8071025604dc20b81fd0e9904de0958071026e07f635585cc826f13dc09b412b89ee18cc0958137824a1d34ae8822a825718cc39a81908243000427b94152e3601c42ed83bd032a13dc85f8f37017a457a083c00100e204da067c12f0eed023e09081070b52023c0674121820e1b34c0085a90b5e16d42d184190455041ec00824b0256092c24786cd0c62122c08398010512064415982bf024215042308129007e081404081fc857f197411542b3849618c4c0081910e6a0acc280822a8567092c245980104560ddcba9830c85131cfc0c842539e4202dc867424bb002047a107c7e70a75041e00085fb020e122c140821e820f17ec083811f025704ac67d8d2b041e0b2a095c487023e123c92686c102560aca083c5fb04560fdc31885fb028a041c32e800708c21f4c1b2824b07ee18c42fd94a10619092e1028677069608d6297877a840b161487341fd8cee49dcb20400d8a22003491041ef88b603620c7c465293a0362098c4e92ded043e3338661030d036651a81ef01b2314c129812f01be317206cc253000601c42ed80d9046a0814129971b188e027c562882d1122043c1c7800300e230fc62e84cb25a21b9c49880db068e094c0018c5d2e2a0b245cf40d983fa092c06c8205031e000409880d9040a01c41448c41057e26ac6238a37075e0e5a15fc00100e203641448c4118be1e9406c8a36851301c4098971b11b6311c51a8205187e4dbc1cb4131826207f610281fd01b231840978c5c83df092c62c4131849603641028131031f316c5188003169a2c2462b41318b8a036409882bf00064fe44d584c316a6000406c8003224a28dc102839904ca02b4032818f04f62bac1df9500826301c42e285d5022a0364102832718c228d461f971b0fa2236c0758c47015a2b8c5a8936f173e04c423184cb0d921e14415944703de21642aa950105b24e54144828a857f01c406c820518be28cc61e971b11b603ac6238b23173a2e3c26593e7057e14e440d937f01b60e1215fc311040909fe29393ee84d70e64b644257a49251e2125c24b04a70364630424b946a0814125800318ba2c245a8424b840a314c51a919f116621c44958b5081b303645a8422d864a01ac09c40d9840a08b406c8205063602bc4738a30845b081411689dd146908b618d820580023032082c09f13b61bd4b4340d998a60c6c2b98a35073a03ac06c96c1020907f60fe8c5318c20c9c5a8839b04ca50320fec8db173e21e45a84105862a04120f9c0012219074e000816902d60cea0e8c1d1057d060e0c1816c83a30b1c12241a5a08a10cc82041a180022a6206ec00101b9060e16182c11f5905b680f8213058a3d7a081c1031fe1057e12d86a1017e09320a4c001026d04d60008c28825f0004001813681f7000461340f7800229ec1c188c081b30e7412983d0818f00041994095812a08c4116821e812b1814c008095018e171c2e840c78c0a600404a80d90d2d02561a6878d07ae5f2a046c5d9019a1fac91b84c080d3006400780072a4e0bfa02dc0010775012e0d781ab0f810056675822e800300041f1804b0129000607d813500d2012c0468001002a016c04a822b07b61ac41c187d306fa1b4c3ba899e811b000408a80150b96012c02d812f0d62) (ReplayFast.packedGroup 6 0x88c0e08d89056a3642101c2c70e3a1c6411484e31b5236146db8db5050e07cc10c8223035e05dc1018da31b4a00be124802e84f3367c05b8db8847b0a9405b827c8407362c05b8da682e709ec58a83b3254102ae0f780ab09d205cc11e415380d60dd40a982c481d30c9c07441f783ee080c0f74273881e0fb406c42258e2a07ca0fec4e9077906861bd82c8833304743a382c682e70e241a1836f00d505c61ba81a082df527c035415784f21d24163414b850a01aa097c59b07b502863c9928f0f910256203843e80d7028404a806b151502860508095151502860ab8273064a052c22b812f180102560a480a1058e113c21d84570b0602540b8816e812b089421d8457065e02841638095053e0afc1d3817309ae13a40cc82d882e708941d38095053e0afc22b800308760cbc0508173089206661f0801908ae160c00185c50baa1e4c2329531076e124c2dd91db01b2092c1ff83fb1f264a3c1b38069089505ce0fe8457000605cc05082c700da06621d3c29f057e07f422b85830cb60f947f6959105b1089621d84570b06000c197879301420b1c3df83e500da13a40b8817303fa0666beb822482e3115c1f2806d0636116c0a5c1391429028622b8095053e2f6c097807117e61af40508c00812b115c21d809515d60522050cbe501422cda04ac45708760b1c138817117e6467c4598817012a052c0b783e52ede0854110409582e20b1c1388bf309d615cc2f1865b053e2f6c22b843b065e052c9b381f30129052e163817117e6467c459881708ae0fa4036814b166505c60ab829f08b62f6c0b88199058e09c4bb58867093e2f941d384ef076e1df4abc8a148333066450a429f88ae0a7c1f483e502de10ee21d8b8a853f11740ab84dd00da15dc22b8bf32d5a22ac14f83f317da17242bf831b01f90a7e0ab831b053d11760ab845b09ba01b459b89b91429116e22b8003180111661bf83688877285421d815688af2ff40ab83272e4e28521d5c3e3075511562e58453875a0f842f5442987de01cc214444f84d209dc112430988ca0c22205c03b0815113603882c68897008427696f088930b1c196824b0e1e45945f386e90dd62cb2223c433079511162eb82c6888316742d78128845b09cc116443f87da10b221dc31101da5c9221cc3b7097d09b6288826c88630f94215c3e906d30edc06c42f585ea1d7414d4309876e12ea0ffc35b03fd03de1c480f6820b132c08240f3af5607ba02ec0f300b906563e9819484cb0994184430186020da21ecc8db100d03460898092814b0294196401d803a03421d2c59d07b1065e30c8196800300041d2440f8856103a205c42b081510be215869e81b3117c06c442d88ae0362214c45901b1108e22380d88843112406c43fb87f603621ffc3ff01b1107e22580d8883b110406c4419887e036220bc69301b1103634080d888131a3406c44078cfa0362202c45501b1100e22780d88803111406c43fd889a03621fcc57d01b10fbe21080d887db107c06c43e98b0a0362163c2c714be0c6cb9d43b986de0f4c1dc9196877b0ef470e43e78aa6535a1f2c69501b10f8e27f80d8802b2c5400a43e189f203621e0ced72aaa3cda05cc3c107c202e405f8e3287c3365405a8db087bf38748189069223e2e0c75c43dd8e4e1c6485643db8b5204a2172c2e52e6d04664cf81192a0d0f662d5800d09210f56805842f086a376a156d089210610c46ef423988b6036411c83d5055a37b21eac42f086a37aa11cc45b01b243246f784312185080610082208417023c34d942e83ef088411c845b01b2402c0fb820a877b45f4219916a84134624711843322e507d605981f4840708841018209086240340fb908284131384110420387aa0882100c2090402080a187ced91b323b8422d83bc83db07b4187437f89e60362149c7970072005c149813f02c107462bb837f0a3d03f699491a928be03f20cdc19b0659060e120811e82db05b40c181d087af15ac10e40ffaa9648ac07f4137826e38521e9c11505150e7e70f843122d902ae05581ee865b4dd41cf832c87170e2c06c43c98bb20f220d2c1a51ba90ab68608433219109b62bf928f09e1098615690fc84bf09b413080bf04bd0a5605d80c105290f2e22e80d887931f4408a848c875313ec06c42d7a54a0362153c27707510a8615082d7054d0f1e420821e878337a474c80b31e2d0efe02d837902c105fe320817f0a410b5e21982d68057116c01580d8877b10cc06c407380e603621ddc22309290ede20e80d8875f023c2eb43ad8b0203621d5d51501b107fe0f081df0a1105f6a9880ac81074edc06c407d80fa020c0be89ab058905f603885db02a70b04092c2db03b101f6092807d045d04962e28153024a13dc9fc971b00e2176c95d92a511ba1c14b4c80d9289e05f4073838483f300ac0ff8479085e10d40fc8e1880030004afe4171800205c21d4c00110e5066e000819a81d3000407441c9800207221d3c0010f55045e0008116863f000418f42dd80020b721d2c0010e3d0e7e0008406814b0004052432d80020cb21cec0011f850e5e00096fc871f00041cf437d80023c121bcc0010fd10d960008daa86af0004b3e433d80021e92140c00105010a1e00082868677000460c43378002304219ac00114350cce0008c14863b00045c843158002307a178c0011835)))) (q (q (ReplayFast.packedGroup 6 0x5f423a808d0fa246f4095c06b077e0342046c0110e1e058c230806b2fca092c06840178c72010447f884102820bfc00b840f09e2023413d85d7069a022c0b6408d8082005c04697e713160b1a046c041002e5f9c0a080410c7223fc17f8017081e13c4245808d02550546196824b017104ae0a080410c7223fc17f8017081e13c41a680ab8116098a046c217033e05f40a44017802e0f840a44017808218e447f814105fe0fec069849d0476005c11180ab00d20fec195808d01520544215408d87f6023416340ab858e210431c800d028206f41fe841d037249342b1875b04520a6200bc0410c7223fc0a082ff07f6034c11d82c701ce01a4420800d03ba005c11a93a507ee1694233812b036a06f40d3841d052602ac2a083fd0ac504ae16380e703ea06dc1f28e45069a04ac675839d040507d616383cf290e00bc70e81f5035908ee420827b0bae0ea420b874e82d34a3c131408d8eee4b2c0b4808d04ee0d5a11ac017092e119c0ad42298d66193c21e420f80e20a1a102c66700de37e415583451bbd07f61438262834306840f741d387c60b1a0dcc5d5029106861ea82ac82eb051410787d720ed0346068834e8297587c76b40d181a2052a0b6d7e704c505ae0a08387045d05a67798e27018246120aec1c1026d051e15c8ff4826f0ad418c410f83fa07ba068c0d10745039630c8186818b051c0a2832900d60d3c06280d186860d0483140c5828e0514194806b07460d3a055c121073a42a204ad12d224e1c5c897408d9d4e03046f9402b802e17fc2fa8593058e02341fd847300561934329829904460864274917d1dce4054087908c8057023429480170bfe17d416383fb01ca144401586490c8e00b42748d73012a110c9654095afce4b2a015c08d0a52005c2ff85f50b260b1c1fd8487005603942888019012a13c4055829904460864068805909d25f9c8af917d2306095480a908d02ba3872055c2c70ca202ac09084e9230a09546b982e504c102ae16384e9230a095415c9122812b0b1c00c800f084e025432795f50886158c276839d0242449c70184352245025632c879d09d20e740909122811b00ac07285c70a22005c30080190926480ca039459261a169423284f10a9e0fe4046809527b202ac163870f0fda03141eb8b7707b20d6c090899e818b0ee4035858d09d20c5a055c0170bae1cd4304812c812b18040b481d302d6491c0ba408d8b8e00ac98683f92406146400b85ff0bea11cc3268647005a02541638593085e02340bb86c709d2537c80a40958c8e175c093867b0aa1023601682c709d24b2a016c73f058e164c21784e9044608640e190431c3a4234773918321de4052015c0e50b8e144400b86010bfe17d400c954d0a5614bc3c88493012a501ca2c85a50b6613c422181a9018a13b40158647011a03dc0e68136805714bca03801901ca17fc2e384930b4a005c300954d09e206a427680c50a221e44295844304da1194a2c8163065600ac016873507a60b1c02d80ab0e1d005e30085f5002e1dec2e383c5092a14bc0944017802e125200fc3052241005e00f80170c8e192c3be8601045200642ff84df0c92103408382c70bea172c10f81c1038605b41e2822f03ba04a435d84e903be16ac2d2803f081e13c4294928f0f920e74209416d84420684267823a803f005c3238601045200642ff84df081a041c16385f530020e940db81bb029a080c20783c503ba0e741c085a508d214a42769518802f005cc008229029a0e9408382c70bea172c1e283f7092e4e941c085a5003e05b432981b90a52103c073897107fa0814a43832a840b085c0d983d32dea01ac1ce8317206e449a0dcd71d029105b600b8229074a172c1e284970b4a11a41c081070032055c0d193d902da08f200fc5ff0bea1e4410284c5036606e41a6832b290e4a3c00f416d858e17fc2fa80190a82193c3ce8121073a44b4334912282cf0eb42bd840e802f08a40b385cb020e18042fa801902da08d48cb858d0f3a236c24b93a5002e16ac2d2870f27b208f20b3c60102ce194c0ab81ab02e908a60838287045109e601f842f083e54641fd80d2847b00fc2fa865902c60fb4278840e802f1254007801708d2220c19042358c0217d41a58235061908a61e38494840744741ee9709214d06b67a08f3d0e2e3cfa06bc0ad0171031600c80d709da49fa061c07d058d02f638a8286817717ac4c583ac816f0eb49a1407584ee09a416f402f89860b1c27484d709c602ec101802f017a02dc06187190e3a01d477481171d4101d621c80c5050e3a7c66d8cdd08061014313805f09a60b7c5aa8a73071a52ec4f78037045a01d45b29595088503160bb81ad1d3e100c20481bd1d3608c40628e56835b05dc0f981ad0432070c73c8e890c8a578a061c0b7017a0b4c7518287036a06fc73482b51d7900be26182c70176080c271802f1c76030c78f828703e606d40bb81c31e023d1439186191e92061c10c8654805f0b1c38c8f4b058e1c7439084c309d202ec10184e3005e0a1c790402f82ee00bc78e8403037a102478c82311dee03161088814805f05dc16381f3035a06d410c81c30caa3bf471b802f1e1102ee16384c3052a030405d80c50d320a1c0f987190e3a38e471b8223038238a415a8e2e84070b1c11e82790e321c7410180b7066236746cd828703e6) (q (ReplayFast.packedGroup 6 0x10dc09f86010c963cd49b58353018e001417580a9065a02e2026c11f000e010c0aa85e50b7605042a0867500d6088c10e830b029217a403882c709de0f842e594e90f72001441080a9040a05c40264043829217a427783e100e2175408f8007028a088c07a83f508ce010c06981032f260372081c141029e150407c40d38292051408f800704460fd42e594a3042e046c01e8141041e053c0d981a301a625c4917959681a70a2c0954043806206dc217862d008600f40a085410f7a5e4c34184df07861dbc0699217020505160a484ef028504fea8c8436827733e468380b51a9104c6239805d0262198433381870275047e09781f30e82047c09781f3011e0ea43a187412ffa088410482151dd604ee6d084331dbd04c684381f11bc504be096813b032104a68638df30866435208cc1ff02c1044e1a6880900ad044600683ba821b0784035410980ee0f3c323821b162a042424a410b8f6e5c7202bc05709290426006822e8207150433f84df07ca526418981b081e30cfcba681d881d3077c03540c587fe07ba04dcd5b0c8e1f9c06284ae81231154003809101361ff401240e380da198ca1180e910010096163802509d2172ca0a9657017604c408b90ce81230b1c22a84e9000e038c95d810b081e02b404840e38c6218ac0be81ac8157172c2f281e4812300ec372408788865f9a012c26900ea09dc01240858d32169c0488b1b010e021471a40919e0e02cc73b40518e9a0142030c57b0291016e3dd87c10b9e1502012c09f03c5001e003814906fe1084056802500c202ac0a4800707c6175421184190842100400680e300b60de410f82eb0ac6024414340e38292003400385d507c20dfc2e280ab00c24e5411740618156001c0a4837f015a17141f183e10baa1084012863100c200d491c40ab800e05241bf80ad0b8a0f8c1f085d5084610840558631004a0f04071838f065a1e6caa240e3822a5bb2055c2c7015615542d68d7d1aee1fb438b870f1afd02ae05685c50142034405540d7848e3cda068c11506b902ae00185db02a6029612682430166096a050c2c70e1e49540568093848e3d32048c2f7039502366658d05016633d203ecf031b9a02cc7364073823240a2034d16122ca1c5c8b140618c62213a01ac5b5022a0df2003c0070291009667c8ccd0166341a003c00d0b8a00d4318848b004a0014003803b007e19ac1a396e3014e0a3c03095bb06fa1fba030c347014a092c1e0405d9dd63d1c0598e20806b171401a81d50cd600d40ea85c5025204441a38441001a08bc2ea894103360df40ea810c806b17140068035045e01a402e866b007e039c06a830c80bb175435d81eb00ba1ae41da806080bb051438883d903d6016c2fb855c806b003401a848300b90186196824b103d01762bd920f0baa046c084822f0af6483c071805d237a0c3202ec377061900d6006857b241e00fc01285f900ae01749ee80e3006a0a741864035845e00d42bd920f01c6006428885c50baa077c2788425061a0b1c14d82e506c60c8c04c9193026e051a02ec57b241e00fc28885c50baa0034038807d04f61d0c01280dd0bf20acc4cf837308d60a3a02bc00d043d014614c82c680830944392823e801f35cc6a587211b0100360a4800f0446005c0a080410c7223fc46e8025108200342ea8051075617541fc94c12b7648e42da8115093a046c0cd83ef00e61aa406c80a106fe016c06b40518c72010401288dd11fe21040069451082e5b5491c811b255500462ec8953022a0d7c1ae400f8292210402b81b700a2005c46e8639008200941fc800f08b202b2007c017008218e447f814110822374012805100ae085c0d981b703460be4008805d001e0bfc3e181130baa0fe4049966f08de131403085db02a60dacb2b824280c3044c049846f0b6259bc00b80410c7223fc0a0800f05fe1f0c46e8011004a0fe44208177001a0db407882f500c2157c1f684191342056c0178905073a0f7a030c2f30205004600880e305fd01762ea83f900420fbc06c837f015a1f2423a805d022a19ac16e87d10fd611c4084405d80d60a5c02d80d080af014400b88dd0c72010401283f910820d3402b83ef011a0b1c0a48091065608dc1bf811d2772018402e80030e1d024600b88dd0c72010401283f911fe02b41bf85ea811b105c06c83e30291015e1a68051002e237431c804111fe050417f80ab09e1014600b88dd0c72010401283f911fe21040068141036a06f40d3813f2b9201cc20e834d02ae0bfc35b87c309e2038c0dc84c50122077c04591eb2fca12ec13a81750e1e0e743f382fa802f210402086390282005c0078107058e023433a8057036a06f4039805500a2052420791df26460d842a085e5023a1c441a6405780ae04bc111848b065504be31c8041011a0e040a4816700ae16cc33a8107002e004442081dd07c2103c9079209025e003c1a38675028202940c6834d0366068c1df83c0825f54c4b6c8003025e03e40a8412f858e11d43d681a30e1e047202bc08d025e005c31c804111fe003402b814902ce4a3c229840f241e1d54b6181a90bca05f2046c017242e14a431c804111fe05242f581490372046c00b92170a52041c1638639008223fc420800d0282122c24184ef0b6e02340da81bd11a204743ad8228811b004400781410286085c0d981b70346) (ReplayFast.packedGroup 6 0x179401e40618bca01c400c803d89be02f2010c1b9002e189c005823100425164038821b01220522010c1b903ce00e40058021005b433c77380b51e8500862e5800b015a11949a884b521d1005e2e580d70072002c0a0821d0446005c01e8493027a5164a0385a50096010c36380d50656008417a928f00c225c200fc5cb007206e4005802d09265164232801f04324a64025805900bf002c05e8117021205dc0428e1c803f002c2e5802d0926169409e81b90c4e007c153819f00be05ec069401f8462002c016945901e2172c2498465280e035c0dc8627003e069c324864d038e52ac01b827500d60e7200fc1770016501c069801f09e20fe421440d3801611cc7e888152181007e3bb800b04ee0d5c00f402d8b96035c0dc85e50c4e121c0b98019005a034c0714173807e002c0d3802b081d034e01c85cb0016103420180d31a86340c66340e38c4e002c15392651a8635040d4402d817a00e42e581b90c4e070c016817301c6356a016d299090e00e42e585e50c4e002c016840d1ae6034a0dcc00b00ae045c2e593a5015a3b9c1038e1c82330eb4216406b823201aa00ac7150029042638a810881231c5404840258e2a0092068c0d100d5028638a80a08023004403541598e2a05620d8c71508a1020e04182c682d71c540b541ad8e2a14120d4c71504f100be38a802e834f1c546e3419f8e2a10ba015c7150055066e1d782c6822f1c5408b419784160b1a0cac3d300d5064619f832c83130cfc0c4418d83d201aa0c1c7150305041e08382c6811f023c163417d832a01aa093c127058d05d638a82108013002416340778e2a01da0b8c38500d505b61c1806a815f02bc1634169867e075a0b1c2dd00d5000619f800082bf1c54342415d8e2a2c520adc715048101fe03f806a82af1c541e741558e2a0e1a0a9c71503f5017e38a805e82a31c543d8414f8e2a5a920a5c7150f19051e38a8396828b0bf403541438e2a56ba09fc30100d5022638a808882771c5492b4131867e0e3a095c71506a1048619f8f0a823f0cfc91d411d8e2a48e208acaeb058d040e38a89d081eb0cfcba640f1869201aa071c50f00d50376bb3806a81af19ac03540d38a1a01aa063c71525f102fe19f86ba81731c54b5740a98e2a5302049c7152da901ee46d806a80eb0cfc2f6407388c201aa038c7d300d501be3e8806a80b71cd416340558e2a1c32027c7150e15013639f82c680970ac40354043851601aa01cc11500d500d61ad806a80470a440354013867e092a005c11f000e05241f080230016004c01a85e508ce03d2009c14907c213bc0118d1f00e20b1c08f85bb029e01dc10f8c510386026404a8013056a4072009c0130e2e0ad480d4013856a405a005c01300165f9a01ac1490bd2008c0a483e11a3e00d40df81c3036a172c08f8007007200dc97f805b072100e60a483e10046347c01a81c3036a05dc2ea811f000e11ccbf380390432010c040808711a2145469b87731a5233e40cb8186808705241f084ef0046009c2608043065a0de406b4043829215042aa80350072121401183e12fce015468f81bf036a17542e581150a1a0e843ce80728073008c0a483e12fce175408f800702aa03d42d580870a820e84aac9216806b05241f084ef0046009c68f8071058e175409d80390086021c01a84c1043e1c3c0de811c808717a40a44035804600e40a484ef00e20b1c1f080270276175408f80870efe1504260870f006a036c08d848d0eb6150c3ce80431e42038cb2b404384d209dc03a80b103c500d61c08675068e00d40cd814a8073047c01b80390099009e02793b32fcd008e0a484ef015a0524011807103f9008e021814900e20b1c27783e1023e001c03780ad028a008c013804b01ea08bc233807b0e1e01f4052807900ba070409b82a9056a529c0e790ea80bb45d438b805c80f7236c64f81210c1d012e011806f023e179408a85cb003216ec0a485d5090a1434a538145043213bc02180ad00e20b1c1f0800700fa02940ae8130804f00640378145022a047c33a81490baa172c2aa8027090a16ec2f28219079214343ce82dc804f047c0218023004e00640a2814909de02b4038800701ea119c02584c10e1e15d4049404b815a01ec03e81370149009e0a484ef015a01c416383e1023e001c1d087ad0b7601dc8ba805d0e2e0822011c01900de05140218115023e19d40a485cb000e02a407a846700460d942a0879306b253fc0134023823e001c07a84670b96528c1fa8149000605142f4867502ee012c05c81c109be1ef43ac81c902c2008c0a484ef015a010c1f0811f08e601f4052807906aa20e440580bf00da53146d040bf856a3caa05cc003003607243dc40a9800600642ea811f090a16ec2f282190a1a0b7433f801a80df052403884ef07c2050c03582c704b202b405280f100da23246de809d16c501360c682308087052403884ef07c217542e5811f000e05042f4804302aa19d422085bb0bca088c026814d05fe01bc2a0816880df0b1c2ea806f1b8e098c324928e80df01ac037866302be0dd4162406f80d601bc078806d1fda01d46f7406f85420aac05f82e6809b047c021867500d6001c0aa822302920f84026831f0566097c701806f02e1013608f800700860554111821d0b7605242208675061617a427783e100e217542e58003009a))) (q (ReplayFast.packedGroup 6 0x24ea7b80088123002400080c6811f002400080b8810b0004054800881070024000809280ff07140044077970e002203ac0090002579a037d4ef0011019ea21800880c300043e1405fabae002202dc2770011015e392800880ab0004933800880a71c9c004404f89920022026c7290011012e2758008808f0154004404389d2002201ec001058100ee3768008805f09a4004401b80022d6c00d802d800228fa00dc00904ee008404e839900ca01b41bf80ad005a0f9400d402d801202f4b0b400f800231f4004800104ee00b451f86b52552003a016c00114022c2458e402780022e92012c02700560004012402b800231f2013c001147e000400480210292000c64084a3045a31a4557802713722d6a013c06300da10c2012ca3f16122d6a010c009000213ac2718c75001213a426180b6803f013c004c0090291005e2a98ccd1ae2111c6bb401580022d6a008c001190100260088015013e0024061808309a201b470e80271e8500560008a3f0002004426580090186020c03692bb1c3a009c2058f43051a011a008c0010012030c0088a39016e137403692bb1c3a290c20596c48023171400493f90186324400080c30bb60b6c00a8336801300440618a490012004405780c3002e000c00f811517560c444738b64803f005c0018009015e004407581d30aee130c0618ab52e3e03fa00bc0110bb6005c16d80c31921005e0008011001202bc0618c6b1472000c633801596122d52008c001002a28fc004831b0022074c0368009002a02bc26185c5002e15ec07e886b111e56fca4986e7003e0dd40b78a66803f02bc1e683892ad627ea00bc011002e005400480af03a62bf4529807b019e27f407a82448023074c0368009002e0054057801f1412074c0368009002a171406188b9062203b440d881d04de223442983f107e656fca4986e7019a27c42bd90f306e2036c3b188eb0021007e5328a0b064e03b4a0c826f0ec60fc41f9959714a5005e00a8009015e074c0018017022a282c45c881b111a56fc4fd401783a60024057800300da030c68f80ad0b2e36f200ac009121a074a004c00103a6030c0048335066e10542bb8ae50fee3fb418383330cb6000c19d818101de0c72004c1d30186005416580eb00120bc42df83f301c20742004c0c3002a176c16582db062a000c176858303a6002416f8007013a0ec487980db020100560e98015159256fc0f1401583a6225441881d92f6202c406d817080230004008806f00f653fc0ca400f80f63202005cc750003041c0058015000213a402f4001801e02f40058001054e0054a2990cc801f005400b80ad005e05dc0078001001611cc02880671dce45f40888219202a03948464017801605dc00a818f09d2003c000800b08e601440338ee722fa044410c8661202a061c84640158292003c00580172bae000c016801f007600f42748025001a008400a802b002e575c01d802d003e00f427480250042000c0ab86a8807b00ec00f8001001607bc1fd80208077007c000800b018a13a4016800b002e091c7a140258002002c079830f0166387200fc00b003e00ec05f401f8016000400f8017092a0574328811909d200b40128f42803f005c03b85c30016007a016c0170159008600b8077001e003400a80010016059c13940178b86002c2328493001e54c42dd80170076007e0b385ea802f005c274800b2a2d005e000800b075a0da2007c12f044a113404782810002002c0cb800f03ee06840f781a303f2016c1de81a522ea139c1248b70801f04bc14081b50016065c1154001801600040078107002e007c0ce81dd007a01d40214017820e003c000800b002e015a00fc1c10501003e000800f088a01340c58126801f172c000800b001e05240858453033e0704048802c801f189c000800b04e20544010805302aa052c00f804b0502003c03f8d490319012e0e081bb0935007e31385cb0002002c08581a708a5005e0e080bc8003018400b80a3003e13ac000818904410006030801f09ae13ac0518c89010a012c00580ab002e02d4030801f09d202f408f822f0002102420685cb08ca063c249809b009e0ffc20f8019189a13040a9928f093902fe01b838c816b018400f84e909ae13ac051800b0612322200fc0850096007a051c0850b9601840058453282a067c0e180ba810b172c030800b010a052422984e9012209c486740918016172c2f5854d08a613a4a0a80570c4e069c323877d004e4b2a042c00b298e094c0058a44805b002c2e5845309d200b203fc271001608fc86784eb0311018600b806100fe0184005819b024e1114a038169025901fe2e5800b02250186005804d009608bc05f81dc802f005c083404b801606dc1408110802f005c02586470016172c05580390212013c232807f01b9005e00b84e90016017e0c780ad005d012e00b804380860084274800b092a0fecada822504e2002c100832b0182190c75087191d45010e0b5803d0c4e052c0a8822507d634e40c6403d845e1b441a640178016005c13882251a86350401e80a303da0504316814b02a2063201ec017044a002c0ce80218c4e05d200fc00b04aa002c891800b056a405200bc1b90042086400b801f0b9600e4005806101e2012c0218059252e00f4249846500bd00f631385e50a820864021848711b200f43ac87bc807b) (q (ReplayFast.packedGroup 6 0x24065801f1be602f41978004801300040368008800f00bc04e8006801f018c017800100860024049800d14ce00cc00c8a63001e23f4438801d002d003e2c180011a3e17540178067006205c43bf803701023524043400d8002000c531806f006a282401e807a801300042bb880f1022204c8fa92e5110a4ca44368049008a298c0018a6700620614020400780360192000c015004200940008063000e091c064880f23ea223402480291491001e0008063004a008400a8b63048e27e42e98065018e1b9c05a816f0059000600485db0002001c0018b7b001627e2003c001002a2d8c5bf803913f1000600a80a10012000c01283ad0b8a176c0088015048e0034013800b149200ec014802b112a196c4388007002e154c1c4803d0001003600a8a6319220124a2280288013005406e8023001e004412a800d202a00241618339230a01847d14009802a0374007801100460034009901504aa0b0c19c82b5230a3e8c89180090105004e00a80dd00250036047800d002500b6016804c80470054007802501ba433a007c04b00463222002c005001d0136b39800e809309ac00740478272003a022c0c5001d0106253800e807f2c4c007403d8242003a01cc0ad001d00d6055800e806702a400740318136003a016d36f001d002e16d800a805701fc005402980ee002a013c327001d009602d800e8047013c005401f812e002a00ec31b001d006e1cc800e80330e6c007401787a2003a00ac1490b8a0b5a009c4110015004600580cd0025003e0078289002200540018134802b176c0a4401381b6030a008c2c50022037c0ec401180160494162400f801e0522003c0d9000e0f2a007c00f00c607640098232801f00541628583002e01b42e285d50bd60044003800e8023033405f8e22801f002c6668e1b07e603ec88780110ee2003c36240178016005c1bf81d901d60b240828232802f171405d401580160cf40ec400b801600f2009c021013d0046aac959701c20fe2007c11b024602ba004c0110f661ed4030962f0012145c2889815002d00263da87af0022005403087b301aa004c3178771003606fc00780d72a4e485c00180a7011201e4050800906fd003e00780d68027004400980bd0f6a1ebc008801500c21ecc0df832f01ae53fc007800300be028c1bf813300fa0aa40368dfe8027018400880190f5e1ecc0098055003606fc0d5832f01ae53fc0078003039a01a4050813101ee31ec039401b817a0042009c0190bfe156c3da80110f6602f419794ff0b9e14b408d8013039a04fc0c8806880231ecc00880cd0c5e01d40288007003618bc02a80852f963e4c0bc85c9023602ba00dc0d31a95004610f8033001a1ecc4ab80110f6a066487981932d4605e400e8041003604a402b91011f4d006e3d981990f6a006a00ec7b321b646240269181003a6004003401d8f66255c00881990f6a43cc0bc82090326006e1e583b7008d004672389570f661ebc3da80610c0a006c11c801103de0134029839e8037066400d800f81c2003a00dc5d5282a098c1a6808b0966011200ac0f92f25004e05c80852f9500461de81ee800b004c0088015042e00140b889e5039a0c6c7f58227055253fc8714015802200e40b88163002a004401c817102c617140be85d50036070c071822f0122189c0a280af00b202341f380b4800b086400281af01820072002c01102e203a410b82190026007c0058005006e00fc053807d056a59d200fc0e9003213b400f8161006a0c0a00fc5c50432002c2a785eb000e0c6cb3a4015811201d40598039003217142ea8171045e00340a681a30062005200dc013002200e40be85c50036088c00ec31b0129006e117801b010604dc18d8ff4803717542c180cf2f964d9a009c0110026006c00e831b0fa900760d581b3037e0b44126825b0506084c877820c8037022403a801b036608ba00dc08900ea02cc01c80190b8a17540b8822f02ca058c006814d0346005611486b3003a039c00f86832b2d004e00980110432085c0b88099011202c4060864f003602cc00a401b8432026401081bf04aa4d6c052401581d200640e5803700d627940e69197059a097415182ba8027004400c81c30382038c009810d002a137c5168213049e0af4122401580e200540b680590149005601a80230eb22794113401381c606bc0e180390b8a175411786271ab602bc15b82e905de34dc16790ef05a90046009819100220dd418d825c80230dd40df81b3038206ac15782cd05c60b8401486190c82012493d817f04ca02dc533400f81ba001c1db838a8017002c007805b004209fc1c980148017002c016801b001e016c9b480108037003c1ca805b0006095c015400f8292003c012801b004d002602e8008812b0254004400180020342050c0a1001101a603480088083010400440e382b20022070c0010362002206ec009000206b205dc0bb0011036e112800881af043c00440d58002060c004409981320022069c1db0011033e004800102bd0336000815b0011031e4648008818b213400440c3ad520022060c14f001102f605e8008817f00240008146817300240008142816f099c00440b5a4aa0022044c089001102ce09d8008816304ac00440af8012000408e40ad89460022055d5f9001102a620d80088147040c004409fafae002204dcaf50011) (ReplayFast.packedGroup 1 0x144fc80010292001403680250bb6002c5bd800316fe007402340058292003c0178001008601b4003800d14ce00cc01f8a631412)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35667 : (runProg 6 (evenMask 217) (s35667,get4 s35667 0) p35667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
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
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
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
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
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
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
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
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h62 h64 h70 h76 h78 h79 h80 h87 h90 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s35667 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3335,Z7459,(R u1 Z8 1)⟩,⟨Z1105,(R Z5250 u79 79),Z1105,Z1105⟩,⟨Z1771,(R (R Z5752 u62 62) u126 126),Z1771,Z1771⟩,⟨(R u113 Z2512 113),Z6839,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z194,Z3652,Z7612,Z194⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R Z5361 u62 62) u126 126),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z1967,(R (R Z5837 u62 62) u126 126),Z1967,Z1967⟩,⟨Z2664,(R Z6961 u70 70),Z2664,Z2664⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4198 u79 79) u87 87),(R (R Z7726 u64 64) u128 128),(R (R u12 Z588 12) u16 16)⟩,⟨Z1410,(R (R Z5492 u62 62) u126 126),Z1410,Z1410⟩,⟨(R Z2097 u72 72),Z6134,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2819,Z7079,Z2819,Z2819⟩⟩,⟨⟨Z994,Z4604,(R (R Z7839 u64 64) u128 128),Z994⟩,⟨(R u78 Z1548 78),Z5653,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2273 107),(R (R Z6708 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3005 43),Z7236,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3436,Z7490,(R u65 Z34 65)⟩,⟨Z1132,(R Z5273 u79 79),Z1132,Z1132⟩,⟨(R u107 Z1819 107),(R (R Z5772 u62 62) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2530 49),(R (R Z6877 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3722,Z7641,(R u8 Z310 8)⟩,⟨(R u26 Z1308 26),Z5385,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2018,(R (R Z5860 u62 62) u126 126),Z2018,Z2018⟩,⟨Z2680,(R Z6978 u70 70),Z2680,Z2680⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4296,Z7757,(R u80 (R u78 Z709 78) 80)⟩,⟨(R u26 Z1428 26),(R Z5527 u87 87),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2178,Z6314,Z2178,Z2178⟩,⟨Z2850,(R (R Z7117 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z1010,(R (R Z4686 u62 62) u126 126),Z1010,Z1010⟩,⟨Z1584,Z5679,Z1584,Z1584⟩,⟨(R u109 Z2316 109),(R (R (R Z6730 u64 64) u70 70) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3067,Z7281,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3501,(R (R Z7551 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1157,(R Z5291 u79 79),Z1157,Z1157⟩,⟨Z1867,Z5795,Z1867,Z1867⟩,⟨(R u49 Z2579 49),(R Z6904 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3795,Z7667,(R u8 Z366 8)⟩,⟨(R u26 Z1324 26),(R (R Z5415 u62 62) u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2048,Z5986,Z2048,Z2048⟩,⟨Z2737,(R (R (R Z7000 u64 64) u70 70) u128 128),Z2737,Z2737⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4420 u87 87),(R (R Z7781 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1467,(R Z5547 u87 87),Z1467,Z1467⟩,⟨(R u43 Z2222 43),Z6470,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2882,Z7160,Z2882,Z2882⟩⟩,⟨⟨Z1033,(R (R Z4732 u62 62) u126 126),Z1033,Z1033⟩,⟨(R (R Z1624 u79 79) u87 87),Z5713,(R (R Z1624 u79 79) u87 87),(R (R Z1624 u79 79) u87 87)⟩,⟨(R u109 Z2356 109),Z6752,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3103 u128 128),Z7418,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3595,Z7586,Z139⟩,⟨Z1206,(R Z5309 u79 79),Z1206,Z1206⟩,⟨Z1889,(R (R Z5816 u62 62) u126 126),Z1889,Z1889⟩,⟨Z2640,(R Z6939 u70 70),Z2640,Z2640⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z3860,Z7688,(R u26 (R u12 Z475 12) 26)⟩,⟨Z1388,Z5453,Z1388,Z1388⟩,⟨(R u8 Z2064 8),(R Z6062 u70 70),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2784 u126 126),(R Z7022 u70 70),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z959,Z4540,(R (R Z7811 u64 64) u128 128),Z959⟩,⟨Z1507,(R Z5569 u87 87),Z1507,Z1507⟩,⟨(R u107 Z2240 107),Z6586,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2942,Z7215,Z2942,Z2942⟩⟩,⟨⟨Z1077,(R (R (R Z5220 u62 62) u79 79) u126 126),Z1077,Z1077⟩,⟨(R u80 Z1665 80),Z5734,(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6814,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3236 u64 64),Z7440,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R (R Z7467 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1109,(R (R (R Z5256 u62 62) u79 79) u126 126),Z1109,Z1109⟩,⟨Z1778,Z5757,Z1778,Z1778⟩,⟨(R u113 Z2516 113),Z6850,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3660,Z7618,(R u65 Z231 65)⟩,⟨Z1254,Z5368,Z1254,Z1254⟩,⟨Z1980,(R (R Z5845 u62 62) u126 126),Z1980,Z1980⟩,⟨Z2668,(R Z6966 u70 70),Z2668,Z2668⟩⟩,⟨⟨Z618,(R Z4236 u79 79),Z7733,Z618⟩,⟨(R u26 Z1414 26),(R (R Z5497 u62 62) u126 126),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R Z2101 u72 72),Z6186,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2834,Z7090,Z2834,Z2834⟩⟩,⟨⟨Z998,Z4620,(R (R Z7845 u64 64) u128 128),Z998⟩,⟨Z1572,Z5658,Z1572,Z1572⟩,⟨(R u45 Z2300 45),(R Z6716 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3016 43),Z7244,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,Z7507,(R u1 Z38 1)⟩,⟨Z1143,(R Z5277 u79 79),Z1143,Z1143⟩,⟨Z1833,(R (R Z5781 u62 62) u126 126),Z1833,Z1833⟩,⟨(R u113 Z2550 113),(R Z6886 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z3759,Z7647,(R (R Z348 u72 72) u79 79)⟩,⟨(R u26 Z1312 26),Z5389,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2023,(R (R Z5866 u62 62) u126 126),Z2023,Z2023⟩,⟨(R u49 Z2694 49),(R Z6982 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4316 u87 87),Z7763,(R u78 (R Z722 u70 70) 78)⟩,⟨(R u12 Z1433 12),(R Z5532 u87 87),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨Z2196,(R (R Z6346 u64 64) u128 128),Z2196,Z2196⟩,⟨Z2859,Z7131,Z2859,Z2859⟩⟩,⟨⟨Z1019,Z4700,Z1019,Z1019⟩,⟨Z1588,(R (R Z5691 u62 62) u126 126),Z1588,Z1588⟩,⟨(R u109 Z2321 109),Z6736,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3077 u64 64),Z7288,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3519,Z7567,(R u1 Z91 1)⟩,⟨Z1161,(R (R (R Z5296 u62 62) u79 79) u126 126),Z1161,Z1161⟩,⟨Z1876,Z5801,Z1876,Z1876⟩,⟨(R u113 Z2603 113),(R Z6908 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3813,Z7673,(R (R u8 Z378 8) u16 16)⟩,⟨(R u26 Z1330 26),(R Z5422 u87 87),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2052,Z6014,Z2052,Z2052⟩,⟨Z2757,(R Z7004 u70 70),Z2757,Z2757⟩⟩,⟨⟨Z883,Z4496,Z7785,Z883⟩,⟨Z1489,(R Z5551 u87 87),Z1489,Z1489⟩,⟨(R u107 Z2226 107),(R (R Z6490 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2889,Z7167,Z2889,Z2889⟩⟩,⟨⟨Z1038,(R Z5199 u79 79),Z1038,Z1038⟩,⟨(R Z1646 u16 16),Z5717,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6786,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u45 Z3119 45),(R (R Z7422 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3615,Z7591,(R u12 (R u8 Z152 8) 12)⟩,⟨(R u8 Z1211 8),(R Z5313 u87 87),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u109 Z1925 109),(R (R Z5821 u62 62) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2648,(R Z6943 u70 70),Z2648,Z2648⟩⟩,⟨⟨Z512,Z3864,Z7695,Z512⟩,⟨Z1392,Z5461,Z1392,Z1392⟩,⟨(R u8 Z2068 8),(R Z6070 u70 70),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2795,(R Z7027 u70 70),Z2795,Z2795⟩⟩,⟨⟨Z972,Z4552,Z7821,Z972⟩,⟨Z1514,(R (R (R Z5575 u62 62) u87 87) u126 126),Z1514,Z1514⟩,⟨(R u43 Z2244 43),(R (R Z6598 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u26 Z2956 26),Z7219,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z1093,(R (R Z5225 u79 79) u87 87),Z1093,Z1093⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5738,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u80 Z2479 80),Z6821,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3255,Z7444,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3394,Z7475,(R u65 Z25 65)⟩,⟨Z1113,(R Z5263 u79 79),Z1113,Z1113⟩,⟨Z1782,Z5761,Z1782,Z1782⟩,⟨(R u113 Z2521 113),Z6856,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3684,(R (R Z7626 u64 64) u128 128),(R u65 Z239 65)⟩,⟨Z1293,Z5374,Z1293,Z1293⟩,⟨Z1990,(R (R Z5850 u62 62) u126 126),Z1990,Z1990⟩,⟨Z2672,(R (R (R Z6970 u64 64) u70 70) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z4245 u62 62) u79 79) u126 126),Z7739,(R u109 (R u78 Z651 78) 109)⟩,⟨(R u12 Z1419 12),Z5505,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6214,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2838 u87 87),Z7104,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z1002,(R (R Z4644 u62 62) u126 126),(R (R Z7851 u64 64) u128 128),Z1002⟩,⟨Z1576,Z5664,Z1576,Z1576⟩,⟨(R u45 Z2308 45),(R Z6721 u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3033 107),Z7253,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,Z7525,(R u1 Z42 1)⟩,⟨(R Z1147 u70 70),(R Z5281 u79 79),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1850,(R (R Z5786 u62 62) u126 126),Z1850,Z1850⟩,⟨(R u113 Z2554 113),(R Z6892 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3763,(R (R Z7651 u64 64) u128 128),(R (R Z352 u79 79) u87 87)⟩,⟨(R u26 Z1316 26),Z5400,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2029,Z5870,Z2029,Z2029⟩,⟨(R u113 Z2714 113),(R Z6988 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4380 u87 87),(R (R Z7768 u64 64) u128 128),(R Z749 u16 16)⟩,⟨Z1457,(R Z5537 u87 87),Z1457,Z1457⟩,⟨Z2202,Z6386,Z2202,Z2202⟩,⟨Z2867,Z7141,Z2867,Z2867⟩⟩,⟨⟨Z1025,(R (R Z4704 u62 62) u126 126),Z1025,Z1025⟩,⟨Z1592,Z5699,Z1592,Z1592⟩,⟨(R u109 Z2325 109),Z6740,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3092,Z7405,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3540,Z7572,(R u65 Z116 65)⟩,⟨Z1166,(R (R (R Z5301 u62 62) u79 79) u126 126),Z1166,Z1166⟩,⟨Z1881,Z5806,Z1881,Z1881⟩,⟨(R u113 Z2613 113),(R Z6915 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z429,Z3825,Z7678,Z429⟩,⟨Z1362,(R Z5426 u87 87),Z1362,Z1362⟩,⟨(R u8 Z2056 8),(R Z6036 u70 70),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2770,(R (R (R Z7008 u64 64) u70 70) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4508 u62 62) u126 126),(R (R Z7793 u64 64) u128 128),(R Z930 u90 90)⟩,⟨Z1496,(R (R (R Z5557 u62 62) u87 87) u126 126),Z1496,Z1496⟩,⟨(R u107 Z2230 107),Z6518,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2893,Z7189,Z2893,Z2893⟩⟩,⟨⟨Z1042,(R Z5207 u79 79),Z1042,Z1042⟩,⟨(R (R Z1650 u16 16) u64 64),Z5722,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6797,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3147 109),Z7428,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3619,Z7598,(R u12 Z161 12)⟩,⟨(R u8 Z1217 8),(R Z5331 u87 87),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1939,(R (R Z5826 u62 62) u126 126),Z1939,Z1939⟩,⟨Z2652,(R Z6947 u70 70),Z2652,Z2652⟩⟩,⟨⟨(R u107 Z554 107),Z3880,Z7701,(R u107 Z554 107)⟩,⟨Z1397,Z5473,Z1397,Z1397⟩,⟨Z2078,(R Z6086 u70 70),Z2078,Z2078⟩,⟨Z2802,(R (R (R Z7035 u64 64) u70 70) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R Z985 u87 87),Z4568,Z7828,(R Z985 u87 87)⟩,⟨Z1518,(R (R (R Z5579 u62 62) u87 87) u126 126),Z1518,Z1518⟩,⟨(R u43 Z2248 43),(R (R Z6650 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2986,Z7225,Z2986,Z2986⟩⟩,⟨⟨Z1097,(R (R Z5229 u79 79) u87 87),Z1097,Z1097⟩,⟨Z1731,Z5744,Z1731,Z1731⟩,⟨(R u49 Z2495 49),Z6825,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3262 u128 128),Z7450,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3403,Z7484,(R u65 Z29 65)⟩,⟨Z1125,(R Z5268 u79 79),Z1125,Z1125⟩,⟨(R u43 Z1802 43),Z5767,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2526 49),Z6865,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3712,Z7633,(R Z272 u14 14)⟩,⟨(R Z1302 u90 90),(R (R Z5380 u62 62) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z1994 u70 70),(R (R Z5855 u62 62) u126 126),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2676,(R Z6974 u70 70),Z2676,Z2676⟩⟩,⟨⟨(R u109 Z664 109),(R Z4250 u79 79),(R (R Z7753 u64 64) u128 128),(R u109 Z664 109)⟩,⟨(R u26 Z1424 26),(R Z5521 u87 87),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2155,Z6300,Z2155,Z2155⟩,⟨Z2843,Z7111,Z2843,Z2843⟩⟩,⟨⟨Z1006,Z4676,Z1006,Z1006⟩,⟨Z1580,Z5671,Z1580,Z1580⟩,⟨(R u45 Z2312 45),(R Z6725 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3042 107),Z7263,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,Z7534,(R u65 Z64 65)⟩,⟨Z1153,(R Z5285 u79 79),Z1153,Z1153⟩,⟨Z1859,Z5791,Z1859,Z1859⟩,⟨(R u113 Z2558 113),(R Z6897 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3769,Z7656,(R u8 Z359 8)⟩,⟨(R u26 Z1320 26),Z5408,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2043,(R Z5956 u70 70),Z2043,Z2043⟩,⟨(R u113 Z2725 113),(R Z6995 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4408 u87 87),(R (R Z7775 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1463 u76 76) u90 90),(R Z5541 u87 87),(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u43 Z2212 43),(R (R Z6448 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2873,Z7152,Z2873,Z2873⟩⟩,⟨⟨Z1029,Z4720,Z1029,Z1029⟩,⟨Z1611,(R (R Z5705 u62 62) u126 126),Z1611,Z1611⟩,⟨Z2329,Z6745,Z2329,Z2329⟩,⟨(R Z3099 u128 128),Z7413,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,(R (R Z7577 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1201,(R (R (R Z5305 u62 62) u79 79) u126 126),Z1201,Z1201⟩,⟨Z1885,(R (R Z5812 u62 62) u126 126),Z1885,Z1885⟩,⟨Z2626,(R Z6935 u70 70),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z449 65),Z3831,Z7683,(R u65 Z449 65)⟩,⟨Z1383,Z5445,Z1383,Z1383⟩,⟨Z2060,(R Z6052 u70 70),Z2060,Z2060⟩,⟨Z2779,(R Z7016 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R Z934 u90 90),Z4518,Z7798,(R Z934 u90 90)⟩,⟨Z1501,(R Z5563 u87 87),Z1501,Z1501⟩,⟨(R u107 Z2236 107),Z6554,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2928 113),Z7193,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1064,(R Z5215 u79 79),Z1064,Z1064⟩,⟨(R u80 Z1657 80),Z5728,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6809,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3211,Z7432,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3635,Z7602,(R Z190 u72 72)⟩,⟨Z1238,(R (R (R Z5338 u62 62) u87 87) u126 126),Z1238,Z1238⟩,⟨Z1959,(R (R Z5833 u62 62) u126 126),Z1959,Z1959⟩,⟨Z2660,(R Z6954 u70 70),Z2660,Z2660⟩⟩,⟨⟨(R u12 Z573 12),Z3884,(R (R Z7711 u64 64) u128 128),(R u12 Z573 12)⟩,⟨Z1404,Z5480,Z1404,Z1404⟩,⟨Z2086,(R (R (R Z6098 u64 64) u70 70) u128 128),Z2086,Z2086⟩,⟨Z2810,Z7073,Z2810,Z2810⟩⟩,⟨⟨Z990,(R (R Z4584 u62 62) u126 126),Z7833,Z990⟩,⟨(R u26 Z1524 26),(R Z5583 u87 87),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R Z6688 u64 64) u128 128),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R Z2996 u90 90),Z7229,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z1101,(R (R (R (R Z5233 u62 62) u79 79) u87 87) u126 126),Z1101,Z1101⟩,⟨Z1756,(R (R Z5748 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u113 Z2508 113),Z6834,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3322,Z7455,Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3337,(R (R Z7460 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1106,(R Z5251 u79 79),Z1106,Z1106⟩,⟨Z1772,Z5753,Z1772,Z1772⟩,⟨(R u113 Z2513 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3653,Z7613,(R u1 Z195 1)⟩,⟨(R (R Z1250 u72 72) u87 87),Z5364,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z1970,Z5838,Z1970,Z1970⟩,⟨Z2665,(R Z6962 u70 70),Z2665,Z2665⟩⟩,⟨⟨(R u12 Z589 12),(R (R Z4200 u79 79) u87 87),Z7728,(R u12 Z589 12)⟩,⟨Z1411,Z5493,Z1411,Z1411⟩,⟨(R Z2098 u72 72),Z6148,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2821,(R (R Z7081 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨Z995,Z4608,(R (R Z7841 u64 64) u128 128),Z995⟩,⟨(R u78 Z1553 78),Z5654,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2274 107),(R (R Z6710 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3007 43),(R (R Z7237 u64 64) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨Z35,Z3437,Z7497,Z35⟩,⟨Z1134,(R Z5274 u79 79),Z1134,Z1134⟩,⟨(R u107 Z1827 107),Z5773,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2531 49),(R (R Z6880 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z314,Z3741,(R (R Z7642 u64 64) u128 128),Z314⟩,⟨(R u26 Z1309 26),Z5386,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2020,(R (R Z5862 u62 62) u126 126),Z2020,Z2020⟩,⟨Z2681,(R Z6979 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4300,(R (R Z7758 u64 64) u128 128),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u26 (R u12 Z1429 12) 26),(R Z5529 u87 87),(R u26 (R u12 Z1429 12) 26),(R u26 (R u12 Z1429 12) 26)⟩,⟨Z2179,Z6316,Z2179,Z2179⟩,⟨Z2852,Z7121,Z2852,Z2852⟩⟩,⟨⟨Z1016,(R (R Z4687 u62 62) u126 126),Z1016,Z1016⟩,⟨Z1585,Z5682,Z1585,Z1585⟩,⟨(R u109 Z2317 109),Z6733,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3073 u64 64),(R (R Z7282 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3506,(R (R Z7556 u64 64) u128 128),(R Z87 u70 70)⟩,⟨Z1158,(R Z5292 u79 79),Z1158,Z1158⟩,⟨Z1870,Z5798,Z1870,Z1870⟩,⟨(R u49 Z2587 49),(R Z6905 u70 70),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3799,Z7668,(R u8 Z369 8)⟩,⟨(R u26 Z1325 26),(R (R Z5417 u62 62) u126 126),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2049,Z5988,Z2049,Z2049⟩,⟨Z2750,(R Z7001 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4472,Z7782,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1468,(R Z5548 u87 87),Z1468,Z1468⟩,⟨(R u43 Z2223 43),Z6472,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2885,(R (R Z7162 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨Z1034,(R (R Z5194 u79 79) u87 87),Z1034,Z1034⟩,⟨Z1625,Z5714,Z1625,Z1625⟩,⟨(R u109 Z2357 109),Z6760,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3104 u128 128),Z7419,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3601,(R (R Z7587 u64 64) u128 128),Z141⟩,⟨(R u8 Z1207 8),(R (R (R Z5310 u62 62) u79 79) u126 126),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u45 Z1892 45),Z5818,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2645,(R Z6940 u70 70),Z2645,Z2645⟩⟩,⟨⟨(R u78 Z492 78),Z3861,Z7689,(R u78 Z492 78)⟩,⟨Z1389,Z5455,Z1389,Z1389⟩,⟨(R u8 Z2065 8),(R Z6064 u70 70),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2785 u126 126),(R Z7023 u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z960,(R (R Z4546 u62 62) u126 126),(R (R Z7814 u64 64) u128 128),Z960⟩,⟨Z1509,(R (R (R Z5570 u62 62) u87 87) u126 126),Z1509,Z1509⟩,⟨(R u107 Z2241 107),Z6588,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2946,Z7216,Z2946,Z2946⟩⟩,⟨⟨(R Z1089 u87 87),(R Z5221 u79 79),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u80 Z1668 80),Z5735,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6817 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3237,Z7441,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,Z7468,(R u65 Z22 65)⟩,⟨Z1110,(R Z5257 u79 79),Z1110,Z1110⟩,⟨Z1779,Z5758,Z1779,Z1779⟩,⟨(R u113 Z2517 113),Z6851,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3672,Z7619,(R u65 Z232 65)⟩,⟨(R u26 Z1255 26),(R (R Z5371 u62 62) u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z1981,Z5847,Z1981,Z1981⟩,⟨Z2669,(R Z6967 u70 70),Z2669,Z2669⟩⟩,⟨⟨(R u45 Z631 45),(R Z4238 u79 79),Z7735,(R u45 Z631 45)⟩,⟨(R u26 Z1415 26),Z5499,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6194,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2835 u87 87),Z7099,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z999,Z4636,(R (R Z7847 u64 64) u128 128),Z999⟩,⟨Z1573,(R (R Z5661 u62 62) u126 126),Z1573,Z1573⟩,⟨(R u45 Z2301 45),(R Z6718 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3018 43),Z7246,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,Z7508,(R u1 Z39 1)⟩,⟨(R Z1144 u70 70),(R Z5278 u79 79),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1837,Z5783,Z1837,Z1837⟩,⟨(R u113 Z2551 113),(R Z6888 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3760,Z7648,(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1313 26),Z5390,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2025,Z5867,Z2025,Z2025⟩,⟨(R u113 Z2708 113),(R Z6983 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4362 u62 62) u126 126),Z7764,(R Z746 u16 16)⟩,⟨Z1444,(R Z5533 u87 87),Z1444,Z1444⟩,⟨Z2197,(R (R Z6348 u64 64) u128 128),Z2197,Z2197⟩,⟨(R Z2864 u64 64),(R (R Z7136 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z1020,(R (R Z4701 u62 62) u126 126),Z1020,Z1020⟩,⟨Z1589,Z5692,Z1589,Z1589⟩,⟨(R u109 Z2322 109),Z6737,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3078 u64 64),(R (R Z7289 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3521,Z7568,(R u1 Z92 1)⟩,⟨Z1163,(R Z5297 u79 79),Z1163,Z1163⟩,⟨Z1877,Z5803,Z1877,Z1877⟩,⟨(R u113 Z2604 113),(R Z6910 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3816,Z7674,(R (R u8 Z379 8) u16 16)⟩,⟨(R u26 Z1331 26),(R Z5423 u87 87),(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨(R u8 Z2053 8),Z6018,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2759 u62 62),(R Z7005 u70 70),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z906,Z4498,(R (R Z7786 u64 64) u128 128),Z906⟩,⟨Z1490,(R Z5552 u87 87),Z1490,Z1490⟩,⟨(R u107 Z2227 107),(R (R Z6492 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2890 u128 128),(R (R Z7169 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z1039,(R Z5201 u79 79),Z1039,Z1039⟩,⟨(R Z1647 u64 64),Z5718,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6788,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u45 Z3121 45),Z7423,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3616,Z7593,(R u12 (R u8 Z158 8) 12)⟩,⟨(R u8 Z1213 8),(R (R Z5325 u62 62) u126 126),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u109 Z1930 109),Z5822,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2649,(R Z6944 u70 70),Z2649,Z2649⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z3866,(R (R Z7696 u64 64) u128 128),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1393,(R (R Z5462 u62 62) u126 126),Z1393,Z1393⟩,⟨(R u8 Z2069 8),(R Z6072 u70 70),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2796,(R (R (R Z7030 u64 64) u70 70) u128 128),Z2796,Z2796⟩⟩,⟨⟨Z982,Z4556,(R (R Z7822 u64 64) u128 128),Z982⟩,⟨Z1515,(R Z5576 u87 87),Z1515,Z1515⟩,⟨(R u43 Z2245 43),(R (R Z6600 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u26 Z2961 26),Z7220,(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R Z1094 u87 87),(R (R Z5226 u79 79) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5739,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2482 u128 128),Z6822,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3258 u128 128),Z7445,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3395,Z7477,(R u65 Z26 65)⟩,⟨Z1114,(R Z5264 u79 79),Z1114,Z1114⟩,⟨Z1784,Z5764,Z1784,Z1784⟩,⟨(R u49 Z2523 49),Z6858,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3686,Z7628,(R Z244 u70 70)⟩,⟨Z1296,Z5375,Z1296,Z1296⟩,⟨(R Z1991 u70 70),Z5851,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2673,(R Z6971 u70 70),Z2673,Z2673⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z4246 u62 62) u79 79) u126 126),(R (R Z7740 u64 64) u128 128),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1420,(R (R Z5506 u62 62) u126 126),Z1420,Z1420⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6216,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2839 u87 87),Z7108,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z1003,Z4648,(R (R Z7852 u64 64) u128 128),Z1003⟩,⟨Z1577,Z5665,Z1577,Z1577⟩,⟨(R u45 Z2309 45),(R Z6722 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3035 107),Z7255,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,(R (R Z7530 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1149,(R Z5282 u79 79),Z1149,Z1149⟩,⟨Z1853,Z5787,Z1853,Z1853⟩,⟨(R u113 Z2555 113),(R Z6893 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3764,Z7653,(R u8 Z354 8)⟩,⟨(R u26 Z1317 26),(R (R Z5401 u62 62) u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2032,(R (R Z5871 u62 62) u126 126),Z2032,Z2032⟩,⟨(R u113 Z2718 113),(R Z6990 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z750,(R Z4382 u87 87),Z7771,Z750⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5538 u87 87),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨Z2203,Z6404,Z2203,Z2203⟩,⟨Z2869,(R (R Z7144 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z1026,Z4712,Z1026,Z1026⟩,⟨Z1599,(R (R Z5700 u62 62) u126 126),Z1599,Z1599⟩,⟨(R u109 Z2326 109),Z6742,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3093,Z7406,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,Z7573,(R u65 Z117 65)⟩,⟨Z1167,(R Z5302 u79 79),Z1167,Z1167⟩,⟨Z1882,(R (R Z5809 u62 62) u126 126),Z1882,Z1882⟩,⟨(R u113 Z2614 113),(R (R (R Z6916 u64 64) u70 70) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3826,Z7679,(R u65 Z434 65)⟩,⟨Z1365,(R (R (R Z5429 u62 62) u87 87) u126 126),Z1365,Z1365⟩,⟨Z2057,(R Z6042 u70 70),Z2057,Z2057⟩,⟨Z2772,(R Z7012 u70 70),Z2772,Z2772⟩⟩,⟨⟨(R Z931 u90 90),Z4512,(R (R Z7795 u64 64) u128 128),(R Z931 u90 90)⟩,⟨Z1497,(R Z5558 u87 87),Z1497,Z1497⟩,⟨(R u107 Z2232 107),Z6520,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u49 Z2902 49),Z7190,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z1044,(R (R Z5208 u79 79) u87 87),Z1044,Z1044⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5723 u62 62) u126 126),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6801,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3150 109),Z7429,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z177,Z3620,Z7599,Z177⟩,⟨(R u8 Z1218 8),(R Z5333 u87 87),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1943,Z5828,Z1943,Z1943⟩,⟨Z2653,(R Z6950 u70 70),Z2653,Z2653⟩⟩,⟨⟨(R u107 Z558 107),Z3881,Z7702,(R u107 Z558 107)⟩,⟨Z1398,Z5474,Z1398,Z1398⟩,⟨Z2080,(R Z6088 u70 70),Z2080,Z2080⟩,⟨Z2805,(R (R (R Z7036 u64 64) u70 70) u128 128),Z2805,Z2805⟩⟩,⟨⟨Z986,Z4572,(R (R Z7829 u64 64) u128 128),Z986⟩,⟨Z1519,(R Z5580 u87 87),Z1519,Z1519⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z6672 u64 64) u128 128),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R Z2993 u126 126),(R (R Z7226 u64 64) u128 128),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z1098,(R (R Z5230 u79 79) u87 87),Z1098,Z1098⟩,⟨Z1742,(R (R Z5745 u62 62) u126 126),Z1742,Z1742⟩,⟨(R u49 Z2505 49),(R (R Z6828 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3263,Z7451,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3432,(R (R Z7485 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1126,(R Z5269 u79 79),Z1126,Z1126⟩,⟨Z1807,Z5768,Z1807,Z1807⟩,⟨(R u49 Z2527 49),(R (R Z6868 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z300,Z3715,Z7636,Z300⟩,⟨(R Z1304 u90 90),Z5382,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z1995 u70 70),Z5856,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2677,(R Z6975 u70 70),Z2677,Z2677⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4268,Z7754,(R u80 (R u78 Z698 78) 80)⟩,⟨(R u26 (R u12 Z1425 12) 26),(R Z5522 u87 87),(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,⟨Z2175,Z6302,Z2175,Z2175⟩,⟨Z2844,Z7112,Z2844,Z2844⟩⟩,⟨⟨Z1007,Z4680,Z1007,Z1007⟩,⟨Z1581,Z5672,Z1581,Z1581⟩,⟨(R u109 Z2313 109),(R Z6726 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3044 107),(R (R Z7264 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,Z7536,(R u65 Z65 65)⟩,⟨Z1154,(R Z5287 u79 79),Z1154,Z1154⟩,⟨Z1862,Z5792,Z1862,Z1862⟩,⟨Z2574,(R Z6898 u70 70),Z2574,Z2574⟩⟩,⟨⟨(R u8 Z360 8),Z3773,Z7658,(R u8 Z360 8)⟩,⟨(R u26 Z1321 26),(R (R Z5410 u62 62) u126 126),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2044,Z5962,Z2044,Z2044⟩,⟨(R u113 Z2726 113),(R Z6997 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4414 u62 62) u87 87) u126 126),Z7776,(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1464 u76 76),(R Z5542 u87 87),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u43 Z2213 43),Z6452,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2876,(R (R Z7157 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨Z1030,(R (R Z4722 u62 62) u126 126),Z1030,Z1030⟩,⟨(R (R Z1619 u79 79) u87 87),(R (R Z5707 u62 62) u126 126),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u45 Z2330 45),Z6746,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3100 u128 128),Z7414,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,Z7578,(R u65 Z127 65)⟩,⟨Z1203,(R Z5306 u79 79),Z1203,Z1203⟩,⟨Z1886,Z5813,Z1886,Z1886⟩,⟨Z2628,(R Z6936 u70 70),Z2628,Z2628⟩⟩,⟨⟨Z459,Z3854,(R (R Z7684 u64 64) u128 128),Z459⟩,⟨Z1384,Z5449,Z1384,Z1384⟩,⟨Z2061,(R Z6054 u70 70),Z2061,Z2061⟩,⟨(R Z2781 u126 126),(R Z7018 u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z936,Z4520,(R (R Z7802 u64 64) u128 128),Z936⟩,⟨Z1503,(R (R (R Z5564 u62 62) u87 87) u126 126),Z1503,Z1503⟩,⟨(R u107 Z2237 107),Z6556,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2930 113),Z7198,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z1065,(R Z5216 u79 79),Z1065,Z1065⟩,⟨(R u80 Z1659 80),(R (R Z5730 u62 62) u126 126),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨Z2435,Z6811,Z2435,Z2435⟩,⟨(R Z3232 u64 64),(R (R Z7433 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3639,Z7603,(R Z191 u76 76)⟩,⟨Z1240,(R Z5339 u87 87),Z1240,Z1240⟩,⟨Z1960,Z5834,Z1960,Z1960⟩,⟨Z2661,(R (R (R Z6958 u64 64) u70 70) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u12 Z579 12),Z3885,Z7712,(R u12 Z579 12)⟩,⟨Z1407,Z5484,Z1407,Z1407⟩,⟨Z2087,(R (R (R Z6100 u64 64) u70 70) u128 128),Z2087,Z2087⟩,⟨Z2815,Z7075,Z2815,Z2815⟩⟩,⟨⟨Z991,Z4586,Z7834,Z991⟩,⟨(R u26 Z1530 26),(R (R (R Z5584 u62 62) u87 87) u126 126),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u107 Z2269 107),Z6694,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7231,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z1102,(R (R Z5234 u79 79) u87 87),Z1102,Z1102⟩,⟨Z1768,Z5749,Z1768,Z1768⟩,⟨(R u113 Z2509 113),Z6835,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3325,Z7456,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3339,Z7464,(R u65 Z19 65)⟩,⟨Z1107,(R Z5252 u79 79),Z1107,Z1107⟩,⟨Z1774,Z5754,Z1774,Z1774⟩,⟨(R u113 Z2514 113),Z6848,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3654,Z7614,(R u1 Z200 1)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5365,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z1972,(R (R Z5841 u62 62) u126 126),Z1972,Z1972⟩,⟨Z2666,(R Z6964 u70 70),Z2666,Z2666⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4206 u79 79),(R (R Z7729 u64 64) u128 128),(R (R u12 Z590 12) u16 16)⟩,⟨Z1412,Z5494,Z1412,Z1412⟩,⟨(R Z2099 u72 72),Z6158,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2827,Z7087,Z2827,Z2827⟩⟩,⟨⟨Z996,(R (R Z4614 u62 62) u126 126),(R (R Z7842 u64 64) u128 128),Z996⟩,⟨(R u78 Z1559 78),Z5656,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2276 107),(R Z6713 u70 70),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3009 43),Z7238,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3439,(R (R Z7500 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1139,(R (R (R Z5275 u62 62) u79 79) u126 126),Z1139,Z1139⟩,⟨(R u107 Z1828 107),Z5776,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2532 49),(R (R Z6882 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z320,Z3756,Z7643,Z320⟩,⟨(R u26 Z1310 26),Z5387,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2021,Z5863,Z2021,Z2021⟩,⟨(R u49 Z2682 49),(R Z6980 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R Z4308 u62 62) u126 126),Z7759,(R u80 (R u78 Z713 78) 80)⟩,⟨(R u12 Z1430 12),(R (R (R Z5530 u62 62) u87 87) u126 126),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2193,Z6334,Z2193,Z2193⟩,⟨Z2853,Z7123,Z2853,Z2853⟩⟩,⟨⟨Z1017,(R (R Z4688 u62 62) u126 126),Z1017,Z1017⟩,⟨Z1586,(R (R Z5685 u62 62) u126 126),Z1586,Z1586⟩,⟨(R u109 Z2319 109),Z6734,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3074 u64 64),Z7283,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3510,(R (R Z7560 u64 64) u128 128),Z88⟩,⟨Z1159,(R Z5293 u79 79),Z1159,Z1159⟩,⟨Z1874,Z5799,Z1874,Z1874⟩,⟨(R u49 Z2588 49),(R Z6906 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3800,Z7669,(R u8 Z372 8)⟩,⟨(R u26 Z1326 26),(R Z5419 u87 87),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2050,Z5994,Z2050,Z2050⟩,⟨(R Z2755 u62 62),(R Z7002 u70 70),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4480,Z7783,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1471,(R (R (R Z5549 u62 62) u87 87) u126 126),Z1471,Z1471⟩,⟨(R u43 Z2224 43),Z6484,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2887 u128 128),Z7164,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z1035,(R Z5197 u79 79),Z1035,Z1035⟩,⟨Z1630,(R (R Z5715 u62 62) u126 126),Z1630,Z1630⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6779,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3105,Z7420,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3613,Z7588,(R u12 (R u8 Z146 8) 12)⟩,⟨(R u8 Z1209 8),(R Z5311 u79 79),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z1918 109),Z5819,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2646,(R Z6941 u70 70),Z2646,Z2646⟩⟩,⟨⟨(R u78 Z503 78),Z3862,Z7693,(R u78 Z503 78)⟩,⟨Z1390,Z5459,Z1390,Z1390⟩,⟨Z2066,(R Z6066 u70 70),Z2066,Z2066⟩,⟨(R Z2786 u126 126),(R Z7024 u70 70),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z970,(R (R Z4548 u62 62) u126 126),(R (R Z7816 u64 64) u128 128),Z970⟩,⟨Z1510,(R Z5571 u87 87),Z1510,Z1510⟩,⟨Z2242,Z6590,Z2242,Z2242⟩,⟨Z2949,Z7217,Z2949,Z2949⟩⟩,⟨⟨(R Z1090 u87 87),(R (R Z5223 u79 79) u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z1673 u128 128),(R (R Z5736 u62 62) u126 126),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u80 Z2474 80),Z6818,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3250,Z7442,Z3250,Z3250⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,Z7469,(R u65 Z23 65)⟩,⟨Z1111,(R Z5258 u79 79),Z1111,Z1111⟩,⟨Z1780,(R (R Z5759 u62 62) u126 126),Z1780,Z1780⟩,⟨(R u113 Z2518 113),Z6853,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3680,(R (R Z7622 u64 64) u128 128),(R u65 Z233 65)⟩,⟨(R u26 Z1258 26),Z5372,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z1983,(R (R Z5848 u62 62) u126 126),Z1983,Z1983⟩,⟨Z2670,(R Z6968 u70 70),Z2670,Z2670⟩⟩,⟨⟨(R u45 Z633 45),(R Z4240 u79 79),Z7737,(R u45 Z633 45)⟩,⟨(R u26 (R u12 Z1416 12) 26),(R (R Z5501 u62 62) u126 126),(R u26 (R u12 Z1416 12) 26),(R u26 (R u12 Z1416 12) 26)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6206,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R Z2836 u87 87),Z7101,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z1000,Z4640,(R (R Z7848 u64 64) u128 128),Z1000⟩,⟨Z1574,Z5662,Z1574,Z1574⟩,⟨(R u45 Z2306 45),(R Z6719 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3028 107),(R (R Z7247 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,(R (R Z7511 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R Z1145 u70 70),(R Z5279 u79 79),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1847,(R (R Z5784 u62 62) u126 126),Z1847,Z1847⟩,⟨(R u113 Z2552 113),(R Z6889 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z3761,Z7649,(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R u26 Z1314 26),Z5394,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2026,(R (R Z5868 u62 62) u126 126),Z2026,Z2026⟩,⟨(R u113 Z2712 113),(R Z6985 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4364 u62 62) u126 126),(R (R Z7765 u64 64) u128 128),(R Z747 u16 16)⟩,⟨Z1446,(R Z5535 u87 87),Z1446,Z1446⟩,⟨Z2200,Z6366,Z2200,Z2200⟩,⟨(R Z2865 u64 64),Z7137,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z1021,(R (R Z4702 u62 62) u126 126),Z1021,Z1021⟩,⟨Z1590,(R (R Z5696 u62 62) u126 126),Z1590,Z1590⟩,⟨(R u109 Z2323 109),Z6738,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3080,(R (R Z7292 u64 64) u128 128),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3524,Z7569,(R u1 Z100 1)⟩,⟨Z1164,(R Z5298 u79 79),Z1164,Z1164⟩,⟨Z1878,Z5804,Z1878,Z1878⟩,⟨(R u113 Z2605 113),(R Z6912 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z406,Z3817,Z7675,Z406⟩,⟨(R u26 Z1333 26),(R Z5424 u87 87),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2054,(R (R Z6026 u64 64) u128 128),Z2054,Z2054⟩,⟨Z2763,(R Z7006 u70 70),Z2763,Z2763⟩⟩,⟨⟨Z921,Z4500,(R (R Z7790 u64 64) u128 128),Z921⟩,⟨Z1493,(R Z5555 u87 87),Z1493,Z1493⟩,⟨(R u107 Z2228 107),Z6498,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2891 u128 128),(R (R Z7171 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z1040,(R Z5203 u79 79),Z1040,Z1040⟩,⟨(R (R Z1648 u16 16) u64 64),Z5720,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6792 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3143 109),Z7424,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3617,Z7595,(R u12 (R u8 Z159 8) 12)⟩,⟨(R u8 Z1215 8),(R Z5329 u87 87),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 Z1931 109),Z5823,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2650,(R (R (R Z6945 u64 64) u70 70) u128 128),Z2650,Z2650⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z3868,Z7697,(R u43 (R u12 Z522 12) 43)⟩,⟨Z1394,Z5463,Z1394,Z1394⟩,⟨Z2076,(R Z6074 u70 70),Z2076,Z2076⟩,⟨Z2797,(R Z7032 u70 70),Z2797,Z2797⟩⟩,⟨⟨(R Z983 u87 87),Z4560,Z7823,(R Z983 u87 87)⟩,⟨Z1516,(R Z5577 u87 87),Z1516,Z1516⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z6628 u64 64) u128 128),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u26 Z2962 26),Z7222,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z1095,(R (R Z5227 u79 79) u87 87),Z1095,Z1095⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5741 u62 62) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2490 49),Z6823,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3260 u128 128),Z7447,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3397,(R (R Z7478 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1115,(R (R (R Z5266 u62 62) u79 79) u126 126),Z1115,Z1115⟩,⟨(R u43 Z1789 43),Z5765,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2524 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z251 8),Z3688,(R (R Z7629 u64 64) u128 128),(R u8 Z251 8)⟩,⟨Z1299,Z5378,Z1299,Z1299⟩,⟨(R Z1992 u70 70),(R (R Z5852 u62 62) u126 126),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2674,(R Z6972 u70 70),Z2674,Z2674⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R Z4247 u62 62) u79 79) u126 126),Z7746,(R u109 (R u78 Z654 78) 109)⟩,⟨(R u12 Z1421 12),Z5507,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6218,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2840,Z7109,Z2840,Z2840⟩⟩,⟨⟨Z1004,(R (R Z4666 u62 62) u126 126),Z1004,Z1004⟩,⟨Z1578,Z5669,Z1578,Z1578⟩,⟨(R u45 Z2310 45),(R Z6723 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3037 107),(R (R Z7256 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3489,Z7531,(R u1 Z45 1)⟩,⟨Z1151,(R (R (R Z5283 u62 62) u79 79) u126 126),Z1151,Z1151⟩,⟨Z1856,(R (R Z5788 u62 62) u126 126),Z1856,Z1856⟩,⟨(R u113 Z2556 113),(R Z6895 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3765,Z7654,(R u8 Z356 8)⟩,⟨(R u26 Z1318 26),Z5402,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2035,(R (R Z5872 u62 62) u126 126),Z2035,Z2035⟩,⟨(R u113 Z2719 113),(R (R (R Z6991 u64 64) u70 70) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4384 u87 87),Z7772,(R u80 (R u78 Z819 78) 80)⟩,⟨(R Z1461 u90 90),(R Z5539 u87 87),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨Z2204,Z6414,Z2204,Z2204⟩,⟨Z2870,Z7149,Z2870,Z2870⟩⟩,⟨⟨Z1027,(R (R Z4714 u62 62) u126 126),Z1027,Z1027⟩,⟨Z1602,Z5701,Z1602,Z1602⟩,⟨(R u109 Z2327 109),Z6743,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3094,Z7411,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,Z7574,(R u65 Z118 65)⟩,⟨Z1168,(R Z5303 u79 79),Z1168,Z1168⟩,⟨Z1883,Z5810,Z1883,Z1883⟩,⟨(R u113 Z2616 113),(R Z6933 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3829,(R (R Z7681 u64 64) u128 128),(R u65 Z440 65)⟩,⟨Z1381,(R Z5430 u87 87),Z1381,Z1381⟩,⟨(R u8 Z2058 8),(R Z6044 u70 70),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2773,(R Z7013 u70 70),Z2773,Z2773⟩⟩,⟨⟨Z932,Z4514,(R (R Z7796 u64 64) u128 128),Z932⟩,⟨Z1498,(R Z5559 u87 87),Z1498,Z1498⟩,⟨(R u107 Z2233 107),Z6534,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2921 113),Z7191,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z1045,(R Z5210 u79 79),Z1045,Z1045⟩,⟨(R u80 Z1654 80),Z5724,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6805 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3151 109),Z7430,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3632,Z7600,(R (R Z188 u72 72) u76 76)⟩,⟨(R u8 Z1220 8),(R Z5335 u87 87),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z1955,(R (R Z5830 u62 62) u126 126),Z1955,Z1955⟩,⟨Z2654,(R Z6951 u70 70),Z2654,Z2654⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3882,Z7703,(R (R Z559 u76 76) u79 79)⟩,⟨Z1399,Z5477,Z1399,Z1399⟩,⟨Z2081,(R Z6090 u70 70),Z2081,Z2081⟩,⟨Z2807,Z7041,Z2807,Z2807⟩⟩,⟨⟨(R Z988 u87 87),Z4576,(R (R Z7831 u64 64) u128 128),(R Z988 u87 87)⟩,⟨(R u26 Z1520 26),(R Z5581 u87 87),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u43 Z2250 43),Z6674,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z2994 u90 90) u126 126),Z7227,(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨Z1099,(R (R Z5231 u79 79) u87 87),Z1099,Z1099⟩,⟨Z1754,Z5746,Z1754,Z1754⟩,⟨(R u113 Z2506 113),Z6830,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3317,(R (R Z7452 u64 64) u128 128),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3433,(R (R Z7487 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1128,(R Z5270 u79 79),Z1128,Z1128⟩,⟨(R u107 Z1815 107),Z5770,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2528 49),(R (R Z6873 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3716,Z7638,(R u8 Z308 8)⟩,⟨(R Z1305 u90 90),Z5383,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z1996,(R (R Z5858 u62 62) u126 126),Z1996,Z1996⟩,⟨Z2678,(R Z6976 u70 70),Z2678,Z2678⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z4272,Z7755,(R u80 (R u78 Z700 78) 80)⟩,⟨(R u26 Z1426 26),(R Z5524 u87 87),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨Z2176,Z6304,Z2176,Z2176⟩,⟨Z2846,Z7113,Z2846,Z2846⟩⟩,⟨⟨Z1008,Z4684,Z1008,Z1008⟩,⟨Z1582,Z5677,Z1582,Z1582⟩,⟨(R u109 Z2314 109),(R Z6727 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3045 107),(R (R Z7271 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,(R (R Z7538 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1155,(R Z5289 u79 79),Z1155,Z1155⟩,⟨Z1863,Z5793,Z1863,Z1863⟩,⟨Z2575,(R (R (R Z6900 u64 64) u70 70) u128 128),Z2575,Z2575⟩⟩,⟨⟨(R u8 Z363 8),Z3793,(R (R Z7659 u64 64) u128 128),(R u8 Z363 8)⟩,⟨(R u26 Z1322 26),Z5411,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2046,Z5964,Z2046,Z2046⟩,⟨Z2731,(R Z6998 u70 70),Z2731,Z2731⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4416 u62 62) u87 87) u126 126),Z7777,(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1465 u76 76) u90 90),(R Z5543 u87 87),(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u43 Z2214 43),Z6454,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2878,Z7158,Z2878,Z2878⟩⟩,⟨⟨Z1031,(R (R Z4724 u62 62) u126 126),Z1031,Z1031⟩,⟨(R (R Z1622 u79 79) u87 87),Z5709,(R (R Z1622 u79 79) u87 87),(R (R Z1622 u79 79) u87 87)⟩,⟨(R u45 Z2331 45),(R (R Z6747 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3101 u128 128),Z7416,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,Z7580,(R u65 Z128 65)⟩,⟨(R u8 Z1204 8),(R Z5307 u79 79),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1887,(R (R Z5814 u62 62) u126 126),Z1887,Z1887⟩,⟨Z2633,(R Z6937 u70 70),Z2633,Z2633⟩⟩,⟨⟨(R u26 Z469 26),Z3858,(R (R Z7686 u64 64) u128 128),(R u26 Z469 26)⟩,⟨Z1385,Z5451,Z1385,Z1385⟩,⟨(R u8 Z2062 8),(R Z6056 u70 70),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2782 u126 126),(R Z7020 u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z941,Z4524,Z7803,Z941⟩,⟨Z1505,(R Z5565 u87 87),Z1505,Z1505⟩,⟨(R u107 Z2238 107),(R (R Z6566 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2934 113),Z7200,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z1067,(R Z5217 u79 79),Z1067,Z1067⟩,⟨Z1662,Z5731,Z1662,Z1662⟩,⟨(R Z2456 u64 64),Z6812,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3234 u64 64),Z7434,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3641,(R (R Z7604 u64 64) u128 128),(R (R Z192 u72 72) u76 76)⟩,⟨Z1242,Z5352,Z1242,Z1242⟩,⟨Z1962,(R (R Z5835 u62 62) u126 126),Z1962,Z1962⟩,⟨Z2662,(R Z6959 u70 70),Z2662,Z2662⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3886,(R (R Z7722 u64 64) u128 128),(R (R u12 Z586 12) u16 16)⟩,⟨Z1408,(R (R Z5486 u62 62) u126 126),Z1408,Z1408⟩,⟨Z2089,Z6110,Z2089,Z2089⟩,⟨Z2816,Z7077,Z2816,Z2816⟩⟩,⟨⟨Z992,Z4588,(R (R Z7836 u64 64) u128 128),Z992⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z5585 u87 87),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u107 Z2270 107),(R (R Z6698 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z2998 u90 90) u126 126),Z7233,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨Z1103,(R Z5247 u79 79),Z1103,Z1103⟩,⟨Z1769,(R (R Z5750 u62 62) u126 126),Z1769,Z1769⟩,⟨(R u113 Z2510 113),Z6836,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3327,Z7457,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3372,Z7466,(R u65 Z20 65)⟩,⟨Z1108,(R Z5253 u79 79),Z1108,Z1108⟩,⟨Z1775,Z5755,Z1775,Z1775⟩,⟨(R u113 Z2515 113),Z6849,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3656,(R (R Z7617 u64 64) u128 128),(R u1 Z206 1)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5366,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z1975,Z5843,Z1975,Z1975⟩,⟨Z2667,(R Z6965 u70 70),Z2667,Z2667⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4208 u79 79),(R (R Z7732 u64 64) u128 128),(R (R u12 Z591 12) u16 16)⟩,⟨Z1413,Z5495,Z1413,Z1413⟩,⟨(R Z2100 u72 72),(R (R Z6166 u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2830,Z7089,Z2830,Z2830⟩⟩,⟨⟨Z997,(R (R Z4616 u62 62) u126 126),Z7843,Z997⟩,⟨(R (R Z1567 u90 90) u126 126),Z5657,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2299 45),(R Z6714 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3011 43),Z7239,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,Z7506,(R u1 Z37 1)⟩,⟨(R Z1142 u70 70),(R Z5276 u79 79),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R u107 Z1830 107),(R (R Z5777 u62 62) u126 126),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2549 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z3758,Z7646,(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R u26 Z1311 26),(R (R Z5388 u62 62) u126 126),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2022,(R (R Z5864 u62 62) u126 126),Z2022,Z2022⟩,⟨(R u49 Z2688 49),(R (R (R Z6981 u64 64) u70 70) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 Z716 78),Z4312,(R (R Z7762 u64 64) u128 128),(R u78 Z716 78)⟩,⟨(R u12 Z1432 12),(R Z5531 u87 87),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2195,Z6336,Z2195,Z2195⟩,⟨Z2856,Z7128,Z2856,Z2856⟩⟩,⟨⟨Z1018,Z4696,Z1018,Z1018⟩,⟨Z1587,Z5686,Z1587,Z1587⟩,⟨(R u109 Z2320 109),Z6735,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3075 u64 64),(R (R Z7286 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,(R (R Z7563 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1160,(R Z5295 u79 79),Z1160,Z1160⟩,⟨Z1875,(R (R Z5800 u62 62) u126 126),Z1875,Z1875⟩,⟨(R u113 Z2602 113),(R Z6907 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3810,(R (R Z7672 u64 64) u128 128),(R (R u8 Z377 8) u16 16)⟩,⟨(R u26 Z1327 26),(R Z5421 u87 87),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2051,Z6008,Z2051,Z2051⟩,⟨(R Z2756 u62 62),(R Z7003 u70 70),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4484,Z7784,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1477,(R Z5550 u87 87),Z1477,Z1477⟩,⟨(R u43 Z2225 43),Z6486,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2888 u128 128),(R (R Z7166 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z1036,(R Z5198 u79 79),Z1036,Z1036⟩,⟨Z1636,Z5716,Z1636,Z1636⟩,⟨(R u109 Z2360 109),Z6781,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 Z3117 45),Z7421,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3614,Z7589,(R u12 Z150 12)⟩,⟨Z1210,(R (R (R Z5312 u62 62) u79 79) u126 126),Z1210,Z1210⟩,⟨(R u109 Z1924 109),Z5820,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2647,(R Z6942 u70 70),Z2647,Z2647⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3863,Z7694,(R (R Z509 u76 76) u90 90)⟩,⟨Z1391,Z5460,Z1391,Z1391⟩,⟨(R u8 Z2067 8),(R Z6068 u70 70),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2787,(R (R (R Z7026 u64 64) u70 70) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z971,Z4550,(R (R Z7817 u64 64) u128 128),Z971⟩,⟨Z1513,(R Z5574 u87 87),Z1513,Z1513⟩,⟨(R u43 Z2243 43),Z6594,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u26 Z2950 26),Z7218,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R Z1091 u87 87),(R (R Z5224 u79 79) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5737,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u80 Z2476 80),Z6820,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3252,(R (R Z7443 u64 64) u128 128),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3392,Z7474,(R u65 Z24 65)⟩,⟨Z1112,(R Z5260 u79 79),Z1112,Z1112⟩,⟨Z1781,Z5760,Z1781,Z1781⟩,⟨(R u113 Z2519 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3683,Z7623,(R u65 Z237 65)⟩,⟨Z1292,Z5373,Z1292,Z1292⟩,⟨Z1986,Z5849,Z1986,Z1986⟩,⟨Z2671,(R Z6969 u70 70),Z2671,Z2671⟩⟩,⟨⟨(R u45 Z634 45),(R Z4244 u79 79),Z7738,(R u45 Z634 45)⟩,⟨(R u26 Z1417 26),(R (R Z5504 u62 62) u126 126),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6208,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2837 u87 87),Z7102,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z1001,(R (R Z4642 u62 62) u126 126),(R (R Z7850 u64 64) u128 128),Z1001⟩,⟨Z1575,Z5663,Z1575,Z1575⟩,⟨(R u45 Z2307 45),(R Z6720 u70 70),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3031 107),Z7248,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,Z7522,(R u1 Z41 1)⟩,⟨(R Z1146 u70 70),(R Z5280 u79 79),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1849,Z5785,Z1849,Z1849⟩,⟨(R u113 Z2553 113),(R Z6891 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z3762,Z7650,(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R u26 Z1315 26),(R (R Z5395 u62 62) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2028,(R (R Z5869 u62 62) u126 126),Z2028,Z2028⟩,⟨(R u113 Z2713 113),(R Z6987 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4378 u87 87),(R (R Z7767 u64 64) u128 128),(R Z748 u16 16)⟩,⟨Z1448,(R Z5536 u87 87),Z1448,Z1448⟩,⟨Z2201,Z6374,Z2201,Z2201⟩,⟨(R Z2866 u64 64),Z7138,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z1022,(R (R Z4703 u62 62) u126 126),Z1022,Z1022⟩,⟨Z1591,Z5697,Z1591,Z1591⟩,⟨(R u109 Z2324 109),Z6739,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3082,Z7399,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3525,Z7571,(R u65 Z115 65)⟩,⟨Z1165,(R Z5300 u79 79),Z1165,Z1165⟩,⟨Z1879,(R (R Z5805 u62 62) u126 126),Z1879,Z1879⟩,⟨(R u113 Z2612 113),(R Z6913 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3818,(R (R Z7677 u64 64) u128 128),(R u1 Z414 1)⟩,⟨Z1360,(R Z5425 u87 87),Z1360,Z1360⟩,⟨Z2055,(R Z6034 u70 70),Z2055,Z2055⟩,⟨Z2764,(R Z7007 u70 70),Z2764,Z2764⟩⟩,⟨⟨Z922,(R (R Z4506 u62 62) u126 126),Z7792,Z922⟩,⟨Z1494,(R Z5556 u87 87),Z1494,Z1494⟩,⟨(R u107 Z2229 107),Z6506,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2892 u128 128),(R (R Z7172 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z1041,(R (R (R Z5206 u62 62) u79 79) u126 126),Z1041,Z1041⟩,⟨(R (R Z1649 u16 16) u64 64),Z5721,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6794,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3145 109),Z7425,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3618,(R (R Z7596 u64 64) u128 128),(R u8 Z160 8)⟩,⟨Z1216,(R Z5330 u87 87),Z1216,Z1216⟩,⟨(R u109 Z1936 109),Z5825,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2651,(R Z6946 u70 70),Z2651,Z2651⟩⟩,⟨⟨(R u43 Z531 43),Z3875,Z7699,(R u43 Z531 43)⟩,⟨Z1395,(R (R Z5471 u62 62) u126 126),Z1395,Z1395⟩,⟨Z2077,(R Z6082 u70 70),Z2077,Z2077⟩,⟨Z2801,(R (R (R Z7033 u64 64) u70 70) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R Z984 u87 87),Z4567,Z7825,(R Z984 u87 87)⟩,⟨Z1517,(R Z5578 u87 87),Z1517,Z1517⟩,⟨(R u43 Z2247 43),Z6638,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2975,Z7223,Z2975,Z2975⟩⟩,⟨⟨Z1096,(R (R Z5228 u79 79) u87 87),Z1096,Z1096⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5742,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2491 49),Z6824,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3261 u128 128),Z7449,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3399,(R (R Z7482 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1122,(R Z5267 u79 79),Z1122,Z1122⟩,⟨(R u43 Z1792 43),(R (R Z5766 u62 62) u126 126),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2525 49),Z6863,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3708,(R (R Z7632 u64 64) u128 128),(R u8 Z263 8)⟩,⟨(R Z1301 u90 90),Z5379,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R Z1993 u70 70),Z5854,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2675,(R Z6973 u70 70),Z2675,Z2675⟩⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4248 u62 62) u79 79) u126 126),(R (R Z7747 u64 64) u128 128),(R u109 Z663 109)⟩,⟨(R u12 Z1423 12),(R (R Z5508 u62 62) u126 126),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6230 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2841,Z7110,Z2841,Z2841⟩⟩,⟨⟨Z1005,(R (R Z4668 u62 62) u126 126),Z1005,Z1005⟩,⟨Z1579,(R (R Z5670 u62 62) u126 126),Z1579,Z1579⟩,⟨(R u45 Z2311 45),(R Z6724 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3041 107),Z7261,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,Z7533,(R u65 Z63 65)⟩,⟨Z1152,(R Z5284 u79 79),Z1152,Z1152⟩,⟨Z1858,Z5789,Z1858,Z1858⟩,⟨(R u113 Z2557 113),(R Z6896 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3767,Z7655,(R u8 Z357 8)⟩,⟨(R u26 Z1319 26),(R (R Z5406 u62 62) u126 126),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2038,(R Z5954 u70 70),Z2038,Z2038⟩,⟨(R u113 Z2720 113),(R Z6992 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R Z4404 u87 87),Z7774,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R (R Z1462 u76 76) u90 90),(R (R (R Z5540 u62 62) u87 87) u126 126),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨Z2206,(R (R Z6446 u64 64) u128 128),Z2206,Z2206⟩,⟨Z2872,(R (R Z7151 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z1028,(R (R Z4716 u62 62) u126 126),Z1028,Z1028⟩,⟨Z1605,(R (R Z5703 u62 62) u126 126),Z1605,Z1605⟩,⟨(R u109 Z2328 109),Z6744,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3098,Z7412,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3574,Z7576,(R u65 Z125 65)⟩,⟨Z1172,(R Z5304 u79 79),Z1172,Z1172⟩,⟨Z1884,Z5811,Z1884,Z1884⟩,⟨(R u113 Z2617 113),(R Z6934 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3830,Z7682,(R u65 Z446 65)⟩,⟨Z1382,Z5443,Z1382,Z1382⟩,⟨(R u8 Z2059 8),(R Z6046 u70 70),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2776,(R (R (R Z7015 u64 64) u70 70) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R Z933 u90 90),Z4516,Z7797,(R Z933 u90 90)⟩,⟨Z1500,(R Z5561 u87 87),Z1500,Z1500⟩,⟨(R u107 Z2234 107),Z6542,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2924 113),Z7192,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z1046,(R Z5213 u79 79),Z1046,Z1046⟩,⟨Z1656,Z5727,Z1656,Z1656⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6807,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3153 u126 126),Z7431,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3633,Z7601,(R (R Z189 u72 72) u76 76)⟩,⟨(R u8 Z1221 8),(R Z5336 u87 87),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1956,Z5831,Z1956,Z1956⟩,⟨Z2659,(R Z6953 u70 70),Z2659,Z2659⟩⟩,⟨⟨(R u12 Z567 12),Z3883,(R (R Z7704 u64 64) u128 128),(R u12 Z567 12)⟩,⟨Z1403,(R (R Z5479 u62 62) u126 126),Z1403,Z1403⟩,⟨Z2083,(R Z6094 u70 70),Z2083,Z2083⟩,⟨Z2809,Z7070,Z2809,Z2809⟩⟩,⟨⟨Z989,(R (R Z4582 u62 62) u126 126),(R (R Z7832 u64 64) u128 128),Z989⟩,⟨Z1521,(R (R (R Z5582 u62 62) u87 87) u126 126),Z1521,Z1521⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (R Z6686 u64 64) u128 128),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R (R Z2995 u90 90) u126 126),Z7228,(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨Z1100,(R (R Z5232 u79 79) u87 87),Z1100,Z1100⟩,⟨Z1755,Z5747,Z1755,Z1755⟩,⟨(R u113 Z2507 113),Z6832,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3319,Z7453,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3434,(R (R Z7488 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1130,(R Z5271 u79 79),Z1130,Z1130⟩,⟨(R u107 Z1818 107),Z5771,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2529 49),Z6874,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3719,Z7639,(R u8 Z309 8)⟩,⟨Z1306,Z5384,Z1306,Z1306⟩,⟨Z2017,Z5859,Z2017,Z2017⟩,⟨Z2679,(R Z6977 u70 70),Z2679,Z2679⟩⟩,⟨⟨(R u78 Z703 78),Z4280,Z7756,(R u78 Z703 78)⟩,⟨(R u26 (R u12 Z1427 12) 26),(R Z5525 u87 87),(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨Z2177,Z6310,Z2177,Z2177⟩,⟨Z2847,Z7115,Z2847,Z2847⟩⟩,⟨⟨Z1009,(R (R Z4685 u62 62) u126 126),Z1009,Z1009⟩,⟨Z1583,(R (R Z5678 u62 62) u126 126),Z1583,Z1583⟩,⟨(R u109 Z2315 109),(R Z6728 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3052,Z7274,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,(R (R Z7545 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1156,(R (R (R Z5290 u62 62) u79 79) u126 126),Z1156,Z1156⟩,⟨Z1864,(R (R Z5794 u62 62) u126 126),Z1864,Z1864⟩,⟨(R u49 Z2576 49),(R Z6902 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3794,(R (R Z7666 u64 64) u128 128),(R u8 Z365 8)⟩,⟨(R u26 Z1323 26),(R (R Z5413 u62 62) u126 126),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2047,Z5970,Z2047,Z2047⟩,⟨Z2734,(R Z6999 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4418 u87 87),Z7778,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1466,(R Z5544 u87 87),Z1466,Z1466⟩,⟨(R u43 Z2221 43),Z6456,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2879,Z7159,Z2879,Z2879⟩⟩,⟨⟨Z1032,(R (R Z4730 u62 62) u126 126),Z1032,Z1032⟩,⟨(R (R Z1623 u79 79) u87 87),Z5710,(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨(R u45 Z2334 45),Z6751,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3102,Z7417,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,Z7584,(R u65 Z130 65)⟩,⟨Z1205,(R (R (R Z5308 u62 62) u79 79) u126 126),Z1205,Z1205⟩,⟨Z1888,Z5815,Z1888,Z1888⟩,⟨Z2639,(R Z6938 u70 70),Z2639,Z2639⟩⟩,⟨⟨(R u26 (R u12 Z473 12) 26),Z3859,(R (R Z7687 u64 64) u128 128),(R u26 (R u12 Z473 12) 26)⟩,⟨Z1387,(R (R Z5452 u62 62) u126 126),Z1387,Z1387⟩,⟨Z2063,(R Z6058 u70 70),Z2063,Z2063⟩,⟨Z2783,(R (R (R Z7021 u64 64) u70 70) u128 128),Z2783,Z2783⟩⟩,⟨⟨Z957,Z4538,(R (R Z7807 u64 64) u128 128),Z957⟩,⟨Z1506,(R Z5567 u87 87),Z1506,Z1506⟩,⟨(R u107 Z2239 107),Z6574,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2937 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z1076,(R Z5218 u79 79),Z1076,Z1076⟩,⟨(R u80 Z1663 80),Z5732,(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R Z2457 u16 16),Z6813,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3235 u64 64),Z7435,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z3651,(R (R Z7611 u64 64) u128 128),(R (R Z193 u72 72) u76 76)⟩,⟨Z1245,Z5358,Z1245,Z1245⟩,⟨Z1965,Z5836,Z1965,Z1965⟩,⟨Z2663,(R Z6960 u70 70),Z2663,Z2663⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4196 u79 79),Z7724,(R (R u12 Z587 12) u16 16)⟩,⟨Z1409,Z5489,Z1409,Z1409⟩,⟨Z2092,Z6126,Z2092,Z2092⟩,⟨Z2818,Z7078,Z2818,Z2818⟩⟩,⟨⟨Z993,Z4600,Z7837,Z993⟩,⟨Z1547,(R (R (R Z5586 u62 62) u87 87) u126 126),Z1547,Z1547⟩,⟨(R u107 Z2271 107),(R (R Z6706 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2999,Z7234,Z2999,Z2999⟩⟩,⟨⟨Z1104,(R Z5248 u79 79),Z1104,Z1104⟩,⟨Z1770,Z5751,Z1770,Z1770⟩,⟨(R u113 Z2511 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3328,Z7458,Z3328,Z3328⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35667 ok35667)
