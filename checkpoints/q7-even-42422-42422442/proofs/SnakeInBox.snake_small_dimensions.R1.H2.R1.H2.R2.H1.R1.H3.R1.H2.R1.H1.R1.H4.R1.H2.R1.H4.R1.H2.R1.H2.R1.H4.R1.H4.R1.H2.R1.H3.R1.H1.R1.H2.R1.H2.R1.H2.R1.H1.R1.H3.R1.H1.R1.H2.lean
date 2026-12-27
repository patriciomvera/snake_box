import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s18700 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046683694) (lf 57349) (lf 57349)) (node (lf 101717107957927) (lf 8560090965708674318344) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950553) (lf 107764085456946) (lf 16711950553) (lf 16711950553)) (lf 9408965512754617893054)) (node (node (lf 1171471) (lf 8264961087021922041886) (lf 1171471) (lf 1171471)) (node (lf 34638576148511) (lf 103366441500684) (lf 34638576148511) (lf 34638576148511)) (lf 1925283) (lf 3375473)) (node (node (lf 1843393) (lf 9150539929242110165056) (lf 1843393) (lf 1843393)) (node (lf 7969930299079227113608) (lf 846777894947979284) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15772246187) (lf 900827138461597726)) (node (node (lf 1053944578863022218) (lf 122608164306980) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 132505178595533) (lf 1071960076548161574) (lf 132505178595533) (lf 132505178595533)) (lf 8121131093) (lf 1144050657881211000))) (node (node (node (lf 7158066364012550996100) (lf 131953878499386) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 66524816023607) (lf 828743699054886924) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056403) (lf 127555697705016) (lf 2056403) (lf 2056403)) (lf 3162407)) (node (node (lf 11879456905) (lf 8855364983772758523934) (lf 11879456905) (lf 11879456905)) (node (lf 1144019871287689374) (lf 1099008059235991564) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 15638241445) (lf 3539325)) (node (node (lf 30239724216359) (lf 9150593979034708475980) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162629) (lf 91270471270436) (lf 59928820162629) (lf 59928820162629)) (lf 69826572574799) (lf 112163272884270)) (node (node (lf 34637904994319) (lf 14161412144) (lf 34637904994319) (lf 34637904994319)) (node (lf 8855446076609772716176) (lf 8707664936990316838954) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16712130803) (lf 837756401773658142))) (node (node (node (lf 13221798021) (lf 139651399532616) (lf 13221798021) (lf 13221798021)) (node (lf 105016045559979) (lf 1098968476816801804) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832804045) (lf 127556503011396) (lf 14832804045) (lf 14832804045)) (lf 3506497)) (node (node (lf 10671546503) (lf 1080969471201902638) (lf 10671546503) (lf 10671546503)) (node (lf 869299194305118384) (lf 104463134605326) (lf 869299194305118384) (lf 869299194305118384)) (lf 66528037642313) (lf 123158389719136)) (node (node (lf 31339370061861) (lf 116008409006092) (lf 31339370061861) (lf 31339370061861)) (node (lf 1062970472097464516) (lf 7231916400593078714404) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 62129856946281) (lf 1116999922454822970)) (node (node (lf 62126769446953) (lf 134154580099188) (lf 62126769446953) (lf 62126769446953)) (node (lf 729159) (lf 130853293113386) (lf 729159) (lf 729159)) (lf 1121531563521933528) (lf 1144019868133081152))) (node (node (node (lf 110510650499207) (lf 131956428636256) (lf 110510650499207) (lf 110510650499207)) (node (lf 9224218816401005428890) (lf 11408850956) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1585320401457315920) (lf 3359067)) (node (node (lf 1810621) (lf 8265006138411358617658) (lf 1810621) (lf 1810621)) (node (lf 8412670170696942895236) (lf 8707628896098669903892) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 136904835670185) (lf 13826023502)) (node (node (lf 128104984289445) (lf 1728524) (lf 128104984289445) (lf 128104984289445)) (node (lf 8781650092566125297806) (lf 1098981674178215972) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132506789224625) (lf 927853686511222860)) (node (node (lf 1089973376418857106) (lf 828737101985054728) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2023647) (lf 8707746005082144538672) (lf 2023647) (lf 2023647)) (lf 1711434936395595868) (lf 131951999451166)))) (node (node (node (node (lf 1204357) (lf 112162400469046) (lf 1204357) (lf 1204357)) (node (lf 135802102669479) (lf 8707691939896383438856) (lf 135802102669479) (lf 135802102669479)) (node (lf 761883) (lf 127555295051826) (lf 761883) (lf 761883)) (lf 3211529)) (node (node (lf 9961593105863866925062) (lf 7527136360068471586846) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 34638307647519) (lf 1062950674377408524) (lf 34638307647519) (lf 34638307647519)) (lf 1876069) (lf 3252619)) (node (node (lf 417827) (lf 9371954901322555981888) (lf 417827) (lf 417827)) (node (lf 8560262142083443753096) (lf 1062952876085444628) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 925805) (lf 1008913529518686238)) (node (node (lf 2885984269) (lf 14161313828) (lf 2885984269) (lf 2885984269)) (node (lf 114912858284177) (lf 6567833617236861780010) (lf 114912858284177) (lf 114912858284177)) (lf 136905641320661) (lf 12214992950))) (node (node (node (lf 4630585349) (lf 112163071557696) (lf 4630585349) (lf 4630585349)) (node (lf 136902151184567) (lf 1098959680723648524) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056347) (lf 1062953978281427006) (lf 2056347) (lf 2056347)) (lf 3326247)) (node (node (lf 936845489248256136) (lf 7822284270745919422504) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1441187619047669808) (lf 8707529813608332689422) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16443547845) (lf 3473791)) (node (node (lf 127005875298439) (lf 9150666037728258162766) (lf 127005875298439) (lf 127005875298439)) (node (lf 100344827939109294114947140) (lf 846770199440212004) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 110621361578709332567834702) (lf 139648916504622)) (node (node (lf 61026049810471) (lf 1044951123972915250) (lf 61026049810471) (lf 61026049810471)) (node (lf 1990867) (lf 8560118005998136262698) (lf 1990867) (lf 1990867)) (lf 17114783987) (lf 92368640786472))) (node (node (node (lf 2617368583) (lf 131955086458956) (lf 2617368583) (lf 2617368583)) (node (lf 138001394393267) (lf 828753594659684364) (lf 138001394393267) (lf 138001394393267)) (node (lf 778319) (lf 127557308317776) (lf 778319) (lf 778319)) (lf 3195205)) (node (node (lf 1269787) (lf 1117004865827602478) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 6789140490831622602772) (lf 1663171) (lf 1663171)) (lf 108807751456828358694338600) (lf 139651064135806)) (node (node (lf 57727112224777) (lf 116009617113100) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465414) (lf 9002803831672416895012) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129722695761) (lf 954870336271843392)) (node (node (lf 131954281685160) (lf 1062965523690389572) (lf 131954281685160) (lf 131954281685160)) (node (lf 974919) (lf 8560090987698906873904) (lf 974919) (lf 974919)) (lf 1121531562716496056) (lf 1144024266179592264))) (node (node (node (lf 900812294115631238) (lf 139654083887216) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1564735) (lf 855780690384781324) (lf 1564735) (lf 1564735)) (lf 106994141370981130044981282) (lf 3440993)) (node (node (lf 10551960965571011592206) (lf 9371954898024021098554) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503843527) (lf 6789194534027151147028) (lf 15503843527) (lf 15503843527)) (lf 9150634525732254580904) (lf 15033983072)) (node (node (lf 101716705222793) (lf 950356288330924052) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535523156041) (lf 127554355527716) (lf 44535523156041) (lf 44535523156041)) (lf 1085498367650955440) (lf 1117004870861127756)) (node (node (lf 3422855189) (lf 6493920521460625080328) (lf 3422855189) (lf 3422855189)) (node (lf 9076798002143725928598) (lf 129754184122416) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 208914994790492) (lf 105564391079976)))) (node (node (node (node (lf 1204359) (lf 131953610063926) (lf 1204359) (lf 1204359)) (node (lf 9076653869361651925142) (lf 127552476479496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608356753915930) (lf 134152364916786) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3195149)) (node (node (lf 927828394321764490) (lf 8265042151815214858270) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 106115691405495) (lf 1540108) (lf 106115691405495) (lf 106115691405495)) (lf 7047258149) (lf 3449251)) (node (node (lf 1466531) (lf 8855365006862502707272) (lf 1466531) (lf 1466531)) (node (lf 15772262603) (lf 8707745989688981749780) (lf 15772262603) (lf 15772262603)) (lf 132507057823949) (lf 1116999920575774750)) (node (node (lf 7315267621) (lf 14161362986) (lf 7315267621) (lf 7315267621)) (node (lf 114912724066449) (lf 7231916403891613597738) (lf 114912724066449) (lf 114912724066449)) (lf 136355885498580) (lf 13691387980))) (node (node (node (lf 2483200005) (lf 131954281152576) (lf 2483200005) (lf 2483200005)) (node (lf 1116998273120780456) (lf 801730896981164044) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6510321741) (lf 15570796648) (lf 6510321741) (lf 6510321741)) (lf 3359035)) (node (node (lf 1220629) (lf 837769590141796398) (lf 1220629) (lf 1220629)) (node (lf 175926222979120) (lf 6789167509130851991566) (lf 175926222979120) (lf 175926222979120)) (lf 7047274535) (lf 107212988088350)) (node (node (lf 1035927981061849222) (lf 116007603634184) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301381) (lf 8560054952304818077732) (lf 121510062301381) (lf 121510062301381)) (lf 140203907735759) (lf 918841538581725238)) (node (node (lf 1450033) (lf 14966734898) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632852) (lf 1062952877561839658) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577781943) (lf 136349106503726))) (node (node (node (lf 11208351879) (lf 123159127523406) (lf 11208351879) (lf 11208351879)) (node (lf 138001528610995) (lf 801734195516096524) (lf 138001528610995) (lf 138001528610995)) (node (lf 1827023) (lf 129757942218856) (lf 1827023) (lf 1827023)) (lf 3457353)) (node (node (lf 1269899) (lf 1144050653250650158) (lf 1269899) (lf 1269899)) (node (lf 97926681115941660810297348) (lf 9002749779680795328532) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 132506789404841) (lf 12215148598)) (node (node (lf 97318121824421) (lf 116010422517772) (lf 97318121824421) (lf 97318121824421)) (node (lf 100949364644899552838074382) (lf 8707664933691781955620) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 132507192107241) (lf 1144021520621748288)) (node (node (lf 1466419) (lf 15839420524) (lf 1466419) (lf 1466419)) (node (lf 1827033) (lf 8707691961886615994416) (lf 1827033) (lf 1827033)) (lf 1007675) (lf 1144026465202847820))) (node (node (node (lf 2885787659) (lf 819741997224280094) (lf 2885787659) (lf 2885787659)) (node (lf 69823350956091) (lf 1098975073886666764) (lf 69823350956091) (lf 69823350956091)) (lf 1876163) (lf 3539297)) (node (node (lf 12819095695) (lf 8855337980866691924032) (lf 12819095695) (lf 12819095695)) (node (lf 57729796874309) (lf 8707655917696434176020) (lf 57729796874309) (lf 57729796874309)) (lf 16040960235) (lf 16644595832)) (node (node (lf 8560118009301034123400) (lf 1044957719029415956) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 62127843434569) (lf 134151425392676) (lf 62127843434569) (lf 62127843434569)) (lf 16846332147) (lf 1117009268907638868)) (node (node (lf 7852204069) (lf 6494019600652427411464) (lf 7852204069) (lf 7852204069)) (node (lf 8120901717) (lf 9002839868166017318962) (lf 8120901717) (lf 8120901717)) (lf 14093884496544365527102) (lf 136350717116456)))) (node (node (node (node (lf 1335435) (lf 112162668904506) (lf 1335435) (lf 1335435)) (node (lf 1515577) (lf 738671705165299724) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 12617973816) (lf 2056413) (lf 2056413)) (lf 3359007)) (node (node (lf 97316511015049) (lf 8855355976573503766558) (lf 97316511015049) (lf 97316511015049)) (node (lf 140200551866551) (lf 13153894412) (lf 140200551866551) (lf 140200551866551)) (lf 6778560549) (lf 3375485)) (node (node (lf 125355601207458) (lf 8855365009061525962828) (lf 125355601207458) (lf 125355601207458)) (node (lf 8634004080183119200394) (lf 127553281785876) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 131957302051020) (lf 107214866432046)) (node (node (lf 34637904994347) (lf 1004403883784994864) (lf 34637904994347) (lf 34637904994347)) (node (lf 123709085524113) (lf 96768432144426) (lf 123709085524113) (lf 123709085524113)) (lf 2023543) (lf 16107307120))) (node (node (node (lf 11074084997) (lf 113263120072776) (lf 11074084997) (lf 11074084997)) (node (lf 34638576115755) (lf 882795691481792524) (lf 34638576115755) (lf 34638576115755)) (node (lf 761933) (lf 16376103028) (lf 761933) (lf 761933)) (lf 3350935)) (node (node (lf 1237015) (lf 864793387331960878) (lf 1237015) (lf 1237015)) (node (lf 106115557171377) (lf 8707664921597154050062) (lf 106115557171377) (lf 106115557171377)) (lf 16040911047) (lf 107214867136570)) (node (node (lf 31339370061863) (lf 950357387037261832) (lf 31339370061863) (lf 31339370061863)) (node (lf 8707854109071898132676) (lf 6567833613938326896676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1144046262788374758) (lf 918841538850160698)) (node (node (lf 35737416622121) (lf 1062965522885083192) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002018649834406084) (lf 8707908131370195288106) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13872496543863466164280) (lf 1144016569598197818))) (node (node (node (lf 1188972292462395396) (lf 123159530176596) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 7010609527555859234970) (lf 882798990016725004) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 12986944728738600517712) (lf 3375445)) (node (node (lf 12550627467) (lf 7527172402059630149686) (lf 12550627467) (lf 12550627467)) (node (lf 125908377247941) (lf 6567806583544469602324) (lf 125908377247941) (lf 125908377247941)) (lf 136904835899561) (lf 12886237248)) (node (node (lf 101716705222823) (lf 122608297689100) (lf 101716705222823) (lf 101716705222823)) (node (lf 113813078204559) (lf 8707691955289546227748) (lf 113813078204559) (lf 113813078204559)) (lf 132507191877809) (lf 1008916280780783688)) (node (node (lf 133603213631667) (lf 666607512983797768) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728711) (lf 1062952877964492848) (lf 1728711) (lf 1728711)) (lf 17114816699) (lf 1117015862554853472))) (node (node (node (lf 13624270987) (lf 1008893184392413214) (lf 13624270987) (lf 13624270987)) (node (lf 35738356146207) (lf 1044932977064558604) (lf 35738356146207) (lf 35738356146207)) (lf 1892547) (lf 3211625)) (node (node (lf 1843359) (lf 9371864829330008408128) (lf 1843359) (lf 1843359)) (node (lf 99135754527527676485877828) (lf 846774596413046804) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16846282987) (lf 107212987285534)) (node (node (lf 90068884532267569981440010) (lf 1004396186398179364) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192781) (lf 8707655927592038826022) (lf 62128917192781) (lf 62128917192781)) (lf 9224480056519836713138) (lf 1117015865977405536)) (node (node (lf 1499191) (lf 93467615510536) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 8707718984583891894322) (lf 15101272277) (lf 15101272277)) (lf 1148555360443678942) (lf 14227767342))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 102266795671606) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 135802102669491) (lf 8707664918298619166728) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711885001) (lf 8560226096787239862322) (lf 16711885001) (lf 16711885001)) (lf 3252619)) (node (node (lf 43432789794827) (lf 9371765731446508404766) (lf 43432789794827) (lf 43432789794827)) (node (lf 34638576082975) (lf 855785088431357964) (lf 34638576082975) (lf 34638576082975)) (lf 1990851) (lf 3457393)) (node (node (lf 123158188507280) (lf 9371900858127027437632) (lf 123158188507280) (lf 123158188507280)) (node (lf 8560226109437932765320) (lf 8707691946493453205524) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9224444023324234301610) (lf 918841536971112478)) (node (node (lf 3288686629) (lf 1062965521542905892) (lf 3288686629) (lf 3288686629)) (node (lf 114912858316945) (lf 12617826342) (lf 114912858316945) (lf 114912858316945)) (lf 991349) (lf 10604380190))) (node (node (node (lf 1089541) (lf 136351925076026) (lf 1089541) (lf 1089541)) (node (lf 4362543145) (lf 882786895388639244) (lf 4362543145) (lf 4362543145)) (node (lf 1728667) (lf 9003074058645175894072) (lf 1728667) (lf 1728667)) (lf 3211559)) (node (node (lf 14026940553) (lf 8855446048566051340318) (lf 14026940553) (lf 14026940553)) (node (lf 1144019871287656606) (lf 15838576652) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 16443613413) (lf 3359103)) (node (node (lf 88859811084653856798556166) (lf 9371954907919625748556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 6494019616045590200356) (lf 44535388872717) (lf 44535388872717)) (lf 69826572574767) (lf 116561319460910)) (node (node (lf 61026184060943) (lf 14966718512) (lf 61026184060943) (lf 61026184060943)) (node (lf 696403) (lf 9002812842170206535722) (lf 696403) (lf 696403)) (lf 17114800375) (lf 864777999537930270))) (node (node (node (lf 882795696851320965) (lf 113263388508236) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 138001528627387) (lf 11006148620) (lf 138001528627387) (lf 138001528627387)) (node (lf 1810645) (lf 9003074065242245660740) (lf 1810645) (lf 1810645)) (lf 3522881)) (node (node (lf 12282224791) (lf 1144019866924613678) (lf 12282224791) (lf 12282224791)) (node (lf 565315) (lf 6272631656766815633428) (lf 565315) (lf 565315)) (lf 108807751488355205487820872) (lf 131952335257712)) (node (node (lf 26940786647049) (lf 122605478772748) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062970472298815684) (lf 7674638258362913259556) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 62129856946225) (lf 1144016570873266234)) (node (node (lf 132504104607913) (lf 1540179) (lf 132504104607913) (lf 132504104607913)) (node (lf 974937) (lf 134151828045866) (lf 974937) (lf 974937)) (lf 1121531563521933496) (lf 918844284810657864))) (node (node (node (lf 110512261177481) (lf 136354475212896) (lf 110512261177481) (lf 110512261177481)) (node (lf 9224227823600260169882) (lf 801737494051029004) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15101272273) (lf 3318163)) (node (node (lf 14832607381) (lf 9371864826031473524794) (lf 14832607381) (lf 14832607381)) (node (lf 5302198343) (lf 9002776801278559600660) (lf 5302198343) (lf 5302198343)) (lf 9150666052579048063176) (lf 14228414548)) (node (node (lf 101716168319113) (lf 1826828) (lf 101716168319113) (lf 101716168319113)) (node (lf 8781650092566125265038) (lf 12617809956) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1085498367919587536) (lf 954875284275494988)) (node (node (lf 3825623077) (lf 1062924286097981448) (lf 3825623077) (lf 3825623077)) (node (lf 1826967) (lf 9002947953457562779696) (lf 1826967) (lf 1826967)) (lf 208915397509228) (lf 139648580960286)))) (node (node (node (node (lf 1335429) (lf 113261912113206) (lf 1335429) (lf 1335429)) (node (lf 105015642742935) (lf 101164197019656) (lf 105015642742935) (lf 105015642742935)) (node (lf 1007691) (lf 8781713126461723738162) (lf 1007691) (lf 1007691)) (lf 3293449)) (node (node (lf 113810124972175) (lf 8265006123018195828766) (lf 113810124972175) (lf 113810124972175)) (node (lf 69823216672815) (lf 1098979471933243404) (lf 69823216672815) (lf 69823216672815)) (lf 7315726437) (lf 3375481)) (node (node (lf 1351843) (lf 7600977402648716738632) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 1098981673104474132) (lf 1663051) (lf 1663051)) (lf 7584194637) (lf 1080953531370700830)) (node (node (lf 7315218469) (lf 14966620196) (lf 7315218469) (lf 7315218469)) (node (lf 132506252353743) (lf 6789194546121779052586) (lf 132506252353743) (lf 132506252353743)) (lf 136905641205973) (lf 12483428410))) (node (node (node (lf 1409392645) (lf 113262583201856) (lf 1409392645) (lf 1409392645)) (node (lf 136901614297257) (lf 9932275724) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956932425629850) (lf 12752224318) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3309867)) (node (node (lf 3422724115) (lf 8265006128515753967656) (lf 3422724115) (lf 3422724115)) (node (lf 175926223028280) (lf 6272631653468280750094) (lf 175926223028280) (lf 175926223028280)) (lf 16443547813) (lf 3506559)) (node (node (lf 819747502366670982) (lf 9150666041026793046100) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912724082885) (lf 7010528450110397169700) (lf 114912724082885) (lf 114912724082885)) (lf 140203907735787) (lf 139651063988270)) (node (node (lf 61026049810447) (lf 1062965522482430002) (lf 61026049810447) (lf 61026049810447)) (node (lf 1728659) (lf 8707691958588081111082) (lf 1728659) (lf 1728659)) (lf 16577880247) (lf 927833891879370792))) (node (node (node (lf 9597689991) (lf 136353133035596) (lf 9597689991) (lf 9597689991)) (node (lf 103916399583387) (lf 1062940778772611084) (lf 103916399583387) (lf 103916399583387)) (node (lf 1040479) (lf 129756331606096) (lf 1040479) (lf 1040479)) (lf 3227973)) (node (node (lf 3959676955) (lf 1117015860944044078) (lf 3959676955) (lf 3959676955)) (node (lf 1613893) (lf 846766899831537684) (lf 1613893) (lf 1613893)) (lf 108807751488355205487591464) (lf 10940039198)) (node (node (lf 31339370061833) (lf 122606955347980) (lf 31339370061833) (lf 31339370061833)) (node (lf 100948774286038799349235726) (lf 96768029491236) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 62129722499121) (lf 1008913531800387648)) (node (node (lf 131953274978448) (lf 14161576004) (lf 131953274978448) (lf 131953274978448)) (node (lf 581655) (lf 8707664940288851722288) (lf 581655) (lf 581655)) (lf 1121530463204868280) (lf 927853683088670796))) (node (node (node (lf 900812294115631236) (lf 139654620758136) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 35738356244535) (lf 882802288551657484) (lf 35738356244535) (lf 35738356244535)) (lf 1892581) (lf 3473761)) (node (node (lf 10551960982613777399830) (lf 9150666026733141884986) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13893165191) (lf 7231916391796985692180) (lf 13893165191) (lf 13893165191)) (lf 7449976939) (lf 16107462768)) (node (node (lf 128104984289417) (lf 950367283447365652) (lf 128104984289417) (lf 128104984289417)) (node (lf 53331750412365) (lf 9003074047650059616292) (lf 53331750412365) (lf 53331750412365)) (lf 1990771) (lf 1144026468625399884)) (node (node (lf 7852154917) (lf 8707529810309797806088) (lf 7852154917) (lf 7852154917)) (node (lf 1777753) (lf 134152230699056) (lf 1777753) (lf 1777753)) (lf 2089087) (lf 109962437656616)))) (node (node (node (node (lf 1335431) (lf 136351656640566) (lf 1335431) (lf 1335431)) (node (lf 9076626847213796245654) (lf 9003074032256896827400) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 855787295641944120) (lf 1827037) (lf 1827037)) (lf 3244301)) (node (node (lf 927828394321764486) (lf 8855337962174994251806) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 140200686117051) (lf 1062953972912341004) (lf 140200686117051) (lf 140200686117051)) (lf 7852630117) (lf 3506553)) (node (node (lf 1351717) (lf 8265096218100487585864) (lf 1351717) (lf 1351717)) (node (lf 13758980235) (lf 107762072190996) (lf 13758980235) (lf 13758980235)) (lf 1080994218402152652) (lf 1144021518340046878)) (node (node (lf 7315267597) (lf 14966669354) (lf 7315267597) (lf 7315267597)) (node (lf 132506252353741) (lf 8560081977201117233194) (lf 132506252353741) (lf 132506252353741)) (lf 1117027414004498644) (lf 13825605710))) (node (node (node (lf 4630683653) (lf 136352327729216) (lf 4630683653) (lf 4630683653)) (node (lf 136352328261814) (lf 828752495148040204) (lf 136352328261814) (lf 136352328261814)) (node (lf 794717) (lf 1099008064067895404) (lf 794717) (lf 794717)) (lf 3391803)) (node (node (lf 14295408787) (lf 864791188308672558) (lf 14295408787) (lf 14295408787)) (node (lf 12953575613) (lf 7010528438015769264142) (lf 12953575613) (lf 12953575613)) (lf 7449927719) (lf 10939924526)) (node (node (lf 1384489) (lf 122604673400840) (lf 1384489) (lf 1384489)) (node (lf 130306155323589) (lf 8707628904894762926116) (lf 130306155323589) (lf 130306155323589)) (lf 140203773485263) (lf 954870335600754742)) (node (node (lf 3288719401) (lf 116011094704184) (lf 3288719401) (lf 3288719401)) (node (lf 134704738771141) (lf 12617859114) (lf 134704738771141) (lf 134704738771141)) (lf 2039929) (lf 864793392700719162))) (node (node (node (lf 13355835527) (lf 131955220676686) (lf 13355835527) (lf 13355835527)) (node (lf 105015911211163) (lf 828755793682972684) (lf 105015911211163) (lf 105015911211163)) (node (lf 2089183) (lf 134155988795496) (lf 2089183) (lf 2089183)) (lf 3391821)) (node (node (lf 1532059) (lf 7084387493895012302902) (lf 1532059) (lf 1532059)) (node (lf 97926681115943859833552900) (lf 90169885884436) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 136904835915945) (lf 13087719478)) (node (node (lf 101716168335525) (lf 116010825220108) (lf 101716168335525) (lf 101716168335525)) (node (lf 131405666967755) (lf 9002812838871671652388) (lf 131405666967755) (lf 131405666967755)) (lf 132507192107217) (lf 918844280247222307)) (node (node (lf 3959873587) (lf 15839518828) (lf 3959873587) (lf 3959873587)) (node (lf 1777863) (lf 9002839867066505691184) (lf 1777863) (lf 1777863)) (lf 8523833403) (lf 1080977169931173966))) (node (node (node (lf 2885804043) (lf 837756396002197534) (lf 2885804043) (lf 2885804043)) (node (lf 35738356211759) (lf 11811553292) (lf 35738356211759) (lf 35738356211759)) (lf 1876131) (lf 3162467)) (node (node (lf 8191210140077751713934) (lf 8265060184905422045248) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120437257) (lf 9002803822876323872788) (lf 44535120437257) (lf 44535120437257)) (lf 16846266603) (lf 17046986878)) (node (node (lf 3959808043) (lf 1062965520469164052) (lf 3959808043) (lf 3959808043)) (node (lf 62128917192783) (lf 6494019617145101828134) (lf 62128917192783) (lf 62128917192783)) (lf 16443662515) (lf 1144030864524427348)) (node (node (lf 7852204053) (lf 6567806576947399835656) (lf 7852204053) (lf 7852204053)) (node (lf 6510288969) (lf 101167015591986) (lf 6510288969) (lf 6510288969)) (lf 14093884494345342271550) (lf 12214255662)))) (node (node (node (node (lf 1597579) (lf 113262180548666) (lf 1597579) (lf 1597579)) (node (lf 4362543159) (lf 765693303332175884) (lf 4362543159) (lf 4362543159)) (node (lf 1827019) (lf 8707746009480191049784) (lf 1827019) (lf 1827019)) (lf 3408159)) (node (node (lf 11879456911) (lf 9150503881753393463326) (lf 11879456911) (lf 11879456911)) (node (lf 140200551866527) (lf 13959299084) (lf 140200551866527) (lf 140200551866527)) (lf 15906709733) (lf 3391869)) (node (node (lf 1026913085091496068) (lf 9150512914241415659596) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1679437) (lf 9003074038853966594068) (lf 1679437) (lf 1679437)) (lf 130307833233612) (lf 105564055535662)) (node (node (lf 34637904994343) (lf 116011094638640) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178546321) (lf 6789203553321033809962) (lf 132505178546321) (lf 132505178546321)) (lf 8523817079) (lf 16644178040))) (node (node (node (lf 13221568645) (lf 123158724870216) (lf 13221568645) (lf 13221568645)) (node (lf 11585104751532957909018) (lf 936838887815544844) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305045) (lf 9003074061943710777406) (lf 15101305045) (lf 15101305045)) (lf 3375425)) (node (node (lf 3691241495) (lf 1008908577555300398) (lf 3691241495) (lf 3691241495)) (node (lf 12953559225) (lf 101164599672846) (lf 12953559225) (lf 12953559225)) (lf 16040911015) (lf 107215269789760)) (node (node (lf 26940786663433) (lf 1004400582565707784) (lf 26940786663433) (lf 26940786663433)) (node (lf 990906280989769924) (lf 6789194542823244169252) (lf 990906280989769924) (lf 990906280989769924)) (lf 1080995317913796814) (lf 954870335869190202)) (node (node (lf 62126769446959) (lf 1062972119954849848) (lf 62126769446959) (lf 62126769446959)) (node (lf 8117540287063797563540) (lf 127554758180906) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13872496543863466033208) (lf 900825488254632000))) (node (node (node (lf 9740205152082650513412) (lf 131955623329876) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9224227824150620029098) (lf 1044928579017981964) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 12986944728738600517712) (lf 3391829)) (node (node (lf 1548443) (lf 8265060179407863906358) (lf 1548443) (lf 1548443)) (node (lf 8412670172896167502018) (lf 6789167512429386874900) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 136905372803273) (lf 13087801408)) (node (node (lf 97318121824393) (lf 116011630624780) (lf 97318121824393) (lf 97318121824393)) (node (lf 131405532717199) (lf 9002839860469435924516) (lf 131405532717199) (lf 131405532717199)) (lf 132507057856721) (lf 1080973874818842696)) (node (node (lf 837769598262853778) (lf 765686706262343688) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 2023635) (lf 12617908272) (lf 2023635) (lf 2023635)) (lf 16846315707) (lf 1144037460319125600))) (node (node (node (lf 11476885643) (lf 1144001175226794014) (lf 11476885643) (lf 11476885643)) (node (lf 69823350956079) (lf 1062947375842476044) (lf 69823350956079) (lf 69823350956079)) (lf 1892515) (lf 3309929)) (node (node (lf 12953313425) (lf 8265069192104676802624) (lf 12953313425) (lf 12953313425)) (node (lf 128107132035269) (lf 8707664924895688933396) (lf 128107132035269) (lf 128107132035269)) (lf 16040943819) (lf 837759151492251678)) (node (node (lf 102266058326154) (lf 950356289404665892) (lf 102266058326154) (lf 102266058326154)) (node (lf 62128917192777) (lf 8707664934791293583398) (lf 62128917192777) (lf 62128917192777)) (lf 2007157) (lf 1144037463741677664)) (node (node (lf 31339772796967) (lf 6567833598545164107784) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368585) (lf 7674728338052042227762) (lf 14564368585) (lf 14564368585)) (lf 1148555360443547838) (lf 15033172014))))) (node (node (node (node (node (lf 1106053) (lf 105565330604086) (lf 1106053) (lf 1106053)) (node (lf 105015777091751) (lf 8781451894593591590920) (lf 105015777091751) (lf 105015777091751)) (node (lf 761931) (lf 114361155321906) (lf 761931) (lf 761931)) (lf 3293443)) (node (node (lf 43432789794823) (lf 7084387480700872769566) (lf 43432789794823) (lf 43432789794823)) (node (lf 69823216705583) (lf 882806686598234124) (lf 69823216705583) (lf 69823216705583)) (lf 1990819) (lf 3482023)) (node (node (lf 319523) (lf 8855446067257749012544) (lf 319523) (lf 319523)) (node (lf 8560262138234951729288) (lf 9002839851673342902292) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1941613) (lf 954852741804097566)) (node (node (lf 3288686605) (lf 1062972118612672548) (lf 3288686605) (lf 3288686605)) (node (lf 123709085573321) (lf 9003074048749571244070) (lf 123709085573321) (lf 123709085573321)) (lf 8121131093) (lf 11275468840))) (node (node (node (lf 872488965) (lf 139650460008506) (lf 872488965) (lf 872488965)) (node (lf 8120705081) (lf 1044916484389896204) (lf 8120705081) (lf 8120705081)) (node (lf 2056395) (lf 129754720993336) (lf 2056395) (lf 2056395)) (lf 3227943)) (node (node (lf 114910844559497) (lf 9371954882630858309662) (lf 114910844559497) (lf 114910844559497)) (node (lf 1581121) (lf 15972810764) (lf 1581121) (lf 1581121)) (lf 15906676933) (lf 3383707)) (node (node (lf 88859811120682653817520134) (lf 9150666036628746534988) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162573) (lf 6567806592340562624548) (lf 59928820162573) (lf 59928820162573)) (lf 62129856700463) (lf 131954482479150)) (node (node (lf 34637770743847) (lf 116011094655026) (lf 34637770743847) (lf 34637770743847)) (node (lf 1745107) (lf 97867943788586) (lf 1745107) (lf 1745107)) (lf 16712130791) (lf 1008893187614048286))) (node (node (node (lf 1006706695) (lf 116561923440716) (lf 1006706695) (lf 1006706695)) (node (lf 103916399648939) (lf 765703198936973324) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810637) (lf 129755526299716) (lf 1810637) (lf 1810637)) (lf 3547567)) (node (node (lf 12282159239) (lf 1144024264971190318) (lf 12282159239) (lf 12282159239)) (node (lf 1614019) (lf 6493992585651732906004) (lf 1614019) (lf 1614019)) (lf 108807751488355205487820840) (lf 131954482741360)) (node (node (lf 31338833158153) (lf 116009482878988) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695823) (lf 8560081973902582349860) (lf 1695823) (lf 1695823)) (lf 62129856913489) (lf 900827140743299136)) (node (node (lf 132503030800529) (lf 1728700) (lf 132503030800529) (lf 132503030800529)) (node (lf 729111) (lf 6789203556619568693296) (lf 729111) (lf 729111)) (lf 1121531563521802424) (lf 927851484065415240))) (node (node (node (lf 756683911430455428) (lf 139653010145376) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12953559227) (lf 828759092217905164) (lf 12953559227) (lf 12953559227)) (lf 1013431976714764496) (lf 3375457)) (node (node (lf 120958896783508) (lf 8855446063959214129210) (lf 120958896783508) (lf 120958896783508)) (node (lf 13893181639) (lf 93468420816916) (lf 13893181639) (lf 13893181639)) (lf 9150666052579048063144) (lf 14228676692)) (node (node (lf 128105521160357) (lf 950349691261059092) (lf 128105521160357) (lf 128105521160357)) (node (lf 8781650092016033906830) (lf 107763145932836) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8892402629997261095088) (lf 1008918479804039244)) (node (node (lf 3825623061) (lf 9126903816) (lf 3825623061) (lf 3825623061)) (node (lf 2023623) (lf 8707908134668730171440) (lf 2023623) (lf 2023623)) (lf 208915397509212) (lf 100066832859176)))) (node (node (node (node (lf 1597573) (lf 116560447045686) (lf 1597573) (lf 1597573)) (node (lf 7010591510958326464662) (lf 12617580552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 614427) (lf 9003074055346641010738) (lf 614427) (lf 614427)) (lf 3326217)) (node (node (lf 711647915559436422) (lf 9371810767442782191646) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 69823216672799) (lf 12348489740) (lf 69823216672799) (lf 69823216672799)) (lf 7852597349) (lf 3408249)) (node (node (lf 1368227) (lf 8855355999663247949896) (lf 1368227) (lf 1368227)) (node (lf 5302231115) (lf 12617678868) (lf 5302231115) (lf 5302231115)) (lf 893005) (lf 1080971123556745246)) (node (node (lf 7315218445) (lf 1062965521677123622) (lf 7315218445) (lf 7315218445)) (node (lf 132505178595473) (lf 846773498377797674) (lf 132505178595473) (lf 132505178595473)) (lf 1117027414004498644) (lf 12886081600))) (node (node (node (lf 2483134469) (lf 116561118134336) (lf 2483134469) (lf 2483134469)) (node (lf 136902151184553) (lf 765702099425329164) (lf 136902151184553) (lf 136902151184553)) (node (lf 1810525) (lf 13154877508) (lf 1810525) (lf 1810525)) (lf 3522869)) (node (node (lf 12013707411) (lf 7527172394363048755240) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028272) (lf 90169483231246) (lf 175926223028272) (lf 175926223028272)) (lf 15369543845) (lf 1335440)) (node (node (lf 1035927981128999074) (lf 9372026976508780085344) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 130306155323595) (lf 7231889378995314442276) (lf 130306155323595) (lf 130306155323595)) (lf 140203907735783) (lf 837769597188259894)) (node (node (lf 34637770711055) (lf 1062972119552196658) (lf 34637770711055) (lf 34637770711055)) (node (lf 64327135043605) (lf 9002839863767970807850) (lf 64327135043605) (lf 64327135043605)) (lf 17114783975) (lf 105562780467246))) (node (node (node (lf 11208302727) (lf 139651667968076) (lf 11208302727) (lf 11208302727)) (node (lf 138001394393259) (lf 11140382732) (lf 138001394393259) (lf 138001394393259)) (node (lf 778271) (lf 134154378182736) (lf 778271) (lf 778271)) (lf 3293509)) (node (node (lf 1302683) (lf 1144037459110920238) (lf 1302683) (lf 1302683)) (node (lf 46734412161093) (lf 7231862348601457147924) (lf 46734412161093) (lf 46734412161093)) (lf 108807751488355205353373736) (lf 13087522846)) (node (node (lf 57727649128457) (lf 116010288283660) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929465358) (lf 6789203550022498926628) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129454063665) (lf 1080971125838446656)) (node (node (lf 131954281685136) (lf 1062977069569114216) (lf 131954281685136) (lf 131954281685136)) (node (lf 974871) (lf 9002812845468741419056) (lf 974871) (lf 974871)) (lf 2056315) (lf 1008918476381487180))) (node (node (node (lf 1138699) (lf 7822176178857304195102) (lf 1138699) (lf 1138699)) (node (lf 35738356244527) (lf 1044931877552914444) (lf 35738356244527) (lf 35738356244527)) (lf 1925349) (lf 3490145)) (node (node (lf 10551960982613777399822) (lf 7600959383852160712768) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8486430125394151096454) (lf 7674638249566820237332) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315742763) (lf 16107724912)) (node (node (lf 128105521160329) (lf 1004410478975811604) (lf 128105521160329) (lf 128105521160329)) (node (lf 62127843434573) (lf 129753378816036) (lf 62127843434573) (lf 62127843434573)) (lf 7852679219) (lf 1008922877850550356)) (node (node (lf 7852154901) (lf 81372987424776) (lf 7852154901) (lf 7852154901)) (node (lf 6510288981) (lf 846777896961245234) (lf 6510288981) (lf 6510288981)) (lf 14093884496544902529118) (lf 123156577386536)))) (node (node (node (node (lf 1597575) (lf 105565599039546) (lf 1597575) (lf 1597575)) (node (lf 9076653869361651826838) (lf 129751499767816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 1062952878501363768) (lf 1810643) (lf 1810643)) (lf 3162383)) (node (node (lf 927828394254614662) (lf 9371846796239801221150) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 140200686117047) (lf 12751192076) (lf 140200686117047) (lf 140200686117047)) (lf 7315693637) (lf 3187075)) (node (node (lf 335909) (lf 8855392028460266979400) (lf 335909) (lf 335909)) (node (lf 15772278987) (lf 114359142055956) (lf 15772278987) (lf 15772278987)) (lf 131957302051044) (lf 100066497314862)) (node (node (lf 7315169293) (lf 1004400585250062384) (lf 7315169293) (lf 7315169293)) (node (lf 132505178579089) (lf 8707655929791062081578) (lf 132505178579089) (lf 132505178579089)) (lf 134706416615636) (lf 14228258900))) (node (node (node (lf 4630814725) (lf 139650862661696) (lf 4630814725) (lf 4630814725)) (node (lf 136352328261800) (lf 103365099159564) (lf 136352328261800) (lf 136352328261800)) (node (lf 6241820749) (lf 15839232108) (lf 6241820749) (lf 6241820749)) (lf 3506491)) (node (node (lf 14295408773) (lf 1008906378532012078) (lf 14295408773) (lf 14295408773)) (node (lf 106115691389105) (lf 96766553096206) (lf 106115691389105) (lf 106115691389105)) (lf 16040927463) (lf 13087408174)) (node (node (lf 26940786663461) (lf 950340894362599432) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306960662733) (lf 9002776810074652622884) (lf 130306960662733) (lf 130306960662733)) (lf 140203773452495) (lf 1144021519950659638)) (node (node (lf 4362477615) (lf 950367285863284792) (lf 4362477615) (lf 4362477615)) (node (lf 134705007206549) (lf 8707746001783609655338) (lf 134705007206549) (lf 134705007206549)) (lf 66528306077753) (lf 1008908580776837178))) (node (node (node (lf 11208417415) (lf 136353267253326) (lf 11208417415) (lf 11208417415)) (node (lf 138001528610987) (lf 103365501861900) (lf 138001528610987) (lf 138001528610987)) (node (lf 1826975) (lf 130857722298476) (lf 1826975) (lf 1826975)) (lf 3359055)) (node (node (lf 10671579283) (lf 8265006136212335362102) (lf 10671579283) (lf 10671579283)) (node (lf 117111747322053) (lf 8707610881700160389140) (lf 117111747322053) (lf 117111747322053)) (lf 136905372803301) (lf 12483584058)) (node (node (lf 92919941079177) (lf 122607894986764) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912858300559) (lf 97867541135396) (lf 114912858300559) (lf 114912858300559)) (lf 132507192107185) (lf 918844288233209928)) (node (node (lf 3691405331) (lf 16376291444) (lf 3691405331) (lf 3691405331)) (node (lf 2023641) (lf 101166881374256) (lf 2023641) (lf 2023641)) (lf 17114816755) (lf 1117009265485086804))) (node (node (node (lf 10403045515) (lf 864777994169073694) (lf 10403045515) (lf 10403045515)) (node (lf 35738356211743) (lf 828760191729549324) (lf 35738356211743) (lf 35738356211743)) (lf 1925351) (lf 3195235)) (node (node (lf 1302673) (lf 8855355995265201438784) (lf 1302673) (lf 1302673)) (node (lf 57729259970569) (lf 96766955749396) (lf 57729259970569) (lf 57729259970569)) (lf 15906726091) (lf 17047249022)) (node (node (lf 3154468875) (lf 14161182740) (lf 3154468875) (lf 3154468875)) (node (lf 53331750395977) (lf 6789167522324991524902) (lf 53331750395977) (lf 53331750395977)) (lf 16577880243) (lf 1144030866671910996)) (node (node (lf 7852040213) (lf 6789167505832317108232) (lf 7852040213) (lf 7852040213)) (node (lf 8120967257) (lf 1098981675117740082) (lf 8120967257) (lf 8120967257)) (lf 115457101795695841518534718) (lf 12482723886)))) (node (node (node (node (lf 1335443) (lf 116560715481146) (lf 1335443) (lf 1335443)) (node (lf 3825655849) (lf 792714901499052044) (lf 3825655849) (lf 3825655849)) (node (lf 2056415) (lf 107764488110136) (lf 2056415) (lf 2056415)) (lf 3473695)) (node (node (lf 14026940559) (lf 9371864810638310735902) (lf 14026940559) (lf 14026940559)) (node (lf 140200551833759) (lf 1062977062656868364) (lf 140200551833759) (lf 140200551833759)) (lf 16443580645) (lf 3416479)) (node (node (lf 1026913085091496068) (lf 9150539935839179931724) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535388921925) (lf 129752305074196) (lf 44535388921925) (lf 44535388921925)) (lf 131957302001868) (lf 107215269134382)) (node (node (lf 26941189316623) (lf 950367285326413872) (lf 26941189316623) (lf 26941189316623)) (node (lf 8265082710607389065360) (lf 7231925411090868355114) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8121147447) (lf 17046831230))) (node (node (node (lf 11074183301) (lf 131954818023496) (lf 11074183301) (lf 11074183301)) (node (lf 11585104751532957843482) (lf 1044925280483049484) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101305037) (lf 129755123646526) (lf 15101305037) (lf 15101305037)) (lf 3408193)) (node (node (lf 10671546515) (lf 1116994970222805038) (lf 10671546515) (lf 10671546515)) (node (lf 12953559217) (lf 12617629710) (lf 12953559217) (lf 12953559217)) (lf 16577781927) (lf 109964250185800)) (node (node (lf 57727649128487) (lf 950360685572194312) (lf 57727649128487) (lf 57727649128487)) (node (lf 1062963875027697860) (lf 846773497975144484) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1144045712696983758) (lf 1080971125435793466)) (node (node (lf 4362477609) (lf 14161477688) (lf 4362477609) (lf 4362477609)) (node (lf 9003002018649834406036) (lf 9003074050948594499626) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13872496542763149099064) (lf 927847086018904128))) (node (node (node (lf 1188989886728839174) (lf 136353669906516) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 9224227824150620029082) (lf 1062942977795899404) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1585320401457348696) (lf 3473749)) (node (node (lf 12684845205) (lf 9150593966940080570422) (lf 12684845205) (lf 12684845205)) (node (lf 7822338331541218279556) (lf 7231889370199221420052) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 136905372803241) (lf 13423370312)) (node (node (lf 101716705222821) (lf 127557509644300) (lf 101716705222821) (lf 101716705222821)) (node (lf 8781650092566125297862) (lf 101166076067876) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507057856689) (lf 1117002671837872200)) (node (node (lf 1089973376620322978) (lf 792708304429219848) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1728663) (lf 8707718983484380266544) (lf 1728663) (lf 1728663)) (lf 16846250171) (lf 105563719991326))) (node (node (node (lf 13624500363) (lf 6863008537417445982238) (lf 13624500363) (lf 13624500363)) (node (lf 69823350956063) (lf 1098976173398310924) (lf 69823350956063) (lf 69823350956063)) (lf 1990891) (lf 3342697)) (node (node (lf 1581201) (lf 8855365002464456196160) (lf 1581201) (lf 1581201)) (node (lf 128106595131529) (lf 9002812830075578630164) (lf 128106595131529) (lf 128106595131529)) (lf 16040943787) (lf 878304192522305566)) (node (node (lf 128655344099490) (lf 1004399484933111844) (lf 128655344099490) (lf 128655344099490)) (node (lf 114912858317001) (lf 8707691956389057855526) (lf 114912858317001) (lf 114912858317001)) (lf 8121131123) (lf 1117024662070427760)) (node (node (lf 93696104730989123407855638) (lf 8707655911099364409352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885013) (lf 8560172053591711318066) (lf 16711885013) (lf 16711885013)) (lf 1148555359906676926) (lf 16107044910))))) (node (node (node (node (node (lf 1138821) (lf 109963377180726) (lf 1138821) (lf 1138821)) (node (lf 101717107859607) (lf 97865662087176) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007709) (lf 8707908135768241799218) (lf 1007709) (lf 1007709)) (lf 3178761)) (node (node (lf 43433863667727) (lf 8264979101420431556638) (lf 43433863667727) (lf 43433863667727)) (node (lf 69823216705567) (lf 1044936275599491084) (lf 69823216705567) (lf 69823216705567)) (lf 8929278100447367282850) (lf 3506545)) (node (node (lf 352291) (lf 9150593972437638709312) (lf 352291) (lf 352291)) (node (lf 8560262142083443769480) (lf 101165002326036) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7584194637) (lf 954870333990141982)) (node (node (lf 7315267627) (lf 1098994318561935396) (lf 7315267627) (lf 7315267627)) (node (lf 132505178595529) (lf 129753513033766) (lf 132505178595529) (lf 132505178595529)) (lf 958549) (lf 1179694))) (node (node (node (lf 1409359877) (lf 109964048269376) (lf 1409359877) (lf 1409359877)) (node (lf 8120639529) (lf 1062930883167813644) (lf 8120639529) (lf 8120639529)) (node (lf 1663131) (lf 134152767569976) (lf 1663131) (lf 1663131)) (lf 3309863)) (node (node (lf 14027202705) (lf 8264961092519480180776) (lf 14027202705) (lf 14027202705)) (node (lf 1441187619047669808) (lf 16375513100) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15906676901) (lf 3408255)) (node (node (lf 100616656707719) (lf 9150593980134220103758) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928551661581) (lf 6789167521225479897124) (lf 59928551661581) (lf 59928551661581)) (lf 69826438094895) (lf 136352529055790)) (node (node (lf 25841409253391) (lf 950367285460631602) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728707) (lf 7231952432688632627242) (lf 1728707) (lf 1728707)) (lf 16712130743) (lf 1144001176435408926))) (node (node (node (lf 2617319431) (lf 123158993305676) (lf 2617319431) (lf 2617319431)) (node (lf 103916399648923) (lf 792724797103849484) (lf 103916399648923) (lf 103916399648923)) (node (lf 794719) (lf 134153572876356) (lf 794719) (lf 794719)) (lf 3178821)) (node (node (lf 819742003734659206) (lf 1008918473160097838) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1630403) (lf 6567779561946705330196) (lf 1630403) (lf 1630403)) (lf 108807456308923179341512744) (lf 136352529252472)) (node (node (lf 57728185999397) (lf 122606552645644) (lf 57728185999397) (lf 57728185999397)) (node (lf 61028331806735) (lf 8707655926492527198244) (lf 61028331806735) (lf 61028331806735)) (lf 62129856913457) (lf 918841539252813888)) (node (node (lf 105564995911824) (lf 1827004) (lf 105564995911824) (lf 105564995911824)) (node (lf 778263) (lf 7231925414389403238448) (lf 778263) (lf 778263)) (lf 9187586568371679461560) (lf 1080973871396290632))) (node (node (node (lf 900812293645844612) (lf 136355548954736) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12886450362) (lf 103365904564236) (lf 12886450362) (lf 12886450362)) (lf 843877) (lf 3408225)) (node (node (lf 1302559) (lf 9150593969139103825978) (lf 1302559) (lf 1302559)) (node (lf 13490512007) (lf 6567833605142233874452) (lf 13490512007) (lf 13490512007)) (lf 8855486620552901755048) (lf 15033720928)) (node (node (lf 128104447385737) (lf 950350790772703252) (lf 128104447385737) (lf 128104447385737)) (node (lf 1712209) (lf 114360215797796) (lf 1712209) (lf 1712209)) (lf 1085498367919390896) (lf 1080976073842098252)) (node (node (lf 7852204083) (lf 6272559592575707807752) (lf 7852204083) (lf 7852204083)) (node (lf 2023575) (lf 9003074054247129382960) (lf 2023575) (lf 2023575)) (lf 208915397443676) (lf 102265856147496)))) (node (node (node (node (lf 1138823) (lf 123157516910646) (lf 1138823) (lf 1138823)) (node (lf 9076653869361651925158) (lf 114358336749576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007643) (lf 129754318340146) (lf 1007643) (lf 1007643)) (lf 3178765)) (node (node (lf 927820697673220230) (lf 7600959365160463040542) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 69823216607263) (lf 129754989428748) (lf 69823216607263) (lf 69823216607263)) (lf 7047258181) (lf 3424633)) (node (node (lf 1400995) (lf 9150503904843137646664) (lf 1400995) (lf 1400995)) (node (lf 13893214411) (lf 8707718968091217477652) (lf 13893214411) (lf 13893214411)) (lf 132507057873101) (lf 1116982328389730334)) (node (node (lf 3288637453) (lf 1004399485335765034) (lf 3288637453) (lf 3288637453)) (node (lf 132505178579145) (lf 7010555475006696325162) (lf 132505178579145) (lf 132505178579145)) (lf 136355885498596) (lf 13422952520))) (node (node (node (lf 4630618117) (lf 123158187999296) (lf 4630618117) (lf 4630618117)) (node (lf 105565532897448) (lf 792723697592205324) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510321749) (lf 13960183888) (lf 6510321749) (lf 6510321749)) (lf 3359031)) (node (node (lf 12013756563) (lf 7822320299542938452008) (lf 12013756563) (lf 12013756563)) (node (lf 1441187619047669808) (lf 7010510423617259749390) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7449944167) (lf 1597584)) (node (node (lf 1035920284480454790) (lf 9372063005305799114848) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886871749) (lf 7674611236765148987428) (lf 130305886871749) (lf 130305886871749)) (lf 132507192058063) (lf 900827140072210486)) (node (node (lf 61026049777679) (lf 14161428530) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400632900) (lf 101166478721066) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114783927) (lf 113259361976366))) (node (node (node (lf 13355786375) (lf 116562057658446) (lf 13355786375) (lf 13355786375)) (node (lf 105015911276715) (lf 792726996127137804) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843423) (lf 9003074085033454960744) (lf 1843423) (lf 1843423)) (lf 3342661)) (node (node (lf 1269907) (lf 1117024657037197358) (lf 1269907) (lf 1269907)) (node (lf 97926681079912863791333380) (lf 8707601874500905631764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136905372803303) (lf 1597486)) (node (node (lf 57728185999369) (lf 122607358050316) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929432590) (lf 846774597486788644) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13577312605488510795824) (lf 1116999922857476160)) (node (node (lf 1080969475564830864) (lf 1099008065611399276) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1777875) (lf 97868346441776) (lf 1777875) (lf 1777875)) (lf 1040507) (lf 1080976070419546188))) (node (node (node (lf 1006739467) (lf 8264898036627138740254) (lf 1006739467) (lf 1006739467)) (node (lf 35738356244511) (lf 1062946276330831884) (lf 35738356244511) (lf 35738356244511)) (lf 1990885) (lf 3514795)) (node (node (lf 10551960982613777367054) (lf 8265042170506912530496) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1646665) (lf 8560081965106489327636) (lf 1646665) (lf 1646665)) (lf 7449960491) (lf 16644333688)) (node (node (lf 8560118005452542083208) (lf 1044951121959649300) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 53331750412361) (lf 130852890460196) (lf 53331750412361) (lf 53331750412361)) (lf 16577896691) (lf 1080980471888609364)) (node (node (lf 3825508373) (lf 90169080578056) (lf 3825508373) (lf 3825508373)) (node (lf 5973385289) (lf 8707691962986127622194) (lf 5973385289) (lf 5973385289)) (lf 14093884496544902398014) (lf 131952670539816)))) (node (node (node (node (lf 1204363) (lf 109963645616186) (lf 1204363) (lf 1204363)) (node (lf 9076653868811560468630) (lf 9529573388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 1098981675520393272) (lf 1810635) (lf 1810635)) (lf 3293455)) (node (node (lf 9731956873) (lf 8265060166213724373022) (lf 9731956873) (lf 9731956873)) (node (lf 105015911309471) (lf 1062957271447273484) (lf 105015911309471) (lf 105015911309471)) (lf 7852564549) (lf 3219847)) (node (node (lf 92370051022980) (lf 8265069198701746569292) (lf 92370051022980) (lf 92370051022980)) (node (lf 13893197963) (lf 8707908119275567382548) (lf 13893197963) (lf 13893197963)) (lf 1080994218402152652) (lf 102265520603182)) (node (node (lf 26941189349415) (lf 950360688256548912) (lf 26941189349415) (lf 26941189349415)) (node (lf 132506252353737) (lf 9002803834970951778346) (lf 132506252353737) (lf 132506252353737)) (lf 136355885383892) (lf 15033565280))) (node (node (node (lf 10000343173) (lf 112163608428616) (lf 10000343173) (lf 10000343173)) (node (lf 1531963) (lf 855774093314916364) (lf 1531963) (lf 1531963)) (node (lf 761941) (lf 15973449838) (lf 761941) (lf 761941)) (lf 3522875)) (node (node (lf 116558232961156) (lf 1144014369366392878) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953575601) (lf 8560090969007209201678) (lf 12953575601) (lf 12953575601)) (lf 15638257831) (lf 107214598701110)) (node (node (lf 57727112241189) (lf 1004384089891045384) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960629957) (lf 93469494558756) (lf 130306960629957) (lf 130306960629957)) (lf 9372026984762366017742) (lf 900827140340645946)) (node (node (lf 7583703087) (lf 1044951124375568440) (lf 7583703087) (lf 7583703087)) (node (lf 134704470204565) (lf 107763548586026) (lf 134704470204565) (lf 134704470204565)) (lf 13872496543863466164312) (lf 1116994971833925690))) (node (node (node (lf 13356032135) (lf 139651802185806) (lf 13356032135) (lf 13356032135)) (node (lf 138001260109995) (lf 855777391849848844) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843297) (lf 134156257230956) (lf 1843297) (lf 1843297)) (lf 3457359)) (node (node (lf 12550660251) (lf 9371810780636921724982) (lf 12550660251) (lf 12550660251)) (node (lf 117111478853765) (lf 6494019607249497178132) (lf 117111478853765) (lf 117111478853765)) (lf 132506789388457) (lf 13087752250)) (node (node (lf 128104447402149) (lf 116011227922444) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405666967695) (lf 846777896021721124) (lf 131405666967695) (lf 131405666967695)) (lf 132507192074417) (lf 927851487487967304)) (node (node (lf 7717969971) (lf 16376389748) (lf 7717969971) (lf 7717969971)) (node (lf 1777815) (lf 855787295105073200) (lf 1777815) (lf 1777815)) (lf 17114816747) (lf 1080987065535823968))) (node (node (node (lf 11476787339) (lf 900806791724908574) (lf 11476787339) (lf 11476787339)) (node (lf 69823350956087) (lf 882803388063301644) (lf 69823350956087) (lf 69823350956087)) (lf 1990887) (lf 3309923)) (node (node (lf 1581215) (lf 9150503900445091135552) (lf 1581215) (lf 1581215)) (node (lf 57729796874249) (lf 6789203541226405904404) (lf 57729796874249) (lf 57729796874249)) (lf 15906726059) (lf 89620801241118)) (node (node (lf 7181033515) (lf 14966489108) (lf 7181033515) (lf 7181033515)) (node (lf 62127843418185) (lf 8707628905994274553894) (lf 62127843418185) (lf 62127843418185)) (lf 16846315699) (lf 1080987068958376032)) (node (node (lf 1387172460663029780) (lf 8707628889501600137224) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 8120901705) (lf 12617924658) (lf 8120901705) (lf 8120901705)) (lf 140204578824383) (lf 12885426222)))) (node (node (node (node (lf 1597587) (lf 123157785346106) (lf 1597587) (lf 1597587)) (node (lf 8120639543) (lf 801722100888010764) (lf 8120639543) (lf 8120639543)) (node (lf 1728715) (lf 8707908139066776682552) (lf 1728715) (lf 1728715)) (lf 3490079)) (node (node (lf 114910844559503) (lf 8265069173412979130398) (lf 114910844559503) (lf 114910844559503)) (node (lf 864796144299327646) (lf 15570108428) (lf 864796144299327646) (lf 864796144299327646)) (lf 15638241477) (lf 3506557)) (node (node (lf 125355399856260) (lf 8855446073854818779212) (lf 125355399856260) (lf 125355399856260)) (node (lf 42336231399437) (lf 134150351650836) (lf 42336231399437) (lf 42336231399437)) (lf 1957999) (lf 109964249595950)) (node (node (lf 61026184060967) (lf 1098994319367241776) (lf 61026184060967) (lf 61026184060967)) (node (lf 8855378520966094717072) (lf 8560090984400371990570) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8523800631) (lf 86871082647582))) (node (node (node (lf 13221666949) (lf 136352864600136) (lf 13221666949) (lf 13221666949)) (node (lf 105016045559987) (lf 1062939679260966924) (lf 105016045559987) (lf 105016045559987)) (node (lf 1843421) (lf 114362363281476) (lf 1843421) (lf 1843421)) (lf 3440961)) (node (node (lf 12282159251) (lf 1008911876090232878) (lf 12282159251) (lf 12282159251)) (node (lf 12953526449) (lf 8781505941087655018510) (lf 12953526449) (lf 12953526449)) (lf 15503777959) (lf 112163273441356)) (node (node (lf 57727112241161) (lf 1062965519663857672) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472298815690) (lf 7010555471708161441828) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1974385) (lf 1116994973108994106)) (node (node (lf 7583834161) (lf 122609506680912) (lf 7583834161) (lf 7583834161)) (node (lf 9003002017000365523092) (lf 129753781469226) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905641107641) (lf 1116998270368809024))) (node (node (node (lf 1188989886728839172) (lf 139652204838996) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 9224227824150619963546) (lf 1098971775351734284) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1585320401457348688) (lf 3490133)) (node (node (lf 1548437) (lf 7527136375461634375738) (lf 1548437) (lf 1548437)) (node (lf 8412634141899923931268) (lf 8560054943508725055508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132506789159081) (lf 13691805772)) (node (node (lf 97318121808009) (lf 134154579509260) (lf 97318121808009) (lf 97318121808009)) (node (lf 8191291231262545068174) (lf 1062952877159186468) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507057660081) (lf 1144024269602144328)) (node (node (lf 1089971177395601554) (lf 801715503818178568) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1827015) (lf 104465416306736) (lf 1827015) (lf 1827015)) (lf 1144052310303654074) (lf 123155906297886))) (node (node (node (lf 1207006482449645572) (lf 7084369466302363254814) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 34638576148527) (lf 11945787404) (lf 34638576148527) (lf 34638576148527)) (lf 1925315) (lf 3162479)) (node (node (lf 1843345) (lf 8855392024062220468288) (lf 1843345) (lf 1843345)) (node (lf 8560262142083443769540) (lf 97866467393556) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16846250155) (lf 878307491057238046)) (node (node (lf 128654337392778) (lf 950357388916310052) (lf 128654337392778) (lf 128654337392778)) (node (lf 123709085573325) (lf 101166210285606) (lf 123709085573325) (lf 123709085573325)) (lf 8121131123) (lf 1144046259834699888)) (node (node (lf 105015777091763) (lf 7231925392399170682888) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101272265) (lf 8707746006181656166450) (lf 15101272265) (lf 15101272265)) (lf 1148553160883421374) (lf 16643981358))))))
set_option maxRecDepth 524288 in
private def p18700 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x114c2fc45fd88a617f20f0c11103c1077e08881de83b704440ed41dd8222077262cc11118b117ee22985fa8bff114c2ff4d33852e34ca63ec10f18f9035622a80d481e711540794d3d86f2141c625430785ca0e24183468b8d1616ea69dc1f303ea2d5a69cc2970186084269bc3ad133d342e1658505067931be32f869e8727113c1c9412182422e0a22ec44708b90aa663782a88d471a8c1544ce98c760ab230fc61f19d20a9a665c2190b8931a666583c5078631a2682c45505ca0e2468246058b461712001c0030cc618123e9c10f0fa53176226828d18b932fe0a789ee8cdf0b94685465f8cde197a32ac6a50ca9323e0878c8e87730e941dc4621874a1882342c6710c860ac2341c6850d0525661c389588d37113465f420f841e1a6a632cc651a4e34d666b863c98d3112c6344cdf8896337a699c4550186035c07945cb88a6172a698c30f085534be2e78d2a9a5b1744695c583198d34a62cd83f51a23111c21985cf1a21083e34e868c841b08341f3820e9a4f1744692c5830bc931a663480ea87630e8c2c083b08b970a642e54d238d460ab2690c59b199d331e22383f50866331a642c3a51909347e1d182cd075d18be352862e8d1733943454d1d8b5216b42434c83874a320a68dc40f19c13466227839707fe1192321c6450c85345e2c285ba9a2b1aa432bc6850cad344e2c185ba9a2317bc673845c99e3112c1478cf088b30fcc1bd845899ef0ea4215466d8b4e17121c9c43d0726119230cc63b0c821a9433786190cda33dc0754d0f8a0e315a686c43f1a0532fe65f80ea99c71a7434d85e699bb18ec32086a50cde186433680eb0812117265dc27719ba338a351ccbb0d45342e298835c99df33bc30c4d098bae17542434d078c3e33a41564d0581160d7a1dec3a508820ef2681c3a507790ee616a83b89a0311141c1830f0675152e21984470c76199434c82ad08be152c2f34cff8936145267ec3a5077133ee337866c80d702b40ed406980d200140354cf98bb2099a64ec4b50936327267bc3c508b9074e0e98bf6855f06ec1574cf58ba21792679c52b0a5a121a678c5230be1332e2258cca99df1a943324ccb88ba199435286190d46332a66cc44b19b133b66308ceb855619b4674c66f0c81333620184db0b91196e666865a99cf1994672c6a50d45338e225859f04ee17ba670c44b0b3e0a342f74cdf8bde337635186a50c760aaa66dc27d089a33662198cb9199e1a6c1e1869d0cce1172319c0cb0ba2113405d81d3050208ec319869d0c3603aa66bc69d0d353356226826f019603aa669c5e518e63182668c3a307da0ec42668c60999f112c2e78cb90bde1a6c666c69d0d4d332e07583cd0bdd33262ec85a308a60a4c2fd4cc78bca1174639cc730d3533161d2858b01a2121a661c2751986086c1554cc3889a18ec31e86a50d3a186434d8c63081e1792660c66f0c3d1a4e336866f0d2532fe1558cbd8c3232ee352863a9973173c2f24cb787fa1712655c3fb08860eea310c44105aa0eea303c05b0c421a5430344bd897e12f41f445cb8bb216bc2fd4231821a08c410483e9097e32aa118c10d025a08c42d285ca996b126c28b4cb38946146a03dc07b085532c627b817c995f11f428a446387a60f542314cad8b4e100c27085c69957015c0974ca980ee05fa169c2c3064e0b4a326c6630c99329e088846f03bd16fe251858f0b2a16fc22183bb0856325c27a851a994b0b9c0104ca385860eb41684ca1822200440ef4c9f87f60fa264ec55109cd172e25f83e88b87170c1ea85ca993713c428a46118d2e184264cc4a70a29316e0858c5a992f0cdc197842a823b042c08e4c9580a204ba649c4ab0233042c08c4c79821631e2312c6950c41180e30186249923144c643c4f309ea10aa2d8c0e3085504a624380210252121c01085b1018a085208fc10b095615cc08f800903bd046e0a8810b1922046c235846d190d32460028007025e11d40bf4c8f89ee05fa646c10b023d1476085851c895b0b1402084ad05bd322e1628041095a0b82644c10b09420462643c12f001e05fa1a1c3d704290cf61a184170679033e06780e4990b0fec641c44307791a26309864b8d12192a640c57303c1045e085811698ff042c02084ad023531f6280807d030131ee0568573048a078263cc4ab0ae60784004811e8fa713f40bf451d847e076c0ee800908de047a28cc51908da14723e5c1070092069c09140938d4a1862048c091001e024a2c9c5730b251f163e287cb06ee0da43e947c58f961f1c1b687c48fab161c3ea47cb8f961f3c1b887c298ef011c258812298eb01f4215407587a20f3c03a8079085531be34786910c7d118e22784630bf210941ae46518d0a19424acc45118dd255e4ab895907d113ee27f817e861317742ed848686070c241e9830289f3042c256811e81a313ec27c842a819f033c0688020899b199c265c69d0cb5119e2668467099531ce34e8666878f0f341e385ee98e31144172830f06fa0d7a637c2e506c531b62ec85fc98d717642bb81e098d317bc30f866f0d55319e0bd817f01a613fc214c5010855096e125807b0301096612d842904b1035605e80d501e5319611282aa83fb086c13581d303f907de0e981f698c709d462e4c61888e0fb4217845c98bf20cc10d881298bb02ec0754c5b807a047a62cc0ad03bd) (ReplayFast.packedGroup 6 0xa344594e0f809a04ba091c0470245383602381248a8f151c259c4af098d012602481af024712cc0914d8f87da363a677ccef01dd382e2638e098c7218a225dc4bb1929381e0f78b608d1300bc167868900fd381627b8ca89c07016c327860c9c03149c2f84dff85c60dbc1a549198a4a0dcc1a64911922224341b789189bfb07bc0f28b389bf737ec0f781e516a137ee5ac81e917dd242e1bc837306f6242a488c36b06ea2442297c52f05d20d7217ec441061e0e0428882d906710b8617e849f00760b826fcc49b094617026fbc3f306de116a6fac3f3075d37ce1e083cb08b633bc0754df1888a03926f7c3730a4237b42f683c30792116c6af83489bdb1aa4355865719f60d241e0845a89b313642e34de789ee129c28b4a8f843e203a52acbdb16c6063c5484a35951e379c52a818b1469379e0c68de6951f2a3c5af8189176100d63bc84c10eb100c60188035005a288a6f5ca911bd306245d94de7832a2ca26f2c18514e9378e5e78bd503ce07940f18beb15ea36ac5a54b6b94822dac0c98b489bc307ac58f4bf19696290c0c98b6c96a713f40be4afd82be045a57bc4a718b52b1e57b8afd16a607cc5634afd83e207bc57e4af797e22bdc0fa8b4c9bbf377c518818314c5377e0c4818516712c965288b89031e2c926eec4a70231359e25d8d669bb71e641bc87909bb30d34202845a9baf10c422d4dd588620de422d4dd3807a0efa6e8c03d00820eea6e7c47908fe14ea6e6c44319f9372e298838d0ad136566ca845c9b9315cc6e3c4a30b1d37162c784a9077518861fd86209b8734742ff4dc1845a16446e082bb0b0630e26e0c22d01fa1e6a322c5870c8936fe0808dbd81fa1e5a6ddc18f032a2bc26dcc4c700b636de305867a81830c341a640bd818202f26dac5070ba2179a6d9ca7103122e5a6d7c50d0bcd299e6d78db314ce2e326d9c183031e2952533c18914cd36be59e8daf165136c60c1819117612f660c58bd89b5f061451a4dad8306063c52f4dab807a36a62558c8c9b4f001c00b80b69b4b101c22e4ce799ce116a6d1c43308b931be6378cb88d17173c345844a9b4316ec349845a8aeb15d462c4d9f800e05fa6c3c2750176111c1554cab81a6361a16bc2d7016a32aa6cec40309b60bfa6cdc395015119b6114866c9b33335c2f24d9789ee32626cacc5d0cc9364e1c083609b230b242154ac185062b026c7c42f08b53636298835c9b17161c67a45019a1217e203ec50100fa05fa634c0cb050e174c6344d898cea19341674d878bb209722dbc5cf0b3617842db85410bd9361627085c89b0711142154d8189ba170a29ac5350a66121a6bfc4a505bd35f628382cd188910462e884109abb35740744d7b88ee163a6bcc4a905b518de31b86a09aef33ec22e4d758ae2163a300c5d90c0135ce10f85ba9ae30b941ae4d6f8a6217e26b6c395067d35ae17186a49ad30b84252833e9acf01440984d65853218026b1c5a30bf115e60ec85788b3f167c6624d6189b2121a6afc6570cd535761e5834a9ab70dac3524d5989e2145a6abc29b1aab17642fd4cd381a617646694d538cae18726a8c5230be1353e1e685ba9a9b102c2f64d1b881e112a62ec09319ca346c62e467f87f219fa6a5c5cf0b3617b26a4c0d701e5351e03b87d299bb0b3466e4d4586260cea330c2e30695131626286610cf1350e2518514818b0c4421540bf818a02fa660ccc101dd3376217858118c2133626683a2860f018c20184e1060d334e2fc8353085502f605e802099a3166c662c5cf089532c625482de8b2f0c3c1ae45918b2e11bc2c84c77800619d2633c5af0bf50be617c85b689f3010427c42f987920be2352c30d069100fe01f82de8d3b0cb421546978b9e33c234ac5a70b8d013e062804f07d11a4616c8cfc8d1f128c25285c107ca0bfa33fc43b08c902fe05f80208cfb162466246778866334a223c44719b9186622386188cdf043c6334645885e33420fbc21b03ed17be1c3866e88c3043c65842d3892a0b4a224c13f18ed03b622680ec875f111c2304123820a048a0bcc10702f10b3e16182ce85a30b0c168434b88920d2a1d1c3a3075d117e223845e8897112c2f740e9889a03a2077c44d01dd17c622585f08bdb112c2f645f5889617d21a8c44906a10d3e224834e869311241a4434d88920d3231bc6450c6d18b6322862c8cc31a5c33046498d2e1922331c6910d1d194e34e865288231a9420846318d4a18c231cc6390cf9193e31c864e8c2f198c30b460b8cc6182a234c69508d119ce34a867e8c2b1a5430a44698ce611a233ac67708d1198633a8468882319842084d4189620496082812488b3111c22c40eb889a03aa22dc44708b5093e127817d08fa05ec69fc01703c10ee61fd8441077117ce22585f298c71134631406b822201aa655c3a5195532a60878ca8995b08ac6564c95821a32522c9c4ab0b2532060888c8089f7043c27d4c6d88a631b2635c11118d50b6e16282da85c30b141704579875215e212dc10f04b504c6086813082f7043c0bd4465889e1192097c10d025d04b6086812c8257043409543bf874a0efa1ddc3a507750c66164831885bb0b1416e42df858a0b7a1afc45106bd0bb616382ec82fb043c0be4181821e06020bfc10f02fd0d86228836086bb11441ae436388a20d8a1b2c45106c9180622986008bf3)) (q (ReplayFast.packedGroup 6 0xb5419d42f98b020be26b4cd6906753ace21b858119e93ac61ca833c9d5f09e415648b184f222c2685cd0b0bc53ab61878383067d3a6e74d86669d2306c41564d078a12178a028c051011903ae68380ea88333a44298838b082e10641ae83e50bf13aae2e685e69ad70da46b54ea984f21fca753c2ad1d4b1e1c0dd87989d470fd46d143b1886e0ec2731c3d90855018616a83fb194a01841804565886e33d2170c56505c20cf2713c1bb05590b9e16b82e71cb936861fa8da09a9f160c11282ab0c7e198c6a78e6308121a6a6a7c3c51a9d0dde0df8e26865310e42f3840b06510be61bb82f89d430fd41108d86898314c474543f1859a0fc217cc435059a130417c43f187e210d41d14e8b8b5e0a6430043f7894a0b6a17cc3f705f12a3e21c8cf4841f36fc1078a8e8d1b021c3c3465d8c06184a328c3ff1d150be61d1865d0996194434682f8957709f455d4e9599ea3a3669a82aa9ca332f40774385861210aa107c20f01fe0e143ca85811d1a39443c94e8d841e0ffc7464385841e03fc1c287930b06394607f8e510f32141c2f186990caa03043c34e51887e34621c2c20f070a19fa55dc2791001083e55d8e9f01fe1e3c2608225041d2aee55d8c6581fe1e6202cce9500b12aee75084391d3e039c2d98e5101fe1e4c632878b0b9608cc3c38091044a021c55d4c6584de3192750c43f1d22394674f80ff0f3a09f47284e9f81fe1e32686c28f0fed1a961fc8d0c87930f243524e9d85fe32961638ca49d37335c2f14e99837e0ac2461c28911853a5e06f8c829d2b18443044e939a4a1a32748c5310716118e23184649d1f16bc2fc4e8d887e3a2e1c2846498eb31d433745bb81763a1a2cec59d044216ea744c449008e181a743c4390a1a393e155869b19c718f42078ce2919b09f4466423d8ba210e411e4a8f9c9e203c05d8dbf105e09d45478e889d0309e413a88b49c9f3a1c6df882f0872160c7278e80919b09e44664e898872398a1b6c909051e22fa060c36d010e0302743cdbf1d0e36fc74488bb84f209bc45d4e899d122382743c4391d0d3a2614188be9d0f3a1c4174d7b88d635ea743cc65103d0b9e05f82e69d0b11c4241858e89c711c423c84e29c7b11e4163847f059238f2025c04b011926c64c5897703d226c26b0c0ad03c10e666d584ad07310156095812d00aa12f264fc3f91a1a32c46b042e785ce327a741cc7d085537ee6fd8b0287630fc41d84e818b96219273fc03d016d16f61ea83d70421049e1eb83d5042616f40934e7d88da11f42c74c67852a319a73dc3d1085539e62b98e6a889b128c25283be88231134208491387e20fdc4894ded861a0dac2938ded0be5375e1b58dd69cef129c6464e658a1a178a6b9c4ab023923a64748287051e22ea474cd7311d132162218c851cc939d6221842a9ce703f43d246378c6e36f26e2cdc51905049e09380209ae70a0c4664c3d8a1a30f231bc63707ea10c42c1845d0cd2198c2ce83f51ae539c61498c6c9b5f31cc67a463781fa1e2431b83f5086211743338cd71a4e1e2a31bc5cb0b060fd4218845d0cce335c65c879c847b18dc0b9823c8c6f17446d7434387aa0d0a11ec637047939be3318e6d8b3a35ca266c375059a133422d4e6b8956163a734c4530bb231d412f4e6781fa1e62732c4ad077d16e60b9823c841f160c72d820f0b71398e155869b0c7a103c692ccd71a49030629280c09cc334d41564d53800a001c046434b9aa60d2a72fc27d0d36103c66f4e5d816602d40104e5b8b06396628385e29caf134426b8d089cab06042368c8c85f70b1c1d383e88087059417d80429ca729c41d68a1c97232e440c9818517692e465f0818d1721345e5138a19032228722dec111021a084a02fc3db07520784109405d87e2345a000c05d0002017a2dcc5b9078616f2728c59b0872160c667441181961042727c59b04fa333a6dac4391b6933761f98cdc8d1f126c34746778b0e19da0b8c22d02e1244627b8516851b0a3c146490b92162442703c1f31c0d2f660c18bd89adb11146b64afd80722bf26a2c4451a8917be22985ee85a700bc1694c7b822231ea6b0c3f91ac116b62d685a91a1233cc2fe4c9f874a327a726c36f05c60d22720c2c5090611c42218e409c970c346ff4c33982a30cc0f88b5e9c9311fc238843b0a2a391e16282c9088a0e5419d4e4587fa3732272c50d0a121d9a21dc4451c7d0e661fc843b19f9018e16282c708f211c41ff839905fe0c0403184e49c8716046294e418b1e33f271fc2c505920d02582c39106752b465638b0503c62b4271ec53906c938ee0af811c806b00d43bb4e39850e38de2258761879a03aa0b8c1c309ba05c2129c25308551d5e3b0836b06ea1d5a3b0c76106de1d5271aca651512061c5294e3385920b1c6c64d9d858a0b1c6ce4e3187fa38be22183ba9c5b0ff41dd4e2b8ed61d7c16687749c53356428984f30bf1358621d83ba8bd3134c6b045e38bc6101c2f44e278a12153a712c005000e0252710c17b02fa001c7104e238222043c1304449820a1122710c46d02391a163428c609327264c0c489629c3f26640c989ba9c3b026c0484e1b896e04b270cc4f7048205f270bc00f02fd274e0ca89d29c2b268c4b181851325059e250816700720472709c4750a2d37be18685cf1bdd1ee613787b89c230144095428d84fa) (q (ReplayFast.packedGroup 6 0x28345ed8abd004a0704041808500b201fa1f2c09319ca17c42f9840f0ec10b86160827d009e173c33b82e110b6152c67286970ff10b861608cdb0af6013c2e7827d15820ee417083fd07ca0f0c1f9844b107a33942a543e599b615ec13e8d110152166466582aa85c3219c353854a809f013c073845705820a94081839505c2217c1f68c610b0e199c2658cd71a16344a170c2c101ce115c1528103009e1bcc560886b1c8e0e5406984451d560ff41f280df016a02cc22383f305c22102223c3a508660e546d186650cce195466b8ebf10820dbc4df8e6d0616111c6ff43e5886618841de88410af60dbc6fb86650cce335c2f283e5088f021c40043c789561652170c4db1d6e0b541898e9c815309f431d8641088e339467d8da5078d013e16080e708ae0a940818ac10b9e336c33b857b009e217416c880d0b4e0b841f583c5078602a472f84db0432171a170c43304fa368c68886650cce19c41e6809319ca335c32182e085b3173c10d8cba809f0b0466d857b01ce115c15281031c8e0e54069844515820ee433680df016a1aac1fe8e4505b236542d380a9009e047426e822b0b8d02a666d857b078a0f0c1f98e5f0432088c2e384dd0fd5013e1d28cdb0b9e10cc13e8e47072a368c68886650cce19c41e6809319ae190c07785e705560ab4040850503ce07c40d880a91ada2d3c4c0804f0626044472e4d9599b615ec1dc84331be2365477d4df1878a0f0c1f98e5f0436201a355c6ef107e0bf4617836f10a919b61de86ef1ded0b0616088350cda20c421985cf0d5620b4630866719c3335c77646ab886619b441887f70d2e3a44355882b19f60df422c88268cdb10cc336882d18c2161c3338cd7197119b636c86db01a6111417e882b1d221fda160c0fd058237c467080b10cd9338607e879d086603f47338ce10cca339434b878699e30b2c7224ce188be11641b9878f06fa1e4a652c5871a0d1a9e6728cf0858303f477c8df101620b04336c6450f290bfe332845e8583099416082ff0f390b061fe82910452169c33682c10b920edc2ae856106790bfe06984451dfa0fcc17f83b90f1d0bfe2e7843307fa02cc05a857b076e0bfc67086a70d56335c67d85e108be14141b3833c85ff1b44403838f09b60bfc6a28ca49dfb10cc6ca86d31df71b4417e880b1d221fca77ccac110d637c40588ef90c8a217277cc6ef0de2034c2228ef785fa215474887fe9deb128462d4ef3847e0852778c4a30b2924662bd8d0681d31954049808701d2103448c4df184ca37c2777c5cf0bcd3a461478e908c0b168c30285c109ba08ba677cc61010e02ec6774e918b9e380447e86ab078a330667d8da291fb23f470042e184fa3a441704c599a8a3972170c39504fa173c2f880ef0bce147c040850505c202a247ec6ab010e3302478c265052632ac069844518b20392476c8ed11fa23c2476c37b11d93bb628485e6877b0ff41de4cf18ffe21ac67888669dd70a3c7004ee98866117a771c01500360b1c046835e9cc7114418783811cc6165a1e4c36b0791087e10f880495832b046968ee315823ba46a785cb1d513ba655d8d4e91a70a0c4694ee7851e3342771cee30fe93b961b9884e9dc709e46a74d91874e3642760c1b5055914be298852e9d7f0e4416a83b9067a15ec28285e29d571bcc17e88569cdb11146b6842b0a0a3aaa560c3f51582368a25cc4b90a75376659b8b6d031a290a686c433197112a625483409583199c66b84331a4e0a545608dd9052a0fd42cd8d0d1a21376641a85cb1029364e2c28e6c9abb09bc6a74d3198e6341a689c42f074522c613788b095830a545608ea91a9d2b061fa8da30cd2198c760468d844a344a31bc68d0f250a5607e82950b360fd4688828f0f0d16de26f82fe8a5f0c3c6c9429588ae18dc07e879101fa0a543ce42fd874a114418783810a5e0bf22b3c4511a610f9632a8093081e102c6ae429581fa159c07385b307ca0fd46d186690cc60a5475f8788852b1e4c07385cb052a1e2c3c38091010e2b022b3c0fd0b6e1e621bec30f06fa159a2dbcdd901fa0fd43ce84331b46160c33286670cd2339466b86630b6d3ad6634878a9cdf131c1678e338c9219e26ecc0fd1bb21e241fa8da31cde19a26ecc5cb1bb137c60698df09bb303f41fa878b1b4636363338cd71adf10cc6934d5f8b0a0fc267bc4510a5e33da1a6c5f90bf6147c13485ff01da1024206845b1abe0d3217ec2fd070933de243830919ed159e2228eb487cb36341f285671add17fe30e80930cae19946ec45678702109429883611b1a14bc2f78e330bfe014c15b808d0ace15a400c85111cae13a26c6c30f0702363247ec37b11f923b61b988ec9bdb10c46f645ad8b5a17ea47ec36f11f93b860698e22844f089c3f44edf822a1fa276ec11718fe02d41df4edb859a21626b2c5af1ac93b660df82ac9daf06fc0da87fc9dab18641564d5b86f60eba658c3bb1962340a171c2e31bea199432a8d5a9da735dc3204ed1807a045a767c1b90ff53b3605d827501dd3b2e088810d042d22c613a88b09d9304ec0914ec78c82111c67d80bb18c22032754c2751d513b16088810f04b139be2c18e6e9d8712942518cfc9d83201475fc5831cd90cfe19f8ebd894a145275dc4750a29196e27b825a8763334432d83b09d73141471a818d03262e2a75bc3911d6b) (ReplayFast.packedGroup 6 0x4fc2638e090f9533be09f84b105ea00a424a85a90892142c7054ca38066328a092c047096204fc092404188820102674c039022d3386124826699a7157465a4ccb82d208d2661c0391c7532f601d8d7e997711f425182670b2a110c0698c86990b0094191844a98e711f42ca4c6389560ff464684431ba1317673e851a982f0c8c3e14bf5894e316c6424bf39c66119a44ec47d0a350ece62d8da90b2a05541d98dd08fa32fcc4918ac1113a03d43e84bf381fe1f425f6c4030b4e08ac6c240418082374a05ec0bd07d12f6613e81c119d11a2e2c0859b0d152d862d38212969f37dc29386650caa33946a68e4c967b168c6aa4b298b46355a58fc1b9054d2c0613d8dec95f333d434c869f012633ec66a8acd878a368a564c49f0b8126fe088810d0419112e247844a93032b04107492b986e2ecc0d48b82923b10dc2c08d20923309b4760491383c63032480c3a903c122e62c3891c9163160c45c487d80f2023a439c8b110e621f4136887090e709ac139887291e30bd434448d7831a2c8a461c46b1d751f563ea85850f2922f62c18587120122e62c387709167160c2c3892a850322e443a8281116503460688353063101762cd805c916f034c12a8c7490bb172c1e08b530bf1215e42b8db117b22e3242bcb3d16be061c5944855960234ec60b484f909e079c0f88b4e909f2d5c0f58bec90570584644481381e23872013c027091a0bd41d682d11c661322405c0d3049a31d2118c15d0231015611880548fff09140f042298452169c10845b98ba216e23fbc5cf1aa11fae76982ac8d570f0c6bb46a7854a040a34dc2751a9d0316062848680af015c097469784e60a9c65e82d68d2306ec13682ac815318ec054861919ca0f0c68d43e584fa0f94674462b8936170a30bc2c31b1108c610382308a0314045658b6103da2d3a280c50115f207ac585450183ea07a45fa43918112185c31542d7810e02ec07740b38a623474280406187220b5c31082d51a8a02cc0308e5c8d1f0334079434b810e09e40768df306951a1e0ff81da8d031a040f781e917e51a0658381e315fd19b65b18b0d03d22fda322ca0d05ea30b22ffc40308020e822fac011002e023a2f9c69f19f6363a2f6c57303b917a602285c7804a016a2d4c48f08920b3c32486228b3305a4032458f97ea2d840f18c168af311540668d908793339432a8527079217b22a5c401087e1192299c4f709e6097a175c35d06c20bac04641558b2a38b42c74067848a12e40f080171ca90136026815500cd00c60188533143200cc51c4533805600bc566440d959207b45ad4405854a089462f43c189fe05f21a4c6810d0e195467d845f075e10141e08348879b2c7c61381ef16e10f2e1d283a90b290abe13982ae86a303bc07683cb079a103420783511a2a17d226dc5d90bf112e60048007048a060423e81e088b30094245832708970bd4167444784360a9a1a7c61d0bfe195c1e0834e881709e445e43bd8026006404643b98b160ff4348437788061a3a1a6c5ab0af10cfe1fa891286271144669430b9d7a0cea17fc4331b5e368a173c5730b2907060658ce50126174c71c40e98a62398a05fcc5d05fd021613a8279116d020e14688c311ad0166043834c809f086c6c3401d809e176402c80fd003a020c05f80851aca147c07482e70616199c66b81c0861731847728ee885cf11141c18d01061e14cc19f41c18cd61a0c6838587109e0dcc1bb40e990b60fb463086770b0e1994333840b0caa132c66b8d130bc60b2c2828d01067a214c1c88e4d107902162198085017609d410d8cc305561a6c2c3863d081e338442d4085901a021440840bf905a02144184083809e07042d1801d088a034c2ec84531b220e941fe842b06260c44187808301d2037c05a8e2306160b9c6b280bf09720fa2185c43304ea086c66182ab1b0e15ec32083f3077233ec41e883906e6117a173c4331022202c1b9845f0ce2190c7548e270fe503a62198621077a15ec66185cb01d10b8634d82ab081e366431e40e99022201c68383f318e6356a041c04f0bb211140698453074a10ac1878313061607042d1801d00b203f42198d910db220ac418837308be1994333865519ae020c0748d6505ce147c726882681d3201405d80e90fed070602c80fd009e2b0441981c10b96204c1198d8718320fcc1f680df107e188442e401d80b203f402785d9088a2b0400e84470b46358c29885cb1aaa09a422582e107da318432285871d8e199c15682ab19ae07942f180b101a60394120823f030e2e92170c84f0ff2203404380bb04360b82225c82d10561fdc6778804888f20cc42e8c610cee1994207809318c60bb62e58812803b016407e844501a6013c2ec84531b22039c1d2842b061e111c2d18d6307fa14b42e586050cfa004c00e8e23018e037c1f4862105d9111e02785d9088a034c22983a508560c3c02c80fd158220cc42a85cb1026317c3ff8ea906fb02ec04382e19ca20aaa160c1d90bd107062e58c5e814713742e44059809e115c07381030526172c6aa85a911e1013e02782e110d2016442f808598c2161c69840598866013c170886900b21a7c67d845908be21041b9837d10ad016622b804f05820a94073810305c221a4560886b1d7e21041bd805901be020e48c83bc80b30c6c6178a910706028c053809d10ae)))) (q (q (ReplayFast.packedGroup 6 0x2e435d40c78202016205cc059006a02e407f86b8817302e406385cb0de902e613e80590de2031c6cc80b90dc20b5c2e788fd0d690b5e07f8058818f016406380ff0d6d031e02c80c701fe1ad2063c01508f204c400d80c1012a09d415286f100b2100422786e108fe021c16b829f03022abc55981a9157e14f42d180c685af1b840438275054a01646d7801508f204c400d80c1012a016423f853d05462afc55781a91b2213ec559405980b21ba2060c05901ea16da02cc6af01ea0d24378805905c6030439086e10ece0dcc01a87390a4a0d446e7876b010e168c74586010e6209a416b40c18de20d2402c82e3006a1b84218836b08060d3c22f86650caa030438c434f8de20d2402c8403074e0b8c66485a30dc2373c30082690a410b5e1a782d68a430dac218845f0cca19c432a864301823b6438e4403874e1b841b5843105c600d439e8cc90e9a117c33280931b9e1c9474580871d9a20421d3c6e106d60b8c1d3877f06a21c921d3c6e106d610c417183a708be199432a80c10e550e9e1d386e085c71c3438186e108061c4c17185250df1100e1d3870c85c71484370870308a6168c1b582e30e02100c063452188fe11e438686e10e0600d437e853b1d16148202cc6af06921bc401a86e107361d5c37f80590dae1bf426d85f30e251b5e37080350de20d24357839b0eae1bfc36b84db0dea0d4436746d787361ce439b83f31bae199432a8e4b010e1c6202cc39b0dda1c2438883f305c61b5c02c47118736136c3af83510e3d1c261cd87088dff0e6c3ab80350dc2147c37686ff0e131c0c17187008dff0e6c37f875507e61d5c370847f08f201642f5853c80b31dac2d185d900b21c8237fc39b0eae1b8428f839b1dd2199432a8d6b0db91bb639c873707e635ac32a86ec89b7168c26d46d786a21c822f9c5270df114861d3871286a3021c293828f069e0d421d3c4311bdd0d263578349072f00d436b434981ea018c37082c5059203f4723843b088a141419d801d06ce1c4c37f870d0a420d242a781bb0df10cfe2208e2c80c7176422982c9074e034c6c14035867e00d408086e91582018a0fbc5810ee901962c0876e80c71b3407b8035872e019419f803503ee17cc031870901ea1b02031c06301f21ac22f9c20f0be6018c35745f38d8228dc3b245b781f21b021cbc33f072e00d22b2c0f50f29019601a833f00ca0e5e2b282c50ba2331c2bd8581072e1e522b2c0f509c72b043664065867e00d403284e31c8e2b443b244e3806a1b04032c0ff00c90e5e1fd8dcc80cb0b1400682c7002a0ffc2db839700c90cfe0fb86f085f71c241078764806b0eec0fb82fb0dc21c442b280350ef21dc41b985f2806b120c23883bb03ee0bec388858d09c60cfc01a8e430ed90cfe37081f7158e0bec1dd87110aca0dcc19f843308b6199c3388cd70c8633d42c08db08acb1d6c3be87770ede0dbc6c785810aca199a388c1f70dc21c443ad877d0eee0dbc2e884331bea3494333471183ee1b8438887790eba0dcc6fa85d10866199c66b8db50bce1da428284411c7d1c460fb85d109c6160c7428c53198e00d21d7cb6d154606245df42fb87760bea1a5ce470dbd0bee17d875903ee34b43ae42fb85f60ebc3708431061a0dbc56381f712322c141a580f50e210d2e065834b0e4d2c161f98d8d1bad246617d83af0dc207dc1f98dd70cce335c6b786c6875f1b840fb82fb160a1b841b783f3158e0ebc338864312321ad2582c36f086637d43338cd71c8e349c3b442fb960a0bec3b24b0583ee1b043bc8ad1841e03d4384406580ca0c02563c6bb158e03fc3a54ac783ee03d437f8ac10e9d1b6e1fc8e408b6f0b1416383ff072e16da1e4c3c90e3913361f684cc83ef1abc07e81f6881b2b4456381e703d610320fbc1f70db528de16282c9088a2c12376c6651bad1b966c58b3f1656061451b45b181ba16c2316c0ff0d7507de0fb83bb81fe1aba0fbc1f70dd10bee72386c083ef07dc37086cd08660bec6fb83bb08bd0bee065826f0cca024c07680870d9d07de370845503ee1b4c0618d9505f6100c37286dd06de17ca0fbc43303ee1b943168d710ccd18b66fb8d8f07771b741b383731b3a1bb20fbc2c507fa3914221857b077602c467a81f70c5a1a821c9c40107250e6e1cd8d9c86730b141648445067136c634887229b5f17646c8c44f087e034c6c84d998b4e366217dc3fd0b4e0bea2b2ccd70ac936962e7867696b7115406b8d9095a32b1c56881e503d22d6a6ccc44f08020bea6cac5a708aa030c17d4d8b9b16063c0c48b8e9b1729a40c18a569b1328cc529818b1511361e1f083db01c2036c6434ca3990e33fa246c48d05ea328a6c2c4ab05cd35ce0b18d729aef1464278851508d61294680853a8be710cc2f98d8a9ae3335c6c54d6d94ca28cc0c18a529acb368c1e18cc484c322dc13046a98d52195c6b540a38b4e08ac0514d5b8b4e137411585c8814710040514d5187fa320a691cd230be135366e88da89a8b086c34b44298852098a267c5a5099e1722225c0290895031e00a801f018e0bea69dc3fd0b9134c614482d6806f00dc05b42fd88820bf2690c3871ae134766498edc9a37126c2a885149a2b011417a805b1b6e119a689c48f05e215141678e330985344627885551a850e4627885550a2d05e603981ab068e0e440bc4d0b8962) (ReplayFast.packedGroup 6 0x387c36b86e1930a064c4be46d783c606544d646d38da61b5c57481e917891b5e0f781e315cd1b4e59d8dfd15891b365cc818914e51b265f486b9832a29ca35bca431696061459b46b58326265a358c1ef128d1aae15d83cc8d470b5c59d468b83262d621e6c3cd0d1607c40f98ad28d172c1c0fa8b5c8d0f11b42378d3f030118fe6f18baf030a2a320eec1571911076e0ee81db08fa005c0c0462d830a28aa30dc1b117e206440c78aa28c330af45f445fb8b4617ea304c5d904c518060768b47172a062453745f7855a18ec32085f399ca33ec6b2428194fe2d540c48ba481b305fc03e817d01b210aa12dc24104b63a0a13fc873050217cc13f8289110917ce469887e8bcf36240c68195164d175e2eb85e7179a078c5a445e783e2079c59c45d797a62cec0f58bc48b6f032c1378619055516a61118b1e8b4b125401782ce8b3f167c13d827d10ed167e462827911291666304861100fd164e2358e128b1f04fc0d48563804a3a22281c4410acd14061fe83e889cf12840b084e689af055c25d44d198562ecc0d28b82847330ac11c8bf6899717542eb8cf31b8508e611c8bb2893f2d740f28b5488c7141c482445187fa11442c585c085ff161c17f4451893e127467e442d9cc2179a1ffc3f91b89069e0d381ab17010c2e185851887e30eac48043b18d46167a1c5c76119890d6e2e982710556337c355864086b325cc4e783ad13910d461208b528693029c1d0419f833e3b2216ec2f508590946022805a84870ea41d5823f03c107fe1e78e7a82df061c62d8a1a824f3ae471a8185175503c675c8bd081db03b40c78193030a2cca076c0cf147e060c52e40cf830e064451640c9831e064c4c1408d83e2244a03ac4a307950176235846d0a71009e1d28e74802703c404d801310260adc01381cc80a3005400d808c80970fbc68f40278716040a009c2b7013603c400981030a961efc07882b70136040c21f846507fe0f3c33f80131aa6204c22882690102012c013835b0bee10ac0648d690f4603b430d84cb104e20b46af8828809703c415b809b00261e8c07882b70136040c21f846507d60f5c1ea83cf0cfe004c3e082b7013603c415080d30546040c21f881304d22604416882907621a2c2b380b10432033a009c2b71026026c078805d0026040c013c43f08c5004e15b809b01e2040c15b809b1026017429881cf026617dc1ad80f106a2004c2cc8d5308a219fc21f854b016e119403a83cf07fe012c028842b01b6034c6b4829f05ba090c0b781270b26009c61781ff152208941a482f1107d009e6108c1d16fe309c58384b10b06009c50542438d0e0574336405d813603c415b82a105460174081867f087e11941eb83d501a616646a980b7019e01d40288213047e0392067cd5304a2090c10980cf00a1031e0638a99187e0c9462243499422310462482f3182d0a9e22883d906b210aa0ffc5910faa311a063c0c718960c8c55140c786420c9c54d40b3975e30940c68a8c80bb03c415b809b020610fc23283ff056e026c0e682b7013603c421f846507a60f3c2a5867f0026204c15080d3054607fc10c85991aa6114413480b70b2208d40ae805d0ac60d6c21582430a0101760d885050aaa165c153863d0c7e132c66b866300ba1e5443580b3018e178a059c4351ddd01763ca858500ba1f441f887c8802703c404d8813056e16942b085570aba02cc00981c685d721547038acb03e22c2a059c67f020501e6427858e80270d4426e84d109ae1644009829f05423a3c2128e5700320baa009c35100f202341758013062a02ca03cc01900ee01e41848503016702cc24383490545169604d82b703991666008801701191596211841501c9033e00780190036033a12ac5a70b460a8a129c25504a514967298a6a8a4335b42908b3b030a2c9a290c18f03122e2a16dc2db1af22b2227dc43307ea339c6a544cd8716152a22fc0f706a110c635d86c503761ad2168c2f505a102a613e80a8850321cc140442d805216a2201c5af10b90fee050859880c328dc03043c98862133202fc3ab00bd0eee2788d1a809b00e4026435185920d421dcce3d00690e9e01c8d7282db11041dc4129937e04a2021c16d00850e5e06c8e6880bf0f7402f43519dc600d2113c225044d0d3e23584770b4a134c69d8594869b032c2198ed48693176c1a6424795ae062450e40af848e02bc64042e383d207b45b842d796b2064c519429588da31ca079cde115a5031e2c188b88183288451481e7143d023e0f48c0e80c709ec3fb4059810e09e4076403580c600d402c810101fa0a543604063811e018c316874a80c7023c1cb803500b20eec107876500c61dec05cc27d1a9d023e02c8ac1006b023c01a86e8811f03e436640358d9a03dc3668035011e03d435c408f811e01642d98e4107f602e406080590dc2166c21980c701ea1ad2063cb4f01ea1af2047c08f0aca2d6c2e680590b02331a060c0f50d91023e05c844501821d443b586e100b20fd46eb86690cc6006c00a81f70b3a023c39a40c1888a01641fa86e101821d1c6eb85cf07921992060c0590b361b840608059085a006c00a80c7011f023c69940c787ea117433486631b261b4a060c76316021c8a05cc0b907ce355a05cc29b01ae006c00a80f3011f03d4047405980b203fc05c80c10d6102e602c80ff018e)) (q (ReplayFast.packedGroup 6 0x110c1fe88b70b92155c495820b00ad06be0538c2f1522065e19283230f4104f60d8820517061fec00980a7157a30bc54881af186e0f942aa81c1124504863ef827f0f2e0a8c09e84db0a62048414681c5032e1fc460c419784fe09a410c8197118e236c1be8916832f08645ed827f04d206d42dd88b482430a8c26d8531117e23ec0438abd0242359c0e28b8317b6065c6a38bb2827b1f7c205813d0466306411088628543381455e428d90e208bc60c427f985609fc14685cb0fc60db2146ce81051a04f459e890884ff21e444587e304e6172c440404d809a03e4026820f81ea1e5a0e0c3251869048646a88bf1c22048445541358c8a30c2026c1c11b7e04d407f827f0f3e1e9c74f820f01460da4615878b0f3a1e140268bd8841f04d43cf87a71d3e0a8461587d104fa09e410788d08f4f03fc3c1479f826a03fc208c419050b024455e86370f0505063d187ad010e1ef209cc57b04323a5209ac411050901362d38135183233340a5813902820132208c27f0822207a2ffcc2d08c7211c76d883a885b3b3c3f6441188062ecc0b987fa8817236c10788dc827b23cc1078906826b08145c1813d026a04ec618880716c50c76065879e853f20a41078832850f1e6c107879084ff09fc14f41c183820a1c0808e7283830a1c18e81c0863f146444e8c34863b040407e87d701fa1ed407e89c30f9a083c21c85071b6a30d434c84110fb2168c7148df9094a17fc616831d185d0a1e205831f050e03fc44388a311a61a84321869110f1102e18f828701fe211c40f886104de174421c842d0ff50c7e143831f01fe222a18fc287038203fc4e188f3120a23841078463087236d44838c350d32168c2088e29094a2a4418f8c2c850f0704081878d0f061e4410787990f22141c61a82870f4e09bc20547a78f6e36d435086431d4d1e963e2839f185d0a1e2d184010f7d07060e080ff050d1e8661a83f718590a1e3d287db050e1e8413e87b8850f1f6c3d187c1050e1eca1b4c3690fba1e863d082710f4d0da640a827d06d1205641a828710291f463e888f904de238a3edc2a118551f4613e828711bd01365068b63009a2e0a3d2c10103830a1446280fd0a0a07043da87db0f4a229c3e641c1925a247c47288a3087207043e848d39b6a225a462c285186a03f43e685070fad118e23188f29173211c3ef820f10c50a1615082848bbf11bc65744ff89fe177a453cdb503821a62452ca8116ae065460a489d8a12143448f43b5876a321a43dcec311091a2e0c7868a90ef11bc44e48558a1214344244809947e07ac53d45ab8a12143447a4285850a30aa0ecc5ab03b234e2403c16714191f8e466887711490ee601a808b06be0ee23d4c1b50f51187640382cd10110a7e14f8c2a85530884154859c861b0164043830d0c390d36137834c81a3107c0684757854a1d5a067c193019d0b4624782d081af176406b45a5864e1692295c52d0a5614c401a84868c0f009430345bf80ea16fa068c41701a10ece25583b28caf128c62e4369904a09bc3f1430d8cae0b1e1868368854f0b1c16482a68f3f09bc07542d585aa0cf2330c27b0f3d13561fe858b09aa17021b4c3690cc109de42a827704e621ea2fac2d9102108462208d4c81ab17d406a416d8a62358a062c3a502da110418480c480ab169c1fe83a500aa0842354c5a7045632da293c5270d52380244ac3a51d86324202ac217045601522a7c5070a9d22166438514910709e40da87ea90fb0904122821090ef09ec13e887887d309ec1f448718436088c453400188ce36dc00044bd845636021f4c2a504ee0a34438405787d212f402b4873812633941c5485d83761faa42ac88304f621c241fc53112b1209e2778bda90270a6c63643e79aae0a6c1f38d4881af0a6c06b82628fef12bc68947f18436203a3f4c36f10791f9617b87248a9f0de42a7442d8376141c21642af84420aba3e8c6991ddd1f262d187bf9bf238a22d6c5c30b421652265c4cb0b591dfe1e08d628eeb320461c40218eea1dcc01046938d261672153c3650069014e02983d908560a9c43e477b941a2d8c0a48c308ec7063450447618fd2086c3f2475b95d22f4c0f68bc48eaf089c11187f08bcf179c5d58d8903122d62046c7570e960644046475783c6079c5b5475583ea2f323a8c96512fe07b44c3474b94622ce40c98b508e6b377c592472b954207b453d4727830a06345e581ed17cd1c4e37f87128e4b011c2588db88c0300a468a435f85920d7a277c72517650d7616382c906ba00d221acd9f0239012e21a804a82f313bc0bc435f858e0d7c01a42858c0223a443c828511491c960c28a9086bf0e341af420d82f605f4007801708ea11f409781e104191c8e01c8e768e432f145a6819117dd1806474888681db03b4300471f830a2b9c57981e715d11c760c98b888e331c6456d8bad03da2e6a38cc71915c607945d1471983e6079c56c471395c21c4656b819314351c265cb8a5f03262ef2381c1f315191c060c38aa08dff1bfc0c2818d15e11bfe50e8187144d1bf662d846f1ac11be673b80f0824f1a1c25c8c8c81e3049c07846f59a9a33f2376c183031e2982366c6cd1695180630086ed032a235a376ca2f0316293a36bca41030a2cd2340c6d70dda251a24fc681093e2b4a376c6ed032226b40f189ba8ddb26640f189948daf) (q (ReplayFast.packedGroup 6 0x1da044c82b00d10136506804d185901a603480890e4629520cbcabd00de055e024809f8cba01fa04ccc7f185902265ed803b0636283452a8069011230bc54884ef09ee0264618814d05ee027c090c02500de16642f44099941a2f6c52a806909de04845c1809900762a44012831b033e188c308807f00da323a090c4f7094e055c21a408980760c6c1998c2d152213bc01484f7024230dc2a98d47157a0114037807f0c26183c3258615089630c40cb84b51706067404483450a75048627b803b15220ccc61681211862156c67f41978aa212d427884d702ae3274638853a809b19142258e33009902661dd8c36810b00a424782511b6e151a02bc46b025d01362a084b2807702146168057009a00ec73b8085185a015c2528a9116c606245d984f70a3501360428c2d09f202146168057009a295454884a505de2d8c506818907222ecc61b84f71c0a24446698abd0a7e30c43bd8491095e17a46db84c680af30d40428c2d152213e402b407780ee19ba042ca91010a026401c819717b6064c73b8c34834f129c661419781322bf4042413580de034204cc09914a90216165804d152228340428bdb14aa064c61a88271bce065c18184df1bb902160268099034e021409a41a781322834548804d05de30d424a85a50c9a193c33d860d031a2ecc08d8b83026a069c618813f096217a42638abd0a82351c61b41a78ac2058405381ca826b0b2c415830281332a4402682ef16c6126402b8c350286020c61780858abe1462041c3230d11013604280830e46013452a4085809a02640428c2f141a01345ed8a91032630d409a81978ab6154c6188121186d04d6548804d17b6064c61a8a551bce13ba042ca91141a04d461684ad02ce0fdc2528d7f088600fc00480e501a62c340428b6282cf2d8c0a7ca91032a30d209ac2f3064620da034cbdb00d22a42090c14d030a2ecc27b82f5091e151c33d860b0bd2027e6548abc813330b42568a54810b07d43ba866c81072a440268bdb00d3064c61a404d9522027c02680690aba157c0a18c31185e32f40688c2c80d3027c5488c35010630bc052805702be01a2041cc350106026455e806f010a30c409a80d185e2053a041c083186a021461887c305e204d2042c19502ce2d8a026c09f1522013422b80d1185e020c04240d1814a0e82042c0a10109027e54889c5138e2834068809f186a15742af8143186230bc17b814f185a12b41fb8d7f16c6110c090414f8646050624786888243001c0c4866f1765027e29f8a0d009a115c0908c2f0ac215646188c3702820d141ce809f157a01bc09a814b89160c9c478414198622834026813509d612bc2458025064e0bd422c87530c8e193430b86730cf614a426384c30b3610cc0a7857d1b41048619281410f8607144568195031a2d8c5d9811b170604fc4158c3081a3013422b80d1069230ba068ca9101a2050c0908c31141a01341b3890b05ee052c1bc8323032e1f1c6168443094a00fc0728427013635641b0414b85ee0094486807f0a8a184c61b864b190a30b42528d58828701c403782a11765048624d8911176606242c984e716c503465068a91009a30d40688121014e30ba090cc35064a04840a0c2f3026b30b40ca84ad16c50486284890c81a3115c1d08c2f064a02163e7837b0f85020e1928323186a32f46164057832a2d8a026c12101fe0484026843f010634640348a0d01a22f6c02b87a90109034608081c680af27144e381430276052c0a68b63170630646188e1b096e1284103820909d2100402b408381060216080878c8107021408081ce809b0484026808301a210fc68c80d3138a271c09a866f01ca29541cc8da6826b209c068c43f1a32034c0e1814101a204d461a855f0a66146c33f854b0946083a0d1cbb3031a2a4209aca91032a04d43dd4141887e346407c80d301a230ac0a08c350abe15542ae85330a3630bc6368c31094a167c1788c2c828330ac06981411766097c2ec859f031604d20a0cc2b138a271c33783970b3e2a440ca813596c612b409a40d1887e346429f89c5138e004c45b8abd1766034461a855f0aaa30bc2328c3707a60d1c0d583630f5d03460c58b6302be05840a884ad141a30c45c186450916342a041c1210202082c5ed812101f210fc041865101222af475281408107082c5ed8431009a048407c843f01a627144e387a5010602140688ec50f460a7c20085a7045617142e4849d09a60c24215825d062a0b02068c5cb0f4a10c407c843f01a627144e381af0802152c2d3822b0b8a172424e84d301a22af41de83550709034624e80d3138a271c068842b04a617741848bb30a7204340d3871a81a3034c4e38315062e034461b8cb5034630d42a188c0810b3a945ed40838f4a013409080f9087e034c4e289c7010a020c2ec842b040a07040d7c29f0f4502163d2804d024203e421f80d3138a271c04285d9085608140d781c1887e0702107c8bd1871082e0908101039904d60af81610269020e1518c2b010621fc43a828b111908162ec85fd1aaa0d4c1ea8464810b0a941518c2b07d2021413b41c18a96095418941af854a08cc2028c188243083c090413d8b9e348a090c04d063e36f43cb827f0fbe048445c8255027a2fb46ad84bd07fa35e42ff413d905e04f42168bda827b172c4e289c7027a33343fd8847035e) (ReplayFast.packedGroup 6 0xd1c1988769108a070c2c0811d044d0d261a286bd06920ccc36343498f2a337435f4347858a031a1a2c0350702117a17dc33305f61de2199c6af1c921b7c3578333014e0b1423886af1c920d1423f8513018d0cce1a286af1c9211fc238851700360cca1a2c035099a1ba43578e49068a00d41c6847f08e20d2c1ba851b0a1a312a1a2c6af07361b7219bc55f0aaa0d72199c17f066300342388c8d01d90cae71f833b07021452194cb39169207b456242e184ea0b82192c43315f10c7e1fa86931d450c5e0138da684c31764069845304c232aa18acceb1b450c4e054827d05550c3622b86a68613037c1cb4091886616da025c04b01210bfe4448ac111ed0bbe4c9898a85b7262c4e9896285ab13e475842d1831a2e62165c4f90de9089e5b88c57032a2a9a0cfc19f0c42089a163c4330b9e08242f042c180a20a9a151c3fd1ab50a8663487e0853f03dc3c1428d87da0bfa145c5ad0b910a1e4ea89cb075a25d213fc38f05a905165b48c21028a2842096c061102d04ae096812b08ee3282114c3a50a0503161fe805d099e0312113c22706e61fa2113c85306f620e20cfc19f06f2089a0cfc84906e6210a041c2f30105033e0c980ce829b10140cf403b829a00ea02ec5a100b901561148054811b06c40464277827e1c920b7c5dd0851033e0b780ce84bf01d465d405387be014a12ec13f0ac509566d686d684a30d3c6bd422786d6214a054c27d015108865f8861b0d72186210fc61b0d922fc2107c2091ddd082e36686ed0d6d082634c85f30d3d081e5308195166d08160c78a1a815318ec054809319ca10242038e36839f09e442e41cb95e22f841d68be680e72d4c03941c187fa17020d7c0cb050616e2051c185177d002e080800a812308cc0cf85e6809708cc20285e6801702440e080ff035e152c005804b073e028c21f85a3074a0c4c1334091809606bc0e084010146002c3e480ff0b460b6c3c787950f3235f43c8404b81fe1e3421f8651001603fc048400b81fe1e340518419087e34640e080df01f203fc2d181af009611443528c9f0b12002c29584db0f061e1c3c5878f0f26072c3c8404b81f203fc3c181cf0f2a0814051841901fe161c02586590caa1e4c31b82c6840b10fc68c80ff0f1d073e0d780ff0f21050622b81408397032c18640a3820203fc05141579396274419389608147073c07c80a30f3a1e643c681570f05028e0e0843f01be03e468c879d0f1e1e343c1843904fa0b640e587890f2a028c35287850af6088c7468cb8839710e40e541cf835e1e420e5c2cd07de161c63783a2838303e40d7845701fe05020d7c0ff02021e340d7854b07260dfc048c79901f21e0c0df8091039a18dc55a41af8f3603e43c180b90f3a06bc2e581cb0b221f540e041cb887a072c06f85db07fd072e227867f07f2036c06f8027065638ba0e0c233080a309a0d7cd5d0f1506b6284850d113106ae4a6818912f5069e37c852083471734131419f843e317a0cec3a510f5065e13a80bb1c9d03ae28481bf1db203ac2048ce282f3194c66b832882cf160c11281619d3234d4683415f8af633c20abc27d0b9e3b6431d863d0126339466b838b08123bb20a7c3d90b2d052e2e7859b1d261a320a1c9e10ec627d20a0c2870f0501160228178826f11ac23a851a824700a416840d1894618aa05ec56f1cd50296235846d1c2e04ba04fc2f517e6112a04cc0470b8d022608c811708da367a042c4451d59015e002805680ff089c3ab883280ef009c2ca407389b61dfa037c3a50a0101b6286884480d301bc0a5405d8b1232da026c455017901261ed84210bf100ee17a8084805b01a40168049007615542538c9a80772d8c02e8c2f1bd601240168069007627144e38c8f009a2a440368337077630b40688c3080bb01240168069007627144e38335152237a4026c4f10aaa118406c85d900ba1452024c03b02ce01cc0998089005a01a40248a0d00e604cc03b404980e6059c0348c35009230c4548813f1706046c026407382ce00ec034802d00e628340af807f011331fc19e407f82be01de0528559039501ce61a804918622a44245802500e62e0c03b8c2f0a921f9203bc049186201cc5c184b1007600b461a8a91004a0c6c4e289c700ee2af4037814b00fe30b4309832b0662180c22487cb035a2ecc615825316a501de0168c351522351c026407380d200b461a804918622a440b381510976046c55e8bb300e6052c04c404980d200b45488c35029e2d8c2508161009201360c68bb2809313f421a402d80d200ec18d8c37009a00b40d38a0d009230c403b8b83027e2a440a1802501122af4702892b013e048a044c02502ad01de0248c3100d2013401681a700760c6c0a88c7f152230b4322814302810126034882b005b01345b1802d157a38146f5402d96c601dc6188089170604dc0268c3700760c6c02486230c222a440a1802d00fd02265b18deb00ee2d8c0268c3700d2381455e807d152202240ad8e0f097e0d940cb8c2f068e045405087aa832f157c05281ca811330c401d831b141a1dec09082f70c8a0ccc617407796c637ac034804d0aba13dc67f404d80d2013457e8166809b30dc61a81670346283461a806900760c6c08d8b83011230c42458541027e01345488025033a01dc0cb419d804a04fc2208c8b05de1c9203bc9c5138e))))) (q (q (q (ReplayFast.packedGroup 6 0x298a11cc2f504b9089e07881fd03ca070a104c47d1cfa38c42ca41bb837608245f781ed184508260dd81f303ca30320fecbcb14f606145d041f78336097200dc01b0a32215415d8c2504ca037c58e81f303ca315c63c8c0e83871bfc57041bb96362bec0f38b0283471d2c5e5818f14f506566dd8d168297387c4aa40f381e606545f3818f01e504e62d886e1128d006e28c801a823b0af4076410f8e962b4c0f282d6819325ec0648944821b063c0ca8be703d62f2a07dc0f3101207ac0c88a6281e72a840c88a70811b175c04687210d162a2c0f58a3281df37945e240d784be32ca04ecb7303262912045cb9114b1008612a8db31691006600c80210db1018e10c8cb68033022c00c404b88660fd40a5401980c6006404e804b04d21bcc16c8d2f0da21b2c37780c301e5012e031810b0222035c1e180ef0b9e33640258cde81df027437940d78866042c088845d0ce2190c1558219093d027600c8063086603bc06b85d11a5a19dc086809d1a5a043c10c821b01f5043e15583150c760f141e1862f03fa1b42086c10b02221c3c38283fd190604e424f40d780321b2c087811101ae1b52077c5eb04d206ec08686fb01de09cc38b410d84d609b40e186f68033018c242810b08e6044408e80190b2a103410c810d034609a413c87170377043c08880d30c11068e67686e2821b042c08881a3021a1bca0d1c10f022209a413e87730e8619dc06981a2803306ec134827d04f21bcc088810b00c6047400c8b3d0e2d0066088810b00c6047456080190e7d06ee088810b00c6047408686f300321b52086c0a919b60aac025c57b0432103200cc5d908a6034c0138111021e034c30482990bb2043403180210902042c00c8473003a146c18c816d0095022e06f80630116082436586d5021e042c08881f703761bcc04e81d30da108260858111023a1b52045c06301163b14134810f021606ea045c08b0de506ee10484331dde17dc28281b110ad04360dd86d500c604343758227044209e413e8728844310cc110422781a610cc08781110c1209a4110c0eb037e0f143f5410d821a1c2c07a86c2821b043411086f6821b1204087810d08f611cc11385390a2a14245df8b8703523152113c10f0222035c365422181ea1aca0ddc1bb01ea1ab20fbc26b04da09c437981c3813a1c520ddc06302160444365811d81220864192857b109e037c20640fb821a044437786d101862d82079c5a71d9503be3a1872d013b16bc0868111053a030c10b408b8bb23b82031c0630dcd019610d83b080c703fc35640518af6354201ac2e301e50086010810f0216082a010c2bd006a0084087811104b21c5c087810d09a100d6087810b02222d8c5fb8a6703c60ad460c4021821e044411c401f98fa0f0418b817a802b18ec320809319f62b34077400d803e003419986db0d82008400684430af2173469580148043007c00683330db60084081401f803e005400683330db603d427182fa8043008400683330db603dc17d8e490d81008600a80f709c5007e0068035058a0b2423f847108820caa00dc2bd0441005619986f0801b0cc4006800b09060ccc238858d187100361998035059203ec045811d001a1d3c3a487470b020f243a280150bde348428f8062802b03ec00683330e9e1d242c0811d0e8e120c238858d08fe144c687874c801b1b3c02881c3023a022c00688450b020fd401a8da3063e1994333873119ca335c04e8eb30ed6130439c400d80a2022c0e183f508660ccc01a82c900ca0d74690836708b61994672809d001a22c4045843307ea0d741b3845b0cd2198c3338cd7151e167400a83c90e763a2c39940158e6e3a2c397400d8116003400f801b002a00840fb83c90ebd027613d8cd080cb01440e1808b006a147c2988ac100c6160438383b90f29018e08e808b0666120c238858d006a0b146238063189a13ec1c38e2a80c70b14199848308e216346238323154d014623f847900a214e428f833308e20474289808b03860fd421984830b1a00d41628ac100c61dbc03287670e1a311c62b832108b63134333835719ae0f9c759873c80c706ec1fa8da30ce219ac32186830d220abc2a787390b961cc2028c2a706ba0274199808b0866070c1fa835d06ce116c3338cd708e2047423f851309061634028876f1cb62112028c2a700a20fd41ae836708b6199c66b866519ca16047598c57044e1d9c39c806310261daa113c5070d89070e08e808b066600d4162847f08e21dc43b483ed0386144c3be8d3d1baa141c0dd86650cce19ac6228ce519ae1a0c16680631b6a153c3ae87810e82147c1c488130581070e04583330ee20fb408e8769006a0b246d1866519ca070c690875d11620f220e1c333006a147c29887810b9e09ec2f8411d8d9e03ec01a82c51a0204740da86ba823b00d40e1838106720ccc458811c838711fc23885150875022e3b6808b0d810476199848308e2163419b8bea81170ccc3bc80350592392417d8765011634141af875905f21dda07dc11d0386392407d82fa83871b0408ec11d0386089c72484e4844f11fc238811d0a2a089a198c3331161070e08e847f08e2145424183330b1a0cc40e14065866601943be43318a121b12113c483066611c42c681c39162315a08ec0fd09060ccc238858d006a003423f801b06920e1c0bf83450a36) (ReplayFast.packedGroup 6 0x13c01f800b101d013e560804f010e21ac13e8065044217dc282850d0f3601840d8884b05aa087a043cac1007e0bb2027c0810af6336c02780871cca007442640878af6336c350864315763b04400404f8102162c2c4857b0886034c1d2803f054a00642298cf9009e018440582211a0e058413482790d3e086463682630fe633ec18483211dd202d40cf408187fa3a5a032c43304fa083a02ccc87094a146a027c44301a6172c0a74015802a013c02c806500c22064560850706f2208c774866719ae05e40af8e5880cb016402780151042206440e8507017d0166027801500c210cc02c881d07da073c3fa4059809e10cc00a806100321fd40e7878b07e604b200ac04f002a00fc02c8803104a0c4c66d8da5044615ec40e86a90fcd005600a800b00ca239c45d8d4e80cb005402ccac1104500562d1801900ca016440e83fd09aa356c1958269009e1fd43f381b90b5210cc00a87eb010e0fcc40d82e9102d0166005881f18c2199433887f50126190c13c85a9055a1e2c3f381b10cee13742078dcb00b2206a032c03f1005013e005881e807f020410d8065062603a405d8275009e33b421980eb1d0e393c1f9885f007e2134282827f1081020604080e900ca086c05d827503f20a94027843301d60b841f5803f0af618120a7c3fd0032114c67c8d630c0a14b4184408181020194750821b062621aa040c2a504ce019413a821b055618ec0498ecd010202ec02783f3029e3a840b68e87003a246c69888c882db14bc41f8e87121d053e07480651d42086c05d827502da08a446780d3036a1a5c4948e87029e2492114c0bb04ea03aa0b6c0651d42086c05d816d119e23ac0da822882db06fc18e882281d3019407482a519f2019413a830b088e18ec0498ecd1d420c443cd816d0c6d0c4613a80bb01d61e62185c1b50f0d03a610d83130f390196074827500161fec43281b500c903a618880e9054a33e40b6800b0ff60c2c42843238e6a00840f681eb15890c4605d8275001603ac43040e98d36002c07482d9125d03a634d821b017609d400580e91d0e2482074c00b04ea02ec0758861054a33e413380d30d361114074892711960c2e0da8d4485d317bc212816c85cb13e41a0418184120602150cc7d06810876649882b0b8501361fe8d030b16168c1d2804d05ca0ba410e8cb08523122c258813f098d0a365ee8b79034a2e520b7c16f01b109de19e833b094e0c4428a426f8e122f9c0c68a7084b32e240fe818d14c5072e12c81ca84c3377419e423d8aba170a11dc48f05e212bc7374197891e0bd413b414594fe28ac0f68aa681fb2bd45e781ed17d5032e761851a81532cbc51d8185168502461628145010a027c4f289ef031227e2042cbb7153206245b24063871a00641878445010a143c28880fd04ce034c191403f807e02a2030c03f047a1f8201fce67106231944308ac110ce00fc410801d00c2216c1fe885500c6037c641857b0521018e733883100c621a463288611582219c030885b08860ff4165803f1042007442a80d308a622541d284330dd609845af81150fde024410c821b03de30cc4088b090b163a2c05a830881233054115819710210186632886107da399c1508830807f3194430803f051a216a01fcc6510c2399c41880910ba209bc06587990dd600fc19281e700c208ec41e863507e63302150c433066d0a462f186a10c861ff476b8eae817f31842c38e9a807f018c4348c6510c2399c41880910432174456088670b460c943198677044615ec408885b0fde0ff47228cad09b200fc6414063817e20c42fa80631b4a0cca11ec0f50f3102fe18580bf047a03dc00e87e0847b2084185843301ee0a8205fc84901ee1f843fe828f017e2084065823c817f02fc07b87e11022006c3fe828f0a3221541488c28817f03f41858ddb061610cc07b80bf0fc1018e199885b0f32399c418804b10ce169c03180a981ea1f82031ccdb015209f42bd806305550cde44187fc86673194430430b820221820a7c445010a0e0c187814f09e60c2a0a7c445010a0e0c2b38d77029d08a6137861f19a9087610e822886632f8c57681f5168504360cd8cee81f7043407d40c5832a2b4a006c00d01890136006804c865700342654323801a33da17ec00d05f90c8600685348613003433e421d801a3422103c00d090d052600680190b220edc62c4147875e37640c58206828b051410e81470292282a10eccbf16b903ce0798b6a82531d8410e8223100902d600684771ac211d405a8443015a0e9414c830902510c7e47688ef11f60dc4482431989460b9a18bc075076a3bc2102c20515ad0ad615a894681df1c64077826c862b099423042fb85f62a2c0f58a7485f7078c0f88a7c85af267469b896884230af42ef801b05ae371c6a18ef107fa13dc108820a85af0b5c17cc0df07990b8e4c58963031e268a16bc2bd0036365c253851509e613d41668e15088a036c21542cd932226840c2896085932dc40c48aa6833b3b0c0ce851509ee0bba162ca9f16d206245dd42c188820cfc6e383be856b06144be42af8d62250a153c7350da614840f181e504b903be0f981ed01dd09b638f80c084d7252c4bc818f131d097656181851431096612c870901160eb43884259830e063429240cf84b209740f280cf15ad097638e8a5084b31bfc0c3818d03ca)) (q (ReplayFast.packedGroup 6 0x2e61018574812b04442b98206807703fc01d879101fe03e404a84cd087e34643c785cf01721e1c2938792817309f4330409581fe03e40a0803b81fe040474f803b07261e743cd80f901721e0a01dc0ff0832002c07c8284804731fc130400384ae13fa000cdab095636a464984f90072033c04a83cb0002042c1e38571007603ac00189eb126e008c10d40eb8b6604cc578813110ee14fc26e831b0301000e6d580cf021636141e3847d000608646d4800701d6350c10740eb8076042c1e3847d1b0a02542d980cf00060864649813309f236ac29f84dd01d60c6c43b822716222c5c6548601155103ae04a8c9309ba14fc01d85b3019e04cc27c8dab01d62c4404f8b1681d7025464984dd0a7e00ec08583c70ae2000425583cb0b6604cc27c8dab01d6027c4b68a23030a008c56e40eb8076042c1e38571000212ac1e58dab03b225c4011403b82160f1c23e8d85019e000c6d4800703ca00ec6a1817f03f900ee64984f9019e02540858d85078e000c0f280eb0b6604cc29f84dd007621dc603819f17fd00ee6498da90072000c10c809509ba14fc6d584f9019e042c6c283c703ca03ac090857108fa00042d98133000e12ac18d825b030a09640dc824b0fa632a401d810d03fe0a2a090c5b302662f2c5e3813110ee14fc26e831b013e2f22075c10b1b0a36a401c80eb13f5042e631809481d7000425583cb019e36a401c8d85078e280c49d89df0ae206144f980238cb604342154001812a16cc0018c93026636a401c8023000e13e46d584ab082e03ac1d9810b026221dc26e831b065a08a40f28001141e27ec50089ff13be1fdc0c28a050fa627ca000c1e5063614fc0008bc9013e2f1a000c53f0636096c0c282591c0a00045fe8c03156e0bcc0904001813e000417b8bfa84b729e404f8a7684b32e7c04f8b9c8453324c6d48039012a36ac27c810b0262137420b83b310ee0cb418d853f0b6604cc00385690fa606040ec821b013e2b740c28a228437279c0c289d883b32b7c0c28a2483032bbc4f4809f15d5042e20b84ab1b5613e407580cf00060864085403b980e280c5ff8bcb181600ec55c410b80fa089a04ac0031b5639e404a814d030208646f18209030a2b940f28ba4812b13e46d585911c5e0f4422184ab1aea39f47358e790796033c00182191b5200e40038005021616f412d82270262195c159800b04ce034c0ec82fd0129083e0bf8226819f033c0e7cda9000e073a0dcc18104cd033e28280031b5612ac0678dab0ae613e40dc420994fe079451540039b52001c27c8dab095608240bf8dab09f206e42b9800283730f1c7188e6a80b71124313860b008e0bd402d40db96f208e45f240ab99de2932051c931126610aa001c0db014606e412c82d101b613e40dc8b9105860424649821b02ca054c0998da90072008c6d581c3172a27f45bc8be5015601c417a80470962123c10780030c0e075c22481770ce9028e11281930145089653081871545088615d821a830336a400384f91b5612ac1328180843736a400380db01e2073e27c8dab095608240bf413792a61ad44dc410d9b5613e40988da9007200140868c9281b7036c07083b310ee15c403a84f9026e159c2558dab01d604c46d48039000e001464781cf04c6099c15d863e839f002c1598267012a0a5c119863e826f01d406d80e1076615c443b85670ade11f423b84ab1b5613e407581311b5200e400380051926002c26e813704ce073c2b4853d1652025608180951b35073e096839502e31154081413789ba0aec2e483d1025a15a43e9863e8263073c28c85df067e3bc2086c413088a195c06b8877026e05c477882a30261022e0c3809d0116295c52d810d13b5083e64981331b5200e427c81b913fa2f845bc8be5008e350417a8606839f39f46a141b99b5200e44ee8dab143a008c0038c9309f229ac1618a6f092a073c23e856b0ae6298c08481e5015629940b2815314da291c0dc8047096205fc52784ed02ea31da0e7c3b308860f1a0dfc16319d106e61d384f913ba33bc53541ad8f1a08943cd416f849605ba0bcc2fb02f1067e17a800082f328c40f38a4082db0ca40b68ae703d62bca0b6c1e90ea905865b48b1903ea314a0afcb3715ca07d45e1412b840204aa0a7c3cf00ea1702096c3350d3903ae2b981548177037c01ac03516aa02ec60840e996ce2c540f48c0481cf2d9c62681f5162902ee0fa8afe816b002c43780151155024e005831f002a024c430889306de2282049c00b016a024c1b88890816b0dec1b9888e8127002c44f801511f5021e0058897002a23ca040c1a519dd01962d580150359018e5d48c1f031a2a1a027cba503d62f0a00ac015046e0a94133403f9de6084a00ac015009e0194031803f101a172c42f827d0bee06d43fc406580c600fc1f6842f11061fcc03183ed085e220c6d288010bb2021c14c85fa80c700fc005880f0016018c43081bf10b21fec65282791cc1018e2e5806501ce002c3f188590ff624742c384370b9e218c3cb8cb9199e1a6434f86a10786339432f86431dd60e8c2d488510fda018c183846280cb002c432404f802a002c02780650102172c4664081802a002c02780650b9621940408409012621cc31d40938016024a040c00b009e01946a788630b9621942e780810af61794350864301270ab40da87fa80cb) (q (ReplayFast.packedGroup 6 0x12e2f384f9150900ee31486390c46192417a844b0a160a42012c0f10bce2eac544807115fa13e40a18c1b05ea0094161848f0076308c649813302a22df40238607008e12c40838125089207e40bb811f17de010e0ea81d718ed00ee27c8c1b091e15ec01d8ed10232045c58181bb08d60014246810d0c8e07e43128125025e2df201dc2f50586041c099815116fa12c400e84c90b0a15fc09186470c4a11a40bb8448803b0bd433d860b0131005e00b879d003a1e3402587970076018475287870a4609ec09e401d803a04043cb401d803a1e6c00b879d0f0e010c34c8ce51dce0a7a021c5831a19007621980170f3a03dc3c18eb5002e1e7400e804d0085007600b879d0f0e03dc3c1828f036e06cc0308785045a360400e857b0f221434163404d802e1e743c380f70f060a3c15b801d0f22000c61e404380862f6a00bc07300be2ca402f80cd00e6168c22986ad0f161744028829d018603e434787970cee1e54221805500de014c2ea8c6b1ac2005c004804d01a9014604082670f161e24039805f03a61e2c2e885ed00d603e46a880510f2d020607b805e80e7017c03980f70f1901ce3cd805f0f0e01cc14d879b054a06b42c185cb0f1208cc1398c1300161e5c0da83f5055101ce3c5805f01f234b43cb405f8f061e1c02f81b1036a06dc0d9878d00c21e14080879700e62b043cd40738f0e3324039822d0f16360414181731766000415986e480bf017c04081970f1902061528103054a07343c180150821017e3c184530f0e017c3c5828302e606bc318869901021e34133834d17ae2e344cd8797087e0472040c78b0f0e05cc080879717b635bc3cd807305662e3a02fc7830f0e176402f878d01020a24633878881030a4c5ef405f8f0600545ed404b861a012c16c878880a319dc3ca404b80961e6c02f8d28809710cc6d2879500961e2c138835b19b2088c2bd86a90f09012e14b80430f0e09ec615404380860144132878d0096037c6d287951aa215ec66c805f84f61e1a028c78b00a2017a025c0430f36012c3c6405f808634bc3cd405180be174c02180df0f1a09c433b8cd900a21e5202fc78b008610cc07b8c690f05010e0058796800f010c1d28c8b000e017c20f84150682211402183a51916055a003c00715ee01d44de897503e6275202fc05f010201d41d2804319160a1a051c0a70399020657b805f874a0eac73f856513a2017c00383a50086322c1d483ab07b60f743ff824303be264410a818d02a2256c4a08c93075a257a02fc9d100be054408d89911da2324c0c6815480bf017c06f805f000e26944d98dab03ce270202fcafd083e10541d2804319160d0400383db07ba084c1d28043191620ac02f89b512a624f404089b680bf017c05b80a312a102de0f281fb12cd028e1d280431916269c49c89a901030c9c17a883680bf0e940218c8b00be02040f2861d134d02061d28043191625ac4b78935064e0bd446c405f874a010c645861d12b5001e0ae83a50086322c6ee805f19262bf47688c89016e036400384230842107c1d483ab07b20f6c1ee8415079e256c0aa80a312ba1ffc11f81df040226444ab8081129103661d2804319160ea41d589c9022224fc1ac89cd03be080417a898d027e22ba003c15d022e001c118846d031a05fc4c840b79da20ea41d581e11c4204440aa818d1321010e27c80d901de010c01c8da91cee06fc09b818102f225040f9895e80bf03bc2b24043879e0f6418284a1060203bc06c80b708460f6c1ee841501ca323464481dd0086137c270801b034e04dc0a6803f00bd069e6f382cc830304dc4b981f3139d05e62828193026e25a40f9899e82ab25044af81ed12a104464b989cf03da26aa077c3a5075639fa06cc3d9079e2bf44158304816f02dc1c7841f07b210541e783411cee00e4182882b0197365c16640b7883e105419d4079847206dc07540038a3201e407780d908c2099464780070aaa39c427b80b70886032c1e88002816f0364077846104ca323c00b8007022213dc28d84a3016e0baa06cc2bf00f303bc18a8154800713dc28d84a709460bac06c80b700f20e94001415594aa044607784f7022103be0aa80ef176505560778a9101de065c0c28bda81df065c132887702aa129c57b80011bba32345fa80091b820784077871904da05e40c28bcd03ca2f4a0bcc0ef03022a2a0aac19702aa00840bc80df034e07d410241a783b22b0a0aac197033e21dc659815501ba0c5a0bcc179030a06e443b8265032e00840e887351ac20784562800903e60aec0d341d1832e05e40c281d101be0c8a0bcc1b9032e067c43b8265128a07f407180dd1ac2321c65982bb02f107f60cb8a2f02aa286412a81d983e60aec29041b990ee09940cb8189030606e40aa824703ea29c20dcc94d033e038c06e8d61190e1cd465981eb14e1067e13582b50312060c4a7415590ee3bc42218cb30cae128c132801b032e055415d8d87054e33340f0800905bd065e15e802c830303bc06081e514f905e60bc82fb146505ee4c4898b085505065ae8b710b6a2da206cc2eb015a01e2001c4f700060362098c3430d29048603e810b05c9047603e825300f50446253851a80f701f41e0807b02f5043608b81190012329a085cc8f000e39da07fc5450475019600d806481d700a40cb40cf823a28d2001c5770005) (ReplayFast.packedGroup 6 0x21f2002c0891926045c08c8025000a11ac03f8129025e04c2030c3dd07c6202a02fc1c50205005e07a801680b3325c02c402f83e600ba02dc245024d01261f880f3003a35842bb85b100d207c40a5401d80921a8c0f9801d158900be384826f005e1c02024c1f5032900ce0dd80330326016c3ad402180421b4a019c0330181011e0d8861b007a08945518061154a2a446a383510002285c54a84f9154e017c02481a11532323423784a100ce2a7c53f81e7151a06fc0a980ab13c900f60d88193030a30d45df800118ae018c01e84b9008d018e0c98c3509f231140d8800118ae06145df8c8d022e11bc250806718a2303c0f38c25037e054c50a8079170d018630d81b1044a2a8c2a184eb1522000427c8aa71532124c161805f02660124646846f0942019c54f8a7f095e04240f3856d151a131423481630b0a191c09189e4809300f4024405f822e3b44024c4b902890086087818f03222a240f181a28037006c0108009043d00ae00d8021001200ac024826701da037c122816c809300ac00d802100120aec2eb80ed01be0122015c0df00360084004802b01da012600d82450d56099a015c0f301f61d2c0f6801d9a2e064c567401b8042002400e801b0056012202dc05b03e607945e6405b95e6079c573402b857613e400080df005603c4017826f03e61bfc56b404980120084024822514e5012600e801b09f200840154033806629f40f28a8a806707cc0f68a748057099407082a0803b0024000802104ce037c00e8245028a099c004802101be038400e824d01a600ac0c9800109f20efc090806500da115416b8c748057099c004802101be000427c801d048a09040dd81bf011200cc0dd813302ca054c02f802b00b6284c6278b851886012461d405f962e2c4458789eb15aa0bd40fb405b805607b45ff8c0716f62fe450180498336016a019cbe715e207b45e5401d84ce13e40008113006609bc0248b91003a070c037872703e608fc5e881bf00be27f4146806101b5007627c8b910002099c019826f039606341698ad70c8e07b40f98625171203c40df805f13e2027400e8c89021a2e4c0fc8124803b06fc4f884f91722125c09981651726160c00e4049800200cc13784f914de293c50e8a6b0a1a07b40f98a6301e208fc0df805f14d2277452381a505ba0184536403389f2000401780490dfe061c3958a97154208fc01981f3152603c40cc81bf13c6017c525813b00b62a74030c1651911017e100815302190126000802f09f229743848a1b03da07cc52880f1047e06fc0248c89021a0804045404982ca054c045402f830a064c017402180120124133802101a603846cb8c991c2a032c643404985760842010c5190636002413380d301be0384024806100c6008402f8ca3110a1224252844d00d60924096807b066202045178b4516462d0403882f10d1102060fa824680f7037c03d818f030607d450d407b81be00c400480a900f6286451c8a3d075a0bc4167854d0c9a23fc2c1867b037a119a03dc18515862cc459683ad0a9a04d417887951556245404b830280d700840b6873503d607b412e40638012099c06980e10092037c122816d00c61d440c7815480c7099c06f800901a603841268c7500c3099c0cf82451361012628c80630946350c44284f7033d002615e80df01c201ec03580610012004612f8d4280130af406f80e100f601ac030808104ce034c0478cf9001210ac008804880130af4070807b01be01ac030826701a6107c6518519061e0cb41978081011e177c2e58008802335dc0e64009857a0f3401a80e703be024c008800907f60c0a047c5df0a32230c13380d3006a0914124815f0592023c20f832f09ea0cb41878ca3110a0b0429b80e702c200a4049854506ee22ca047c42b02f607d44ba406184ce034c1e8841b083a05ec4bb806103ea275a035c08100f6146415e80e104ce034c25384f9000e09dc44280a700d5020615e808080f70af403d808181ea073203dc08100f60af4070826701be051c12289b1006a018c405404b8096010a040c4f9057a002c03d833d014e040a03dc2bd01c2037c040808f010e14640328267163a02fc42283fd059601ea047c08705fe005444c81671135020628c8065057a099c06f80a3163a031c27c807b96da051c122808e80e70af4133401d85ea12c400e84c880df2ccc5d8802f977a00bc06f8ae0805f13e45da849703e607b45d58ba1037e27dc0178c89021a2ee40fc8201091a2ddc32384b1027e1894706402f805e04cc0b2815302ba2ee45bb8b9505ea12c402d801d036e131a035c44f020501a6064813880c7107c1e580750951018625185df033a165202fc9910356060c0c2894480af22942f389bb1372015c6fd80e3101601ea02bc24503b6093c1064055848209140b74053899e081a026c1150099014667085be809b2da4590813f13dd012e0a2818d18ae011e60781ed1639010e5d28ae503da2f0a01dc4431a3900a65b78bc103122a92012c5e700c603c40128afd02850096012804b01e2179c014803b031a2dd40a8811908d632540348ab0807729240a8811900ae045a014c025009600a4161848b0bce0414258804719de00ec09281f9009a294c27681a502ea2a04541851d008629d2026c0250096011c09f82f50052380c2d2404b8bce012c0c684f9174d)))) (q (q (ReplayFast.packedGroup 5 0xcc007801912c62a340178a43019e07c40f781e300062a9c5158281015a02bc6408dc9063200341084039837e00e401980df1456258c0078a4300b607d45538573015e01440a3403f801e082a01cc00f057206fc1054033805e003c10582bd0065007e6e4801f05cd00de01f849f003e3722019c02f001e051c10582ef0072071c0b4803704be128c1288095006500de017800f041600e40e3815b02d2051c02385550052010c11e803703122c840a081a90f61011e017800f028e082c1778039008e05a4024801105f10126017800f041600e40a3804702d20842023c2bd038d010e017800f0416051c15e816b0aba072201cc02f001e02841054037801e2cdc0278bc302be02b40f88baf006e332c05c81c0805f2bf401c802b9cee0082013c703145500960f98bd48043003c0238be905a229ca00ec043028a061407e400f80420c5400e80211c0a386427b8267048a09340158cb300ea350c222855d0abe018402a8c8f021635241e883e1001e00940a489b0804b002c2e4803d00be08ba010c02100ce073c03e8021049a092c12282db004e0a540bf8da7004a038402a402180e60076010801d005e012427b8267196601d4126844500a901260108001043d00be010800105c5008600e802b04cd007618a801c803f006402e83fd00a5007600e826518fa007c15d85c300d20124046401f8576007c000826518fa31ec2f686870ae602bc062840309fe01dc0a581ef0dc20aba00fc00104ca008434080dd003d007600e82651cfa05f200ec0df057600bc00e80f280d33bd4017406784ca00aa01ec22b004500ae06f80670112042c0348245007a03f403581c5005501ae0338245021601a401e80fd000e002c0708171101501a6122814480cf091405d405b94fe290c0f48a2a807f127c17383cc804b26bc4c481e912e9008e13281c904ca034c2d385b30a7e008c10e80250aba034411e814f0b920f441eb83fd01ae00fc43e85950636111423b857100b2383c0484025828e0384012402384ca071c07a85cb0362169c10c80df01c2029c034806b04ca016c63f803b0046031c04388450d0a019a02dc98b1312016a035c0d30226051c122824d048201f403089b1006a10ac10b80a5079501a613281c70142029c04d80e101be086407a81b10b4e14146ee855d029e15540228115002a35442bd85e30d42190c1588ede808b08dc4c58aad16ce27bc5b7880b008a2cda02dc80b028d00ce06f849e805f0004019805b000203c4017871280cf019c3338c611059019e66b80670a1a20a2033c433017e3bbc48140658b12354200ac0b5017e21b400a88a880c7111428c402580c2) (ReplayFast.packedGroup 4 0x99400481c70266004c00282950162034c007800b06323bc403a8cb31a8634444d88571063604b464b855d01d2021401882c501fe00a2005c00f028d002600980050b2202c4132800f0012324c011822f0252127c5ae8baf0632062c02b4009838a0022002c017000a003c00a820b094e02c400882490056385416680d304ca003400580e10036040c643851b0ace38946cd4015800a141400980b104ca0034005801b020615740e28ddd002a00d41e6812b009900160588265001e00640a38021003a20ac11f800b0036040c0e2810d000a008c11a401d8042003c0a3826501ea071c0ae80b303e62f0c62b818d154d004e05880d3001e0e9422180131a060efc1e884f9006a092400e401388860e9405880d304ca0034007801b00260194718858b07660bbc01f81470aba321c2af8d1100b200dc1628029049200f4140805b01d208bc0f48159166e27bc59082f70b1d004e221801b0a7e0994006801309f200ec16580011cf202f40a8815d07ae20ac109814d14162dfc60e80eb1841004e22180d300360e94006800f007e051c2aa8dc91b8e157c140857103d2098c0098044803b01640a34019801e012a008c00f0039000e00180411b810036017803300722a344b1800d001e290c0f881e3154e29fc0a3825f0946007c008400d8072)) (q (ReplayFast.packedGroup 3 0x31e4000815d04122a32006c18517d5002e0048af5030a009a004c005001e2ebc0f981f103ce2b9459b86fd1749001e133800581be00140078ae5000e2b4c0c48a2a800f002400280d3001a003c27c882b01be2b944f68b131632123c5158977000e06340388b1d0106129c58a855f00c62212004c03f00122bdc0104009800a003c572862d15e900160028009000200fa004c013000a16442d980b104ca003c00481c70266002c27c8d85078e20ac0ae8011002a005c29f8019013e0bd418d846710ee19e4059864903ca082422c8c0e8033003450581e5140d005e13281cc802b30740f28c00802330840f28c088017) (q (ReplayFast.packedGroup 2 0x1c0008219057208840014001800e001415e8000800b001415e8006800b0014007802115ee00240068bc280130014004800b030a0092002c013000a001c00a82b90007008401580031bb900560028aa701be009a009c005000e2a9c01f8a43057207c45464005800a001c008c2bd007d00160028dab1926) (ReplayFast.packedGroup 0 0x1680070022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18700 : (runProg 6 (evenMask 217) (s18700,get4 s18700 0) p18700).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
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
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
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
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h26 h62 h64 h70 h76 h78 h80 h87 h90 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u30 := (R u62 (R u26 (R u22 Z1537 22) 26) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s18700 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4978 u12 12) u76 76) u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1388,Z6834,Z1388,Z1388⟩,⟨(R u107 Z2274 107),(R (R Z7717 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3263⟩,⟨⟨Z300,Z5253,Z300,Z300⟩,⟨Z1584,(R (R Z6992 u30 30) u70 70),Z1584,Z1584⟩,(R u113 Z2517 113),Z3826⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z5776,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1885,(R Z7248 u30 30),Z1885,Z1885⟩,(R u113 Z2726 113),Z4220⟩,⟨⟨(R Z1093 u86 86),(R Z6316 u30 30),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2078,(R Z7536 u30 30),Z2078,Z2078⟩,(R u62 Z2958 62),Z4728⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5008 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1420,(R Z6907 u70 70),Z1420,Z1420⟩,⟨(R u109 Z2323 109),(R (R Z7762 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3498⟩,⟨⟨(R u80 Z396 80),Z5294,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R Z1622 u87 87),(R Z7032 u70 70),(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R u113 Z2552 113),Z3879⟩,⟨⟨Z941,Z5829,Z941,Z941⟩,⟨Z1955,(R (R Z7410 u64 64) u128 128),Z1955,Z1955⟩,Z2795,(R Z4392 u87 87)⟩,⟨⟨Z1156,(R (R Z6490 u64 64) u128 128),Z1156,Z1156⟩,⟨Z2101,Z7584,Z2101,Z2101⟩,(R u107 Z3028 107),(R Z4773 u8 8)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5028 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1494,(R Z6944 u70 70),Z1494,Z1494⟩,⟨(R u109 Z2360 109),(R (R Z7826 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3618⟩,⟨⟨(R u107 Z556 107),(R Z5547 u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1673 u128 128),(R (R Z7151 u64 64) u128 128),(R Z1673 u128 128),(R Z1673 u128 128)⟩,Z2645,(R Z4032 u8 8)⟩,⟨⟨Z1000,(R Z6034 u70 70),Z1000,Z1000⟩,⟨(R Z1994 u70 70),Z7427,(R Z1994 u70 70),(R Z1994 u70 70)⟩,Z2841,Z4544⟩,⟨⟨Z1219,(R Z6594 u30 30),Z1219,Z1219⟩,⟨(R u43 Z2212 43),(R (R Z7631 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3099 u128 128),(R Z4867 u8 8)⟩⟩,⟨⟨⟨Z174,(R (R Z5047 u12 12) u76 76),Z174,Z174⟩,⟨Z1517,(R (R (R Z6970 u64 64) u70 70) u128 128),Z1517,Z1517⟩,(R (R Z2460 u16 16) u64 64),Z3733⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z5712,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1781,Z7223,Z1781,Z1781⟩,Z2674,(R (R Z4096 u12 12) u76 76)⟩,⟨⟨Z1028,(R (R (R Z6098 u64 64) u70 70) u128 128),Z1028,Z1028⟩,⟨Z2046,(R Z7459 u30 30),Z2046,Z2046⟩,Z2885,Z4624⟩,⟨⟨(R Z1305 u90 90),(R Z6721 u70 70),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2236 107),Z7669,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R u62 Z3179 62) u64 64),(R (R Z4933 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4994 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1395,Z6844,Z1395,Z1395⟩,⟨(R u45 Z2301 45),(R (R Z7726 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3352⟩,⟨⟨(R Z323 u8 8),Z5269,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1589,(R Z6997 u70 70),Z1589,Z1589⟩,Z2522,Z3854⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5782,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1889,(R Z7261 u30 30),Z1889,Z1889⟩,(R u62 (R u22 Z2749 22) 62),Z4236⟩,⟨⟨(R u22 Z1101 22),(R (R Z6346 u64 64) u128 128),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2082,Z7567,Z2082,Z2082⟩,Z2975,(R (R (R Z4739 u8 8) u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5013 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1446,(R Z6915 u70 70),Z1446,Z1446⟩,⟨(R u109 Z2327 109),(R Z7772 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3506⟩,⟨⟨(R Z402 u70 70),Z5376,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R (R Z1647 u30 30) u64 64),Z7049,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u113 Z2556 113),Z3884⟩,⟨⟨Z982,Z5847,Z982,Z982⟩,⟨Z1964,(R Z7414 u30 30),Z1964,Z1964⟩,Z2808,(R Z4418 u87 87)⟩,⟨⟨Z1161,Z6514,Z1161,Z1161⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7592,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3037 107),(R (R Z4785 u8 8) u87 87)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5032 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1499,(R Z6949 u70 70),Z1499,Z1499⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7836 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3633⟩,⟨⟨Z618,(R Z5563 u87 87),Z618,Z618⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7192,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2652,(R Z4048 u8 8)⟩,⟨⟨Z1005,(R Z6046 u70 70),Z1005,Z1005⟩,⟨Z2017,Z7432,Z2017,Z2017⟩,Z2852,Z4568⟩,⟨⟨(R (R Z1249 u86 86) u87 87),Z6638,(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u43 Z2222 43),Z7638,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3103 u128 128),(R Z4875 u8 8)⟩⟩,⟨⟨⟨(R Z192 u76 76),(R (R Z5053 u12 12) u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1572,(R Z6974 u70 70),Z1572,Z1572⟩,(R u49 Z2505 49),Z3760⟩,⟨⟨(R Z746 u16 16),Z5746,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1827 107),Z7228,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2678,(R (R Z4104 u12 12) u76 76)⟩,⟨⟨Z1032,Z6186,Z1032,Z1032⟩,⟨Z2050,(R (R Z7482 u64 64) u128 128),Z2050,Z2050⟩,(R Z2891 u128 128),Z4640⟩,⟨⟨(R u26 Z1315 26),Z6752,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2241 107),(R (R Z7684 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R Z4942 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4998 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1409,(R (R Z6877 u64 64) u128 128),Z1409,Z1409⟩,⟨(R u45 Z2312 45),(R (R Z7732 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3373⟩,⟨⟨(R Z350 u87 87),Z5280,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1599,(R (R (R (R Z7008 u30 30) u64 64) u70 70) u128 128),Z1599,Z1599⟩,(R u49 Z2526 49),Z3861⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5798,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1924 109),Z7274,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2772,Z4244⟩,⟨⟨(R u22 Z1108 22),(R (R Z6446 u64 64) u128 128),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2088,Z7571,Z2088,Z2088⟩,(R (R Z2995 u90 90) u126 126),(R (R (R Z4743 u8 8) u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5017 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1461 u90 90),(R Z6935 u70 70),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u45 Z2331 45),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3589⟩,⟨⟨Z459,(R Z5521 u87 87),Z459,Z459⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z7097,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u49 Z2579 49),(R Z3984 u8 8)⟩,⟨⟨(R Z988 u87 87),(R Z5954 u70 70),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1980,Z7418,Z1980,Z1980⟩,Z2821,Z4484⟩,⟨⟨Z1201,(R (R Z6532 u64 64) u128 128),Z1201,Z1201⟩,⟨Z2178,(R Z7601 u30 30),Z2178,Z2178⟩,(R u107 Z3045 107),(R (R Z4823 u8 8) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5037 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1505,(R Z6960 u70 70),Z1505,Z1505⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7845 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3656⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5585 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1755,Z7200,Z1755,Z1755⟩,Z2661,(R (R Z4074 u12 12) u76 76)⟩,⟨⟨Z1016,(R Z6058 u70 70),Z1016,Z1016⟩,⟨Z2022,Z7440,Z2022,Z2022⟩,Z2867,Z4588⟩,⟨⟨Z1254,(R (R Z6698 u64 64) u128 128),Z1254,Z1254⟩,⟨(R u107 Z2227 107),Z7648,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u62 (R u45 Z3115 45) 62),(R Z4882 u8 8)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5223 u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1576,(R Z6980 u70 70),Z1576,Z1576⟩,(R u113 Z2509 113),Z3764⟩,⟨⟨(R u80 Z758 80),Z5757,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1849,Z7234,Z1849,Z1849⟩,(R u113 Z2708 113),(R (R Z4112 u12 12) u76 76)⟩,⟨⟨Z1040,Z6216,Z1040,Z1040⟩,⟨Z2055,(R (R Z7488 u64 64) u128 128),Z2055,Z2055⟩,(R u113 Z2924 113),Z4684⟩,⟨⟨(R u26 Z1322 26),Z6806,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2245 43),Z7695,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3235 u64 64),(R (R Z4949 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5004 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1413,(R Z6902 u70 70),Z1413,Z1413⟩,⟨(R u109 Z2316 109),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3460⟩,⟨⟨Z385,Z5288,Z385,Z385⟩,⟨Z1611,(R (R (R Z7021 u64 64) u70 70) u128 128),Z1611,Z1611⟩,(R u49 Z2532 49),Z3873⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z5819,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1939,(R (R Z7286 u64 64) u128 128),Z1939,Z1939⟩,(R (R Z2784 u86 86) u126 126),(R Z4380 u87 87)⟩,⟨⟨Z1150,Z6456,Z1150,Z1150⟩,⟨Z2093,(R (R Z7577 u64 64) u128 128),Z2093,Z2093⟩,Z2999,(R (R (R Z4747 u8 8) u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5022 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1477,(R Z6939 u70 70),Z1477,Z1477⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3613⟩,⟨⟨Z512,(R Z5532 u87 87),Z512,Z512⟩,⟨Z1662,Z7124,Z1662,Z1662⟩,(R u113 Z2613 113),(R Z4008 u8 8)⟩,⟨⟨Z994,Z5986,Z994,Z994⟩,⟨Z1990,Z7423,Z1990,Z1990⟩,(R Z2835 u87 87),Z4524⟩,⟨⟨Z1206,Z6554,Z1206,Z1206⟩,⟨Z2202,Z7623,Z2202,Z2202⟩,(R Z3074 u64 64),(R Z4858 u8 8)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z5042 u12 12) u76 76),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1513,(R Z6964 u70 70),Z1513,Z1513⟩,(R Z2456 u64 64),Z3707⟩,⟨⟨(R u109 Z664 109),Z5672,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1774,Z7216,Z1774,Z1774⟩,Z2669,(R (R Z4082 u12 12) u76 76)⟩,⟨⟨Z1020,(R Z6072 u70 70),Z1020,Z1020⟩,⟨Z2035,Z7449,Z2035,Z2035⟩,Z2876,Z4604⟩,⟨⟨Z1293,(R Z6714 u70 70),Z1293,Z1293⟩,⟨(R u107 Z2232 107),(R Z7656 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 Z3147 109),(R Z4895 u8 8)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5230 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1580,(R Z6987 u70 70),Z1580,Z1580⟩,(R u113 Z2513 113),Z3794⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z5767,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1858,(R Z7239 u30 30),Z1858,Z1858⟩,(R u113 Z2718 113),(R Z4200 u87 87)⟩,⟨⟨Z1068,Z6300,Z1068,Z1068⟩,⟨Z2063,Z7508,Z2063,Z2063⟩,Z2942,Z4700⟩,⟨⟨Z1360,(R (R Z6817 u64 64) u128 128),Z1360,Z1360⟩,⟨(R u107 Z2269 107),Z7708,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3258 u128 128),(R (R (R Z4973 u12 12) u76 76) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4991 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1390,Z6835,Z1390,Z1390⟩,⟨(R u107 Z2276 107),Z7718,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3322⟩,⟨⟨Z315,Z5257,Z315,Z315⟩,⟨Z1586,(R Z6993 u70 70),Z1586,Z1586⟩,(R u113 Z2518 113),Z3829⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z5778,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1886,Z7253,Z1886,Z1886⟩,Z2731,Z4224⟩,⟨⟨(R u22 Z1096 22),Z6334,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2079,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2079,Z2079⟩,(R u62 (R u26 Z2959 26) 62),(R (R (R Z4734 u8 8) u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z5009 u12 12) u76 76),Z35,Z35⟩,⟨(R u26 Z1424 26),(R Z6910 u70 70),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 Z2324 109),Z7764,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3500⟩,⟨⟨(R u80 Z397 80),Z5303,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1623 u87 87),(R (R (R Z7033 u64 64) u70 70) u128 128),(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u113 Z2553 113),Z3880⟩,⟨⟨Z959,Z5831,Z959,Z959⟩,⟨Z1956,Z7411,Z1956,Z1956⟩,Z2796,(R Z4400 u87 87)⟩,⟨⟨Z1158,(R (R Z6492 u64 64) u128 128),Z1158,Z1158⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7586,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 Z3031 107),(R Z4774 u8 8)⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R Z5029 u12 12) u76 76),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1496,(R (R (R Z6945 u64 64) u70 70) u128 128),Z1496,Z1496⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7828,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3619⟩,⟨⟨(R u107 Z557 107),(R Z5550 u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7189,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2649,(R Z4034 u8 8)⟩,⟨⟨Z1001,(R Z6036 u70 70),Z1001,Z1001⟩,⟨(R Z1995 u70 70),Z7428,(R Z1995 u70 70),(R Z1995 u70 70)⟩,Z2844,Z4550⟩,⟨⟨Z1245,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1245,Z1245⟩,⟨(R u43 Z2213 43),(R (R Z7632 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3100 u128 128),(R Z4868 u8 8)⟩⟩,⟨⟨⟨Z186,(R (R Z5048 u12 12) u76 76),Z186,Z186⟩,⟨Z1518,(R Z6971 u70 70),Z1518,Z1518⟩,(R u80 Z2479 80),Z3756⟩,⟨⟨(R u78 Z716 78),Z5731,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u43 Z1789 43),Z7225,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2675,(R (R Z4098 u12 12) u76 76)⟩,⟨⟨Z1029,(R (R (R Z6100 u64 64) u70 70) u128 128),Z1029,Z1029⟩,⟨Z2047,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2047,Z2047⟩,(R Z2887 u128 128),Z4628⟩,⟨⟨(R u26 Z1309 26),(R Z6727 u70 70),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u107 Z2237 107),Z7676,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R Z4936 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4995 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1403,(R (R Z6847 u64 64) u128 128),Z1403,Z1403⟩,⟨(R u45 Z2309 45),Z7727,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3357⟩,⟨⟨Z335,Z5272,Z335,Z335⟩,⟨Z1590,(R Z6999 u70 70),Z1590,Z1590⟩,(R u49 Z2523 49),Z3858⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5789,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1890,(R Z7263 u30 30),Z1890,Z1890⟩,(R u22 Z2750 22),Z4238⟩,⟨⟨(R u22 Z1102 22),(R (R Z6348 u64 64) u128 128),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2083,Z7568,Z2083,Z2083⟩,Z2986,(R (R (R Z4740 u8 8) u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5014 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1448,(R (R (R Z6916 u64 64) u70 70) u128 128),Z1448,Z1448⟩,⟨(R u109 Z2328 109),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3524⟩,⟨⟨(R u1 Z414 1),Z5377,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z7069,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u113 Z2557 113),Z3885⟩,⟨⟨(R Z983 u87 87),Z5857,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1970,Z7415,Z1970,Z1970⟩,Z2815,(R Z4420 u87 87)⟩,⟨⟨Z1164,Z6518,Z1164,Z1164⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7593,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3041 107),(R Z4792 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5033 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1500,(R Z6955 u70 70),Z1500,Z1500⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7839 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3635⟩,⟨⟨(R u45 Z634 45),(R Z5578 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1731,(R Z7193 u30 30),Z1731,Z1731⟩,Z2653,(R (R Z4054 u12 12) u76 76)⟩,⟨⟨Z1006,(R Z6052 u70 70),Z1006,Z1006⟩,⟨Z2018,(R (R Z7433 u64 64) u128 128),Z2018,Z2018⟩,Z2856,Z4572⟩,⟨⟨(R (R Z1250 u86 86) u87 87),(R (R Z6650 u64 64) u128 128),(R (R Z1250 u86 86) u87 87),(R (R Z1250 u86 86) u87 87)⟩,⟨(R u43 Z2223 43),Z7639,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3104 u128 128),(R Z4876 u8 8)⟩⟩,⟨⟨⟨(R Z193 u76 76),(R (R Z5055 u12 12) u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1573,(R Z6975 u70 70),Z1573,Z1573⟩,(R u113 Z2506 113),Z3761⟩,⟨⟨(R Z747 u16 16),Z5747,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1828 107),Z7231,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2682 49),(R (R Z4106 u12 12) u76 76)⟩,⟨⟨Z1034,Z6206,Z1034,Z1034⟩,⟨Z2051,Z7484,Z2051,Z2051⟩,Z2893,Z4648⟩,⟨⟨(R u26 Z1316 26),Z6760,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2242,(R (R Z7687 u64 64) u128 128),Z2242,Z2242⟩,Z3211,(R (R Z4943 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4999 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1410,Z6879,Z1410,Z1410⟩,⟨(R u109 Z2313 109),(R Z7733 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3375⟩,⟨⟨(R Z351 u87 87),Z5281,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1602,(R Z7012 u70 70),Z1602,Z1602⟩,(R u49 Z2527 49),Z3863⟩,⟨⟨Z883,Z5802,Z883,Z883⟩,⟨(R u109 Z1925 109),(R (R Z7277 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2781 u126 126),Z4252⟩,⟨⟨(R u22 Z1111 22),(R (R Z6448 u64 64) u128 128),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2089,Z7573,Z2089,Z2089⟩,(R Z2996 u90 90),(R (R (R Z4744 u8 8) u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5018 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1462 u76 76) u90 90),(R Z6936 u70 70),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7792 u30 30),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3591⟩,⟨⟨(R u78 Z492 78),(R Z5522 u87 87),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u80 Z1654 80),Z7099,(R u80 Z1654 80),(R u80 Z1654 80)⟩,(R u49 Z2588 49),(R (R Z3994 u8 8) u87 87)⟩,⟨⟨Z989,(R Z5956 u70 70),Z989,Z989⟩,⟨Z1981,Z7419,Z1981,Z1981⟩,Z2827,Z4492⟩,⟨⟨(R u22 Z1202 22),(R Z6534 u30 30),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2195,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2195,Z2195⟩,Z3052,(R Z4849 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5038 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1506,(R Z6961 u70 70),Z1506,Z1506⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7848 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3672⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5653,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1756,(R (R Z7201 u64 64) u128 128),Z1756,Z1756⟩,Z2663,(R (R Z4076 u12 12) u76 76)⟩,⟨⟨Z1017,(R Z6062 u70 70),Z1017,Z1017⟩,⟨Z2025,Z7442,Z2025,Z2025⟩,Z2869,Z4589⟩,⟨⟨(R u26 Z1255 26),(R (R Z6700 u64 64) u128 128),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2228 107),Z7650,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u45 Z3121 45),(R Z4885 u8 8)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5224 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1577,(R (R (R Z6981 u64 64) u70 70) u128 128),Z1577,Z1577⟩,(R u113 Z2510 113),Z3765⟩,⟨⟨Z776,Z5763,Z776,Z776⟩,⟨Z1850,Z7236,Z1850,Z1850⟩,(R u113 Z2712 113),(R (R Z4118 u12 12) u76 76)⟩,⟨⟨(R u22 Z1044 22),Z6218,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z2057,Z7489,Z2057,Z2057⟩,(R u113 Z2928 113),Z4690⟩,⟨⟨(R u26 Z1323 26),Z6807,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2247 43),(R (R Z7696 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3236 u64 64),(R (R (R Z4967 u12 12) u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5005 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z1414 26),(R Z6904 u70 70),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u109 Z2319 109),Z7750,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3462⟩,⟨⟨(R u80 Z387 80),Z5289,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1614,(R (R (R Z7026 u64 64) u70 70) u128 128),Z1614,Z1614⟩,(R u113 Z2549 113),Z3874⟩,⟨⟨(R Z932 u86 86),Z5820,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1943,Z7288,Z1943,Z1943⟩,(R (R Z2785 u86 86) u126 126),(R Z4382 u87 87)⟩,⟨⟨Z1153,(R Z6458 u30 30),Z1153,Z1153⟩,⟨Z2094,Z7578,Z2094,Z2094⟩,(R u43 Z3005 43),(R (R (R Z4748 u8 8) u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5024 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1489 u30 30),(R Z6940 u70 70),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2356 109),Z7813,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3614⟩,⟨⟨(R u43 Z531 43),(R Z5537 u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u80 Z1663 80),(R (R Z7136 u64 64) u128 128),(R u80 Z1663 80),(R u80 Z1663 80)⟩,(R u113 Z2614 113),(R Z4012 u8 8)⟩,⟨⟨Z995,Z5988,Z995,Z995⟩,⟨(R Z1991 u70 70),Z7424,(R Z1991 u70 70),(R Z1991 u70 70)⟩,(R Z2836 u87 87),Z4532⟩,⟨⟨Z1210,Z6556,Z1210,Z1210⟩,⟨Z2203,(R (R Z7626 u64 64) u128 128),Z2203,Z2203⟩,(R Z3075 u64 64),(R Z4859 u8 8)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5043 u12 12) u76 76),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1514,(R Z6966 u70 70),Z1514,Z1514⟩,(R Z2457 u16 16),Z3708⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z5682,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1778,Z7217,Z1778,Z1778⟩,Z2671,(R (R Z4084 u12 12) u76 76)⟩,⟨⟨Z1021,(R Z6074 u70 70),Z1021,Z1021⟩,⟨Z2038,Z7451,Z2038,Z2038⟩,Z2878,Z4608⟩,⟨⟨(R Z1301 u90 90),(R Z6718 u70 70),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2233 107),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3150 109),(R Z4897 u8 8)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5234 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1581,(R Z6988 u70 70),Z1581,Z1581⟩,(R u113 Z2514 113),Z3799⟩,⟨⟨(R u80 Z811 80),Z5769,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1875,Z7244,Z1875,Z1875⟩,(R u113 Z2719 113),Z4210⟩,⟨⟨(R (R Z1089 u86 86) u87 87),Z6302,(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z2066,Z7518,Z2066,Z2066⟩,Z2946,Z4708⟩,⟨⟨Z1362,Z6818,Z1362,Z1362⟩,⟨(R u107 Z2270 107),Z7712,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3260 u128 128),(R (R (R Z4974 u12 12) u76 76) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4992 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1391,Z6836,Z1391,Z1391⟩,⟨(R u45 Z2299 45),(R (R Z7722 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3325⟩,⟨⟨Z318,Z5258,Z318,Z318⟩,⟨Z1587,(R Z6994 u70 70),Z1587,Z1587⟩,(R u113 Z2519 113),Z3830⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5779,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1887,Z7255,Z1887,Z1887⟩,Z2734,Z4230⟩,⟨⟨(R u22 Z1098 22),Z6336,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2080,Z7562,Z2080,Z2080⟩,(R u26 Z2962 26),(R (R (R Z4735 u8 8) u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5011 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z1426 26),(R Z6912 u70 70),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u109 Z2325 109),(R (R Z7765 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3501⟩,⟨⟨Z398,Z5306,Z398,Z398⟩,⟨Z1625,(R (R (R Z7035 u64 64) u70 70) u128 128),Z1625,Z1625⟩,(R u113 Z2554 113),Z3881⟩,⟨⟨Z960,Z5832,Z960,Z960⟩,⟨Z1959,Z7412,Z1959,Z1959⟩,Z2797,(R Z4408 u87 87)⟩,⟨⟨Z1159,(R Z6498 u30 30),Z1159,Z1159⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7587 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3033 107),(R Z4779 u8 8)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5030 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1497,(R Z6946 u70 70),Z1497,Z1497⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7829 u64 64) u128 128),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3620⟩,⟨⟨(R u107 Z558 107),(R Z5558 u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7190,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2650,(R Z4036 u8 8)⟩,⟨⟨Z1003,(R Z6042 u70 70),Z1003,Z1003⟩,⟨Z1996,Z7429,Z1996,Z1996⟩,Z2846,Z4556⟩,⟨⟨Z1246,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1246,Z1246⟩,⟨(R u43 Z2214 43),Z7633,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3101 u128 128),(R Z4869 u8 8)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5050 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u78 Z1548 78),(R Z6972 u70 70),(R u78 Z1548 78),(R u78 Z1548 78)⟩,(R Z2482 u128 128),Z3758⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z5743,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u107 Z1815 107),(R (R Z7226 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2676,(R (R Z4100 u12 12) u76 76)⟩,⟨⟨Z1030,Z6174,Z1030,Z1030⟩,⟨Z2048,(R (R Z7473 u64 64) u128 128),Z2048,Z2048⟩,Z2889,Z4632⟩,⟨⟨(R u26 Z1310 26),(R (R (R Z6730 u64 64) u70 70) u128 128),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2238 107),Z7678,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R Z4940 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4996 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1407,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1407,Z1407⟩,⟨(R u45 Z2310 45),Z7728,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3359⟩,⟨⟨(R Z347 u87 87),Z5276,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1591,(R (R (R Z7000 u64 64) u70 70) u128 128),Z1591,Z1591⟩,(R u49 Z2524 49),Z3859⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5792,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1892 45),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u62 (R u22 Z2754 22) 62),Z4240⟩,⟨⟨(R u22 Z1105 22),Z6386,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2085,(R Z7569 u30 30),Z2085,Z2085⟩,(R Z2993 u126 126),(R (R (R Z4741 u8 8) u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5015 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1457,(R Z6933 u70 70),Z1457,Z1457⟩,⟨Z2329,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2329,Z2329⟩,Z3570⟩,⟨⟨(R u65 Z440 65),Z5382,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z7081 u64 64) u128 128),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2558 113),(R (R (R Z3974 u8 8) u12 12) u76 76)⟩,⟨⟨(R Z984 u87 87),Z5865,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1972,Z7416,Z1972,Z1972⟩,Z2818,Z4470⟩,⟨⟨Z1165,Z6520,Z1165,Z1165⟩,⟨Z2175,Z7595,Z2175,Z2175⟩,(R u107 Z3042 107),(R (R Z4816 u8 8) u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5035 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1501,(R (R (R Z6958 u64 64) u70 70) u128 128),Z1501,Z1501⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7842 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3639⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5580 u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1742,Z7195,Z1742,Z1742⟩,Z2654,(R (R Z4056 u12 12) u76 76)⟩,⟨⟨Z1008,(R Z6054 u70 70),Z1008,Z1008⟩,⟨Z2020,Z7434,Z2020,Z2020⟩,Z2859,Z4576⟩,⟨⟨(R (R Z1251 u86 86) u87 87),Z6674,(R (R Z1251 u86 86) u87 87),(R (R Z1251 u86 86) u87 87)⟩,⟨(R u43 Z2224 43),Z7641,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3105,(R Z4878 u8 8)⟩⟩,⟨⟨⟨Z194,Z5202,Z194,Z194⟩,⟨Z1574,(R Z6977 u70 70),Z1574,Z1574⟩,(R u113 Z2507 113),Z3762⟩,⟨⟨(R Z748 u16 16),Z5754,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1833,Z7232,Z1833,Z1833⟩,(R u49 Z2688 49),(R (R Z4108 u12 12) u76 76)⟩,⟨⟨Z1035,Z6208,Z1035,Z1035⟩,⟨Z2052,(R (R Z7485 u64 64) u128 128),Z2052,Z2052⟩,(R u49 Z2902 49),Z4676⟩,⟨⟨(R u26 Z1317 26),(R (R Z6763 u64 64) u128 128),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2243 43),(R Z7688 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3232 u64 64),(R (R Z4947 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5002 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1411,(R (R Z6880 u64 64) u128 128),Z1411,Z1411⟩,⟨(R u109 Z2314 109),(R Z7737 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3382⟩,⟨⟨(R Z352 u87 87),Z5284,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1605,(R (R (R Z7015 u64 64) u70 70) u128 128),Z1605,Z1605⟩,(R u49 Z2528 49),Z3866⟩,⟨⟨(R u26 (R u22 Z894 22) 26),Z5803,(R u26 (R u22 Z894 22) 26),(R u26 (R u22 Z894 22) 26)⟩,⟨(R u109 Z1930 109),(R (R Z7282 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R (R Z2782 u86 86) u126 126),(R Z4374 u87 87)⟩,⟨⟨(R u22 Z1114 22),Z6452,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2091,Z7574,Z2091,Z2091⟩,(R (R Z2997 u90 90) u126 126),(R (R (R Z4745 u8 8) u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5020 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1465 u76 76) u90 90),(R (R Z6937 u30 30) u70 70),(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u45 Z2334 45),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3595⟩,⟨⟨(R u78 Z503 78),(R Z5527 u87 87),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1656,(R (R Z7117 u64 64) u128 128),Z1656,Z1656⟩,(R u113 Z2602 113),(R (R Z3996 u8 8) u87 87)⟩,⟨⟨Z990,Z5962,Z990,Z990⟩,⟨Z1983,Z7421,Z1983,Z1983⟩,Z2830,Z4512⟩,⟨⟨(R u22 Z1203 22),Z6542,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2200,Z7614,Z2200,Z2200⟩,Z3067,(R Z4854 u8 8)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5039 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1507,(R (R Z6962 u30 30) u70 70),Z1507,Z1507⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7850 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3680⟩,⟨⟨(R u109 Z657 109),Z5667,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1768,Z7211,Z1768,Z1768⟩,Z2665,(R (R Z4078 u12 12) u76 76)⟩,⟨⟨Z1018,(R Z6064 u70 70),Z1018,Z1018⟩,⟨Z2026,(R (R Z7443 u64 64) u128 128),Z2026,Z2026⟩,Z2870,Z4592⟩,⟨⟨(R u26 Z1257 26),(R (R Z6710 u64 64) u128 128),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R u107 Z2229 107),(R (R Z7651 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 Z3143 109),(R Z4891 u8 8)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5225 u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1578,(R Z6982 u70 70),Z1578,Z1578⟩,(R u113 Z2511 113),Z3767⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z5764,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1853,(R (R Z7237 u64 64) u128 128),Z1853,Z1853⟩,(R u113 Z2713 113),(R (R Z4120 u12 12) u76 76)⟩,⟨⟨(R u22 Z1045 22),(R (R Z6230 u64 64) u128 128),(R u22 Z1045 22),(R u22 Z1045 22)⟩,⟨Z2060,Z7491,Z2060,Z2060⟩,(R u113 Z2934 113),Z4692⟩,⟨⟨(R u26 Z1327 26),Z6808,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2248 43),(R Z7703 u30 30),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3237,(R (R (R Z4968 u12 12) u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5006 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z1415 26),(R Z6905 u70 70),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u109 Z2320 109),(R (R Z7753 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3464⟩,⟨⟨(R u80 Z388 80),Z5291,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1617,(R Z7027 u70 70),Z1617,Z1617⟩,(R u113 Z2550 113),Z3875⟩,⟨⟨(R Z933 u90 90),Z5825,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1944,(R (R Z7289 u64 64) u128 128),Z1944,Z1944⟩,(R (R Z2786 u86 86) u126 126),(R Z4384 u87 87)⟩,⟨⟨Z1154,Z6466,Z1154,Z1154⟩,⟨Z2097,Z7581,Z2097,Z2097⟩,(R u43 Z3009 43),(R (R (R Z4750 u8 8) u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5025 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1490 u30 30),(R Z6941 u70 70),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2357 109),(R (R Z7814 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3615⟩,⟨⟨(R u107 Z551 107),(R Z5539 u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u80 Z1665 80),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u80 Z1665 80),(R u80 Z1665 80)⟩,(R u113 Z2616 113),(R Z4016 u8 8)⟩,⟨⟨Z996,Z5990,Z996,Z996⟩,⟨(R Z1992 u70 70),(R Z7425 u30 30),(R Z1992 u70 70),(R Z1992 u70 70)⟩,(R Z2839 u87 87),Z4540⟩,⟨⟨(R u22 Z1212 22),(R (R Z6566 u64 64) u128 128),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2204,Z7628,Z2204,Z2204⟩,(R Z3078 u64 64),(R Z4861 u8 8)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z5044 u12 12) u76 76),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1515,(R Z6967 u70 70),Z1515,Z1515⟩,(R (R Z2458 u16 16) u64 64),Z3712⟩,⟨⟨(R u78 Z703 78),Z5699,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1779,Z7220,Z1779,Z1779⟩,Z2672,(R (R Z4088 u12 12) u76 76)⟩,⟨⟨Z1026,(R Z6082 u70 70),Z1026,Z1026⟩,⟨Z2043,(R (R Z7452 u64 64) u128 128),Z2043,Z2043⟩,Z2879,Z4612⟩,⟨⟨(R Z1302 u90 90),(R Z6719 u70 70),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2234 107),Z7663,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3151 109),(R (R Z4927 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5247,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1582,(R Z6990 u70 70),Z1582,Z1582⟩,(R u113 Z2515 113),Z3800⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z5770,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1879,Z7246,Z1879,Z1879⟩,(R u113 Z2720 113),Z4212⟩,⟨⟨(R (R Z1090 u86 86) u87 87),Z6304,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z2076,Z7527,Z2076,Z2076⟩,(R u62 Z2947 62),Z4712⟩,⟨⟨Z1383,Z6825,Z1383,Z1383⟩,⟨(R u107 Z2271 107),Z7713,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3261 u128 128),(R (R (R Z4975 u12 12) u76 76) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4993 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1394,(R (R Z6838 u64 64) u128 128),Z1394,Z1394⟩,⟨(R u45 Z2300 45),Z7723,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3351⟩,⟨⟨Z320,Z5263,Z320,Z320⟩,⟨Z1588,(R Z6996 u70 70),Z1588,Z1588⟩,(R u113 Z2521 113),Z3831⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5780,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1888,(R (R Z7256 u64 64) u128 128),Z1888,Z1888⟩,(R u62 Z2748 62),Z4232⟩,⟨⟨(R u22 Z1099 22),Z6342,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2081,(R (R Z7563 u64 64) u128 128),Z2081,Z2081⟩,(R u62 (R u26 Z2965 26) 62),(R (R (R (R Z4737 u8 8) u12 12) u76 76) u87 87)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5012 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u26 Z1428 26),(R Z6913 u70 70),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 Z2326 109),(R (R Z7768 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3505⟩,⟨⟨(R u80 Z399 80),Z5358,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R (R Z7036 u64 64) u70 70) u128 128),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u113 Z2555 113),Z3882⟩,⟨⟨Z970,Z5844,Z970,Z970⟩,⟨Z1962,Z7413,Z1962,Z1962⟩,Z2807,(R Z4412 u87 87)⟩,⟨⟨Z1160,Z6506,Z1160,Z1160⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7590,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3035 107),(R Z4783 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5031 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1498,(R Z6947 u70 70),Z1498,Z1498⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7832 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3632⟩,⟨⟨(R Z559 u76 76),(R Z5561 u87 87),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7191,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2651,(R Z4040 u8 8)⟩,⟨⟨Z1004,(R Z6044 u70 70),Z1004,Z1004⟩,⟨Z2006,Z7430,Z2006,Z2006⟩,Z2847,Z4560⟩,⟨⟨(R (R Z1248 u86 86) u87 87),(R (R (R Z6600 u30 30) u64 64) u128 128),(R (R Z1248 u86 86) u87 87),(R (R Z1248 u86 86) u87 87)⟩,⟨(R u43 Z2221 43),Z7636,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3102,(R Z4872 u8 8)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z5051 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R (R Z1567 u86 86) u90 90) u126 126),(R (R Z6973 u30 30) u70 70),(R (R (R Z1567 u86 86) u90 90) u126 126),(R (R (R Z1567 u86 86) u90 90) u126 126)⟩,(R u49 Z2490 49),Z3759⟩,⟨⟨Z724,Z5744,Z724,Z724⟩,⟨(R u107 Z1819 107),Z7227,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2677,(R (R Z4102 u12 12) u76 76)⟩,⟨⟨Z1031,Z6178,Z1031,Z1031⟩,⟨Z2049,(R (R Z7478 u64 64) u128 128),Z2049,Z2049⟩,(R Z2890 u128 128),Z4636⟩,⟨⟨(R u26 Z1311 26),Z6751,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u107 Z2240 107),Z7683,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R Z4941 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4997 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1408,(R (R Z6873 u64 64) u128 128),Z1408,Z1408⟩,⟨(R u45 Z2311 45),(R (R Z7729 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3372⟩,⟨⟨(R Z349 u87 87),Z5278,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1592,(R (R Z7005 u30 30) u70 70),Z1592,Z1592⟩,(R u49 Z2525 49),Z3860⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5793,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1918 109),Z7268,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2763,Z4242⟩,⟨⟨(R u22 Z1107 22),Z6404,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2087,Z7570,Z2087,Z2087⟩,(R (R Z2994 u90 90) u126 126),(R (R (R Z4742 u8 8) u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5016 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z6934 u70 70),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u45 Z2330 45),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3572⟩,⟨⟨(R u65 Z449 65),Z5384,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1650 u16 16) u64 64),Z7087,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2576 49),(R (R (R Z3976 u8 8) u12 12) u76 76)⟩,⟨⟨(R Z985 u87 87),Z5867,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1975,Z7417,Z1975,Z1975⟩,Z2819,Z4480⟩,⟨⟨Z1167,(R (R Z6530 u64 64) u128 128),Z1167,Z1167⟩,⟨Z2176,(R (R Z7596 u64 64) u128 128),Z2176,Z2176⟩,(R u107 Z3044 107),(R (R Z4819 u8 8) u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5036 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1503,(R Z6959 u70 70),Z1503,Z1503⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7844,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3641⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5581 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1754,Z7198,Z1754,Z1754⟩,Z2659,(R (R (R Z4068 u12 12) u76 76) u87 87)⟩,⟨⟨Z1009,(R Z6056 u70 70),Z1009,Z1009⟩,⟨Z2021,(R Z7435 u30 30),Z2021,Z2021⟩,(R Z2864 u64 64),Z4580⟩,⟨⟨(R Z1252 u87 87),Z6694,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u107 Z2226 107),(R (R Z7642 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u62 (R u45 Z3108 45) 62),(R Z4879 u8 8)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5203,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1575,(R Z6978 u70 70),Z1575,Z1575⟩,(R u113 Z2508 113),Z3763⟩,⟨⟨(R Z749 u16 16),Z5756,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1837,Z7233,Z1837,Z1837⟩,(R u49 Z2694 49),(R (R Z4110 u12 12) u76 76)⟩,⟨⟨Z1039,Z6214,Z1039,Z1039⟩,⟨Z2054,(R (R Z7487 u64 64) u128 128),Z2054,Z2054⟩,(R u113 Z2921 113),Z4680⟩,⟨⟨(R u26 Z1321 26),(R (R Z6792 u64 64) u128 128),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2244 43),Z7693,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3234 u64 64),(R (R Z4948 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5003 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1412,(R (R (R Z6900 u64 64) u70 70) u128 128),Z1412,Z1412⟩,⟨(R u109 Z2315 109),(R Z7739 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3388⟩,⟨⟨(R u80 Z384 80),Z5287,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1610,(R Z7018 u70 70),Z1610,Z1610⟩,(R u49 Z2530 49),Z3868⟩,⟨⟨(R (R Z930 u86 86) u90 90),Z5818,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨(R u109 Z1931 109),Z7283,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2783 u86 86),(R Z4378 u87 87)⟩,⟨⟨Z1149,Z6454,Z1149,Z1149⟩,⟨Z2092,Z7576,Z2092,Z2092⟩,(R (R Z2998 u90 90) u126 126),(R (R (R Z4746 u8 8) u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5021 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1466,(R Z6938 u70 70),Z1466,Z1466⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3596⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5531 u87 87),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u80 Z1659 80),Z7123,(R u80 Z1659 80),(R u80 Z1659 80)⟩,(R u113 Z2605 113),(R Z4004 u8 8)⟩,⟨⟨Z993,Z5964,Z993,Z993⟩,⟨Z1986,(R (R Z7422 u64 64) u128 128),Z1986,Z1986⟩,Z2834,Z4520⟩,⟨⟨(R u22 Z1205 22),Z6550,(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2201,(R (R Z7617 u64 64) u128 128),Z2201,Z2201⟩,(R Z3073 u64 64),(R Z4856 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5041 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1510,(R Z6963 u70 70),Z1510,Z1510⟩,⟨Z2435,(R (R Z7851 u64 64) u128 128),Z2435,Z2435⟩,Z3684⟩,⟨⟨(R u109 Z660 109),Z5671,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1772,Z7215,Z1772,Z1772⟩,Z2667,(R (R Z4080 u12 12) u76 76)⟩,⟨⟨Z1019,(R Z6070 u70 70),Z1019,Z1019⟩,⟨Z2032,(R Z7444 u30 30),Z2032,Z2032⟩,Z2873,Z4596⟩,⟨⟨(R u26 Z1258 26),(R (R Z6712 u64 64) u128 128),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u107 Z2230 107),(R Z7652 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 Z3145 109),(R Z4894 u8 8)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5226 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1579,(R Z6985 u70 70),Z1579,Z1579⟩,(R u113 Z2512 113),Z3773⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z5765,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1856,Z7238,Z1856,Z1856⟩,(R u113 Z2714 113),(R Z4198 u87 87)⟩,⟨⟨(R u22 Z1046 22),(R (R Z6232 u64 64) u128 128),(R u22 Z1046 22),(R u22 Z1046 22)⟩,⟨Z2061,Z7497,Z2061,Z2061⟩,(R u113 Z2937 113),Z4696⟩,⟨⟨(R (R u26 Z1330 26) u30 30),Z6814,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u43 Z2250 43),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3252,(R (R (R Z4969 u12 12) u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5007 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z1417 26),(R Z6906 u70 70),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u109 Z2322 109),Z7759,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3465⟩,⟨⟨Z389,Z5293,Z389,Z389⟩,⟨(R Z1619 u87 87),(R (R (R Z7030 u64 64) u70 70) u128 128),(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u113 Z2551 113),Z3878⟩,⟨⟨(R (R Z934 u86 86) u90 90),Z5828,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1950,(R (R Z7292 u64 64) u128 128),Z1950,Z1950⟩,Z2787,(R Z4388 u87 87)⟩,⟨⟨Z1155,Z6486,Z1155,Z1155⟩,⟨Z2098,Z7583,Z2098,Z2098⟩,(R u43 Z3018 43),(R (R Z4770 u8 8) u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5026 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1493,(R Z6942 u70 70),Z1493,Z1493⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7822 u64 64) u128 128),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3616⟩,⟨⟨(R u107 Z554 107),(R Z5546 u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u80 Z1668 80),Z7149,(R u80 Z1668 80),(R u80 Z1668 80)⟩,(R u113 Z2617 113),(R Z4020 u8 8)⟩,⟨⟨Z999,Z6014,Z999,Z999⟩,⟨(R Z1993 u70 70),Z7426,(R Z1993 u70 70),(R Z1993 u70 70)⟩,Z2840,Z4542⟩,⟨⟨(R u22 Z1216 22),(R Z6580 u30 30),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2206,(R (R Z7629 u64 64) u128 128),Z2206,Z2206⟩,Z3094,(R Z4865 u8 8)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R (R Z5046 u12 12) u76 76),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1516,(R Z6969 u70 70),Z1516,Z1516⟩,(R (R Z2459 u16 16) u64 64),Z3713⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z5709,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1780,Z7222,Z1780,Z1780⟩,Z2673,(R (R Z4092 u12 12) u76 76)⟩,⟨⟨Z1027,(R Z6094 u70 70),Z1027,Z1027⟩,⟨Z2044,(R Z7457 u30 30),Z2044,Z2044⟩,Z2882,Z4620⟩,⟨⟨(R Z1304 u90 90),(R Z6720 u70 70),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2235 107),(R (R Z7666 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3153 u126 126),(R (R Z4932 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),Z5248,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1583,(R (R (R Z6991 u64 64) u70 70) u128 128),Z1583,Z1583⟩,(R u113 Z2516 113),Z3818⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z5775,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1884,(R (R Z7247 u64 64) u128 128),Z1884,Z1884⟩,(R u113 Z2725 113),Z4216⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z6306,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2077,(R (R Z7530 u64 64) u128 128),Z2077,Z2077⟩,(R u26 Z2950 26),Z4720⟩,⟨⟨Z1387,Z6832,Z1387,Z1387⟩,⟨(R u107 Z2273 107),Z7714,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3262 u128 128),(R (R (R Z4976 u12 12) u76 76) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18700 ok18700)
