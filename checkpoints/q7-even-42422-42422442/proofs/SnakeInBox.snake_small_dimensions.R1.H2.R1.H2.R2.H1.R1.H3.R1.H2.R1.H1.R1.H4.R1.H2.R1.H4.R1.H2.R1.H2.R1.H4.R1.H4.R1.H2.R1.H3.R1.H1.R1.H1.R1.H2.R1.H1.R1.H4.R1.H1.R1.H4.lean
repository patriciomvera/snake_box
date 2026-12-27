import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s32955 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 57349) (lf 57349)) (node (lf 86441664369572064459407374) (lf 6862963493724590800912) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1613893) (lf 9298023791147809767454) (lf 1613893) (lf 1613893)) (node (lf 135255433986214) (lf 122606285078542) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 40134926082057) (lf 1144021517400522768) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035927981061849222) (lf 6641539518842936737816) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939107644646129676) (lf 113261241024556) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1144050111280365750) (lf 738665112659066888) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1171471) (lf 12080144436) (lf 1171471) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 954849988058529820) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038938879508502) (lf 138553498501216) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3547567) (lf 11141382182) (lf 3547567) (lf 3547567))) (node (node (lf 810731505810817156) (lf 918841539252813888) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 100067639099544) (lf 1008918473160097820) (lf 100067639099544) (lf 100067639099544)) (node (lf 8389369933) (lf 9371954895824997842998) (lf 8389369933) (lf 8389369933)) (node (lf 3326259) (lf 884840) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1335435) (lf 3244399) (lf 1335435) (lf 1335435)) (node (lf 106113677910161) (lf 7527082309176361648144) (lf 106113677910161) (lf 106113677910161)) (node (lf 8412634141899923931268) (lf 102265856147496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13429788191944442740780) (lf 14966587502) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 110512261243017) (lf 107212987154460) (lf 110512261243017) (lf 110512261243017)) (node (lf 11342749833) (lf 7527046284777389129752) (lf 11342749833) (lf 11342749833)) (node (lf 1695949) (lf 9371954890327439704108) (lf 1695949) (lf 1695949)) (node (lf 16980599027) (lf 738678309214519308) (lf 16980599027) (lf 16980599027))) (node (node (lf 927828394254614662) (lf 13826023502) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64324987412501) (lf 918828887084204060) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510288981) (lf 9297996781644673400884) (lf 6510288981) (lf 6510288981)) (node (lf 3277077) (lf 16375873652) (lf 3277077) (lf 3277077))) (node (node (lf 10268893319) (lf 1144026468625399884) (lf 10268893319) (lf 10268893319)) (node (lf 1126004372998013082) (lf 7822176178857304195102) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1826975) (lf 9372080998813587701818) (lf 1826975) (lf 1826975)) (lf 3211583))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (node (lf 1351843) (lf 8264979093723850162192) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 7084369471799921393704) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389566565) (lf 14160822320) (lf 8389566565) (lf 8389566565))) (node (node (lf 13624254603) (lf 112163272884252) (lf 13624254603) (lf 13624254603)) (node (lf 26941055131685) (lf 7084360455804573614104) (lf 26941055131685) (lf 26941055131685)) (node (lf 680003) (lf 116560447045686) (lf 680003) (lf 680003)) (node (lf 16980599029) (lf 107761535320076) (lf 16980599029) (lf 16980599029))) (node (node (lf 10805715087) (lf 864790088998453300) (lf 10805715087) (lf 10805715087)) (node (lf 1499191) (lf 864790088797028380) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 9371900851529957670964) (lf 761931) (lf 761931)) (node (lf 3408159) (lf 11006738468) (lf 3408159) (lf 3408159))) (node (node (lf 10805780629) (lf 83572547584016) (lf 10805780629) (lf 10805780629)) (node (lf 106115691405495) (lf 116558836432926) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990885) (lf 8265096213702441074752) (lf 1990885) (lf 1990885)) (lf 3342661))) (node (node (node (lf 10134560903) (lf 107212047613968) (lf 10134560903) (lf 10134560903)) (node (lf 6641602578041397330052) (lf 9371873810140984098832) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302231115) (lf 9298023796645367906344) (lf 5302231115) (lf 5302231115)) (node (lf 1135041812513980596) (lf 14966177900) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 81000834017446539126980612) (lf 13087604776) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416605737) (lf 9371810764144247308312) (lf 35737416605737) (lf 35737416605737)) (node (lf 134704470204565) (lf 123158187999296) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089153) (lf 9530343438) (lf 2089153) (lf 2089153))) (node (node (lf 15944596496389) (lf 1008906378532118582) (lf 15944596496389) (lf 15944596496389)) (node (lf 12282290327) (lf 927843783054671900) (lf 12282290327) (lf 12282290327)) (node (lf 1826971) (lf 9298023804341949300790) (lf 1826971) (lf 1826971)) (node (lf 3162411) (lf 12751192112) (lf 3162411) (lf 3162411))) (node (node (lf 10671579283) (lf 86871082516496) (lf 10671579283) (lf 10671579283)) (node (lf 175926223028272) (lf 7379517371482252951582) (lf 175926223028272) (lf 175926223028272)) (node (lf 7852630117) (lf 9298167931624653324364) (lf 7852630117) (lf 7852630117)) (lf 3424597)))) (node (node (node (node (lf 548875) (lf 3309923) (lf 548875) (lf 548875)) (node (lf 88521357582479) (lf 102264245534736) (lf 88521357582479) (lf 88521357582479)) (node (lf 55531042086981) (lf 9298077834343338311710) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282128667113555558440) (lf 14161182740) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 84122371432583) (lf 10201096216) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112241189) (lf 7379409281792660979736) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832738501) (lf 139649520484396) (lf 14832738501) (lf 14832738501)) (node (lf 206716105818200) (lf 93467615510536) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 43432789794827) (lf 12214362166) (lf 43432789794827) (lf 43432789794827)) (node (lf 133602945179827) (lf 11274616860) (lf 133602945179827) (lf 133602945179827)) (node (lf 2023641) (lf 7084369478396991160372) (lf 2023641) (lf 2023641)) (node (lf 3293449) (lf 11409817642) (lf 3293449) (lf 3293449))) (node (node (lf 954862087250813060) (lf 1135014321366990912) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638576115755) (lf 1008922871206674460) (lf 34638576115755) (lf 34638576115755)) (node (lf 16980386013) (lf 7822284280641524072506) (lf 16980386013) (lf 16980386013)) (lf 3522869))) (node (node (node (lf 7158066364012550996100) (lf 3178869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123705863905425) (lf 9371756716550672252944) (lf 123705863905425) (lf 123705863905425)) (node (lf 5302198343) (lf 113260972589096) (lf 5302198343) (lf 5302198343)) (node (lf 1648378493627318350) (lf 14161313828) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 7379454317793297612932) (lf 1597468) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10994736881380184383522) (lf 100065759117336) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 15101190289) (lf 109963242962996) (lf 15101190289) (lf 15101190289)) (node (lf 17114816747) (lf 87970326347788) (lf 17114816747) (lf 17114816747))) (node (node (lf 26939175854089) (lf 15033720928) (lf 26939175854089) (lf 26939175854089)) (node (lf 1387172460461588500) (lf 12214255644) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510288969) (lf 7600923348458071916596) (lf 6510288969) (lf 6510288969)) (node (lf 3408153) (lf 10738303080) (lf 3408153) (lf 3408153))) (node (node (lf 10671546503) (lf 1135023662652096547) (lf 10671546503) (lf 10671546503)) (node (lf 35738356244535) (lf 94568603549726) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457348696) (lf 8265042170506912530496) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3506557) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 7527136352371890192400) (lf 1351717) (lf 1351717)) (node (lf 12101460469257547055112) (lf 9371765736944066543656) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7852564533) (lf 14966833214) (lf 7852564533) (lf 7852564533))) (node (node (lf 13624500363) (lf 116561319460892) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964965) (lf 9371756720948718764056) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728707) (lf 105565599039546) (lf 1728707) (lf 1728707)) (node (lf 69827243663423) (lf 134149814779916) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 10805715081) (lf 1008905279020490804) (lf 10805715081) (lf 10805715081)) (node (lf 65425170161703) (lf 954862082686615580) (lf 65425170161703) (lf 65425170161703)) (node (lf 1007699) (lf 7084387493895012302902) (lf 1007699) (lf 1007699)) (node (lf 3522847) (lf 91266444820518) (lf 3522847) (lf 3522847))) (node (node (lf 119307817394313) (lf 7379382255796850196496) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015911309471) (lf 6715425577628246376478) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990887) (lf 9371954901322555981888) (lf 1990887) (lf 1990887)) (lf 3424585))) (node (node (node (lf 11208351879) (lf 13087408144) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 711652306021744664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15772262603) (lf 9371873823335123632168) (lf 15772262603) (lf 15772262603)) (node (lf 2023543) (lf 76974940848136) (lf 2023543) (lf 2023543))) (node (node (lf 112709673787531) (lf 954870334661230632) (lf 112709673787531) (lf 112709673787531)) (node (lf 11215908654132547092496) (lf 8265096191712208519192) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9002984002601856041108) (lf 138551887888456) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980385985) (lf 90169885884436) (lf 16980385985) (lf 16980385985))) (node (node (lf 29139004465157) (lf 1144021519950659638) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953510069) (lf 1144016568389681180) (lf 12953510069) (lf 12953510069)) (node (lf 2056395) (lf 9371846809433940754486) (lf 2056395) (lf 2056395)) (node (lf 3309867) (lf 901168) (lf 3309867) (lf 3309867))) (node (node (lf 12550627467) (lf 7379409277394614468624) (lf 12550627467) (lf 12550627467)) (node (lf 21475369008) (lf 9371765731446508404766) (lf 21475369008) (lf 21475369008)) (node (lf 7852564517) (lf 9372081013107238862932) (lf 7852564517) (lf 7852564517)) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 8191075032088930599054) (lf 116557896908816) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681115943859833552900) (lf 9298113863140357341214) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449960491) (lf 1310803) (lf 7449960491) (lf 7449960491))) (node (node (lf 110511187370119) (lf 878307490654584856) (lf 110511187370119) (lf 110511187370119)) (node (lf 26940786647049) (lf 92369177608216) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 9371765739143089799212) (lf 1695823) (lf 1695823)) (node (lf 8523849851) (lf 104462731952136) (lf 8523849851) (lf 8523849851))) (node (node (lf 87420906365063) (lf 12482797626) (lf 87420906365063) (lf 87420906365063)) (node (lf 6863008549520194945170) (lf 864783491727163420) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728663) (lf 8264961099116549947444) (lf 1728663) (lf 1728663)) (node (lf 3293453) (lf 10738303024) (lf 3293453) (lf 3293453))) (node (node (lf 1677910023) (lf 954873085252239432) (lf 1677910023) (lf 1677910023)) (node (lf 105015911276715) (lf 1144037459110920220) (lf 105015911276715) (lf 105015911276715)) (node (lf 1135030266232471756) (lf 8265042167208377647162) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3506487))) (node (node (node (lf 4630585349) (lf 3408249) (lf 4630585349) (lf 4630585349)) (node (lf 1008911880453079192) (lf 7527091316375616405520) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13893181639) (lf 139649252048936) (lf 13893181639) (lf 13893181639)) (node (lf 16443662515) (lf 122606686961702) (lf 16443662515) (lf 16443662515))) (node (node (lf 1006739467) (lf 107214463729692) (lf 1006739467) (lf 1006739467)) (node (lf 129205167038635) (lf 112160387203096) (lf 129205167038635) (lf 129205167038635)) (node (lf 1843405) (lf 123157382692916) (lf 1843405) (lf 1843405)) (node (lf 9372081034555501134010) (lf 90169349013516) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1225005488064806924) (lf 16912769148) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 99517816152213) (lf 13690830876) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973286937) (lf 9371810779537410097204) (lf 5973286937) (lf 5973286937)) (node (lf 3522841) (lf 747687705076613156) (lf 3522841) (lf 3522841))) (node (node (lf 1261021641035644936) (lf 1135030259721961507) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 69823350956087) (lf 8264916051025648255006) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101272225) (lf 7822338327135587500096) (lf 15101272225) (lf 15101272225)) (lf 3473729))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88255274378863047984037892) (lf 9298023783451228373008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 8264979106917989695528) (lf 13490512069) (lf 13490512069)) (node (lf 112434676543674628493180980) (lf 884819) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 42333143932939) (lf 10603487262) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926672416781) (lf 9297978751853001097240) (lf 59926672416781) (lf 59926672416781)) (node (lf 64327135043605) (lf 116560715481146) (lf 64327135043605) (lf 64327135043605)) (node (lf 14093884494345342271550) (lf 882793497424855054) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10403094675) (lf 1144013269854871604) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503480342) (lf 837769590141796380) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1007643) (lf 8264979114614571089974) (lf 1007643) (lf 1007643)) (node (lf 3309861) (lf 11140923430) (lf 3309861) (lf 3309861))) (node (node (lf 1269787) (lf 9663905808) (lf 1269787) (lf 1269787)) (node (lf 864796144299327646) (lf 7527082316872943042590) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1925315) (lf 9371873840927309676616) (lf 1925315) (lf 1925315)) (lf 3457357))) (node (node (node (lf 7305658333200028598407) (lf 819734300642795536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88859811120682653817520134) (lf 819738698689249304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 9298167911833444024360) (lf 1679437) (lf 1679437)) (node (lf 974903) (lf 738678308946083848) (lf 974903) (lf 974903))) (node (node (lf 112711552868493) (lf 1134999473396146216) (lf 112711552868493) (lf 112711552868493)) (node (lf 1369129474381381648) (lf 756691601501437980) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 729111) (lf 138552156323916) (lf 729111) (lf 729111)) (node (lf 3187075) (lf 9932996628) (lf 3187075) (lf 3187075))) (node (node (lf 83418980840616371454885892) (lf 918841538850160698) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953510041) (lf 954868679756480540) (lf 12953510041) (lf 12953510041)) (node (lf 1810525) (lf 9371864823832450269238) (lf 1810525) (lf 1810525)) (node (lf 3244337) (lf 107764890763326) (lf 3244337) (lf 3244337))) (node (node (lf 1279072873654468620) (lf 6715371526736136437776) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1581217) (lf 8264979101420431556638) (lf 1581217) (lf 1581217)) (node (lf 15369543845) (lf 122604673695752) (lf 15369543845) (lf 15369543845)) (lf 3490139)))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1204359) (lf 1204359)) (node (lf 8191210140077751713934) (lf 6715425569931664982032) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377247941) (lf 9372080983420424912926) (lf 125908377247941) (lf 125908377247941)) (node (lf 68726792478797) (lf 116011228725310) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 110511187370117) (lf 1008913529116033048) (lf 110511187370117) (lf 110511187370117)) (node (lf 10920940892388331913224) (lf 94568200896536) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12322920488879339945998) (lf 9371783753541599313964) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8523833459) (lf 9127706632) (lf 8523833459) (lf 8523833459))) (node (node (lf 7600770206283894702214) (lf 12885450816) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8929061901273685835922) (lf 11543085084) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1630359) (lf 7379535397975390371892) (lf 1630359) (lf 1630359)) (node (lf 3490065) (lf 13154648132) (lf 3490065) (lf 3490065))) (node (node (lf 3691241495) (lf 1144024269602144328) (lf 3691241495) (lf 3691241495)) (node (lf 138001260109995) (lf 6715371534432717832222) (lf 138001260109995) (lf 138001260109995)) (node (lf 778271) (lf 9298113878533520130106) (lf 778271) (lf 778271)) (lf 3440955))) (node (node (node (lf 4630683653) (lf 3506553) (lf 4630683653) (lf 4630683653)) (node (lf 303139) (lf 9297978747454954586128) (lf 303139) (lf 303139)) (node (lf 15503777927) (lf 8264952085320225423400) (lf 15503777927) (lf 15503777927)) (node (lf 8389566579) (lf 14161362986) (lf 8389566579) (lf 8389566579))) (node (node (lf 80396297311661228071944203) (lf 105557411520540) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1053936882281627786) (lf 138548666662936) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1646737) (lf 105565330604086) (lf 1646737) (lf 1646737)) (node (lf 1711436586065756268) (lf 93467883945996) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 88520417992845) (lf 17047249022) (lf 88520417992845) (lf 88520417992845)) (node (lf 16443154597) (lf 16912449564) (lf 16443154597) (lf 16443154597)) (node (lf 14564368537) (lf 9298086853637220974644) (lf 14564368537) (lf 14564368537)) (node (lf 3473693) (lf 97867541135396) (lf 3473693) (lf 3473693))) (node (node (lf 1261056275853246472) (lf 1144037463741677664) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 69823216705567) (lf 102265185058846) (lf 69823216705567) (lf 69823216705567)) (node (lf 942187) (lf 7822347334334842257472) (lf 942187) (lf 942187)) (lf 3178821))) (node (node (node (lf 4764803079) (lf 3539327) (lf 4764803079) (lf 4764803079)) (node (lf 125905692598437) (lf 9371846788543219826704) (lf 125905692598437) (lf 125905692598437)) (node (lf 119310502109321) (lf 7527136365566029725736) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104664461493) (lf 16376291444) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 42334217707533) (lf 918841536971112478) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611226276) (lf 8264979098121896673304) (lf 11611226276) (lf 11611226276)) (node (lf 134704738771141) (lf 109964048269376) (lf 134704738771141) (lf 134704738771141)) (node (lf 1148555360443547838) (lf 9529851918) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 7748434236364146507923) (lf 918841538581725238) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388631) (lf 1135007169977434140) (lf 12282388631) (lf 12282388631)) (node (lf 1810635) (lf 7527136373262611120182) (lf 1810635) (lf 1810635)) (node (lf 3227943) (lf 107763548586026) (lf 3227943) (lf 3227943))) (node (node (lf 3959660571) (lf 900799095143366672) (lf 3959660571) (lf 3959660571)) (node (lf 1144019871287656606) (lf 9297969747952281223198) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7315726437) (lf 9371954905720602493000) (lf 7315726437) (lf 7315726437)) (lf 3457359))) (node (node (node (lf 13745036271621) (lf 864780748316999696) (lf 13745036271621) (lf 13745036271621)) (node (lf 819747502366670982) (lf 1134990677302804504) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12249124504285601153092) (lf 102266124582956) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16577880247) (lf 855771899257929736) (lf 16577880247) (lf 16577880247))) (node (node (lf 7527046280383705464964) (lf 11543273516) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 63225878454323) (lf 837756396002066460) (lf 63225878454323) (lf 63225878454323)) (node (lf 778311) (lf 138552290541646) (lf 778311) (lf 778311)) (node (lf 3293443) (lf 11007164452) (lf 3293443) (lf 3293443))) (node (node (lf 99516071190661) (lf 1135014320964337722) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148088985) (lf 954873077803057180) (lf 12148088985) (lf 12148088985)) (node (lf 6510321693) (lf 8265096208204882935862) (lf 6510321693) (lf 6510321693)) (node (lf 3195187) (lf 134153170223166) (lf 3195187) (lf 3195187))) (node (node (lf 10551960965571011592206) (lf 9371702673355143708688) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 614467) (lf 7527136360068471586846) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 122604674154504) (lf 7047274535) (lf 7047274535)) (lf 3440993))))) (node (node (node (node (node (lf 90117) (lf 3162467) (lf 90117) (lf 90117)) (node (lf 88521357615255) (lf 9371720687753653223440) (lf 88521357615255) (lf 88521357615255)) (node (lf 46734412161093) (lf 9371810767442782191646) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274569) (lf 14161133582) (lf 7047274569) (lf 7047274569))) (node (node (lf 79790579942186610048679940) (lf 107212584484888) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 6715326495137909162008) (lf 1384489) (lf 1384489)) (node (lf 12249124504285601103884) (lf 116559775957036) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7986913385) (lf 747672308155727880) (lf 7986913385) (lf 7986913385))) (node (node (lf 17043571204107) (lf 13087703092) (lf 17043571204107) (lf 17043571204107)) (node (lf 92487031319405306755432466) (lf 1008893184392282140) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1777875) (lf 139653010145376) (lf 1777875) (lf 1777875)) (node (lf 3178761) (lf 91270203375654) (lf 3178761) (lf 3178761))) (node (node (lf 954846693886673028) (lf 954870336271843392) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565331456152) (lf 1144026463994478620) (lf 105565331456152) (lf 105565331456152)) (node (lf 6241755165) (lf 9372080996614564446262) (lf 6241755165) (lf 6241755165)) (node (lf 3391797) (lf 901224) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 123705863954577) (lf 7600869285471334072336) (lf 123705863954577) (lf 123705863954577)) (node (lf 8412670170696942895236) (lf 105564391079976) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438324303) (lf 134151156957267) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 6198790635083801870468) (lf 107213658325020) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92919873962120) (lf 8264916047727113371672) (lf 92919873962120) (lf 92919873962120)) (node (lf 15101190345) (lf 100067638165556) (lf 15101190345) (lf 15101190345)) (node (lf 16980599019) (lf 87970325856268) (lf 16980599019) (lf 16980599019))) (node (node (lf 1187857) (lf 14227767363) (lf 1187857) (lf 1187857)) (node (lf 64324987297813) (lf 1008900880973791260) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385289) (lf 9371783757939645825076) (lf 5973385289) (lf 5973385289)) (node (lf 3293461) (lf 107762877825092) (lf 3293461) (lf 3293461))) (node (node (lf 12282175639) (lf 1008922871206674467) (lf 12282175639) (lf 12282175639)) (node (lf 1126002723126591642) (lf 8264898036627138740254) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843297) (lf 7527172407557188288576) (lf 1843297) (lf 1843297)) (lf 3244351))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (node (lf 1368227) (lf 9297996761853464100880) (lf 1368227) (lf 1368227)) (node (lf 57730333745221) (lf 7822239234749645635624) (lf 57730333745221) (lf 57730333745221)) (node (lf 8389566549) (lf 14966128688) (lf 8389566549) (lf 8389566549))) (node (node (lf 11476787339) (lf 116553869975580) (lf 11476787339) (lf 11476787339)) (node (lf 26941055131661) (lf 7822230218754297856024) (lf 26941055131661) (lf 26941055131661)) (node (lf 942163) (lf 123157516910646) (lf 942163) (lf 942163)) (node (lf 16980549853) (lf 9396092940) (lf 16980549853) (lf 16980549853))) (node (node (lf 88520417976457) (lf 878307492533633076) (lf 88520417976457) (lf 88520417976457)) (node (lf 34638307680279) (lf 900818886352863260) (lf 34638307680279) (lf 34638307680279)) (node (lf 1007709) (lf 9298167918430513791028) (lf 1007709) (lf 1007709)) (node (lf 3440927) (lf 134151425392676) (lf 3440927) (lf 3440927))) (node (node (lf 10268876937) (lf 6641512492847125954576) (lf 10268876937) (lf 10268876937)) (node (lf 106115691405471) (lf 123155906297886) (lf 106115691405471) (lf 106115691405471)) (node (lf 1876163) (lf 9298113881832055013440) (lf 1876163) (lf 1876163)) (lf 3293511))) (node (node (node (lf 11208302727) (lf 711647908310794256) (lf 11208302727) (lf 11208302727)) (node (lf 8412526040113757855906) (lf 9298167898639304491024) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7181279307) (lf 9371810772940340330536) (lf 7181279307) (lf 7181279307)) (node (lf 1135041812513849524) (lf 720652915320127496) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 81000834017453136398098442) (lf 864783498371137576) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055115281) (lf 9371846792941266337816) (lf 26941055115281) (lf 26941055115281)) (node (lf 9003002018649834406084) (lf 138551351017536) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114603713) (lf 134149948997646) (lf 17114603713) (lf 17114603713))) (node (node (lf 29139004497941) (lf 1008913531129298998) (lf 29139004497941) (lf 29139004497941)) (node (lf 16577388711) (lf 954865381221548060) (lf 16577388711) (lf 16577388711)) (node (lf 1728715) (lf 9371810780636921724982) (lf 1728715) (lf 1728715)) (node (lf 3195179) (lf 13153894448) (lf 3195179) (lf 3195179))) (node (node (lf 10671579275) (lf 6641539514444890226704) (lf 10671579275) (lf 10671579275)) (node (lf 21475369022) (lf 7822239229252087496734) (lf 21475369022) (lf 21475369022)) (node (lf 7315693637) (lf 9298113889528636407886) (lf 7315693637) (lf 7315693637)) (lf 3473749)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105014166282391) (lf 105562780467216) (lf 105014166282391) (lf 105014166282391)) (node (lf 46734412128261) (lf 9371864810638310735902) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449976939) (lf 122606687879206) (lf 7449976939) (lf 7449976939))) (node (node (lf 92918464454791) (lf 13087473688) (lf 92918464454791) (lf 92918464454791)) (node (lf 26940786663433) (lf 8264852997332330070040) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758931085) (lf 7527082324569524437036) (lf 13758931085) (lf 13758931085)) (node (lf 206716105719896) (lf 9127198728) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 43432789794823) (lf 13087719478) (lf 43432789794823) (lf 43432789794823)) (node (lf 102816485367955) (lf 810740295393411100) (lf 102816485367955) (lf 102816485367955)) (node (lf 1777815) (lf 7379517383576880857140) (lf 1777815) (lf 1777815)) (node (lf 3358987) (lf 1310768) (lf 3358987) (lf 3358987))) (node (node (lf 1237015) (lf 1144019869408149568) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909018) (lf 1135023662652096540) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832804045) (lf 8265006138411358617658) (lf 14832804045) (lf 14832804045)) (lf 3359031))) (node (node (node (lf 872488965) (lf 3228021) (lf 872488965) (lf 872488965)) (node (lf 123708011454617) (lf 6863008529720864587792) (lf 123708011454617) (lf 123708011454617)) (node (lf 6912860231) (lf 116559507521576) (lf 6912860231) (lf 6912860231)) (node (lf 7852679219) (lf 14966620196) (lf 7852679219) (lf 7852679219))) (node (node (lf 7379454317793767399558) (lf 98959536447516) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10994736873683535806474) (lf 102264782405656) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1695889) (lf 112162266251316) (lf 1695889) (lf 1695889)) (node (lf 17114816699) (lf 87970326364172) (lf 17114816699) (lf 17114816699))) (node (node (lf 26939175837705) (lf 15033172035) (lf 26939175837705) (lf 26939175837705)) (node (lf 12148170917) (lf 12482723868) (lf 12148170917) (lf 12148170917)) (node (lf 794713) (lf 7822284277342989189172) (lf 794713) (lf 794713)) (node (lf 3424537) (lf 10738319464) (lf 3424537) (lf 3424537))) (node (node (lf 12282224791) (lf 1135023662652096579) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244511) (lf 6641602572536254922782) (lf 35738356244511) (lf 35738356244511)) (node (lf 193520556818524) (lf 9298059838636526469184) (lf 193520556818524) (lf 193520556818524)) (lf 3375425))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (node (lf 29140078370853) (lf 7600923328666862616592) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135754527523827993837576) (lf 7084387486198430908456) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7852433461) (lf 13154017348) (lf 7852433461) (lf 7852433461))) (node (node (lf 1155085) (lf 123158389325852) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 7084369463003828371480) (lf 59926403964941) (lf 59926403964941)) (node (lf 1990867) (lf 109963645616186) (lf 1990867) (lf 1990867)) (node (lf 14093884496544902529118) (lf 738678309348737038) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 720655664502898824) (lf 1008913530995081268) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11437512784544503578662) (lf 1008905279020367900) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 679963) (lf 7379535399074901999670) (lf 679963) (lf 679963)) (node (lf 3178789) (lf 97867675353126) (lf 3178789) (lf 3178789))) (node (node (lf 14563942553) (lf 8264825971336519286800) (lf 14563942553) (lf 14563942553)) (node (lf 140200551866551) (lf 6862999530218191224862) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892547) (lf 9372081002112122585152) (lf 1892547) (lf 1892547)) (lf 3457353))) (node (node (node (lf 13355835527) (lf 810727101253836816) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 756688302966538264) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 8265096200508301541416) (lf 13758980235) (lf 13758980235)) (node (lf 974963) (lf 630578721601978376) (lf 974963) (lf 974963))) (node (node (lf 112711552835723) (lf 1008898681950502947) (lf 112711552835723) (lf 112711552835723)) (node (lf 1369129474381414440) (lf 9371900836136794882072) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 9003002017000365523092) (lf 139651399532616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1843393) (lf 93468420816916) (lf 1843393) (lf 1843393))) (node (node (lf 46732801187861) (lf 864793393975787578) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282405033) (lf 900825483422728220) (lf 12282405033) (lf 12282405033)) (node (lf 1663131) (lf 7822338321638029361206) (lf 1663131) (lf 1663131)) (node (lf 3326251) (lf 16375513136) (lf 3326251) (lf 3326251))) (node (node (lf 1279038238836817932) (lf 9297870661063897497616) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575585) (lf 7084387480700872769566) (lf 12953575585) (lf 12953575585)) (node (lf 6778560549) (lf 9372081019704308629600) (lf 6778560549) (lf 6778560549)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 1335429) (lf 1335429)) (node (lf 8191210140627843104918) (lf 123154966773776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747322053) (lf 9371900839435329765406) (lf 117111747322053) (lf 117111747322053)) (node (lf 16846250155) (lf 1728672) (lf 16846250155) (lf 16846250155))) (node (node (lf 84122371432581) (lf 900827138058944536) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727649128485) (lf 8264898033328603856920) (lf 57727649128485) (lf 57727649128485)) (node (lf 61028197556295) (lf 7379535393577343860780) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389615731) (lf 107761266884616) (lf 8389615731) (lf 8389615731))) (node (node (lf 113810124972175) (lf 13087752250) (lf 113810124972175) (lf 113810124972175)) (node (lf 8929061901273753084066) (lf 1008898681950502940) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1827015) (lf 9297978767246163886132) (lf 1827015) (lf 1827015)) (node (lf 3293455) (lf 11946688562) (lf 3293455) (lf 3293455))) (node (node (lf 3691192343) (lf 1135017065582231587) (lf 3691192343) (lf 3691192343)) (node (lf 105015911211163) (lf 1144052852273938460) (lf 105015911211163) (lf 105015911211163)) (node (lf 794719) (lf 9371846811632964010042) (lf 794719) (lf 794719)) (lf 3522871))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 1008911880453079184) (lf 7600878292670588829712) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15503794375) (lf 6715425583125804515368) (lf 15503794375) (lf 15503794375)) (node (lf 16846315699) (lf 14161330214) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885787659) (lf 100066497314844) (lf 2885787659) (lf 2885787659)) (node (lf 129205167022219) (lf 113259898847256) (lf 129205167022219) (lf 129205167022219)) (node (lf 15101173905) (lf 138550545711156) (lf 15101173905) (lf 15101173905)) (node (lf 2072701) (lf 747674507178983436) (lf 2072701) (lf 2072701))) (node (node (lf 1225005488064806920) (lf 16912449603) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 134702322573477) (lf 13825064988) (lf 134702322573477) (lf 134702322573477)) (node (lf 729113) (lf 9298059832039456702516) (lf 729113) (lf 729113)) (node (lf 3375389) (lf 93469494558756) (lf 3375389) (lf 3375389))) (node (node (lf 10330573011789929414664) (lf 1135030259721961539) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823350956063) (lf 9371720695450234617886) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843361) (lf 8265060184905422045248) (lf 1843361) (lf 1843361)) (lf 3506497))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 88255274414894044026257412) (lf 9371810759746200797200) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 110514274869385) (lf 9297996775047603634216) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104664576213) (lf 1728620) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 15944059559941) (lf 10603749406) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403915789) (lf 9371765728147973521432) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726248130400632900) (lf 123157785346106) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114816759) (lf 87970460532750) (lf 17114816759) (lf 17114816759))) (node (node (lf 12013707411) (lf 1144021519816441908) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 864791188308672540) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608356753915930) (lf 9297996782744185028662) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3326245) (lf 11140956198) (lf 3326245) (lf 3326245))) (node (node (lf 2080612379) (lf 810727101253779472) (lf 2080612379) (lf 2080612379)) (node (lf 1144019871287689398) (lf 7600869293167915466782) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1990851) (lf 9298113886230101524552) (lf 1990851) (lf 1990851)) (lf 3359055))) (node (node (node (lf 1122313) (lf 819734301515366416) (lf 1122313) (lf 1122313)) (node (lf 100616656707719) (lf 837753097467166744) (lf 100616656707719) (lf 100616656707719)) (node (lf 42336231399437) (lf 9371954888128416448552) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800691) (lf 747685508200841224) (lf 8523800691) (lf 8523800691))) (node (node (lf 112711552835717) (lf 1144021519011135528) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132547092496) (lf 10603446300) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 680007) (lf 139651667968076) (lf 680007) (lf 680007)) (node (lf 3252619) (lf 134150351650836) (lf 3252619) (lf 3252619))) (node (node (lf 99516071190675) (lf 954870335869190202) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282306713) (lf 1008911876090232860) (lf 12282306713) (lf 12282306713)) (node (lf 6510321749) (lf 7822347328837284118582) (lf 6510321749) (lf 6510321749)) (node (lf 3309873) (lf 12751536190) (lf 3309873) (lf 3309873))) (node (node (lf 10478164980977407000588) (lf 6862945479326081286160) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1597507) (lf 9297996769550045495326) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 14161084424) (lf 1892455) (lf 1892455)) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (node (lf 88521357598865) (lf 6862999522521609830416) (lf 88521357598865) (lf 88521357598865)) (node (lf 117111747289221) (lf 94569274638376) (lf 117111747289221) (lf 117111747289221)) (node (lf 68726792233005) (lf 122608298491966) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 92919001391241) (lf 1135014318682636312) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342766245) (lf 6715389545532692463640) (lf 11342766245) (lf 11342766245)) (node (lf 12322920488879339913230) (lf 8265042159511796252716) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8523833451) (lf 720654015100207116) (lf 8523833451) (lf 8523833451))) (node (node (lf 927820697673220230) (lf 13087801408) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1482805) (lf 810742494416699420) (lf 1482805) (lf 1482805)) (node (lf 2023575) (lf 7527109350565335220276) (lf 2023575) (lf 2023575)) (node (lf 3522833) (lf 1310824) (lf 3522833) (lf 3522833))) (node (node (lf 3691175943) (lf 954875284275494988) (lf 3691175943) (lf 3691175943)) (node (lf 855786745484361882) (lf 6862945487022662680606) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843423) (lf 9371900854828492554298) (lf 1843423) (lf 1843423)) (lf 3506491))) (node (node (node (lf 4630814725) (lf 3539321) (lf 4630814725) (lf 4630814725)) (node (lf 319523) (lf 9371765723749927010320) (lf 319523) (lf 319523)) (node (lf 8486430125394151096454) (lf 9297969753449839362088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852679253) (lf 14966669354) (lf 7852679253) (lf 7852679253))) (node (node (lf 9597722763) (lf 105557613084700) (lf 9597722763) (lf 9597722763)) (node (lf 8633913990596238000266) (lf 139648178307096) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1843345) (lf 109963377180726) (lf 1843345) (lf 1843345)) (node (lf 1711436586065756252) (lf 9395634188) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 9731956877) (lf 819754091852234787) (lf 9731956877) (lf 9731956877)) (node (lf 16443154581) (lf 17046683676) (lf 16443154581) (lf 16443154581)) (node (lf 15101272265) (lf 9371873829932193398836) (lf 15101272265) (lf 15101272265)) (node (lf 3490077) (lf 104464611000356) (lf 3490077) (lf 3490077))) (node (node (lf 88520954929289) (lf 1144052856904466556) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823216672799) (lf 105563719991326) (lf 69823216672799) (lf 69823216672799)) (node (lf 106994141370981130044981282) (lf 8265069192104676802624) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195205))) (node (node (node (lf 2617368583) (lf 112163272884259) (lf 2617368583) (lf 2617368583)) (node (lf 99517145063557) (lf 9298077826646756917264) (lf 99517145063557) (lf 99517145063557)) (node (lf 14564270217) (lf 7600923341861002149928) (lf 14564270217) (lf 14564270217)) (node (lf 139104664330421) (lf 1004410481794383934) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 42333143932933) (lf 954870333990141982) (lf 42333143932933) (lf 42333143932933)) (node (lf 11611226252) (lf 9371783742546483036184) (lf 11611226252) (lf 11611226252)) (node (lf 119311307415701) (lf 112163071557696) (lf 119311307415701) (lf 119311307415701)) (node (lf 2089213) (lf 97866064740366) (lf 2089213) (lf 2089213))) (node (node (lf 1220629) (lf 954870335600754742) (lf 1220629) (lf 1220629)) (node (lf 16577388723) (lf 1144014369366392860) (lf 16577388723) (lf 16577388723)) (node (lf 2056413) (lf 7600923349557583544374) (lf 2056413) (lf 2056413)) (node (lf 3309863) (lf 11409358890) (lf 3309863) (lf 3309863))) (node (node (lf 2080595987) (lf 1008885487810871312) (lf 2080595987) (lf 2080595987)) (node (lf 1144019321196298398) (lf 9371756724247253647390) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7852597349) (lf 9372081006510169096264) (lf 7852597349) (lf 7852597349)) (lf 3539279))) (node (node (node (lf 22541666230281) (lf 878307490117713936) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035927981128999074) (lf 1143997876691763224) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12249052438445024641036) (lf 105564659515436) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 17114783975) (lf 6125057697579801018376) (lf 17114783975) (lf 17114783975))) (node (node (lf 918828891648401546) (lf 878301994438541356) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 32439284424723) (lf 864777994168942620) (lf 32439284424723) (lf 32439284424723)) (node (lf 974919) (lf 123159530176596) (lf 974919) (lf 974919)) (node (lf 3318163) (lf 90170691780644) (lf 3318163) (lf 3318163))) (node (node (lf 117108257235077) (lf 1144021520219095098) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953395353) (lf 1135017065582231580) (lf 12953395353) (lf 12953395353)) (node (lf 6241820749) (lf 9298113876334496874550) (lf 6241820749) (lf 6241820749)) (node (lf 3227955) (lf 13154189380) (lf 3227955) (lf 3227955))) (node (node (lf 10551960982613777399830) (lf 94567664025616) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1614019) (lf 7600923336363444011038) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 122604674187272) (lf 7449927719) (lf 7449927719)) (lf 3473761))))) (node (node (node (node (node (lf 90119) (lf 3195235) (lf 90119) (lf 90119)) (node (lf 88521357615247) (lf 98965710602256) (lf 88521357615247) (lf 88521357615247)) (node (lf 55530505183301) (lf 9298059819944828796958) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258185) (lf 1004407180038225934) (lf 7047258185) (lf 7047258185))) (node (node (lf 79791760605864921497911300) (lf 878288798956634136) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 6862900447727854010392) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758980293) (lf 123156845821996) (lf 13758980293) (lf 13758980293)) (node (lf 1693418338862825560) (lf 91268592222216) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 43431850270731) (lf 12214255651) (lf 43431850270731) (lf 43431850270731)) (node (lf 102816619602099) (lf 1134993975837704220) (lf 102816619602099) (lf 102816619602099)) (node (lf 1827033) (lf 139654889193596) (lf 1827033) (lf 1827033)) (node (lf 3211529) (lf 91270203408422) (lf 3211529) (lf 3211529))) (node (node (lf 954862087250813074) (lf 1008913531800387648) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105565197238424) (lf 1008919572671741980) (lf 105565197238424) (lf 105565197238424)) (node (lf 8389369885) (lf 7379562422871689527354) (lf 8389369885) (lf 8389369885)) (node (lf 3424565) (lf 901228) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (node (lf 123708011454623) (lf 8264952072126085890064) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172895966150788) (lf 109962437656616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826438291535) (lf 1004393987374891044) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7379382255801213173892) (lf 286748) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 9371720692151699734552) (lf 1400875) (lf 1400875)) (node (lf 1695945) (lf 102266661453876) (lf 1695945) (lf 1695945)) (node (lf 16980598971) (lf 10738565132) (lf 16980598971) (lf 16980598971))) (node (node (lf 9346855575561) (lf 14228676692) (lf 9346855575561) (lf 9346855575561)) (node (lf 1387137825643986964) (lf 1144008871808172060) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 729173) (lf 7379562419573154644020) (lf 729173) (lf 729173)) (node (lf 3326229) (lf 107762877841476) (lf 3326229) (lf 3326229))) (node (node (lf 10671546515) (lf 1008922871206674499) (lf 10671546515) (lf 10671546515)) (node (lf 9224227823600260169882) (lf 9297915704756752678942) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457348696) (lf 7600959383852160712768) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3277119))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 1400995) (lf 9371783738148436525072) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 8264961092519480180776) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389566517) (lf 14161428530) (lf 8389566517) (lf 8389566517))) (node (node (lf 13624270987) (lf 116559171977244) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416811) (lf 8264952076524132401176) (lf 59926672416811) (lf 59926672416811)) (node (lf 679955) (lf 138550679928886) (lf 679955) (lf 679955)) (node (lf 139105000128732) (lf 9396125708) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 9731940489) (lf 1008905279020367907) (lf 9731940489) (lf 9731940489)) (node (lf 65425170161715) (lf 918833285130780700) (lf 65425170161715) (lf 65425170161715)) (node (lf 761883) (lf 9371954894725486215220) (lf 761883) (lf 761883)) (node (lf 3473695) (lf 93469628776486) (lf 3473695) (lf 3473695))) (node (node (lf 14563877013) (lf 6715299469142098378768) (lf 14563877013) (lf 14563877013)) (node (lf 106115691372703) (lf 138549069316126) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876131) (lf 9371900858127027437632) (lf 1876131) (lf 1876131)) (lf 3375433))) (node (node (node (lf 13355786375) (lf 711647910458277904) (lf 13355786375) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 9371954874934276915216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5167996939) (lf 9371846801737359360040) (lf 5167996939) (lf 5167996939)) (node (lf 1103514964915290292) (lf 6124949611188743929864) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 81000834017453136398098436) (lf 918841537642201128) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 35737416605713) (lf 9371864807339775852568) (lf 35737416605713) (lf 35737416605713)) (node (lf 8117540287063797563540) (lf 139650862661696) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2072801) (lf 10738630676) (lf 2072801) (lf 2072801))) (node (node (lf 46731190542357) (lf 1135014320695902262) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642841255) (lf 1008908577555300380) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056403) (lf 7822320307239519846454) (lf 2056403) (lf 2056403)) (node (lf 3244331) (lf 852016) (lf 3244331) (lf 3244331))) (node (node (lf 12550660251) (lf 6715326490739862650896) (lf 12550660251) (lf 12550660251)) (node (lf 175926223028272) (lf 8264961087021922041886) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693605) (lf 9372081009808703979598) (lf 7315693605) (lf 7315693605)) (lf 3490133)))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 1106053) (lf 1106053)) (node (lf 105014166282383) (lf 109960827043856) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681079912863791333380) (lf 9298086841542593069086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742795) (lf 10738098224) (lf 7315742795) (lf 7315742795))) (node (node (lf 110510650499207) (lf 878301993096364056) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727649128487) (lf 9297870665461944008728) (lf 57727649128487) (lf 57727649128487)) (node (lf 14832738445) (lf 9371756731943835041836) (lf 14832738445) (lf 14832738445)) (node (lf 206715971502168) (lf 74773770403848) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 9961376916589078724614) (lf 12482723875) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 102816619585683) (lf 819747494782369820) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728711) (lf 7527091336166825705524) (lf 1728711) (lf 1728711)) (node (lf 3178765) (lf 104464342564912) (lf 3178765) (lf 3178765))) (node (node (lf 1677910035) (lf 1144021520621748288) (lf 1677910035) (lf 1677910035)) (node (lf 11585104751532957843482) (lf 1144030862041055260) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16980353237) (lf 9298023806540972556346) (lf 16980353237) (lf 16980353237)) (lf 3408183))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 864779649745617040) (lf 7084369458605781860368) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 5302181895) (lf 123156577386536) (lf 5302181895) (lf 5302181895)) (node (lf 16577896691) (lf 1004407181514620964) (lf 16577896691) (lf 16577896691))) (node (node (lf 7379454317793767399556) (lf 98966985670684) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 90068884532266470469812234) (lf 105563317338136) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1679561) (lf 113261777895476) (lf 1679561) (lf 1679561)) (node (lf 16846315707) (lf 1098966279404814348) (lf 16846315707) (lf 16846315707))) (node (node (lf 10035244958226898321416) (lf 15033983072) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12148170901) (lf 12885426204) (lf 12148170901) (lf 12148170901)) (node (lf 6510288921) (lf 8265006135112823734324) (lf 6510288921) (lf 6510288921)) (node (lf 3473689) (lf 134151156957288) (lf 3473689) (lf 3473689))) (node (node (lf 12282159239) (lf 1135023667417153620) (lf 12282159239) (lf 12282159239)) (node (lf 69823350956091) (lf 6862963501421172195358) (lf 69823350956091) (lf 69823350956091)) (node (lf 193520556818520) (lf 9371846814931498893376) (lf 193520556818520) (lf 193520556818520)) (lf 3408193))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (node (lf 88253503491431971867082756) (lf 7822284257551779889168) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12101532535098123534344) (lf 7600896320263237877800) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 68727329300533) (lf 14161576004) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 15944059559947) (lf 138551552344092) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941055082509) (lf 7822239225953552613400) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728659) (lf 112162668904506) (lf 1728659) (lf 1728659)) (node (lf 14093884496544902398014) (lf 87970460073998) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3422724115) (lf 1144013269854748707) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544503578646) (lf 1135006070465789980) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1007691) (lf 7527109351664846848054) (lf 1007691) (lf 1007691)) (node (lf 3195173) (lf 104464745218086) (lf 3195173) (lf 3195173))) (node (node (lf 14563877001) (lf 9297843639466133225488) (lf 14563877001) (lf 14563877001)) (node (lf 140200551866527) (lf 7084360459103108497438) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892515) (lf 9298077857433082495048) (lf 1892515) (lf 1892515)) (lf 3391821))) (node (node (node (lf 11208417415) (lf 810727102260609040) (lf 11208417415) (lf 11208417415)) (node (lf 10847144912192706764834) (lf 10200776728) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15772278987) (lf 9298113868637915480104) (lf 15772278987) (lf 15772278987)) (node (lf 1040503) (lf 720654014831771656) (lf 1040503) (lf 1040503))) (node (node (lf 95117487743109) (lf 1008898681950724136) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369121227708629008) (lf 9298167903037351002136) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 729159) (lf 116561923440716) (lf 729159) (lf 729159)) (node (lf 139654889996480) (lf 9932505108) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 83417800140907063963435012) (lf 900822184887795747) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282405017) (lf 918839882200645660) (lf 12282405017) (lf 12282405017)) (node (lf 2056347) (lf 8265060179407863906358) (lf 2056347) (lf 2056347)) (node (lf 3178801) (lf 104465550524466) (lf 3178801) (lf 3178801))) (node (node (lf 10478164980977407000588) (lf 9371657637358869921808) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581247) (lf 7379535385880762466334) (lf 1581247) (lf 1581247)) (node (lf 16443547845) (lf 122606285029384) (lf 16443547845) (lf 16443547845)) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (node (lf 8191210140627843104910) (lf 138548129792016) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377215173) (lf 9298167906335885885470) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772246187) (lf 1310815) (lf 15772246187) (lf 15772246187))) (node (node (lf 92918464454789) (lf 918841536568459288) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727112224777) (lf 9297915701458217795608) (lf 57727112224777) (lf 57727112224777)) (node (lf 12322920488879339946054) (lf 7822257251347178405932) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8389615723) (lf 9127657480) (lf 8389615723) (lf 8389615723))) (node (node (lf 113810124955783) (lf 12885426211) (lf 113810124955783) (lf 113810124955783)) (node (lf 8929043885775664726162) (lf 1134999473395925020) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1826967) (lf 9371765743541136310324) (lf 1826967) (lf 1826967)) (node (lf 3375377) (lf 855781796473192498) (lf 3375377) (lf 3375377))) (node (node (lf 2080563219) (lf 1135017065582231619) (lf 2080563219) (lf 2080563219)) (node (lf 138001528610987) (lf 92369580261406) (lf 138001528610987) (lf 138001528610987)) (node (lf 778319) (lf 9371873833230728282170) (lf 778319) (lf 778319)) (lf 3359035))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 8265006124671624741008) (lf 7822239221555506102288) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13490512007) (lf 6862999535715749363752) (lf 13490512007) (lf 13490512007)) (node (lf 9224480056519836713138) (lf 1004407181648838694) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033271307) (lf 107214597963804) (lf 5033271307) (lf 5033271307)) (node (lf 837764100167843978) (lf 116558433779736) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1679505) (lf 139650057355316) (lf 1679505) (lf 1679505)) (node (lf 68727732084845) (lf 91268860657676) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1225005488064790536) (lf 16913031292) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 134702322573461) (lf 14227767324) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101272277) (lf 9371846808334429126708) (lf 15101272277) (lf 15101272277)) (node (lf 3391773) (lf 11006246948) (lf 3391773) (lf 3391773))) (node (node (lf 1261056275853262868) (lf 1135030264486920288) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 34638576148511) (lf 98966650126366) (lf 34638576148511) (lf 34638576148511)) (node (lf 876645) (lf 9298077853035035983936) (lf 876645) (lf 876645)) (lf 3522881))) (node (node (node (lf 1006706695) (lf 3473791) (lf 1006706695) (lf 1006706695)) (node (lf 99517413531813) (lf 7527172381168909221904) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512009) (lf 9371783751342576058408) (lf 13490512009) (lf 13490512009)) (node (lf 134706483601589) (lf 1826924) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 24740957921293) (lf 13087522846) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119232770189) (lf 7084387477402337886232) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762089264516544363790356) (lf 138550948364346) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114816703) (lf 1098966279539032078) (lf 17114816703) (lf 17114816703))) (node (node (lf 12013723795) (lf 878307492667850806) (lf 12013723795) (lf 12013723795)) (node (lf 12819292339) (lf 954863182198259740) (lf 12819292339) (lf 12819292339)) (node (lf 1827037) (lf 9371783759039157452854) (lf 1827037) (lf 1827037)) (node (lf 3162407) (lf 11140972582) (lf 3162407) (lf 3162407))) (node (node (lf 1946378259) (lf 837748699420655632) (lf 1946378259) (lf 1946378259)) (node (lf 9371810785588751548574) (lf 7822230222052832739358) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 8929278100447367282850) (lf 9371900862525073948744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408207))) (node (node (node (lf 13745036271623) (lf 878301992559493136) (lf 13745036271623) (lf 13745036271623)) (node (lf 127005875314855) (lf 864774695634042904) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928551710733) (lf 98967589650476) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523800631) (lf 87970057420808) (lf 8523800631) (lf 8523800631))) (node (node (lf 774698310208405636) (lf 11543085091) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 810734797835190300) (lf 1466419) (lf 1466419)) (node (lf 974931) (lf 116562057658446) (lf 974931) (lf 974931)) (node (lf 3260675) (lf 747687708834709540) (lf 3260675) (lf 3260675))) (node (node (lf 117108257235091) (lf 1008908582051905594) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953493673) (lf 1144019866924613660) (lf 12953493673) (lf 12953493673)) (node (lf 6510321741) (lf 9298086854736732602422) (lf 6510321741) (lf 6510321741)) (node (lf 3326257) (lf 12751568958) (lf 3326257) (lf 3326257))) (node (node (lf 1279072873654419468) (lf 7084306408210998558736) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 565315) (lf 9371783745845017919518) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 855758701561626632) (lf 7449944167) (lf 7449944167)) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 1597575) (lf 1597575)) (node (lf 106113677910169) (lf 7084360451406527102992) (lf 106113677910169) (lf 106113677910169)) (node (lf 8412670172896167502018) (lf 98967321215016) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13429788191944845590572) (lf 14966587496) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 110511187435657) (lf 1144021517937393688) (lf 110511187435657) (lf 110511187435657)) (node (lf 92919941079177) (lf 6862963498122637312024) (lf 92919941079177) (lf 92919941079177)) (node (lf 113813078204559) (lf 9371846803936382615596) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523833403) (lf 78074720927756) (lf 8523833403) (lf 8523833403))) (node (node (lf 927828394321764490) (lf 13423370312) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 29140480991253) (lf 837764092583575580) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002143725928598) (lf 7822257255745224917044) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3178773) (lf 1310828) (lf 3178773) (lf 3178773))) (node (node (lf 10268893331) (lf 1008918479804039244) (lf 10268893331) (lf 10268893331)) (node (lf 1126004372998078634) (lf 7084306415907579953182) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827023) (lf 9298167921729048674362) (lf 1827023) (lf 1827023)) (lf 3522875))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 352291) (lf 7084387473004291375120) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 9371756729744811786280) (lf 1646665) (lf 1646665)) (node (lf 7852679221) (lf 1728560) (lf 7852679221) (lf 7852679221))) (node (node (lf 10403029131) (lf 107215269134364) (lf 10403029131) (lf 10403029131)) (node (lf 1053944578863022218) (lf 6715425574329711493144) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1008919579920498832) (lf 112162400469046) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 1711436586065690716) (lf 76972793659404) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 88520417992841) (lf 819754092724666420) (lf 88520417992841) (lf 88520417992841)) (node (lf 134702322458773) (lf 819754091852234780) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272217) (lf 8265096207105371308084) (lf 15101272217) (lf 15101272217)) (node (lf 3522845) (lf 107763145932836) (lf 3522845) (lf 3522845))) (node (node (lf 10268893321) (lf 5829855753602429288464) (lf 10268893321) (lf 10268893321)) (node (lf 11732417495893935570974) (lf 109961766567966) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1892581) (lf 9298086860234290741312) (lf 1892581) (lf 1892581)) (lf 3227973))) (node (node (node (lf 4764852231) (lf 139651063988259) (lf 4764852231) (lf 4764852231)) (node (lf 125906229469349) (lf 9371864802941729341456) (lf 125906229469349) (lf 125906229469349)) (node (lf 972888033719779464) (lf 7822284270745919422504) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 134705544077493) (lf 122608298033214) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 42334217805837) (lf 1008913529518686238) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119165653132) (lf 7822284261949826400280) (lf 95119165653132) (lf 95119165653132)) (node (lf 134704738771093) (lf 113262583201856) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114833089) (lf 107761669537806) (lf 17114833089) (lf 17114833089))) (node (node (lf 15944596496403) (lf 1008906378532012067) (lf 15944596496403) (lf 15944596496403)) (node (lf 12819292327) (lf 864793387331960860) (lf 12819292327) (lf 12819292327)) (node (lf 1810587) (lf 7822284278442500816950) (lf 1810587) (lf 1810587)) (node (lf 3326247) (lf 11409391658) (lf 3326247) (lf 3326247))) (node (node (lf 2080595979) (lf 1143993478645252112) (lf 2080595979) (lf 2080595979)) (node (lf 1581121) (lf 6863008537417445982238) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 9298086866831360507980) (lf 7047258181) (lf 7047258181)) (lf 3375445))) (node (node (node (lf 40133852274697) (lf 1008913528579162128) (lf 40133852274697) (lf 40133852274697)) (node (lf 1035920284480454790) (lf 6198817661073102192664) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124496039062568972) (lf 109962706092076) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114783927) (lf 738665108900970504) (lf 17114783927) (lf 17114783927))) (node (node (lf 918828891447050372) (lf 954870334929666092) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 63225878470707) (lf 918821190502694940) (lf 63225878470707) (lf 63225878470707)) (node (lf 581655) (lf 138552693194836) (lf 581655) (lf 581655)) (node (lf 3326211) (lf 90170691797028) (lf 3326211) (lf 3326211))) (node (node (lf 117110136316053) (lf 900825489529700416) (lf 117110136316053) (lf 117110136316053)) (node (lf 105565331554472) (lf 1144024264971190300) (lf 105565331554472) (lf 105565331554472)) (node (lf 8389369941) (lf 9371900852629469298742) (lf 8389369941) (lf 8389369941)) (node (lf 3277107) (lf 13154222148) (lf 3277107) (lf 3277107))) (node (node (lf 10551960982613777399822) (lf 6641602564839673528336) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630403) (lf 7822284265248361283614) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 14161117196) (lf 16577781927) (lf 16577781927)) (lf 3490145))))) (node (node (node (node (node (lf 155655) (lf 3228003) (lf 155655) (lf 155655)) (node (lf 105014166282395) (lf 100065222246416) (lf 105014166282395) (lf 105014166282395)) (node (lf 42336097181701) (lf 9371846796239801221150) (lf 42336097181701) (lf 42336097181701)) (node (lf 7047028777) (lf 950349691261059092) (lf 7047028777) (lf 7047028777))) (node (node (lf 79791760605869319544422404) (lf 10200834072) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 22542605918217) (lf 7084261376612771282968) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980237) (lf 138550008840236) (lf 13758980237) (lf 13758980237)) (node (lf 206716105818216) (lf 747672311913824264) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 43432789811215) (lf 12215148598) (lf 43432789811215) (lf 43432789811215)) (node (lf 100617462112403) (lf 1144001175226662940) (lf 100617462112403) (lf 100617462112403)) (node (lf 1777863) (lf 6863008549512073887796) (lf 1777863) (lf 1777863)) (node (lf 3227913) (lf 91270203424806) (lf 3227913) (lf 3227913))) (node (node (lf 954862087049461892) (lf 1135012670153392192) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1531963) (lf 1144027563506122780) (lf 1531963) (lf 1531963)) (node (lf 15101305045) (lf 7527136375461634375738) (lf 15101305045) (lf 15101305045)) (node (lf 3506485) (lf 16375513196) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 106113677861009) (lf 9297969740255699828752) (lf 106113677861009) (lf 106113677861009)) (node (lf 1630279) (lf 112161460944936) (lf 1630279) (lf 1630279)) (node (lf 1648386740300103782) (lf 122606552743972) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 7379454313395251101828) (lf 1335324) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10994520700901422022666) (lf 98966247473176) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1843407) (lf 105565196386356) (lf 1843407) (lf 1843407)) (node (lf 17114816755) (lf 855771899526365196) (lf 17114816755) (lf 17114816755))) (node (node (lf 26939175854093) (lf 15033172003) (lf 26939175854093) (lf 26939175854093)) (node (lf 1387172460461703188) (lf 12080021532) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 5973385241) (lf 7527136372163099492404) (lf 5973385241) (lf 5973385241)) (node (lf 3375385) (lf 1098986071956291652) (lf 3375385) (lf 3375385))) (node (node (lf 12282159251) (lf 1008922877850550356) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 9371702681051725103134) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 7822320312737077985344) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3326271))) (node (node (node (lf 11074117765) (lf 3441021) (lf 11074117765) (lf 11074117765)) (node (lf 1466531) (lf 7379562399781945344016) (lf 1466531) (lf 1466531)) (node (lf 12101532535098123534404) (lf 9297978760649094119464) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7852564565) (lf 14161526846) (lf 7852564565) (lf 7852564565))) (node (node (lf 11476885643) (lf 116553870237724) (lf 11476885643) (lf 11476885643)) (node (lf 24741897609229) (lf 9297969744653746339864) (lf 24741897609229) (lf 24741897609229)) (node (lf 1745107) (lf 139650191573046) (lf 1745107) (lf 1745107)) (node (lf 2089087) (lf 9396142092) (lf 2089087) (lf 2089087))) (node (node (lf 10805715085) (lf 1008905283517022260) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 927840484519739420) (lf 34638307581975) (lf 34638307581975)) (node (lf 680011) (lf 9372080995515052818484) (lf 680011) (lf 680011)) (node (lf 3490079) (lf 11140464678) (lf 3490079) (lf 3490079))) (node (node (lf 10805780617) (lf 6862873421732043227152) (lf 10805780617) (lf 10805780617)) (node (lf 140200686117023) (lf 139648580960286) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925351) (lf 9298167925027583557696) (lf 1925351) (lf 1925351)) (lf 3408201))) (node (node (node (lf 10134610055) (lf 878288798419763216) (lf 10134610055) (lf 10134610055)) (node (lf 8412526037914533249156) (lf 9372080975723843518480) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893214411) (lf 9371864816135868874792) (lf 13893214411) (lf 13893214411)) (node (lf 1135041811574325428) (lf 630578717843881992) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 95117487743115) (lf 954855485616971816) (lf 95117487743115) (lf 95117487743115)) (node (lf 35737416572945) (lf 9371873814539030609944) (lf 35737416572945) (lf 35737416572945)) (node (lf 9003002018649834406036) (lf 123158724870216) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2072769) (lf 1098966279941685268) (lf 2072769) (lf 2072769))) (node (node (lf 46732801155093) (lf 1144014371850010678) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 1135009369000722460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 9298059833138968330294) (lf 1728667) (lf 1728667)) (node (lf 3260715) (lf 884784) (lf 3260715) (lf 3260715))) (node (node (lf 12550627475) (lf 6862900443329807499280) (lf 12550627475) (lf 12550627475)) (node (lf 175926223028272) (lf 9297978755151535980574) (lf 175926223028272) (lf 175926223028272)) (node (lf 7852564549) (lf 9298167936022699835476) (lf 7852564549) (lf 7852564549)) (lf 3539285)))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 1138821) (lf 1138821)) (node (lf 105014032031895) (lf 112159850332176) (lf 105014032031895) (lf 105014032031895)) (node (lf 97926681115941660810297348) (lf 9371873817837565493278) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742763) (lf 14966587440) (lf 7315742763) (lf 7315742763))) (node (node (lf 92919001325703) (lf 878304192119652376) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727112241161) (lf 9371657641756916432920) (lf 57727112241161) (lf 57727112241161)) (node (lf 990904631520952460) (lf 7379517379178834346028) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056315) (lf 97865662087176) (lf 2056315) (lf 2056315))) (node (node (lf 87420906365067) (lf 12483584058) (lf 87420906365067) (lf 87420906365067)) (node (lf 133603213631667) (lf 837761893560287260) (lf 133603213631667) (lf 133603213631667)) (node (lf 2023635) (lf 7822239241346715402292) (lf 2023635) (lf 2023635)) (node (lf 3195149) (lf 10738270256) (lf 3195149) (lf 3195149))) (node (node (lf 2080579607) (lf 918844288233209928) (lf 2080579607) (lf 2080579607)) (node (lf 11585104749883086422042) (lf 1135030259721961500) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16980353229) (lf 9371810782835944980538) (lf 16980353229) (lf 16980353229)) (lf 3424567))) (node (node (node (lf 2483101701) (lf 3375481) (lf 2483101701) (lf 2483101701)) (node (lf 1008894837821472912) (lf 7379517363785671557136) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 98531217785703672605851654) (lf 138549740404776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846332147) (lf 122606553202724) (lf 16846332147) (lf 16846332147))) (node (node (lf 1138699) (lf 98960543219740) (lf 1138699) (lf 1138699)) (node (lf 102815948431499) (lf 109961363914776) (lf 102815948431499) (lf 102815948431499)) (node (lf 13758963857) (lf 116560312827956) (lf 13758963857) (lf 13758963857)) (node (lf 16846250171) (lf 738667307924226060) (lf 16846250171) (lf 16846250171))) (node (node (lf 1224988445433233416) (lf 16912449571) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16443154611) (lf 13422362652) (lf 16443154611) (lf 16443154611)) (node (lf 729161) (lf 9298023803242437673012) (lf 729161) (lf 729161)) (node (lf 3490073) (lf 747687701318516772) (lf 3490073) (lf 3490073))) (node (node (lf 1253401) (lf 1144030866671910996) (lf 1253401) (lf 1253401)) (node (lf 35738356211743) (lf 7527046288075924013086) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101304993) (lf 7600977398250670227520) (lf 15101304993) (lf 15101304993)) (lf 3440961))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 88255274414894044227608610) (lf 8265006115321614434320) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12101532535098123517960) (lf 7822257249148155150376) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 68727329169461) (lf 1728616) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 42332338626571) (lf 139651063988252) (lf 42332338626571) (lf 42332338626571)) (node (lf 59926672416805) (lf 8264961083723387158552) (lf 59926672416805) (lf 59926672416805)) (node (lf 1744981) (lf 113262180548666) (lf 1744981) (lf 1744981)) (node (lf 14093884496544365527102) (lf 10738581518) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10134659219) (lf 1144013272338382900) (lf 10134659219) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 1144013269854748700) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 614427) (lf 7822257256844736544822) (lf 614427) (lf 614427)) (node (lf 3227941) (lf 107763280150566) (lf 3227941) (lf 3227941))) (node (node (lf 7969714099905612644488) (lf 9371630615761105649680) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140200551833759) (lf 7379508364282998194206) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990891) (lf 9371864833728054919240) (lf 1990891) (lf 1990891)) (lf 3440973))) (node (node (node (lf 13356032135) (lf 878300893047848976) (lf 13356032135) (lf 13356032135)) (node (lf 10847144904496058220550) (lf 810731499300290584) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8634004080183119200394) (lf 9371900844932887904296) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974951) (lf 78074452492296) (lf 974951) (lf 974951))) (node (node (lf 112709673787525) (lf 1008913530189774888) (lf 112709673787525) (lf 112709673787525)) (node (lf 1369129474381414416) (lf 9372080980121890029592) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 974937) (lf 123158993305676) (lf 974937) (lf 974937)) (node (lf 3162371) (lf 97866467393556) (lf 3162371) (lf 3162371))) (node (node (lf 83418980840614172431630340) (lf 900827140340645946) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953510057) (lf 927847081589604380) (lf 12953510057) (lf 12953510057)) (node (lf 9224371956932425629850) (lf 9298077847537477845046) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211569) (lf 134152364916786) (lf 3211569) (lf 3211569))) (node (node (lf 1279072873654468628) (lf 92368640737296) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12953575585) (lf 7822257243650597011486) (lf 12953575585) (lf 12953575585)) (node (lf 16443547813) (lf 1004392885984198664) (lf 16443547813) (lf 16443547813)) (lf 3391835)))) (node (node (node (node (lf 1138823) (lf 3195245) (lf 1138823) (lf 1138823)) (node (lf 8191210140627843072142) (lf 139647641436176) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111478853765) (lf 9371954882630858309662) (lf 117111478853765) (lf 117111478853765)) (node (lf 137454725709994) (lf 1826976) (lf 137454725709994) (lf 137454725709994))) (node (node (lf 92919001325701) (lf 954870333587488792) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727649128457) (lf 9371702677753190219800) (lf 57727649128457) (lf 57727649128457)) (node (lf 12322848423038629232654) (lf 8264979109117012951084) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8389615675) (lf 9127690248) (lf 8389615675) (lf 8389615675))) (node (node (lf 711647915559436422) (lf 12886237248) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8929061900174174208146) (lf 1144006672784883740) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2023623) (lf 7084387492795500675124) (lf 2023623) (lf 2023623)) (node (lf 3457297) (lf 12751994942) (lf 3457297) (lf 3457297))) (node (node (lf 2080563207) (lf 1135017070347386952) (lf 2080563207) (lf 2080563207)) (node (lf 102816351084699) (lf 6641584558137745408030) (lf 102816351084699) (lf 102816351084699)) (node (lf 1040479) (lf 8265096210403906191418) (lf 1040479) (lf 1040479)) (lf 3391803))) (node (node (node (lf 4630618117) (lf 3473785) (lf 4630618117) (lf 4630618117)) (node (lf 1008911880453030032) (lf 8264961079325340647440) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15503843527) (lf 7084360464600666636328) (lf 15503843527) (lf 15503843527)) (node (lf 2007157) (lf 122606687420454) (lf 2007157) (lf 2007157))) (node (node (lf 2885804043) (lf 107214866432028) (lf 2885804043) (lf 2885804043)) (node (lf 1053944578930204834) (lf 123155503644696) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1843401) (lf 102266795671606) (lf 1843401) (lf 1843401)) (node (lf 14020088513050675347548) (lf 747674510937079820) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 79724190736521) (lf 17046986878) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148056213) (lf 15033171996) (lf 12148056213) (lf 12148056213)) (node (lf 14564368585) (lf 9371864822732938641460) (lf 14564368585) (lf 14564368585)) (node (lf 3440925) (lf 90166933192740) (lf 3440925) (lf 3440925))) (node (node (lf 1261056275853262856) (lf 1144037461594194016) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 69823216705591) (lf 100066161770526) (lf 69823216705591) (lf 69823216705591)) (node (lf 942181) (lf 9371864829330008408128) (lf 942181) (lf 942181)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 3506559) (lf 2617319431) (lf 2617319431)) (node (lf 95119098552453) (lf 9298059812248247402512) (lf 95119098552453) (lf 95119098552453)) (node (lf 13490495625) (lf 7379562412976084877352) (lf 13490495625) (lf 13490495625)) (node (lf 139104664461525) (lf 1728622) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 42333143965709) (lf 864777994168983582) (lf 42333143965709) (lf 42333143965709)) (node (lf 95119165653132) (lf 7822257240352062128152) (lf 95119165653132) (lf 95119165653132)) (node (lf 102762974726248130400632852) (lf 139650460008506) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783935) (lf 93468018163726) (lf 17114783935) (lf 17114783935))) (node (node (lf 12013756563) (lf 900827140072210486) (lf 12013756563) (lf 12013756563)) (node (lf 12282388647) (lf 1008906378532012060) (lf 12282388647) (lf 12282388647)) (node (lf 1810643) (lf 7379562420672666271798) (lf 1810643) (lf 1810643)) (node (lf 3211559) (lf 11408900138) (lf 3211559) (lf 3211559))) (node (node (lf 1946378251) (lf 864770297587531792) (lf 1946378251) (lf 1946378251)) (node (lf 1144019871287689374) (lf 8264952079822667284510) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1876069) (lf 9298167929425630068808) (lf 1876069) (lf 1876069)) (lf 3440975))) (node (node (node (lf 40133852209159) (lf 878304191582781456) (lf 40133852209159) (lf 40133852209159)) (node (lf 127004935774343) (lf 1008889885857382424) (lf 127004935774343) (lf 127004935774343)) (node (lf 59928551661581) (lf 100067101294636) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114783987) (lf 10738532360) (lf 17114783987) (lf 17114783987))) (node (node (lf 918813498284261508) (lf 11544059948) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 32439284441139) (lf 819741997224149020) (lf 32439284441139) (lf 32439284441139)) (node (lf 679959) (lf 123159127523406) (lf 679959) (lf 679959)) (node (lf 3285391) (lf 90170691289124) (lf 3285391) (lf 3285391))) (node (node (lf 117110136283283) (lf 1008913531397734458) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953493657) (lf 918844280247222300) (lf 12953493657) (lf 12953493657)) (node (lf 8389402717) (lf 9371873831031705026614) (lf 8389402717) (lf 8389402717)) (node (lf 3162419) (lf 12751585342) (lf 3162419) (lf 3162419))) (node (node (lf 1302559) (lf 8264898028930557345808) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 7379562407478526738462) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 1004407179635572744) (lf 7047274567) (lf 7047274567)) (lf 3408225)))) (node (node (node (node (lf 1204363) (lf 3162479) (lf 1204363) (lf 1204363)) (node (lf 123705863954585) (lf 7379508356586416799760) (lf 123705863954585) (lf 123705863954585)) (node (lf 7822338331541218279556) (lf 100066832859176) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13429720636300764741676) (lf 14966587500) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 110512261177481) (lf 86863767650332) (lf 110512261177481) (lf 110512261177481)) (node (lf 11342766217) (lf 7379472332187444281368) (lf 11342766217) (lf 11342766217)) (node (lf 999912930287337614) (lf 9371900847131911159852) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17114833147) (lf 81373255860236) (lf 17114833147) (lf 17114833147))) (node (node (lf 927828394321764486) (lf 13691805772) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 64324987412517) (lf 900814488306286620) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777753) (lf 8264979113515059462196) (lf 1777753) (lf 1777753)) (node (lf 3227925) (lf 1310830) (lf 3227925) (lf 3227925))) (node (node (lf 10671562903) (lf 1135019269370642508) (lf 10671562903) (lf 10671562903)) (node (lf 1126004372998078618) (lf 7379454321087469649950) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2089183) (lf 9371954898024021098554) (lf 2089183) (lf 2089183)) (lf 3162431))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 417827) (lf 7527109330774125920272) (lf 417827) (lf 417827)) (node (lf 57729259987013) (lf 6863008542915004121128) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727329415221) (lf 1826864) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11476770955) (lf 109964249595932) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 6862999526919656341528) (lf 1417261) (lf 1417261)) (node (lf 696403) (lf 113261912113206) (lf 696403) (lf 696403)) (node (lf 1711436585663037532) (lf 104463000387596) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 9731956873) (lf 864790088797028387) (lf 9731956873) (lf 9731956873)) (node (lf 1098977826827436180) (lf 837768490630152220) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564270233) (lf 9298113875234985246772) (lf 14564270233) (lf 14564270233)) (node (lf 3359007) (lf 11006705700) (lf 3359007) (lf 3359007))) (node (node (lf 88520954912905) (lf 6346364587667236257808) (lf 88520954912905) (lf 88520954912905)) (node (lf 11732696719070832541726) (lf 112160789856286) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1925349) (lf 9371873836529263165504) (lf 1925349) (lf 1925349)) (lf 3293509))) (node (node (node (lf 9597689991) (lf 878285499884830736) (lf 9597689991) (lf 9597689991)) (node (lf 99517413499013) (lf 9298086833846011674640) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 8265006128515753967656) (lf 1663051) (lf 1663051)) (node (lf 1135041812513980628) (lf 14966161512) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 80999653353768227677749252) (lf 1135014319085289502) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611177100) (lf 8265006119719660945432) (lf 11611177100) (lf 11611177100)) (node (lf 121510330671253) (lf 116561118134336) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089185) (lf 9530310670) (lf 2089185) (lf 2089185))) (node (node (lf 46731190509587) (lf 1008906383028650038) (lf 46731190509587) (lf 46731190509587)) (node (lf 16577454263) (lf 900822184887795740) (lf 16577454263) (lf 16577454263)) (node (lf 2056415) (lf 8265006136212335362102) (lf 2056415) (lf 2056415)) (node (lf 3522857) (lf 11409408042) (lf 3522857) (lf 3522857))) (node (node (lf 3959676955) (lf 6198817656675055681552) (lf 3959676955) (lf 3959676955)) (node (lf 175926223028272) (lf 7084369466302363254814) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258149) (lf 9371873843126332932172) (lf 7047258149) (lf 7047258149)) (lf 3391829))) (node (node (node (lf 40134926016521) (lf 1135014318145765392) (lf 40134926016521) (lf 40134926016521)) (node (lf 8486322021408760414342) (lf 86871619387416) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12249124504285601153036) (lf 112161729380396) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577781943) (lf 90169080578056) (lf 16577781943) (lf 16577781943))) (node (node (lf 918828891648401540) (lf 12080021539) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 92484965266054652776169490) (lf 927828389891653660) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 974871) (lf 139652204838996) (lf 974871) (lf 974871)) (node (lf 3350935) (lf 91270202916902) (lf 3350935) (lf 3350935))) (node (node (lf 117110136283269) (lf 900827140743299136) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565331554456) (lf 954875276826345500) (lf 105565331554456) (lf 105565331554456)) (node (lf 6241820701) (lf 9298167919530025418806) (lf 6241820701) (lf 6241820701)) (node (lf 3309875) (lf 13154238532) (lf 3309875) (lf 3309875))) (node (node (lf 10551960982613777367054) (lf 6715389541134645952528) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1663171) (lf 8265006123018195828766) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 14966423564) (lf 15503777959) (lf 15503777959)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p32955 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x156c2ae839ea24b12fc891c64309ad422e2d0908aa157161429986432155448633683ad21111d1e3a381faa08f411c1f2511f8a72431a85dc1012175427e2ae8555213d44767e18830a237024c0448028a233192c34451178cda41a282ec5930a5615dc82e478d869a0e2c3c68797908a1e5a88ac84f0f15444e4188688a223424441747e9909e1fa428050c18cee19ec2ea504b875e412c860510fa12e0f9a886c5512119442e29c84e6a21318dc34447b58f6e1ed2883c8550fb3209c3ec510582ca190c83351039f22153c0f8510180fa06da87fc16503693ebe2cc83bb1f5d43f63228688a1c3131c32d90e0a1f719c47d150f98a5615e42d450f78b2619c434e83b721eb1b3484985a8a1e70ea41f150f185ee3eb2877c5a1079a3e92876c17d09cd43ae0608028a1d313ec22650e78d224232830c16303dd41060f7904120c1438e2d090e29f5f1a447d78f92a1cb14a42d350e387863e92870c58d09cd437e427884d211d43762bc85a4a057131c81550db8b4a063c40081fb0e931edc3a4478f906a1e3a86cc5790a5a16940da90d78ff2435641a872a9f5f3ebc84650d3a09607ea868c691210d433e2808727109e1fa2866c7ab0f66213c3ff873f0ffa07ec2a285a8a10f0ec4843908ea08f411c426482b905a20aa85ac5970af242d2851d0a30e7d432e35486a70ba942560228181003e03f23a3c747212a0f92864c59f0d560f3436c50c7898e162c27350c5898e139a861c41309c543060cc9076a17f032c0f850bd83e242ee065814aa173131c27150b78ffe1ff285ac52d216742642d450b183b207ba857c1ef215b414c394504383a6063c82181fa9f6b3ed40da40ad831e41da055c0ab001a02b2855c16520bf12fc82f50a98d2e1aea853c2f71ed94296182839ea13b165c84e50a3909e1fd2830c59720c142862d083c5213f06ac109509d8b521fd442790618e7e213483050638b0a418a84dc1e3021e0842833c527097e419a3c9c7b70f2542661f190978ffa42563ff87b2a1271fd4848c84f1099423e2cb867507621b32846c5970cea0eec366508b879206ac7d250638766418a844c6cd210f213442790858f560f8a841c1df0d2e42062cc819905ee0ed41c58797108a1d040fd507f8cea0ec4834507d8cea41a283dcfbd0d7541e64228842a0ef16641d581df03f541d642387e109ad41ce3fb8f94a0e3035c03e8e62a0df21143e3506d8d763ef47ca47e1906a1f82835c4bf0a42135c7e28f94a0d3165c34890450d9a210c4228850a0cf135c0da90658fbe211439450638b2e1a448228843108a1d04428906183f613fc366505f89ae1f8441a873703dd417635d85a91f7b3ef4421505b8aa21aea82cc6370d75415e3ff8746a0ab3efc0f75053908a1cd2828c689209f1ff43ff8838a09b0ebc7d3904b87c6412639f9047909e1eaa822c6910d75410e0f7873f2083213c399503f833e3e9281ec1e30425094601d8250a077162c20984e48bff14cc0db45fd8bfe17f428e502984860df41b1851d0bfe40a281cc839206f1ffc3975035817e03d2819c7310e9503fe063856e81f703ec00780fea05f091c81750318bda1982817c153066a3fa2816c0b7055540ae2c384e6a05301bc13e502781860ae2812c3f508ee1042811cfef0e954086123832f0c620c523dfc7f30f7d407e3aa874aa03b10d4014501b87ea13442075019848e171c2e7828100320c6280bc247002e007c14085c906314056305861ca02702c409380dea02314dc28e4fc7809a3f1a807c1e903ce00a2387c83f0e1d4036427882ea0171d943798fde8ddf1bbc00550098c2615ba803c53709cd1dde38e8731907a1dda380c7010e6140163bd882d0ec9400e30585f50c3a16ec40a883d100510961fd8424a00301bc28e4fff80d209f27fec70f107e1dba40ec27904f6005c2e382bc8dff1bfc40e4755907a1d52405c241009e17c41334759902a187a379c6f30eb11d862dd86ff10151bc63b086f10eda0baa7fdc2eb1ff31d5441e876c9fef007c15783169feb1db4176477d8eae1d8e41f876285ff053417f46f78dee1df2386cfef0e193fce1fd804f0be210827f8c3fb009e17c4211472382de1bee37d87229fdf20f43b04fed8eae1de641f8778800f08fc003805306020d0413f4feb90361c463f987108f7b20b43de4fe98c620c5a7f3c241009e17c41324fe590321d3e416874e9fc7185406482ba900f1bcc40385ba9fc31d8441e88149fbf08f402d826e823f213c39f411d823a005c08f4fdd8c620ccc3324fdb80ae17e41374fd9819215ba7ebc66d0d163f561f38fd3906620d43d74fd1906e209c3e54e81851a0a147404fcf8c260ae27e6c6af0d5a17527e5cfa904323f260f180289f8f0fec27085ed08493f163fb8fc3908a1f7a7e0c57903da169c7dfc7351f7b21143fb4fbb88c211ea7dcc59f0a3a1b4c2b74fb78d4a1b127dac73f109e1c9a7d9c59903be1a740fe8fb18d9a3ebe3a387ff10ad3eb60ec838a873b18542b7439b873a15b41cd4fab8c1e18727d4c1a503c208627d3c59903a63e6a7d2c1e504253e8e17b834c9f43145c2848f9f814211727cec5330d113e6e1d78f929f33073c7cbc09b06f93e562c985210ae616a27c9c19903f53e462ba847a9f1f15d47c6c5930b4b14b42d240c1817a03042b74f8b82a60c527c4c23904a1) (ReplayFast.packedGroup 6 0x191489886baa1c316640c781faa01b15fc0b290b0993f164c8874c9d82b606c264dc15b21891f4e80687d2992f1a8c35085d4992b19b43454c938aba15b436247c9906a1f225d6d0d70361280639588350e6b1ebc1f1434b98360d2c63d87350db6147c5d6853b0a7e14dc50091b30b2615e48d28aa5193e43e40b2880121621cf63db873c94032a7464b8c9502ca3e543fc88350e5606c403d84b914012eb65d691b1192646b429a9121154a327464f8081193315fc0b281b1215a42c2649d1b10a3e326454e8c93192e19b404086070a6a1a2c64a883902ca1ffc39781b0975b147c29e8c9b234e468a39acc7b06962eb436d86e5236a31e42bc859321f244843fb8aa5108a1cd4858914502b6059464690e1193d326e8d78c9aa35b46b464d51b1a346164c29590f9234a1ff43fc8aa5193a1ffc41a80810c0e20e439591a9a30606da8d1d1a319252eb61a58c7b23521b6c5d64bb3833e086c04e81ce975b306c37291b1236a164c29590f90ffa1ffc3d98bb3193246445d651b18dca46c25d9d1a507c60eac5d951b1a36246d664b91b3a24232828d8c5930a5643e43fb87fd108a1ffc39a87b307d215e417391b11406469450051b1833e086c04e81cf02b642c463c51a98db6306c1a58c7b235246c464e8c932243165c89051b198f60d2c60d86e5235f46b464b51218d3a44828d6cca10c0e14bc336869d075a46ae345882f109b213c2cb884d0d9946a636d91a9193a324c29591a4a35314a48d191a7991246962bc90b38b260eb4859477b905a1dea8d1c5290b26326487c86070cda4686827868aa33f1a742cb83b70cea1b328cec5790d3a466e0ec83b9213b4274278919989de3ec28cbc69d076e43c28cac52b0d3a0ee484e51938ce21a2a227c60700fe100c22747df8a721f7a3e2c4610a56164c30384030852111c24b91810f8903be077802889ab12fc26a518f81ae07c28c6d17b07d146263259066a30b0594833434b8dca0d2a3a3c5990e8d460e27f868aa283414c3d651398b06450282fc57f20bd442e0b5905ea1b705ac0f74a9b864207ba1a5c34b19091e2e1d9866d0b32063c299878b22711be600587f30df127fe2bc81d311ef166486d47df8cb623da39fc18f0369139e263858d22150d2e1a58c7b0b3243e43fe87ff10721ecc3fb88450fbe1cd4295857903a607dc36d873f046208cc8c6919106da306c8c184c70b1a14e41f481ef02b6139c27286371fce1a3430382970526327404e8e7e8e7f1b6c1a5859921f21fd4427873f1f4e1a944ff8a9b23120e1418291271912166487c87fd0ffe20e4295866d0d1218dc3624a9b8b322a6c648818f0cda0ecc89c49ff8db60d2c60d89ff231e0db42cc90f90ffa1ffc41c87b30fee21143ef8735183614ac2bc81d32322460c263853907d207bc173815b1406139c8c28637013a1a343038c9ca3230ecc85a518f98361b6c4ff858d06da166487c87fd0ffe1ecc3fb88450fbe14ac2bc9183191f0ecc1f149ff8b3243e43fa884f0e7e3e9c3fe87ff107214ac648866d07661a2c739860705ce323c25c89fea31b166487c87f5109e1cfc8c65183991a460c64f518d9f4e31da8c5c07b036d46262cc90f90fea213c39f81d3074e07ec0c78a98a30f056c0f74f938b320eec7c95185839e068c1be5183897e05ac32584d686971b941a547e58ffe1f9238dc7b70e35460642787d2a2ff1a948524a9f80f601fc54f41b9807a03d20d8c1b909e206c28bec5510a8607ba8bdc1b50e2b43543d745a78af2164c23091770e2a1c5c42788270fa61fec24b84ed0b4d45e625f852502d6192c2bf84d6a187131c861517781ae04c281dc4c7207545d6303852f00fe45ce214844ca2e31ed41f4516f87620f8a85ac59321690d2e36d834a9ce7164c739516d882a138a803c4c70b1a196c803516b8cfa432287fc1d103dd43b629390fe91ef131c2c690ec8697322463d88f71752306c2cb86a503ca0e7c17a834b21160c141c2821b13f63214173910fa1f22ec63fe87ff0f660fa21a5c34b076231da1a5cc1b06960e0a3c5c84f0f5620bc39383e70d160a5c0db434b8b4219b42cb903f0436321429590f90fea1ff442787ff0f161ecc41c83e70d160b9c146834b13fd23de47b83c9175123de1d3859711ee2ec485ad09921f123de1d381e511ee321485a8a9891ef0e9c2cb8c1b11ee086c88748f7833e165c60d85a1042223dc887c9fb190a0b9c739d10f21f123de2cb866d0222306c47b8c8504f214ac87c87fd0ffe1ecc41c83e70d16181c14b828d18fa0274739516983260d3c14781b6a2cf163c3625165831e434a8b1c16503dd434e2cc90d2a2c3131c876515f824a07c2898c689108744c442150498756063c1f1904920ed45761f1912d22b741e43d651598b0a058c8309157a15a06d28aac3b91f63165c7d8515382c6191489bc533226d45462998585097e059432184d7229f447434450898b2e42228a6c691228d448e25f81652245452e0bf8177005145262d081ab03ca08628a3c64520b945160ec9060a2871634362514181ae07b289fc4670add44f62b5848ea27714ac7ca864b20a143d62c985770d2243d289cc73f109a07ec2a886cca26f06d489ad0390d1144ce0b5857f0c96417a898c845106144be39d87ff109144b634b912b8c8a1aea894d0e90d093ec67d881faa24f)) (q (ReplayFast.packedGroup 6 0x491e8a784d6a48b01242105107892a441c3654fc1a1aa3f02921c4ff2375490605d80f8a47f1f24224523d8afa059c32784d6a41b14c431b84eb08024834224523b8ad2123a13ac275247319fc30052378b6608da91ac67d079e1b62919c10104311dce37c8772a4631f4439c522f80320602916c7d90e8948ae34891f8a45306d4913c4ff0d1148962c190530f9a07b42a7847aa447011407a5221a2f2192c8a743098cf20c2431a521f8a9a1b2a90ec5510d99443608f90911f2744347c9521b8c96059c89b52198c6e431290bc533221d1abe0f2830522920e7c1cd86af204d4856348866d0d95484e21f868487330e642b7521183ca086201fc03f0149483e00f8180860f069c1834fc18e861f5c7e05039a40640e48e351f9877647e4846520d89fa06da905c4fd0891482634e92078cda1b3264dc6371935481620191f4a407064c0db52018cda43d28ffc429092d1f0e3e1880ea3fb010c20f51fb88d215ba7e5c1ad1f9547e642b905703fd47de0c781d303f147d62b9864323e73e547e284d2a3e315e42d481d30fea047c0fc47e38fa21f8a8f7d11521f547b626a8fc30fee16a28f5c1a5005147a633691e78d221b328f2c21723c708440f283d2a3c345f435d4307860e056288ec5ed0841199e88e84d28cc7199c2e08662a3bf149c321857d2227135c8338fc309fe444a8eec461092d476e2d48fc509ad47660d28158a0db160c0b290ed080641b28ebc6f90fd5460e86a87f10a66460c87651d58b0a42a28e9c53302ca448c83281b2a3a304f404a883ca39f1bbc38e51bf8c86471a885d10b036d465602785f104d1442e86a87f90b5943e608f87f50b5943962308494a1b3414c41350cd809a1082836d06509a941ae0ed90e0a087056c863502d807e010c272502580ca147280ac6371fef056c2744fdb809613a27e5c1a700513f062ca91be9f6715fc8854e818aee41b2427c59321b121162c990cc907f166482140078486001a41ec5a11f9520d62c98fc08a47077c8ca444f8a46113a419c57320d520b629590f6904f1614830482587723eca411c59321c909462f58250903f1614822481d8b2643e240bc2451039204e2ec9014901308ec81648058bc64092401c28b1d011ffe0108ff685ff08fc17f47b7851e3f6a0fec59903f916b62c985ac860308fc1804303847e0c0a137c23b04dd09b611d826c855708f415542a7847a0a9a156c23d05590aa611e82a8881b0fd4206440f87ea103a208c3f50821093e11c824e84a708e412944978b2a125a26bc4bf09ad134e25f84d28b57164c2d546cd8b2e1b32100c599040107e62cc81f883ff16640ff46cf8b2e1b3a365c5970d95126e2ca849a892b165424a44998b2a1262126c23904991e763db879c8ebf1edc3af47898f6e1e222a9c7ff0aa51c663ff87188e771ffc39d471f905a1c7a383c82d0e0d1f0e41f87c28f7720fc3dd474d907e1d323f9c83f102d1f4641387d08e2f209c38b4501906a14023f8c83510651e1641a87848dfb211437e47cd908a1f323c1c8450f051c2e427870a8173213c05c4795909e1e523d4c7a910491fbe3d488128f831ea43e0442f8fe610ba389c7f30e251c263f987088f4b208c3d2472190461c822ddc83d0b751bbe41e86ee8fdb20f440f479f907a1e7a2ddc8030b751fae40485ba8f8720142dd45538fe2154a385c7ed0aa51bf63f785528a031fac280442f8f8610ba05cc70b0171002e37e800a8deb1bd400551cd8cda455634e81df22a909c611d8270a39706640fdc59903f5430e29b858b218547260cf82128da3165c36851c78ce23e727cdc5991f3545b62c6916c976714fc5d9503d8b4240f281fc5a1207d409e12290269fff090c7ff4fdd8bde3f727f4c2471fd13f3e1228fce84d3090413442678482099a20ec3fb0839108e1fd84228c6b132c31a4159899a0562131c24104c50996120826484c30904130427f848609fa140c24305010ad612282b484fb090c13e427b848609ea13cc24304f113ae26384ea89cb131c27244e9898e13a2237c3ff08dd107e1fd841e88430fec210443b87fa10ea15ec24505790ade12282b68577091415d42b9848a0ae224fc59d093d1b662cf86d8862f091c18b4319848e0c6218ac24706290c4612383108627091c1894f8b848e3e2a10bc5a1042d08462d082109f4b16847d242138b42084a10ac5a1042945261e491489fc709147f14fa98b423ea28e2c19d039d470e02180a28433168410c51c1886614728dfc1f90a9e125a8dec193237714b42d2c593036e435c2d251b7a2221a228c4c19306a145b6263865722d943760b3918889c7181c271509b8b42426a397c64f0e5d41d62c290b0a0df193c8db483783a63eba397c4bf0b0a1cba3fec7e510911f2e2148fbb089241bc3e6472f8d7605ac83a472b8b2616943fe87f90ffe20d441c872b23511cb62c990dc89c7131c0408533106e13fc27d81b70e5a1cbc41387ff0f9620e4225868d080218dc27151b9821e044401451238a66161489151a98a66020430391a8a36f161488551b5833e43ba2d4c5930b5146ce3388688a3631a5c82e51af90861aea8d6d0af036120de26385330c0e469c34584fd106e20e441387ff0f961cbc22581b10802056c27251a78a66020430381b720721a2a8d2c21f2115468e2cd821f207d443e33686910b0a) (q (ReplayFast.packedGroup 6 0x130c70682f10ee21dec37987ea9c1b0fc470652eb86ea32d2972c1990ce214ac1dd92eb25534aa42d443f7805a43840ff854b03a607740ed80550a0205c41fb91cea59f1fe43968b26a5471fc486a9356a07714dc861903b0c6e056c9724951847608fc1a7494d8dd64d5437d837b06ea0dbc651852b0ce2253437386e1158e4a8c564494d8dce1b844a68d47259e2d324a6c1990ce214ac26785770b521fd43fb87f9023e42443e687f121aa439c8e39193036e25444a686410c722d3c0e981f926ba28a425a84b91a6e34d430184c4a6bb01f40838d35094a34ea9adc5770b511d163a287d90e86166408384290a02151c24b53598a6606d29abc533238e326c0da53518a6a161c9a786311f164d42972c67125c94d3685c934d21894d561ba8cb0a6a7162c27553518cc217b4272534fa18a42e40a9934d809a06029a2c55b0aba0e82998c4b91fe54b762fe8280a19f035c0974df58b2a064c3388533085201f49928df5219d46e629b903aa30b011402484e4a2274c848dc8fc9a642085c10a81a91f912af604a808b00511bee88986eb06ea1bec55e8d3d06de34443738d430afa190c0c991851695477e05d811a8df7477c373911306ea2af437d836f2699477e37d8abd22260dd41b786432662477c0b28b3c8fd70c0c3db834e885f151c23084630fd21fac02c842e8df70dd49a244c58aee14b42c991bb036a00b42208077088a1fa42a384c508f611e430c87eb0df64b729a6cd1303264b1c5a652a58c121fbc3a94abd86ea1b9c88986eb06f60dbc5628ac3157a2b1c98386710c864a94344534b83ca085228cc50b0a3211729a4d1c7209e1cb29a2d113195d4cc695291c6a437177c7c4901f04dd444e90d837b0dd64c1c9a293310c9615cc0b39112a663486c9a2837b26620dbc92d8a70a68f3c4c772831d1df14d169988b34a687467c60953418ce24b8299ac67521e94c860f081a5042520ce3278832a3b715cc8ed51d983c2476297ac3c30429486e99886eb06f629dc99886eb26420dd41b78b892436064c5ab521b82ce192c1f8921b1dce4cd497a47c1831e4aea069c0d30f814cc699083f126620dbc1bd86eb156a4c1c325857f02d6491c37092f6a67f1824042933d8e12204299dc7f70e59455e0b1857922ae451299cc193109d4cde01e80f6a66b1b7433153338c6e44da910c52524414c8e8bc8cfea63b4c749919256a663058c77251eb835247aa997c07d0361465e8cb879710a2467a996c6710cda2d6a995c5970b2a2982994c643229d4c9e3f8868aa64b14cc03e9202a29f453c269531d83324c72991d0570f214c861bd837503094c7e32291b0a63b0ed487d47878aee4b82193c4d70f0e0c9a98dc61b0d794c66338866d1b054b8632292e0a62b19143218d3c858f4c5498c82c71ead4c6616082cd1d710b1e1638ebaa62b3cd498a8f32a62f0b041678f5c85930b247b3531585863ac2989c04b262317bc134530fa61e2edc1dc8cb6a61f0edc1dd8bb8a60f14ac9834fb5831e3ed4870530d80fa46ea985c5430b514c2684985a8a60f14942998ae8a5db4bb47905305909a16a21edc5a10b3e0f6a981c66d0ce228ea980c19303694bfe325857b248d4bf61dd8cc0a5f719148dbc691236e1b3297cd27d0d114bde336867115a54bd633686711b014bce29987f121aa1a2c27f81b4a5e3041c96b52ef873e3f3c1cd47e388061f8a976cf13063e3be2975c5450a863ec2974c2b10ba91e4e3c98858a5cf1494321857d248d4b960c991368f0f1f943c352e3a222467a970d13122594b7e3b1876ea5bb05c406886f8a5b7076496cc58503e14b5e74d8e6d02563b3241ac52b10694b562bc852b24fd49be2bc926e908b0ebc0cc884507c54b4e2bc881d1f7e49ba968c6ff0c3d3f8630785e10c3e3f8415552cf877627fa966c16303694b2e82981f0909b21343fa4fc59f8a45e2839c07b036106268299072830b06240088184a593035c41a52c782ca213a962c6430d114b0e32186baa583475483c8740a57f003c05252bda0f21aea95dc163109d1f0606b80cd081a002e3e0800aa573011c07a52b7818600a295ac16523bd4ace7ca87f71f86448a82ac1650afe074c82a872ca56341d4957cfbf0e594ab63188664a55718dc3f891c6a55344343fa52a787fe15ba8dfd1bf254b413c7ca413380fe04ca951c3bb21e94a862b985a8a53f146c10c529d87424a6e30a80c905713e4e3c8878f20ae214c7c9529983ca45fa94bc04704d14a563368688a527413c8e35291860a4a3e355839ea37b01ec8de528d8f821d4a945c1d303f54a2608391fe8fc715ec7dd87e309a54a1e3ed874903f94a16399811f2302496692c81f8a5071724330479d87161e744255281a4de49fe7df85a8a4fb20e493dd0b70b5149e605d80f4a4ef1fc434452758d561b62939c7f723c3414c83c91e0a4e3153423f526f83a607ba936c4610e1549ae284851b039d49a63778814a1cb10a487251ed8ae6148420191eca4cf181c8c95265a4761b123acc5bb0eb1498e306870aa25301fc3039128a4c3428c2d44635861e18d28f3c67523cd497e0c581f8a4bb17c4212525b8ce244ea3fdc7d90ff5496627e8496a4af0ed40ef91caa4ab100431b90b8a4a749343945251a0a607b2927c7ed0c4d493606b9224a497064c8765249879e084a2b4c5690d89) (ReplayFast.packedGroup 6 0x2faa987c59f0b424a966648bbb077233928cdc5850d2e466a950c0571099490e1da8d8ea45716fc15e51f9816e0aaa1ebc59f0b420f5a4f8c9f107b1397e091811c98e716742d0805f02410ba615f82e91c7e0c6c6398e5f057e0ba471f831b18e60bac1ee859b0b4208cc70b4e618c220aaa72fc12305d938ee2ef85f5254a093a6ffc5f50c1137ee09180f698e70afc3b8874f049e177c2f28e5e989f0ed466b49f780b609ba4f8c36d0461277e7c98c20909b17ec13748258b424c3a174c2e91c550cc62cf8c3085d30ba416a8dfe85d337fc71f8e1704aa0ba4198884d13be27dc63989f10cda2094627814713e5313e2b0855f189d31ce4fb92e513bd27de2cf814713f1277e2d0814713bd27c60a389f0909b0cc470b82550b36051c4fb433185d209546fd8331109a19b4412484d83be167c4268c4918e61fd408f81fd07560da46314c738b3e166c6398c4d8a5616b2426c59f0b3631cc0ef83b50a56167c2cd8c730b3a490c634433184aa15842af859f0b361554282884d18e631541d183a1060a0cc419983a7189243140cc8e6118dd213612a85610abe166c2aa884d18a20e8c1828333188a1b140cc922b18e1213612a85610abe21341d383a11841213642684ff03fe047c3fa8c4c989f0c141d14c4d89de16b2426ce3b189a314c2bb8691109a16aa626c59d189a157c2aa86c50cb6313c2958573248615449824e3b8ac2157c2aa850507460c1419883330d8a431471d8c4718da0664730c5212542428c0ff4e3b8d2243d4278852123f2310a6fdc5a104aa2e52174ce1704aa0ba40a189ef0de316742d08b95020e30a2174ce3b016e0afc9af83dd0de2048c174860f0c223982378ce3b26be0f7405b8255057e27bc0948dfb0c1e1bc4155535f8abe167c2cd855506721b14376535d8c124b2e3f7875c9f27167c2cd85a11f250ba696582e89f2730c45ca8c2d233a2c221a9c19907763e4c1a95355805e3e22975c5e525d63f967f2861ea5b302cc96c52eb806a3e2296fc4571fe54b6630882ed25974b7c155524d80b64932930c2ed1ffa0382926c5f91ff30bb47fc826ea487041c87c81fca41718c418a493b807a04dc49d51bb8a524d6a8d0c5290b59400e2ec9002a2af01a4261513383560f141108216812714e4049817b039d440e2bc8f2fa13216a2741cebb1e6a0b4c7b34e7d856e0af405f82de9cf70b5402380fc9a3316342c7842483eb07d4686c293051a0a5c73d41f583ea0a541448e8283eb07d473e4d0b8bde0ce43324bd18512093a0c1c00d0032060a5a2c01b003a43024a6c71b100124f610e8212915f035c09a42638bde098a207c64b081d22b6023826091571bec1c0478980160e02377d2cb0e811866093926103f114661da8bb4885f3efc0f8440fa2f205ac3f38789065107d61478f2e83e74abc8a241eb832614b48ab40af803e061a03cc0c1230a03d203ac5252265019e2c180dd03e501660f5854503e9002e1ba837b154e103c20083fb00160fc437593550a5a253437d84cf06ea0dbc141805915ea22b445788ab13a62cf49758671032646845a187f50fee1fe429b903b082e44543f890d525462d148e39193240606d42ae85710b1a01e403a8b4d0c7210bc1a78351029a0e9c0b89321042a084c38e80670dde02bc014440f80161bac9aa852d0df60dd41b7840f167a4bac0c991a116861fe429b87f121aa471c80a81b4881f002c20744138aea16a2005c05906ea281437593550a5a1cb43fc90d50016064c0db807d109e056c3fb905307e2253437d8375269218dc49e84130a3213a42858618927b4d24296872d0ff243540c981b700fa213c0ad87f70f9a414c5e785372076440c5e845198dd64d5400581930a5a1cb43fc90d5036e0fc428c86eb26aa002c9a486370df6064c427815b127a142c862855d218e0fc402c83ed042a3a945e4c049127524f61ba86fb0dd64d541f8800b0a5a1cb43fc90d5032606dc03e8413269218dc427815b0fee414c30c90c50aba0fb4109493b817603da30cd0e30a6e34cc68c81d925b214660958f0a8827064c39687f90af21634951850b0a6e438c68c882d0dba34d2005c6eb26aa1cb43fb87cd20a615e41f8894d0df60dd41b78bc90826343406b8619099e15e439687f70ff224ec49e84131a1a002c0ad88010e361fc4921855d0b1a344c28c8d0b00fa433c8dd81010316084228cc72d0ff243543f8852d0a6e13a431b8689236213fc68381b721c601cc28c400b81ae414c005924c88271cb43fc90d50f921fc42bc852d0b16104c921815b26b206c427f807d0d12342c31b90c2882714b420084131a1601f490591baa48714b427284eb0a6e18dc685868900fa490a005d0d526b207b497981b1031a06440eb85dd00f201f40055357817e03da881c0d70af218dc27486198802440a217c7cd0b26176c2fc842f0c1211e440686190b754bae296807d0b5a4b3e86b9202881f0dd402c89d28017002c20747c38f8618228d0c52d0b59383602584ea8fd7012c02784e48cf746842d440598dc201622fbc6372691130e14082f18cf61b6202cc37506de328c37593550a5a0dd414192eb05e2016490190d5259d0bc60c9884f164d01660918b27005a19c40c9852d0b2615e49a4872d02ba20b43fa87f9222a1fc434585db05e214042fb805908824cfa178c95107ba)))) (q (q (ReplayFast.packedGroup 6 0x125a9f5c18f0cda44da9f4c05f01454f9e34b869118a94f9631893c6a7c7420c62853e18c8a4f2a07cc0bf01f14f7e15783a0a7bb17bc13353db9a060ee466952fb8cda4bea218c59d08624042333c6070af6100c33353d58c8a4f529ecc52b0aea192c8f953d79f7a42a29eac66d20a14f4e32186451a1d4f4634b931aa79f0ee490453cd8c36036423f53cb8a5616a43fc87f121aa48a29e4c063014d47ce20191f2a78f17bc3304fd98b3e1aac7ec83a0a78b063c90244d78c96135a9e1d0330d994f0681681cea77f210c343538b875e0eac6aa5365a6ca4e2c5fa53bd87c6434c3d6855120f244aa9c6d15b0d7143769c684ff21b948b6230810703f248b424b53bba2b60fa2842c3b3210a4ece08f909127654ee617283e8a76f0ecc869855121114ed62d98f1ca4e3150c93850dd8af643729d9c3b32763481c2a890e0a75f0eb48239382a75b16cc78553ab823e42440fe8551240d4ea6299868aa74f19c43368d62a74b4e9432286431a554e96697864b1b8509a615d85bf04d14e8e1fe84c90a394e8607380ed0051471629c81752389199e2928666a73f0c2c0acc19d02b13dae7b18f6b09a23bb29cec43500e14e2e1d5938aa233149488c539ba7061a7417b939990a21e5c1c55397897e15ec37e48c5918a232401448b3916a22cc01446878d0e13bc34653958cda160432290688ccf199c346514f8a5e15ec201864b229d4e3e1d6938ea72719b41d99068a72319f433b8314a71f19b42bd864320d14dde3229376a71b14cc0b392fe8b2f0eb41d48b5a8a93165c84887e90a92481a9c5c3a9075a2fa271dc2931c754bae16992eaa49b0a3492653618af24aa2840c1df2101463e2c1918ea59b064c96652058a66462a81cc53320713a0629492048c9f193c7404bd187624d82164c5df17a10b0616082c8a3eb14848fa529187964a429c4c5332325480e2999202a0c7074c83144e18bda13829c3c691211d24f60cf893c9cf702fc73d538581860ad2924c1ab24914a661e49298a47b149c91e425184720942402c03710094dee0cf937a8d7f14d435f5313867a4c4a8b6c53722d94e0e34e83ad240d4e0617a838f26ff0a9416d51058b0a44129bec52520dd4dc60b59370a13b1a441d9909ca6db0e2c3cd879720ae21449b6537b843a438a808c4c720214de608f85990d2e41dc0ef84f70e154dde3369131208941be83785510e5d4dd60f285a10d4a163c2b7537383ca08429b8c5730a424a029b7c46123fd3cc61d4890a9d0f14d42c390b890070fec2e985c30a72139485c817d0cc10a1e0fa828710063cc41488e86a6db077c9b5c3b90d9a07ee27f81fa87270e4c2b753679cfa0b629b1c53f07f60ff47cf535f8b3e13241fe930f8cfa4c3a7a4c6a50add3cde1fd83ff1d1b163c247428783ea3a3479b82871e914c3e0d1851ca5c7414c8c752d99342266420189aea48719b489d46bf8b0e1392270c4e108451ae635c85430d7d42963969093233d40ce2a1855111ed408e29992e32325277e4ef85549ff30cb41cf4555824227c42aa8c7a9f2731043038d569cbb37146e08bfd25ca3572721c931126a17521a9c67506a51ede11d87b69c7f40cc1814e35a2fe1bb26f8c063014537be6f78df09c5f15842af859f0b4238bc1cf45558b3e166c3768e2b0672157c2aa86c49c57395471f82cf1c5538be1ae83d8855318441544e2d8c560c0a4f8c3dd0b3e166c4f886ec9bef0a4c1668c1a93e3385c1ee89f10ac2157c2cd85a10aaa08c41b68df7073e0cbc3624df79bee39224f8c59f0b3616844f84e2783be43823a8c04104c91c263a88709010537e616192d89bdf37bc6fc82911c5d37be1498dee9be3389c6f882951c852fde5fe840317ed37de2cf85a126c637dc9b08e01a486300a6fbd3630b3e16845ef8d63189f0ee46a44825a046094a378c60f05550cc6627930e8243048471f83310de237dc2b0855f065638041cf88251c6a0a3472e4e018b3e16847004df78506167c2d0827900c60cac6fb8e0187da0f626fbc5610abe37da378c36926be0cc671f812105d20a0c378827900c60cc47178def852e37ba198c28305260a4419846f186d20d743788e011c5a0a4c72e4e3786560e7a718c06904f137de1cf88251bee0a5c72e4e01989e167c2d08ce5261e1bc47004e25977633740838a0a9c1f182c30f4e0198e62eec1d88bb698e70ecc1dd8cb8989f167c2d08c4f19ae0ecc5dc4c4f8b3e16841d583ad178d20962cf85a1104a2f1c6278cc693bf0fc470b46f18ac2157c85243ef80c609f2198c27900c637e2179c06304f10ba617482f31c4a0a4c71b42f3851a0a1471742e99c4e390c1448e3082430ba49b389df26d6048415f86f113de380406582f302962c247108331074e16742cd85a1172a30b46148f93021627fc3128c211522383c7fc83c1011209e470542f3a6ce277c9b586f113de0e9c2cd85a1044e2e546168b0913fe2a42090c2e90196277c9b383ef26d61bc41ee82bf0b3a168470782f30ee21bcc9b6812118e601a46f68e0b254238829b6c0c305b51bc62ce85a102461bc408e8e00a6d70dd49b34e0187de38024efd36706ea15842af89df073e0c1472485a106622e541dd8c1ea6d314a46d3536785d2032c9af82dea6c716849b1936587660ec41d68bdca6c7167c2d08bc7075e331a9b0c3bb076e) (ReplayFast.packedGroup 6 0x1f443d6884b0d0e0fa489585f505ce153434a847b0c4e100441086bf0e9e056c12883289a7312ec50b4d338b0211c47958d3301ae31bc51d4d338b0e166c26381f11d561cf4a1a8045109603dc895868f018131be52c89cf0c0e0dcc4fc4b7b8cce19142c08b7b0a5616a456287f9074e1fc43448b8d8cd249d25bdc667158a517436f942096f3041c230928503e12b16322941f13520f8a4d5c1d3031e14cc8ac49a98f5e265627894468ccf199c4228b39216a0e9c1d98d05198a264e33e92748ccf199c6a18b4d03a6264c25d8d47096e129c51383b31a664a1c69c49938cce1b7c6a1466782d2340459c86df0947160c0e984bb096e129c251852f0cce0ecc5338de50fbb035c94481f10e7a1f6a333c1d30a6a0f8c86987ad0f5e13fc82987f10d1250ac0f744a3932a264c6ed80d109e250ca0b4c1690946198ca3c8cae82d305a42518d991a7e0eac0ef8b8b0b064134a3594531e2e35ec324c7ad06aa414c54d8f1289a7056c0e744a38cc6128c3218f20894705a465985250c9651448a78b6682d305a425184d328de32bca2c8cc089a733f4251c1690aea14ac2d487f90fe20f74251864328da134c8d98ca289a715d429585a910021ed43fc87f128c9128ea398b4d02d244ec338946f16b105a626981690946520a03bc07723ad128e33184a309a605a4324904d0c8a520467d86df1afa199c0c28aeb02c63b9a333cdd506e631bc3038f2c8c9316045c48b79169214bc9bb86df171905a626984a31bce374c4d589a91a7e2e2c2978de301a3160c0e9866d076649dca1983e3211218f43248195032e1eac3d687af0d36424482987f10da207bc0f8868b0bea05a406844d38946198c26981850a4a199c3218ee70fba41bc8318165158a1b7c56447dd8cce15ec29290dd164d199e2928b7b28ee34cc563818f20d9134e29284a30cc651d432184d303a641bc831904d20be056c658853d0dbe11c469a8d150806068c79391fd039d134ea3a86430946199c5a18b4b0806134c3ee909128921b7c5a746678c8615ec292945926ee2cdc36f8b5b16fa0dcc3338b16a8eb128ca398b7a81a303448eb54739966453e292864b28e52dee5bd8b4d171e453c3369474a90b063c0b181d30b0642be8579358a8f72c9c0b28aa6a1bb43749bb8a770dbe29eaa3bc52521ba192ca398a788947128ca3b947b290734f4a4086df1a81520633683b328ff1a44844547b8946198ca3cc6451e41128ea3b8de71a7e2e2c2c184a31bc71b7c6f444a383a626a44d5866d076649dc9db83e3211218f43248195032e1eac3d6869b2122128c9d590530da2378c0f78625021205a48eb5477a8ee51e465886df28f551f61d98cb4a8f7190c5939063196951e6a3b852520de2cdc2bd852526ee41bc36f8b3aa8ef51c4659852528e62e3c93b94758dbe2e4aa39c1d31f6551c63258cb2a8df0f74a36c5a328bd51ae6cc946987560f8aa33c2e707cd51961ee852b0b46191434483e30dda19a46b9c3a724e9211629588449a9f35ec6b98a35245a353a627c3bb189d35de6bb8a3b1aaa48b46c154558806134e292857b09a53f667ec856ea62b515498a8d42a38319fc8e0546385aa03e2a30c2e71859517e376945d8cfa0f2e1e59274a8b704040a55459875e0664a0f5277876619b49db83e309e249dc3d754578b024c6aa2ac31b262a192c6f3545383be0eaca2884f121a551461d581df07c6434ca2387aea50f041c9439288a89f3f54344544d87662aeaa25c10708c20ecca24885510ae1f6482b849709fa07fa8adc3ab2152456c1f14fd98d563f641d0846f8c2a11baa24c3b323d148b608384610b0216640ef83ab0d2e07f4916874109ee1bf2a17c52f0b02041c94487d7285e511e3f89226a88b0a941c654438802111a944c4612511510608080cb00e6052a9c6c2e527190d661ac851ca87f19143218caea87b14d4815538d8c364e341f4501d87fa4072a1dc2e5191150e63228cb4a81f1914a07543788021afaa1ac535230a4ff2a19c66d276d49563f887c90d1a495422354318f5e0f9a7e0c07d020e10a47e085fea43b14cc33683b3243950be3ea87db20f21d24895855103f148b62cc8461020e48b40fc84f30dfa1d02a16cfcb0cfa10d2a15c15b0c6e40aa390c40102db18dc743405d80ba076c0ee86f50e4205b29e8c58127a1509e3f890d50f1e4e248e393590bfe0d341a8862b029a509aa14c3b3075e3602a13c3031fda1edaa12c3b31a051de63ab87790605508e32b90c4a8430ebc661541f8b024ef2a0ec6570d894ec608f90912761506e33885330f561ebc88a87f121aa0d348e3832103695066a0c8d8b0766367aa0cc3ab07723722a0bcce1282b0eac6695283808e4f726e3c5bd25051e763ce90a895db2bb46ce90491b8d504e2e185d30cc109fe2fe827ea823172c2e986812745503e3218d40a48f1494923540d8176017c08b540ba1221b4292ec04f24b9502619b94078096099a90ec689105e047c848921d21c1501605d8116a807054c18b54019fe63a1a9ffc27904f601b42fe53fd8a6a40ac88e86bea7f7115c8168420a023032415e4435886a40429fcc241048a0b5a241c3bb198511f623e854109054fde8489206a7eb4fd41dc83b51b014fd66cf83bb1aa14fce12a82dea7e3054c1968314a24b149489253ef8b7e173c33053ed820e)) (q (ReplayFast.packedGroup 6 0x74ca0b90d28833197420c84ea93531f741a0805d02d20c6c4d48a7714e602de295935b10021ed43fb90790fea1e5408f857703be02da4d4c9a90a562aac573c3ab220526a602e8ab68fbb017469f43f792a20fda02ed48100b9183629292c483fb1dec180405d80ba2e1c0fe8ae70dbe2da20fec4b10fba05a402e8b8706da129c25d89a903be0eac825860d03f926a65a884bb094e12dc4d44ae78c8615f48ad49a996c227544d48b5e8c1b14f42c3817d0d7e43142f693fb039e062c86941fd9a9e35aa05bc3ab0d2e42a49bc9077071a07f41f2838b0d7a18e43068195016e0c041628d7680bb1f740d7816906362b9c5c3805d06da2ca202ec6430afa149425f85990ce20ebc0cc91b326524b9c41783f50072047c88a87e91f3607fc4a8805c970f05a43ee904d06da12ec1bc86df1476312417393ac95cf2b9c59a8b8715cf12c45734b878fba05a4826836d19812b9e1c387dd0a7a06bc0b4831b0b0e05f41b686bf218a17b49fd91c520422b9c36f84bb096e2df45ad89dd094e26a45c345b7860616dc1294ae7a09a3c4c73b8ee505fe053401687238e461dfa3eed4810fb92b8e17283e48fbb12c43ee4a5d8e2a0fa242bc0d503e11f7636f87dd15ca12ec25384b714b91f7636f87dd15762cec0c7910519fd1f7636f81690976129c25b87dd15c627745c3885716f92b8e29985870a6a07dc793815b20561afc9fe94350cba4fec006800f02322b8c8388a1695c729649788dd08fbb160453d89cf15ce2b8c0e987dca1774124595506d80d2045a82fd18501ed014620b902d230a1fac028477782de1ddc180505788c248c423d4f278e7e42b479350058a560ecc336818f276640cc6b9c7f51ae63ec27e0c52b26b53c9e0e98f269bbf15f48924ddb83a607c4576d0bb03f105a657683dd02d21bb26e7c6070d0d274e17383e882d312c44e984b102d1297652e8dcf10ae377a0b4c16915da52046794dd78de62132637c57d21512bb65768cb30dbe2bb46eb8c6f0d2e50fc82e8cb09baf31bc824869702d22bb436f8cab0b1632c4553905d0a722c9c31b90c51bab056c9694c6f98de2bb46524d5187563292637d45d15da328c8268b2695db1b7c637900520ae3754576852b216a35447e08b6703be51a482490d30f5e29e427f83730fe21a2c3038b1495db05a41ee8d9d15da375c6ed81df28d214bc86987af09fe1fc434583730c0e31c26eacc6f200a375282bd00518de514c66a5031a47e1fe2802cc6f0dbe34fc6ed8ac5216a3f023c8c67103321e427e0c84516b1376e6bf904d171d1e461a68791216e415c6ed4dd78c6e37846eb90c326293cb68d9882f1072047c85b8ddb9f3635ce2a285a89aa331bc36f816919d234046788d5119fa453c59c4d51a372056c9698b3898df1b7c322866728a60ebc6378d51074e505482e868f0db13546334867d1bca3542637c6df0c8a199c637852f1bb635cc3348689107242dc9ad94209e4f16140f74ee78a9a15048954c6f82d21b7c32294530cce0e9c1d78c6f1a7e12b465d4de58aee2d1a6edc6df1a7d31be666899319792d1e29592f8958b0ebc66249d382d233c24d4c1070a5e19c41d781990e8a07fa42bc18f1f811c868b8883a8ccf19141f187af0fe2118c9de854521a5118e2789226865326a4869416988c60ca433381691a42351c1d5866d0d3a455490384f110ae42dc39084131a851c86333832902d234841d584631a8e1a74903885120a6077c25d8a27231e2d320b4c46307ba1bb423183290cce05a425d84b7094e1c845a389d3245a2cfa231c32919661b7c1948581158a2d2c29585a90fea1fdc08f879520f231bc0ef83ab0d2e4de483b925721524f441c5838d08c611940ca8639060235de80282aa98df0ca45628667167d2b162c0859903a6384463786971aee14ac2d487f50fee414c83c8ac503e135de36f8329196131be333832919492b162c086498e1611d435e44a389fe4c9a194c64907ba1bb456286490cce05a419484a3172644845b344a38c8a5204a298b688653129c25b81d30946413478f8f1b135652046bb832918dd2b1632483dd09761bb2324c6670dbe19245628b8f0a5615d42d488010f6a51a45b34ac58c8a514c59546498dbe199c2c18ac50c9242d46eac3ab19a9374e27290312189192682681d31b3a35fc1d5945307c6192478b4ac58dbe199c2c18645158a0e9ca0a852b0b52451c3fc868f0fe21a2469cc6690db11e161498f1a8ccf1e1433385811a72374c6ed8de51ba93aae30d80d924e2515a6f2c58103a632c429585a9213a1fdc9718a289bb7374c69c87850cce05a425b84a70e422d3c4e9944b168d1c862c0859903a6376c33683b30d2251247d8885109ee414c39086fd08ea07c26edc1d3145234d43ee8d3a9ba734e425d87850cce16046e98dd5969614ac2d487f5212251245a74dd39a7212ec3c286670b02074c6e9909d1969374ea408d449a731e146e98b268e431f3483c8d390e421ae26e9c785209a1b7c6518d3f87ba517a69cc5810d7a153423c4d33a25e07c25bdc1f903e251042ff478596f60f743c288218b461bb23c2cb7b0cce160432293930f0a2e4425d84b713ba129c5be942f170d1e163338ac528b22dec2c08645272605a40e989ab284a12ec25b8d331a720ca6322858101ae4e340f887370e72414c39e87850fe2) (q (ReplayFast.packedGroup 6 0x74c8b24b7b903a20043da83e3289a20743fc90d50fee414c3fa811f0af2074c0c78b7a89c301342704f1185a63c42942c58f1f6d49f61e592c5079649f422686db06e64a1291fc82f247e20e293ed0dd079649f4962c6e5166d49f659d900514d9493e927881496bf1ea43ae444d96be0f2c372844d18592d7e1e5844d16be1b6c8c88c30a4ef139488e90c496bf2c24226cb5f0a5e181c93b81d309460ecc1e586e521ba340c93b81d316be181c2978579103a1fd43fb87f9023e414c3f887c90d1613fc27d81f9089a040403990bc8947128c1f15277879643745af86e5166e49dc303852f24fa2cea93dd27b0f65128e86984a30f5d49f633691ab0d16150c93e51ab8cda46aa957c04b04c12d7e5af86e5079536068268d808c3305cc30c52879af2453c6884b5f89722d7a942d285250e4a2692f83e2a50f21145ad5285875e0ecc5ad525f8a56497a93bc3b3167507fe0cc83af03fd499e29f817b00a12d7e5af8ce6a37f461c8624b5f96be2cbc8df90b4a4bf1eac3d9923fa12242dc3c54b5f96be5174597881d0fea047c7d38cbaa463091c1218366a45b0f8c3369089244f1eb4829917c96bf12e45af51cd875e32da6eccfa7214620726c8c3b327152d7e1e586db16be36442958ae722422df26c8d1211bb12d7e8e68d91216a2d7a8e6c3ab0766364a8dfc3b319d545c631b943ca2871b6ca124b6199de414c5b046358ca618d28a0c28b2541439e12382450735437636d83caa17f196c8a1502b8b1a196c7db43cb879640aa7f6c64515db1fc48d943cb896a0f2a224c42908910f2e25d91410a560f2c02e859915da3fb46ac8db1033219c425f864323ea4d6c3fa87f909721fa43f892131b453fb625c852b26b61fe43f8857719be190c8f991b31aad3a063218d858ce23792576d0dd0a560f2c02e8aed16da36c4837836d1a4d2bb602e836d274a46c425c945f1b123a046c24a75a38a00a2225c15b24dd0f2e53a83cb00ba112c6708fed00ba14ac9ad87f50fee1fe408f90530fe242fc1be809b194e16140e9864503e2118c57650bf95962b04346c6452365112e53a83cb1fda01742258adf03460dcc049945f18be34b432285851b163c8489693dd108e3be43f8868705263c2a225ca7507964374376853906e6068c263805d0b3e19f428e842728be14e4295935b0ff21f243f887f720f2414c2c2926f02b612e40e790e700e6112c3038c37225a312a225c68d217e112a873cd85225a349286ecfed21b929d602e8ce11fda29d402e852b26b61fe43f890e70ce21a2c25c8cd90c0e2ab48adc3791845439e295935b0ff21f243f88fed00ba2b2c29c837902fa310425c8d570c0e1a34345863709f6510c274504b8202497a53ac05d06da2ab21e5cfed00ba439c53a852b26b61fdc3fc90790fe215dc295915b1682191489691b316ba2d4c344904b0cd20f2a8adc37906da2c445a98d6509722daa8acd0ad0e7d44962c29124a2ab162c2b7514180ba33827f6c4bb00ba3fb467051258c361f7489786bca1cf01745b94fed9fda40ae02e8ce29fdb40ac295935b0fee414c0e987f921aa1fd408f85771fd9437602e8aaca17f100485dc63709d13fb685f8feca09719b45ba502b80ba2cb27f6c1d3031e06dc0fc807328b53cb61da88f69e4f4abc96d4ddb90a61fc43424dd18c8646c232ad0e7257a2142184c655061123de2bb88f69b0f063c6c391cd1b6d35de02f80289acb14bc9334a358a4a0ca632191b282d30f948a081f080bb05a402e8379065101766b28a350cda01749db8d6b831e06645684d6586520dac0b44329865228d402e8cc50cda06649db478ba616481a30cc1e7273d0ca630c8329146a017455c818f0a6648743c593b30c6e1c9c39f815b162a43b4a1e8c6c9a9f1b1c621c3dd0dd92e1e02e8ab896c3160c0f74a35865201744d4c6df1a091f762c180dd03e10ca602e83291a010fde02e8d0086530fdc194881d0fea047c7d3805d19890fde30c832900ba2ae440e87f5023e0f740c7907728be0fda3c8ccf9020e28521fbc05d19a90ca602e8b38860715f417fc643215102de19483e280bb017405b87dd05fe413466142ff970e02de1fb805d07ba1f7437685770f22074c295935b0fee414c0f892d3135205a418d8303016e20043da87f90fe20f8c1f483a705fe49d433486890d160de43218c4305ce181c51a84b91ac90bfe01981af02d20c6c26784c70a720bfc1bc89f1183e4ffc7898f0106560a1477c42ff85fe1c8e0a68722860702dc295935b10021ed43fc87f10fea445408f83028f2305a418d80b70a564d6c40087b50ff21fc43fa9115023e2ca4181c671075e06643c88f2d1f360d4434583e703fe18e40ed805b0bf20a341818fed04dd26a60b4831b135202de82580b68fbb0fdc30cc36d02d10fde02e87dd07ee074c8268619159e063ca1090d28c330fdc3ee8619209a2aa230cc58503a614ac9ad87f720a607c440087b50ff243543fa811f209a063c1f485ff0c3201cc6ed8a0687ef017459b8a6d0fba05a418d852b26b61fe43fa811f222a2ca4295818f21aa06dc39f85990ce20ebc8df83f69353211465b47dd93522d843ee90ba970f017459b4b6193524124299818f03a616143ee8b6126b61fd43fb87f91002047c82990d50f6a07e40f881b707d2049c0398ddb14112d8602e83dd031e) (ReplayFast.packedGroup 6 0x3c5c1c48f088b6f1d943a7877b0b6d40a61b090288e631cc4a354f6fa3c60f627a1c017001e029a79ccef91e160a147804eef863e3ba47a183211e710c7e7b78eef063e3bca7b7c323063a3dbaa36c017001e028a0b7c14d02dd51ae31583008ed71d743b5946584de00141555463835613ec2b68218a20314c4880545b80be477aa2cc1e10421415e2c1943d1d0e056c200905700b1514e0d0821b02220842922c5ed24890cd619a8f8aa8a3006400f811aa89b19c43c3544b85b21b147db86a3057919ee295867a9b0b19146c24def9bde4ffaa23c6451bc9510e29591f08263487c4a68130a0b34164a1e5441985a0b8464254339f7e41d2a17c4cd098e061a9e0c53902f64f02a15c631062549fe2c080d724fe4b6aa03c33d280d50a60e380a2a2af030c15e47e7a2f205ac3f3873d00b13ac6007811a85a70b4c7584fd98d56167c7ec44c38986455c0d48218a2c314e48b040518a6e014287ccc8518ee43e45d442bb8c260aeaa0fcc4d21264e0a24cd18121221262a0bc64324394fee2c2905320f241d49fd90a8a8171ccc420907523aa4fee0ad91709f7b3ef48ea4e8386724f72169c2d31d060b3476242d385a60b3c75d4eb19e823ac474153d78cea0d42936c613056d487e2ba85aa8f1316542ba926c82a305440c0454b843e067c8f1913489e71e241bf449389e6124c37e44fb8cfa1b6224cc49b093213ec90f42018a9608029e9c7f521224e0c3fc866d03260ec4a135135833e087c10b4fb382d63a7a6c8c1d91f651f2e63f84bb13f64f4c372866d0a66321c2c08d91190614d425b84a718fa320403e87cb08021394743815b0c6e44d40d847cb80fa1f2c06b8b18a7a731fc2c38589190636466c893d18dd631ea6c8cc870c86149402e938f175231e48458d9118ed4ef61ee93bd1752067c9ca83a7075a3e9463c53bd8d66017463d47878a561e1a9b2c1651f6943e69729364a1c30eac0ef852b21f24382851d25721463f029b2c6e1191144462bc882ca0331b9c64350178af216a2808c64320b936468d99111270d04ce1738132915722ac1bf41e79b224d920acc1e702b1185630a901086cb0d941c8901720320af203cc4c700f144a62979128a45314cc914509d8aee4272234c4690c2d4e2e2bb93d726b54dae0ef9091023e1a749b552bd83324e2a367c551257a1eb20fdc11f21221b3c368855103f53ac61688eb0a7674c4c36253b187fe0fec247539f8d221af29c6c4cd09960c52819c72721aa047c3fc8f8d0a8a43827d8c52d031e0eec33a92a9206615147d8538b8cea3ec29bcc52d26b5135e29584d6a12f425c2d6523f8a5648fa6b9d033031e14ac33693b11ae50426084862523ad4cce0239462a65315dc8965327820247fa985c72b19954a9e26492a6a5ff502c3fa4159861a0562526ca510fbe293297cc64b2365135e2b984d6a5e3063c9ac52879f7a1af2940c3ab0ccd496e9e98d7b0c96344a8e6c3ab2399496617282e7183544fe2ce913ea217041c8c0811f0aa2153492c50eb8836139286ec07d221542f68dc90c3209f056c999503188d20ae26d8c5750b521fd408f918116f71184083925896d740c44114b118c963e548278dce889b15e4940444b96f621421e5c4b5089611341e586e519c1134e28881a121d510de21b851c8897113422584d3250e2c446ac925b1b612c46943844b0b462dac22690bc89a7112c2d18b6b09a607e42268b1121ba36c45b68fc59f8a3e5286ec44d03f2168c2698b6b08962c4485ed3d919bd2c462958d271a5615d420185a90ff20dcc3f887c9186e181c85e8446889714ac22683cb1622112c6ac8b6d0db64d846db444b962214ac22685750b521fdc3fc90530fe2437497883cb089a4e9c0fc85390a5644242c6844aa5e314ac5ba92a916a54a1e22685a309a6329a588c1f90796168c5b5852b089a0dcc36d8b111b6e31645b6866d0c0e15e433d4b118aea11340fc85a316d60f2c2c6853906e61b6c943866d0a5616a43fc87f10fee414c2c6868b168e181c31b844b16214a1e29585750b521fe43f88c630c0e1a2c27d9286a5cf181c34552878a5615d42d487f90a7249525b5c44d19c2437426984b9089a36b4336844d1b46349429581f907964a1c3368da30aea14ac2c6853916d616a43fb87f920a61fc434486370897112c86252879b4e4bfc0b58b6aa17b13ec34544d3889a338422684d321ba14ac85e936119c942f622681f906da32e20fcc4b503f1361e0b2926e804b004c012818083f30f2c372844d155a134c22690dd03f242f467041f9889a33840c7844d2576329c1e5858d0cb63edc1e5865b03a6063c39687f5023e07e408087f921aa1fdc829858d0a6611346c3926f02b613ac200928700e606da943c72d0fee1f342bc844d0296032c2558fbb199246746df527d818203f285ec4d3089a42f28b2c637252942f60c792c719bd412e86284eb0a6e3fca6c0c57302ce192c9e54b7b8f2e0e32269cb2d089b45945bd927d089a0f2c86e92e70dca413404d81d32096434c1f1818b09fe1ecc85b881d250e360429c84d325c5412e82681d3076650a468a8579103a4b4c8a787f50fee056c6be811f20a614e40e7904b21794b9e226837316f54b8e8449227a44e0f8a962c04b030d4596226837916f70f2c3728b7a849f17941274b7ba1ba49f45bd9425156e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b3449c852908261fd48c0936f02024ec4a318f310a52440a9d8c8d50a522b9a366c4130fea424434e83ad0d9a13d42dc4f37923e24b479b88a8a4d349a430f4f3783b215e429485ad0fee414c0f880cb1e6e24d46e893b10b162492a84c71907cd541e2c58802aa0b07648c7550389920ff429c8f34aa031b6c4da54ff8a72163427247fd8c86183442191d48d0705943fe44c58aea46ec3fb9079225a1fe486a87cd0fea1a5c30286030a6607648d885b90d0618e427b84c4a6271afc9898e86a8c70f3ca31463d8c7a400aa7ec11b043153ee0ec85790e5a10be06a842e9f1b15dc7c687f720a641d40b28924a3e714848f954f98046007410e819f0236085aa7bc1df03b2228274dc1071d351c3634b858525b641d435e80330166038438686f0a9eb1a7434b89baa9e742dc39d900d1f2a232a38ac53321e61c5498054f18d4a4a9aa77c23100b931be3068643106241e463754ed8a721392953c5a103ca4a9aa4fc52b293d53ae2c38802a9d318dca65c5392995539e2d081ab274553962b2855f0a39538e2949172a46707449195159a2b20162a70c58d2171537e0a380faa4e71cb40b19272a9bb0a847414eb1891603da731c1271cc5061e0c3800d1d61536ea6d8a9100fa3092a6dc07b00fe2aba86bc19326b2435c2d550938d3a481c84985aaa1eb19d487a8a6ca66b14b499a54d98dce3412a6bc6eb19615356297910ea9a71e3c9eb54d18e5a2a623c9c3b70cea1e4c8cf541ba8361ebaa67c0d719e552060b1857f290153360b1922ca5e3056c97847938f263e8e0c98fa2a987530c90f4fbf81ae487c7df8058a99705f427454c983a6434a9cdc3b12735531e0cf83d304251f0e323863b0f853a6e06b8e9aa6231fac9884f9b8b4608aa377c58301ae074c3778f9aa98b083408e54c39f7e463a1cec39d07490cd63188334a983064ca5fd00d297b42b4876536583a6149c9b2518b8a5a4b3254fc52d0326462a13dc27b1c6209e42e5800d1f91135e06b8a9f1cc5059e0b384d6a977160c5bc50a78752429aa5cc1d31f691d162978744821b07dc08654b78a3a0d8c13f4fdf8bf23f7a80dc5f520354b2e3aa87b69fbf18249658fdea6bb14e485c4f099e120b14785501ba6ba1eda01cc039203509c602b85f9051e09c2a5ac061037a028aa59c01701e938b60a68e2ca9630d04a57c1af07052dfe5bf80d9142152b615f80faa95710f4052541b8ce2506ca1354a981960b7aa53c2290795506e0c9941aa94b327423154a38446422a951c193254507ee1d981faa79b15e40ec80d5085e16aa946d28d04a138360278e0c90ab49242b692348fb308dc119819f24211e2e23093cc8a8314ac2a091ff23021f643fa88550f151506295866d0a9a150498251b78c8619b48db5293a52616aa98dc585263513560b284d483f308c40fc54a1876627fa97fd2ff0e59527e32191daa93b43bc1e686ab0a361b62a4dc7dd0aa2515a9f0c58502c64f82a4cc1e50add0e661cb8398a86320c441c883b20a640dc3da816300b250c40d85497807a0294a4ac01701ed07b62bf816503d948362c180d71f75327664e920ca92716342b7549183a64272897d12f103d523e0f2819f0436084aa46c19f04364dca3f1c52f0c861f8a2a9c697097e190c2a9884918dd2de60e980d716f150c609583e88f674354a1847198e321eca932c58f24c92f262458bc8a80f17bca03548b83ca1aac1e683a0a8cb17ec3089464a91319b436854878c0e19b433d42f185e209eaa41c57d0c86445a16bc2c705ae31ea5d6cbad0b5152063259246a133426439641b3824a06ca05ec0bd01ed44669de9118a8e3091c12283a4a7db132c18b53d19fa245d22a3c5950ce206648d9882f23021fa42a393eca3df01744f249958d2e191417b8671132a151489592e1108213c48f749958ce20e2c3c689950f31446688c8bd8818b031408d53bd8c8a192c60853179d46049473a530fa39a2edc1d48bb8a233190c5ea4f358b3e4c3a032c45500ca10ea799d43f28e233f2642ccc917760ed465c44d3833a134a63ac66d223108ae6428c75153208ac36f8c888f970ecc0e98691211213fc869422b8f9608ac63d821f17520ecc33686e528fe321a63acc8516321b7c6448c75242e4c5a63acc750f963ccc5d4822518f63cd463b90d1262f1b946434f359e662ea43e5822518f62c648908c790cda088c4fd9299190e4544348858519060dac60d925900f60fa43d687af20f2435464e90589e671b7c644908527a11f2e2588f3315321b7c3e58c889e671b942588c8718fe12ec37586df13f631ec64493bd1e1631d41bc925885833ccc98b82c11ead3cce79a8f41058a3cca3fec64323aa1ff46ef54779f5e3402a3ac1e30421376e3368ddb279d4f7e04880990052403c9ef50db8afe436aa39c21b236940a681493fea5eb089497a5399833e087c9b950f58a5a43d29b6c69d03be0ee49b652b182c64ac2900c6070cf53eb634e83b705ee4e648cf47db8d2e3eb23a4c52b2401166693d83e4840316643eb87db0a021d2410051fba3f6175213ec06f04f951be2bb852d24f643ca3cec6970f3942ce29590b2a53f4a7c36c502d817e4ae25b5c52908522daa805d02d24ed38fe2c3902d27f9202607580f3005116e620987890fe916d6805880884a716d42dc8e3f04a547e630791f8a3c7) (ReplayFast.packedGroup 6 0x16442b8852b0b521fe43f883fb236618dc274815b1f7e222ca398868917f0f340f28023003a22fc44648fd91ca1aac95385710a5616a43fc90d50fe20fec49288ef121623ce8e39015260123be28490c891cb1aac95385710a5616a43fc90d50fee3f0c36d916b11ca492c891896491cb1aac95385710a5616a43fc87f10db6237c44d83291119237e1e681e50046007445fc19f28e653f2449c991117e255c925889291bb19b4898881e9087190c3368843103d236e2cd83ff099216247a448d994ba4c02465c8b701ae25c2451c5531225228686c87f690cf008c00e885b8236452241ac15b1f7d200e2bc91628f13056c31b87388dbb17442e985cb0b86390a366c643134d154e451892d0d9a154c49088a90dba1b9c3c4889b0af2076429583fb1ba246c47e088970c6e1fdc829880303de22540ad93528f131cb425a87890af21fdc829914507f6267c8d88dd120ea18dc4cd815b09d214dc4c7872b001623923c4c5790fee414c0ec81f10fea076441a87890dc253d241ac3fb1c9611dc7284803a0f2414c2bc81d90d2e4b6c2dc86bd08ee392a36ec86911521b342a9880310ce1b7444e88971ba220d236ec5790a5616a43fb8fc320a60fec1ff86dd0dce216c891927f25b6266c065848e8dbb15e429585a90fee414c0ec88a10b1e1b744d089af01ae07b2450c57929f614ac2d487f71f86414c1c385d10046216c89192db11fa032c15e82da90cf15e429585a90fee414c1fd86e710b646c493f90750c6e056c275858b0dc2268242dc6e1137520d636e889a90071b3444589210cda22a42bc852b0b521fd4848869d0d96189431187f71f86200c49a9123106a4f342bc852b0b521fdc83c905307f60fcc8d8927f20ea190431c86370d7a056c30f84eb102a162c42d85ba906b3e344d648038dce154a366c8a9106a154c37086cd1272467446a46cd8aa61b3441a8227097217442e985cb0b86219c1e2909f0dce200c48e89251c8646ec3218fbc90cf154c37088670ce219b44b448678aa620d42bc86e10a5624e448588618d3a0edc9824835914624b2366c8a3125a1b342a9883511521b8443086e711b2237ca838dd111b521862bc8523127120d641a83ed0aa520d6a7c85528d9b228c490899d0a7e1b340ef88350a5615d42918db1082622043fa935f11e520d646594bb10f91b364ce853f1146154c490883510c2219c43e81d90b420874477852b0d9a21fc2ae8697100616e425f8a10906b3a044ce853f002a008c23880f71146154c2e985c3106a232c46e80d70b421b342ae88ef1006197c4da89a70c863ab241ace81133a14fc00a8023124211842a98595004e007429584130fee414ca8288a10b423cc4366855d03a24e5c462883510051b3636683c7878e24f2798c69d0d2e233c36e88cc9d03228c2a9821d29ee2284a6188dc933b11c445184bc91e7047c92b8874906b228c1fd85390b1a13940ad88ef106a219a477c5530b42067c36e9411078a53e241ad4f71142237406b883491471bac2a946cda1421b3244cc9af0c8626ea442c9bb12d226e474089ae8af7104c7ca899a8aa715ec48d89210aa6221444c88a303b220742bc87f71002414c3da81ef21e6056c477895b09723cc2477c3fb09ca13a42c6863723622592451c52b002a009c011801d11660ea4451888328de543436d88cc91474d8c25c88a310c2425ca33489991e6154c83b88990dbe3cd244cc1d912c622641d49363097223bc43e82e707be1eb4829918f095a267283bc88507f63cd483b90e10dbe4aac4b150e18dbe269a83bc1d9297e42ac0c989650dca258a442c53f0a7614dc44288f312c62264a6089a6910b00540138023003a221444188c5116651bc2b9882d119a1b6c4674885903a1fdc40090530f6a43cc446900d12b5154e2a991ad110a14dc4459077103a1fdc829900d124941de2d18015004e008c00e8883118a15cca7990b31092233c36d82ff1199221644288832a1a19f4a7390e1114122161fd81d9103a15e43fa87f70ff242cc08f90530fe207bc0ad88852762412446a94e70cd219f47ce90bb135d221644e859f0cfa4e8ca73818b20ee22128d6c8f31e6a1b7c79a867d03b222648d68537134e42aca8051ada9ce412446e4f35896e44844dc48f3896e232a2a9c4c907fa14fc9b184b91e6a23cc2a988cb119e1b9425888cd235a23022a9c1d922424d8c25c88f30b2a26e437284b129d626ec6798553135d23cea86857921662204479950f85ce327aa86d41f119d4aae38a90f302b61ebc95584e8aa1711844ce53b187f60ff464c807308b9210e421860ca1531eb48794f318ae613241fe81d9103a42cc6e887f71002414c3da900d03e243cc798885f11024ec443a4f318196207440087b521e613241fe80d71e6242a467993b1112942a61fd83ff2152123a9d8c53f1e6942a62c789349e630fec1ff89651d1a256239cc58520ea1cf442590a88d9b067ca08457b923624843668f310e7222a22a9c57b08c2154a8d6d38310a241e41fd8015004e008c00e938f0b0241140b688c49e6f0eb4a41473989761b7c39c47d18806483239cc4b10e7244844d04739896221a42c181d907f6463c399873921221f449c1920d25b21afc0ad8f37113a1b94a754f3780fa46b2798c6cd1236448436f89988d9b247448d8921125a14a479b88a903b2)) (q (ReplayFast.packedGroup 6 0x1fdc82983fb1f8a451c348917d07e626ba2a9d4130b2a26d44dc894b0b0a1a449be8645134e411471195071082542c385433b841614ec37080a50dd622a401381f71242008c00e81190aa626d443e894b020e0cea2a9c81d0fea154c2bd887f229a21ba2bdc1d3103a1fd42958db12216240c7e29147133e541c4d645539376254c440910b228d14ee1bb80a487e714e47fb433b86361914a098ee2814b009c10588a90dd6074c370833b014a26d44b18faf13710cee44583690dba26ac48142258d9a26d2105c20b0dce246a105c6e5004e1b6c496820b004e24e480280a506da222a105c92d07f6082c4a988cf1f8a4b4c4d7815b02c6163427285391139082e1d9928882db0db4a81894b229e269a052c90b25ca24e2013c553004e0fcc4bb86e5004e154c2bd88b7111e25e405292b512e502962a980270af60fcc4bb86df12f622dc447853307f63a1c31b88dc804f1e2c46a8023003a009c84585ad2291009e25d892111aa15ec0f2853b004e05b42588023003a12dc052811b25e9029600a801d014a008c07b8891130222f443d907112fd05b646a857b0a76142c36f81e511b60fec0b686bf1d0e0cec4a1416d87ba2392013c18b03ca236c111820b044a009c35585af254d009e013889b111a227497b83b128fd009e1fd87e3004e23f44b486bf1d0e19c482740278a660fec00a80270046007486888b3256a23740b6895a8fc7005400e887f12ca26ec1d884b7014a37d44cb4225844a079446d83fb112226244aa88bd0ce244144c186bf209e3a1a29dc8d50046007429d83cd21de48442d6c223023514ee46a81e511b615ec2d094110a3e14ec29a85ad0fc6438c7d28989130626341d391b68fc7088c112887b112226244aa898312fe22f403e819323a516b646a85a1282214d42bd83dd11aa079446d88e48af723542d0819f0af616b43c5853d234a50423c5c3f3125916b646a88df0af70fcc2a989770aa6248437284b112f253ac4b88973097612dc43b896f11961f8a1f9c8d507e6154c2bd937b122515ee2a989130f1614ac4908023003a0f0c2bd822110b616b43fa87f921aa046c8a4921110ce224c0c588830dce1b8444c4883885214ac2ca866d0fd212fc492486790b615ec110893d116a232242dc57b0442008c00e885b08f215ec11083c307f6008c00e811b2422142c4a1886721720cec272486787f6009c8939021065a13a219ed0b9067a139242fc18109d515ee1e18023003a4d2c08d908b10be22ac3c5837510be1b9c84586e1096a14ac2d188850af619b43fc87f10d162384303891c90bf438c285908b07860fec013847911f6250a3c5c8a30f160f0c110934b21c6142c1fd83fd027e11723c5c85f0f1618dc451852b07f600540138023003a219c4418537218613a485c815b0ae216a43fc87f121aa2254479895711652256295930110e9220e3c58015004e008c00e8883118a190c37388cc9107228c433885f0f161cb43fc90d511062844925887491071cb43fc90d50af2219c373888312b646f437d88e89107190c925896490bf1e2c42f8883112e190c45f48838c6e0fec29b90c309d2220c41a88948f17228c46084790a6e250c445853707860fec013878b211623ee47d833b09ca408489348fb87f613a485c832d224d1e2e23c8537078614ac49083fb002a008c1108867131e0cec8dc84e501ee15c489385a906661fdc3fc87cd0fe2471c4b2887512b21e2c16f88fa931f14dc29583fb002a009c011801d218613a485c815b0ae216a43fc87f1238e22cc43a89579f7e25624a1c3fb002a009c0c0941309d12306451888b1182088445a8867119122d629588b11f2a1fe443387f1238e22d2460c52b21162304464c95b26922322460c5731162230445a493d910615e41108867111a23063388b46917f1b9c44d48b182ca476a42ec18d23ad0fce46a88a30b4622fc1f986ed08f31634a7843f387e64a9c34794f1126a404449243f3917e208448d83ff09924dd44608571117e24841f9891f0cda14ac4908015004e008c00e84130fea460423c890b229204049b7885d1162231242ed29910ba222c49294811205217629f891c88f314ac20988010f6a45ba1f9c3ff09924dd4359852b07e621744d789a1119e118420987f50fee1fe48c087cd1f861fc486a917912a64a644b486712366492c345863b113a14fc96c899908f611e487280dd2005230645f852b0b46168449e88c1135e268420987f70ff23f0c86a8591119e45e44a99299282225a40cf924b1139230649e88bf0cda14ac2d185a1002a009c011801d0b22250c4ab88c1118a104c3fc87f11162504445a819f25f24f4c44148b1a53244ec4584957924a20743fb8fc322f21fe486a89572532240a4abc5a12822062c0cf90ed1115250e29585a1130222f44c184130fee1fe47e190d522f2250c94c94110316067c8768890927b22fc2d183ff09924dd437648e591ca23f64d789bb119e4ad444e48e58ba2174c2e585c31c86246c868890a8fb31f649a548bf8db61aac95385710a560fec2d487f90fe2435445f916b11ca23bc46688b511e61a348d9888329d222c2472c6ab254e15c429585a922d622fc3fc87f10db600540138023003a233445a8a35118922fe355923511ca1b6c47e88bf11162494a83891e917f1b6c47788fd117e1aac95385a308e2) (q (ReplayFast.packedGroup 6 0x132634f86ab19a910762b6924907ba1b541f5c2130567067c1bf42a78f2a1eaa12ec69f1671094e7a68f61051a3dca126c4cd27d903861068141046500d661883bb1729001e729825304ba038406582df063600d4153824d0e9a1dbc3a986ff000e38e41c4831b0bca131c72b8e4f1c06182c1f58e3b25d6393421e8471083a16fc81342a781c238a212ec2a701c3179c729825301c2155c18d856506560ce43628e091cb2395c7228e4f0c56053411f860b0bc200cc26385f504ba190c47387610e4a1e04709816f28d60fc4a58425d91e2400a12dc573168d038612d8253000e38e412284c9099a0974061802900be131c44880e084bb179c12a825b04ba155c0038e39048a159426584c9098e1334286850f0a220de4150833905361b143008071190e175401482b31632320c54c868318f117a67fe82ec8bcf0b4472945b78bc60faa070ce531be6382472b8e4d05a204ac01585e308ee0fac40c881b0f7a1c1c388880501c2039400281650105094e129828d1c9d094e1298e3287d7182c23b861e84a70fac1298e2887d70fac08685b71be50fae1f585b7852e393a1f5cdf31ca6001c71c80410992133412280630052030c7018e4f0506001c71c85bd0082099426484cd048a018c01482af102e0afc2f98e090bb20d04019831b098e0cac19c836d1cae391472c860b047e0534315946b0efe1e043888761202624444448c9912450e2609382ec855b003c15e42a7859a38a201ac0350066381a003ce09000e0b0c059831b00663914195832f1cae38a472c8e610bd22092003c007006a0b0c059831b1cae39843b2874f049a094e1498e4e821b0a741f7405b8b661bb2003c2c30166016c7148e570c2239843b2876901660a9411e80cb06360ce414d8e091cb200cc0a680071c9a0b6c7f340078c561dec1fa85e70df2201c2f9800680b738a41298389070e0b0c059831b067238247238e59029a043402d834128d61bdc3b386f11ca504361f58e1280b738cc72382c30166395c73087650ed21bcc38991411be6384c02082a1038e223c70183d1024e016c0864253858602cc1298e29067238241538e5884a70b0c059831b006a094c0a68e0884a7094c2db82ac854f21bc37b8767054d224e02082a12851224692e84ad1fe1223e09e93e8910b131c26692c4810b0154094808490d300f426484cd017635da3becb5f0c51127e7b38ebb05963d5a24ecff3280e42e223cc0bb20d90ffe4b091d687fb1674286849d0add0e563f890d523510e4e98f8db4822f006400f811685571844950877d055504ce1ca839280470794947401d910a008c09986ed07fa00541ff8885125a008c49a849f020214ac2bb85a910021c6c2558869094a2474250891f003a22a493f90cf122601f49bd888a826704cc370891a82670ff400a83ff093e0404252891d004624d4250891f110a24b429585770b52200438d84ab10d204cc4708479219e22a223cc015094a247401189350942247c442892d0a5615dc2d487f71f86220c49287f90fe212ac434807d1116540c1bc890b0d1a240a011c0230db624e2011c0150942247c25588691152035c252891d110a24b4373891b23421fdc3e687f521220074a0f891308f224949ec840312063e4494c854d211e242a00ec01509560ffc1fe8023003a045c24f488d8aee14ac9849214910b129c00a48838c86515201fc1bf292a00fa27cd30f1909124e27c849290ff14c486e487d8a4222c243dc5332601135629384d490ef14d471f45eb8aea47ca208c5eb082121d616291f890df0c84716486782762f2242dc137281900e62f380388c6b1ab431a405d8d660172237c04129b90326064846e8fc712ac00a478b9ffe171c81341098c460422398c52f24a9034e1fa80d28e3f14cc7da45498cda152238ec52f25cd1b7629990fc8c6b19e431a46cd8b0e50d232fc3b3189d104601d84108ba7071c15145d1a582495a140c3db050201b480045c381ae16048299079231e01642a8815b20b116be0e988568b5b067c04991128b2b00f493c457b959205945a74553807a02fc0a280f48a7740a40e583848097012c19b826087f70fb41e943f3859e0b44750433b8b1643aa0f1d38503c5089e2f29354813314fc04c81ce83c708540f182b4844b0f0c089934a84171ad43fb90530fea1e540ec90b125b6463c01980cd01aa082c307838f02de0534398871c8417187c40a88191fde1c7c155816f071d046685b91a0814b451c6874027a6420c4478a4015804e082c45480a5002a168c451945f023105b61708c9e8233246c826890a802b082c2e885d30b96170c7218015014a246a00ac027041622a40528015023205b436f87cb11f905b601388a90b0a082c05280150232074c1fd86bf1d0e056c31b81ef20c61cdc3f890d524521b7c44e411983ee53bc4c24015804e082c45480a507f600544c289b5209a258c0b689b90766418c3338637044a532c4a540159242009c10588a9014a07dc2e980230b860074a75865f294e046400a8989130621ec32181070b663b5200ad4a729d60054508914f209a21bc1b68874802b529ca75853d002a41342c28b790962266c4ac864326be418c6794015896216cc00a802301ee21fc74d899e814b009c454820b12421bac05286e10a760cec2e885d30b96170c72181d3044e154ca098903103a) (ReplayFast.packedGroup 6 0x451a17fc2ff06910fae1b78a6a85ff2c9c0e582ff263e2cda1d5c1c11ddd0d263558b2a85ff1b8c0528b2c84734c3403e94a48413077c79641cb8d3e2ce42b6820903960f1c11c41cb8d3e0bfc05281cb0412338c34f86ab0d1e1b8c1b8834885ff1a7c5e2820903960bfc1b892d50d4e1a7c355868f0ab6074c93790db02b60d0c6cc90811af50bfe34f80a503960824353855b26e2370c6ea834284130bfc10483ab03961a7c355857902c61cb442787f7031e414c8a28bf285ff1a7c11c86e31a0108260528209014a072c1d583eb0dc60bfa1f5c69f0d5615b42bc933b20a645146c6872d0ff243548c58d5307e249221d5c69f15710d266ce8c15210235fa17fc69f1a0108e605282098d3e338a0f9c57903e5072e34f8cb2814b1a7c0528cb3014a1aac2b681cb0472082436a91c9043e2c9c6588ca519460a061d490b4841308e40e580a50dbe0a045da869f0d1e074c8268d1120ba207492d82090fed0a060e580a5167a2d2c4228af484731bcc0e5c56d0396492435580a50d3e1a9c2ad8239043e07041a18cb1194a374465742398ada072c92481ab079e0d2410c41cb8396029459341cb847216140e58341014a1a3c14090530f2e41e43ed82ff0d760eac0d790b125b60f460a680330e4651aa1d5c58520f20bfc1d58a8117aa42649fd8bd68757161483c82ff07ba0174824823127f62b0a140c0a50fee207436f8cb084731aac0528ca483971aac05281ca841314e412e41cb9aa22ed20e2c5fd0501029610480a5038a1a7c353868f0ab6199c32283e30f5a41e4895857d0b0a08e40e081cb1ba60f4211cc69f07ba0714052868f07c61eb483c912b0b0216142be86450d721ebc3f886670d4e0dfc1c2828304720f3c57942398c8a1a1c2ec8f791eee19849e3860b0bea17b479d8f7104720fd420887b90f7e16ec408866b0c1214bc87e4347a236073a104c0a50daa3c5a052c1c50ada02941a3924904121aac02e8af9263e0faa104c347038a01740e285850d560eac0ad856d014a0d1c92482090d1e1074264c6452256212442390370fe248a220eca850c8a1ce21d5c56d014a0d1c92482091dca10740b186ab14fe0eac555441d8ada02941a39249038a01745794347874e02941a381ab0ada0864104834987ba1b7c2f3434784120f7436f8230868b14d46e94209814a071434f86ab0d4e1a3c2ad820903820d1432283430cc63bcc1b9834707a22f042c2821f043628448a38d97069231aa1e8cb01043e41745c443478d561a3c2be864f02d60d1c1e883eb8dbe2c0a1e8c21f04362d944ed8349a25a0b9c9dd434795e2087c5894345838a19141d586ab0d4e08240e0869f0ab60d0c3318ef30be605ac5954209838a017405282090ada49240e286ab15f216142b692490d561a3c8958849216e207436f8bf0841315b405292490d3e1aac353855b07560824a0183430cc64ef479043438a72374a104c3ab0ada029492481a30cfa0e9c34f83dd0aca156c2cf836706e6082479086630a7240a2104c637277a4bb429c880b217102961d381c50d3e1aac353856d0d1e156c18983d10412429c05286f323922bdc322905d26fa1ce45f28be302b614f46e940a58d5607143538313074e0824853868f068602941a48344814b0d1c32280a502d61ce2052c0a51af10d2634f86a70ab610721a1c6ab06861bca1a3cb570c9e2d521a2cb2915524ac46614343843e4c3a159c19f043e084a104c3a707ba15b42d8820905660862104c1c5099215cc1f585b10e221aac353869f0ab608241a383490a7508262b985b10e22082435586a7062615942cf83431e9601a496e4343838a13242b983eb0b621c4434f86ab0d4e156c1a283430a77374c0e0853a8e230e9c2b68213033e1bce1ee837e8b631aac98743eb87a2071435583eb15f22fbc34785250e5d0fae1d383dd0ada0fac0e286ab0d1e16c42f9864f19a517ce3558cd08b630f7410f837e8ae7142c2b683a70be6084c35583dd038a15cc34785b10de62d943278b628de7147c8378cd08be71aac1ee81c507a215cc28f868f15f21cbc5f745738a720dfa29dcb2b22a62aaa264c6ab196d0f4635591cc84bb1614347855b20a641e40f78c9b0d7507aea5d8d74838b07ac34f8bc5038a1aac1ee81eb0a760f441b983a704ba1a7c55c81d3099114ee0f5825d0d561a7c353855b178a33540e983ab1e2e453c67e841d157213260b1871e883b072c0e08dd2838b07ac12e869f038a10740e581c1178a1a9c34f855b229e14ea0e2c59f0aca1a7c1ee825d09920e1434f81c50d4e156c7858f010ae6070c73b828b185d15ce772816b0a77374c67e41c5839a14e40e28f0b1cee3b94780816b051631b2264c3dd205214ec20e8539038a0df433183571e263b941908f20883b0f741c241eb87ba15b420e81eb03560f3c10c84c90b4615cc2f3c141046d15ce0f584c9083a097410d83730d3e207440087b507d22854288c2e7185d132634f86df1a0107ae20e825d0d561a7c34784c9074e15cc0f58cd51a0243c410f8799157243543c792cd09de3e8a0f5c6ab0d3e097420e85730a22086c66a81eb1571144612e85790b461aac34f841d09920e9c2b9820d0d4e0c4c1ee868f046e335450a81d905ee43c476d879b038e1cec8af8e8e89931aac353831309921a7c28845738d3e3312288d0a71989)))) (q (q (ReplayFast.packedGroup 6 0x33f22f3c02d06e2179a44bd05303e2032c16d45e78bce227239fccfd1b0a32ba2f3d37b0bce2f022fbd37b1781179e9728cc0805b2cd466885f7005a168c2f3873f0792264c376473f8b4608c466f8bc100ba33f22f3c5f7005a168c39f908b0bce452239fc5f7156a33b42c786db1f6e18dc39687f90fe21cfc44b94a119fd225e44b8c128e7f371466f94a1178117de3738ab5005a0da40edccfd0af232bca1f927282e332bc5e0872d0fee414c0e9882719f903be7ee82d8805b17dc4588ab511563344660802d166903a607480ee805b33f439688010f6a1fe486a87f10fea424401681e5032614b40b881db19be06dc1f48cff0d56130c9c481ff80e60a5c61581dd9c6e0a8a0edc3a7079a42646e24171a70e337a016c1930a5a0c6c45b88c3118e2e2c5b88b0126b60ebc81987f50e7e06dc47b811f005a076c0ee81ff02e201548e748b78e5a1fd408f8bc11f4e337a455ccd119822cd455a88b3115522d624582de91670f0c873872d0ff243543f8938924061bec6158a9f052e0a3c508822104f63bfa455cab5115622763708cfe844b0884112489b87e23c2a2fbcced0dce22c42fb8b3490230ec4296889a8bef20442fb8cc0912f19b47ce45f7863617dc6c4889711391de634c828b0ef24a822fbc58f0bee3eda408cacd15ae2b742c785a30db63edc9838aeb0c6e0ec440848b191622cd23bbc3b10a5a0f8c3bb908691632ad4660872d0ff243548c58cae915322ac4548be291573ec45e048a9a5fa27fa451cd9916c62b5c9f08d1c913b1b6c6cd489b91360f9c3bbc54324f50f460ec87db0b0a475483a92db15360f420a6c14d0eed226e823908e826703240994899878a444a19ecff306790ff629e821f033e073a062c06b0a1a15bc1fe80c488234a3420843118b420c54188938d0c66526244bd3d3103922562968bac912319c433d488f8a72070c805486f8a72131c8c2927c908318b4340482580ae17e499f481b8a0e142430043a38d4a0e8a40bc6a524d91e6e05f879a902348fc94a480583a6063ca5e81ec8f7f4f6c5e1479d8f3a0a341458e6a8f3b399414b8eb6893f399c759828f1d790b0e24f879d0f7a0b0c76247bd9eba1e7616882c51d711e6e01e80fc8f3330b46188a911ae62e523bdc4c729250fce29c8768859b1dec1f98efb059a3aa23bdcef71e223a8a3b7d47b195d031e15a9385018e08423b4c58d232a4c44a7047678b1a13aa3b2cca5076e328a3adc01f002203d2057c00f015d1d662f792968e830104130473d82c614cc8ac473b80fa2e7a399c5fd07dd1c9629591b28e471704133471f983e30841db8c308def16347db4035806a307a055c31b06ee002c05546558bc21d6217dc2fb17290a9e1d490f1054e0f8a17dc2fb1841174633893492712057490180550dea1be437b875b10de1edc1a742fb983e1acc0fb871f162619548268c5f0b0a0ed417d883f0e450bee47688eb209a317c3388585076a077c34b81990ba218e43208725105e1c9c39988410d7a495c3a087430f2e1e3c3ed838d05f6183c1bb8a9324064e240b092db06a202cc02b872f8bf2475a392c11f1c4e1c8e1bb8a928e3f428c60f47138c3e1bfc39246558caa1c7c38946558caa2c2c61d8c33172e30d40ef87231f5e30f2391cc33172e41343718c368cab1cbc3918c3f17362c3c8268c4b0b0a191437193e70caa3152391c723161a2e642c2912d108242449e78c490dc64a046204723a1062bc4841864505ee07642c291970f3a2e9c1d486e317391c4e3898c388e3f1c7c391872f98a62e9498e8c468e4714ac322935b27161fe47f68c3e8e3f2e5c61d8c35214630ca389cc4518e24f8c5d14711884213a20c3d451030d1a9e34a92630d7919ae3fb921e8c9f161485745f38afa1a443368643235e183215bc2b925360adc0f4856e8bbf1634a1145b18b0a4782011c3cd004515ce061811a8a77177c14a8f888a33162c89f44c58a32328a20ec1d90b0a34cc8ea43c78a6a4d321a4d1e31e250d1693c800d23bd0d0e006922e814b1b8405242ffa77e475211cc00f241d072e9e39400814b0bfc0e5834903b2029411c8343068a14e412e87f70dbe0f1a1a2c69f0d1e1b7c29d43438b0a1a9c34f855b225a4df4424873b20ea056c1a18cde84730bfc0e5834903b21614052868f04720d142b9841d03dd0d1611c82ff03960d2405286a70d3e156c2c2912d26fa212439d914520ea2b740ad834484731b7c11c44478bfa0d9a11cc0a505fe072c1a481d9158242ac69585850d1e156c69683c720ba1fdc3fc863720a609743f887c921aa41d429b815b1a4a13ac200844704722872223c533127e25042558d29085212d422384c51a4d15ce0b1914715bd14ee9d2853b236234b229dc53b0a4a364229dd1471b81107639e884b22590f1e7e08d2c8693072c17f8585014a1a9c34f86ab0d1e156c1a48d170c8a1aec42488470e7640dc3f287f122f236241e38beb083a451c6c5441d8d561a9c34f855b068a056c20e821f24522b5220ec6ab0ada492436a8d492392471c56a43c79a2e16144d581d30a762b521a4c6ab194a072c17f85850d4e1a7c355856d0d1e156c1a4841d078e1b8c5f8864503a61aec424873b0fca45e46cb853ba30e0d0a20ec3490b0a1aac34786450d76212442390370fe210740b19228883b1b8c56c43498d1e) (ReplayFast.packedGroup 6 0x2f1a12ec17b0675075606b81b58c6e415a06dd4511f5101de2c381e50b42434450c8a31145e28cc4e2887110e6058c2988461085213bc1d381b5020247fc12e87d50fae188c31290530b62435441380590c9a18fc0d881d703aa036c03b41b58b0e48447d4818b078e06d431b85b10e510976348849b09321f54393825d036a13fc8834981a0a641e482d918e92f7161483f497984963aba4bbc54f19e10a9e1d49227054d1aee90f8fbf2986153c3fb815b0aa2100483c90bb0d75153e06b921f29861fdc2a787cd1f2125ce31b90c690233f348fd425d898e153c22f825d0add105e20b84e88ef31cb43fc90d50fea424488a852d0cea0ec40c9881126724f5c84792ff069a06dc0ae877892e315740e891be92df058c49f84efa44e13ba4b4c16321fd25961d68cd089df42241f184ff09de45ea4b1ccd503e632ca4b0c7ad07c5256e8ca8fda92b31054274495787ba0f4c4788f168f1346e43c490c292ab348c8ea8d4692a704444a5c229033e426c2548015223600a40bc83fc87bf51041ef4943906e2aa24a0c3b3178523c64788cc6927f0ec4661493d85ce30c249cc0dd141d225e0ec8797288a225a49ac4750ca923f61d8816911fa0f92496c01d00512496a1d8a169247188c31287609243044ca46491f944a28dc8cb8a40923b4aa465b491b87ba0ec46398bb6922703c4932490b83164b1a481ca19233e28a213ec51d0bfa09f247ec7ab0aa2437a3d9c3b10f66492a0ffc3b103fd23ee1d68cd291e30ea466b452787622aa20ffc1650a4e07fa240c4d1090123ae10f91b4875f0ebc0e988de91d31a5c3ec82d10d790d1607d84a10689239e2bf90ed20ca135228dd0c9079a146c90848e5879a07941d248e19dfe3c3c1478e7491b70b9c4f048c3890e12342b748b385b24a0c16d48aba0f64d6a419c3a9141120a62b382108f1b0bec5d2472f82d620ca38cc9c51f4e26f2386c3a915550b2e1c7820b85961c320ffca012601076e55a820b03b605c40ff82310bee2f0402e86db19f9082e2fb81db0f1907fe2fb81db0dbe1e320edcab50e5e082c2fb871919f61b6c40e88010f6a1fe486a87f1079a1aac0f281db07d24a4466084c3271207fc901420b905217dc397871902e233fc67d820b103a1fd48c088ab1982422c8a49299020232bc95d84fd23ba08dc0898cf491571fe486a8533259a4f4a414c5f70e5e1c640b886ec8e331b7c37285a319fe33f48689217198232bc4559149142204042588ced01ae0dac61582e70e311cbe55a85f70e5e33440ec86df19f6164c1058579103a0a040f987f50fee1fe44008cc1195e414c83c90d50f6a1b6c0f883e919fa1a5c35e84750e1613dc27a836b0bfe19ec14b8c2a8e3301ec1f48719025913262c28163099101c608880708fb307640f84715879a1f6217ec2fd0bb61c523c6ccff210a2f02397c73f19fd1c5632892cb105102ce33881930b0a076434b90f307521c543c687ab0f5a1ebc0b0815d05fa44543ca905320f21fc486a8351071a4b6c8ea86bd2712480c02b80b30c82183c39748aba94633ea39fd12119a11c4e0fb822d00b917de66f8171966a1c4c0b885f70e7d22a614b91928e2705c438983710dc222aa077c0ef1f6d22769ab82d88e7f334437387130e7e05c43708377113a33048cb8cae913b37a46be944d1a811cfe1b881708e271bac67d41718dd605c459a413181ae04c20b8c6e7156a33ec38981710e7e22cc6604713956a1c4c39f817106d222748458221142233b465781631f7d22761b4889c82e32ad40b886e119f622a467f417199f60da40b848c182b6213a451d07920a6526a39fc73f0dce33f23eec1d90fb91cfe59a8cfb0d661cfc46188a28e7f334467d871319da4c1c93f8a110dc20da439f88c104421a5c0ec859319da160439687f720a641e496d86bd08ea384437e48cf82b641ca389c6eb0e25078e0f18f08913b2e2457481850cc64c5469e81631de51c4e2388cfb041700b459a40ad84aa52a2016c713068202b444e81af005a33b446784b5142215e446d820b19f9237e06a82e502d11c4e0168cc10502227466f416f871a0e2c307871302dd236e98f8cfc8417207434b91b10fee190483c820b0d7923567998f20919f1b6c2bc8cff2166337a44ec6e1005a02b444e8371119d2276373889d1bd241741bb940e919f444466048cd80fa2daa464c1d910ad231e0c992048e7f1cfc5f1919d1af90f463fa87f70f2a414c83c83d0913b1a7434b8de8815b227401685a319da231c4648ab50e5a1fd408f8cdf015a2f0442a88cb896a08da464ccdf224233fa463c369118523161f88f1691832b348888aea913b00b44608cc1113a1b6c55a8cdf28de33f2460c8c10059230e55a81f3195d2306370889d99822ad48528cfe8e7f15e42d487f5023e424492b9342805b00b459a45e78436422a016ccd1005a33b42f3889d0e7e337c5e0908b0436284464f82e706e630aa45fc63725091cfe39f8cdf117e23045e08cfd28e63f0450888010f6a0fa417383791855230667f8cfd11621d2245fc58f0db63edc31b8cc119fe22c491f87248e7f22fc39f8cc0917f337c36d8cff116242d245eccc121a233f245bcc1317c6434460848b18762330244ec5e71162337c45b945d113922de66f86db232233fa458ccdf1bb23302455ccc125ca33fa44eccff2922)) (q (ReplayFast.packedGroup 6 0xea415390fb02b64864231449d8db62f1a013c2f7004d111ea538a168613325c85f40678dca019a0dac3e31fa63e7203bc07d00fe2a5a033c5c300ce111c2d9805d036a161c25d830880cf019c223836d00ee06d425d84b10dbe12dc504849d0a5e287c52a8a59075a4e5224ec4470b0e16cc25b806703464f0429a84b124ee0db436f84bb00ee06d41b985350b0e127416680c701f60b1c4fe910f1405111e25d8077036a1b7c25b8a090c9e266489084468b5b086c2d647d38502330201fc03d007d1f1e0248eb08c5317ec31447918bb2383a39cc6ab11c914ee017853a8b2b04dc2ca433386664f9226ac57f09a91cd60b88b7084bb14e412e46ef8326509a084c10b02111ab629988f28cbb439c9ef45af851e406a269c51509a509ee47d8d028487090c13d43d58b0a16ba033c4bb00ce01dc0da85b323de41344f589e710c6219405983d50829019e25d806684030ea44ca406780ee06d42d985870402067c9e08535096212dc25386df24ee056c0be80671472290c5338a2703b24e6a033c067145e28eca6a8a1880cf019c52c8a1f0dde2952033c58526064cac29786ad0e6a076434b83a925c221ac4368a231452240c214846112f646ac4288853220e18e432086070c06414c3cb86fd0f1e188c3b080670cba0e3239aca4514361bbe1d893948d5b28fc9708a20840312ec03b81b5040201dc0da86ad0b0e14d4503883325461cd2356c9c71342271232ec4f70ed64f5a327c98f0cba273a184c309096e1b7c4f486ef13d910564e6805d137901de25d81b5142a16cc03b908b036a105203bc0770b8706d425d8a14882b01744f043d58b6601740da858709761b7c4f691ef12f60c2631b864522c2278a03bc1b500ee12ec36f898480ef06d42d985870a6a01dc8da819f207e4e649e083a7020212c425d84b7094e49dc981817d140a1614322906919e62964530852f26de1f4c87e4077836a16cc25884a7096e12eca4e80770612434450343098612273a03bc535133201dc22341d5a5ae4c5c0948e62836b048c2d985870a6a12c425b81b5067a0754166c5870a6a0b7c16c81eb817e417a0eacf9b01f60b320dac1d5036a16cc78d8f1f0bea3c7430581230962105415f8813102a1fb44cf8626836b07542d984b1094e12dc1ea81eb0369105607d899683d7048c5e2811d03d61e4476683730a2106d636f84b103aa06d44d6899d15dd06d60ea86df094e12c460c8a8d181230345ec866d0a66035ca1881b50d110f562d986df096e14d425881d50b0e422c98c86f3033e40fc9e083a724ee056c1f187ad20a64b8ca67805883ab07542e185b307ba12c425b84a70dbe1054327836d07aa079c78b464f8b6601742c28e111c2a193c0ec86972816263c3858c0f08c2302a327cbf5179653545f644158b661b7c25b84b103aa170c2c3819f27824ff40ad817d082a263ca1c8738882b329466b94d51995075632785c30962129c36f8123082a14cc32e898f11ba33340ea8cce8c9f170c36f8415099232d44c78ca48b8716cc02e864f0d22421c25884b70b861ab41b6817d176e21dc1fe46ad80ba1ab45da94d517791ab681f91a5074e328c9ca8cbc8b8701742c386ad211629fc5df85c317791ab634890870b0e2aa465e8cbb0b8714cc2e1807d11ba1f1c3948c9c8c9f193c2d9805d09621b7c4ed8cf3207e170c1d389608c9f16cc327805d024612c436f89db06122aea327c5b30d5a422c02e864e93b71b7c5e346ad824612c436f8cf30d5a2aea4e4c3e906e624f24e1c0c120bd267e8908cd491030dac610465d91020fa432e89c3142d22063d687af27f61fc486a8a450b8633cc4408637287a430c0ad932f1b2522062d8846302b644048dc8d928cbb161c29a88f107c61eb43d793fb133d105655d8691135e481c42893fb15550c2667985870a6a1ab44e4888106121974743841514b2138c1b589f893931ab42e187ad07d2270e1b5893c8d5b331c2c3853525461cdc50b80d70b860164418815b22e2471a184c1e50b0e14d42cd84c7060a06ac1e490e7073a1ab418449bb86d62a424dcd121194926be1d68aaa933b351c60c948519e51d16a3e8bb48ddf14bc46e4447899228a2116c4b904590e761ce867f088d08064e68a39133a290a0f5c201178a07ac33886ef1f4e06646ee87451b9907ae5f381eb1add08064f58a3914b6297c52b8ac50f2219c40cc84290a5e08049b749ad876648b41f194c902b61ebc278943d0fe245924d3c10123b926869fd90a8930b26848268985147526864f690d113c9263e4c79382933f4a8c6aa499d8b0e14d495187af21e5266e66a9049178926664e189cf29aa27224cbcf9b05a6264e8ca93128c9f29fc5da84c98c8a13240b185510b62193c41884629323056ca1b847a931f4244a05498982fe0cea4c2c58503a60ecc83186910c6e50f40ad9040930705d40ac471184fa0d9a1a3d1d9068d167629c817d22c20d1c19791d8886f167433f843685731b6c1e685390046522c864939101860ae4008817501b616fc9f784a50e210d1e0cf821b21360d1a05ac0b508ea49a2439c3cd0d560794a3887e32916008c157830b86162af40ee487197621cb23ebc19f04363e62326c163054d0e767e6839d0ba914c62988a108c7f18dc8214531a98600b224dd04d198d126660b8163128213ba1e3cbb70762) (q (ReplayFast.packedGroup 6 0x10ac55b8abb103a1fe43f887f702da14ac55480d30fc60f340f286ab098619c48d9863715221b6c0f2947101a6019c0ff8ab91ff20774451860d012a022c55881db2226431c28591d081a70ebc0698415138220743fb90530af218ea069c41500ce08a455189cb1516035417281d3076605a4571854301a5105611484150af2207485988010f6a170c54e89c7135e2b8a2e1c415103a20043da85c2882b019c1ee823704522a8c4e580d505ca4ebc56c908b159e421c2a188fc875f0ebc03383dd046e1bbc4e786db08291bbe259881d0fee414c2bc83af0c7710ac42b81d314fd10ae1148a98875f0ebc03383dd046e08a42158579103a1fdc829863b10aa273a31dc06707ba08dc845822910aa2a944648ada88570f7411b8aa313960b9478543af885612cc40e87f5023e1c64259857904522aa454c83af14fd10ae259881d10021ed4215806707ba08dca4e8aba845318ec37782290e1b15e48598aaa8ddf18ec114806722422b6231dc06707ba18ec11886ef0e030f2c53f46ef8966207440087b50ff21fc4295863b0e0208a453f89c10dde0ecc553946713751c0611484b3103a1fd453f910d155118ee0f282290d8e019c1ee84b30a5620743fc87f10c760f243778e35154d1bbe114866d221e31d43448ab90d9f076c327c6370ded18ee25982290a4e42d22e1c06707ba08dc84585498a4e0f8a114c2290a92019c1ee81f704622e1a114c2290a931b6c55d4229845215242e18abb096629fc1e7867d03562aac55c81d9103a1fe43f887f720f2414c3fa87950af214ac2c98121057e1a5c8d88dd125b61af431c81db0196221c44484c727020d9c1b58a9104fa14dc55786070d1613d627a866f0d4e24d437e45c389662ae4555931f154d152e98f8ac88a9308a4254c4a90967019c55b44a9903a20043da842b87c61c34554416fa0ea4b6c8ea86bd006619040b74229845210ac207c067188508a6114840f157629fc35583dd090307941e684c310e60e0a114c229087f019c69f440f80ce0f7420786ec885745ac53f440f80ce0f7411b949d14fd0c9e6c28a828453019c0ffcaa9154e2adc6c28ab8836319b492581930e4e239c88a83f512a207fa069d3f70f55019e372806680eb15fc36740678362034c1d9806726ca08a43e5807519660db455c406780ce06c419380d2845306c406987cb198a4134069422381ae0ec42bf85250cda513c7eb83e70c761eac3d6909120a61f3484794890aa215348018481227107fe0b2857f0b864484292866d07621ecc92581930dde1c9c380854911ce214c88a883b211e52249eb868b0d3617d4146843e81a706c4363807507ba103c069822304522f144988cb306da152c088894b03fe4c82111c0d3081e01d450a8bc519660db42588cf100ea32cc0d886c707ba33142a583b102020de4288950922ed07fe30c83d281a7034c03381db0afe149420781b10cda01d45e2892f12662ae4254822302ca448467c924719aa422c66283b10f66492c0c986ef0e4e1c042a48853222a20ec214842b240e4f5c9c4869b051a1f0a069c06703b6103c03a81ff142a24bc6598ab901a60dac288443f887e1f0a0ffc06703b6103c0d88ab903fe3312207c1b1081e12cc42180670e7d12ce25991a500ce210c5e044b38d22019c259908719823cdc65b44b38d22019c8438cc1176e111ea4183a72345103e033884303b50c7e7ea8d64836326a4259831f03621b7c1ee8447081d12ce36f81b1063e01d4327871310261f8439084b319e60c7c03a884b10921f946ef888302b60db45d98d349097190c1b689548fc30db4514471380ea0f743f083d30e2619c46378cd68e2728ec5f48d1512ce08a42a5932112a5193e18f86430362149403a864f0e26204e207831e8e271c4c8d9883b0f6a1f9e1f18a17178e0e9ca47464f863e4ad403a864f234a1c861b68bda8c9f06c418f89cf2946193a389ca3b17d234544b3948d0c32254a0d8c6df1a0a1b7c0d88075196a0f740918713209a0db466346cf82ca170a0d8c6df0361191e33886468b87419c27f9246836334142e1831f0afe190c0d88bc68c8f1c8434441b1896233cc06b841d19ae01d48d183a7196a06c41f2c379127906c60b486cf07c9034e0b2857f0a4a46341f484ff031a06443d687af248e414c7e190d52306191c02c84d50362111406947e1a56a4bdc6378ada8c9f2a3c95a8c188b870c7c682840fa56a2aea18fc6df00ce33fa03ac6e500ce01d48a7831f064f1f2c67e431f8dbe019c03a914f19fd01d603a840f00ce19b491084bb142101d63728067063e0c9c18d866300ea087c79043278c9619146f1407580ce170c2bf917900ea1f842a8884722560c9a2e1c6df1825103e3728067081e19b491081db22420c6c331864f043e170ca3c8d988c9f19b491081db0d8e0c6c88c8c11116e207c42587b507d20b9c1b98ba08b87019c336922103b6469445e440f8962103c372831b00ce198c2e1816b0c963bcc0e08f208b870c6c2e1806719da035c3278bef22321074608464f80ce0c6c331821f11a9170e2e1857f22f201d43f387e10aa2035c4238cf3225623ac60445c380ce2f0403388eb19fd103e258806703b61f9c06b86df19e50c9e36f8c18863f019c0ed85250afe05ac325840f064e0bd4372831b030a198c18f42a7a1e61eac3d791150fe2) (ReplayFast.packedGroup 6 0x481c34791e90f5e1fc4033892b124e33ec29282230a924a5206dc93f01b60f9a181c30300ce24fc115866d211215442a183e30f5a414c0f880cb0f56463c8c0854d00ce105416f8f61054204ac7484415882a049c67784a1095a33dc8ff8ce6882b3c2c0e3820d05733a2c0928ed881b71eac84891e91a01009e06980270572067c06d84150b220db42c885d3054e19ba2c8c0db103a20043da85910ba7207440087b5277116461f1857f9066281a06dc81d10021ed40fb80db024651cc3f340db8afe0de440e88010f6a0afc03383dd01b6174a2bfc81d10021ed40b683e905ca27ba2a7c61100ae145e2fd826f16be189a254c09314e90ae601380d304520ae40cf9473082b086c15f80c7068b3c2478e42b9804e034c15c834506da019c509841500ce10ac25487df00ce330c6698cfb075207642bf88de8953019c1f487ad20a6334c96d8d00868b08a41a28026882b019c254434587ba019c38a842b057e284c06a83451d750ae6114802701a60ae420a44a981aa284a15cc06708560afc1ee80db06e60ae2215c2e514250ae636d8067057203541f487ad20a610ac68f92db1a8510ae03382b90856330a15cca25095228da06dc0a5033e079436d83cd0e2a0e84864802325361424287851727223ee406d84a10572164220ac229014a48d4181c3dd06f905be5d981752039009e069802702de1054181836d054d0c0e40e87f720a615e4069854f2162056c14083031f8614ac0cf801d120e281c10d8bb3197619241bc8c1f22060e9c25585ad042e12d465f87d302021f1465e464987ba328c3eb91790a7233022a7c3030c9228241b6854f19491926181881d10021ed43fc87f1141232dc33886db0c91153e487801d103a1fdc7e190b522f2153a324c90f003a33541f1860d0a9f0e9c2d68cd086071a4c2a781d929860db41408cbd0d2a20743fb90530af242c40ad828120f20c0c8d886491981153e2a7836d0d25153e34986db103a1fe43f88cb70a5619c48d9863710021ed466a89d30c1a0de42a74693814a1a4c91a881d05021fdc83c8ca326521a5636d8cc48d271a4c64f82e706e63082349c6db196e329431dcd8519a910560b7802701a618ec20a80d306da19be40e87f71f86285c85a83a7003a24dc65a85ad2645105620a863a8c9318dc88f463b91e242d20b7c02701a605bca2e84150bce285a2e9c92507d1105640e88010f6a27220b7c02701a610540b745c3a50a32f220ac6db082a170c35583cd03ca130c8da9473103a20043da87f90fe214ac4fd8a070ce21a2c1f485b113de22a414681c71d09170e20a85c3193e0b9c1bc8c1e8b87207440087b50ff21fc429586712366274c31b8379185e18342a745b184aa174a2a7cc2b0a7205f4a6590c70802153c6134415a8e646d440e87f90fe214ac20a8a07236628143228a14882b0e1c40e87f90fe21fdc83c85790a5607dc20a8909198a328c482912b216a43f432286950d260efc33786870d721e8c2ec8806882b20743fc87f10a5646cc31b8f330a72070427490c7082a10046c28976882b13a486384010a9e32aa0b7c02702de034a1f2c101026105be0b7881d10021ed40fb87e707ca327a0b7c81d081e1fe43f8852b198e32d433891b3227618dc37b8cfe804f05a4013816f04030db4069416f804e05bc10082a7814a48d2100c0671b3e09ec6a28deb0b0a45720b7c43f02d3019c20a402780ce330c06982a7043605a401389570db6080487987ad20f2414c3d583a900ce0c6c33880d3043605bc68085850d2e225a0b7c79503b2321c70a8e110b0a1a5c96d864902dd08060338cd2804f086c03382010db60f741e98d9f04f6009c6a2420180ce32c4680820119a50a9e0b482a70451152631b916719dd0a9e15384ed80ce330a153c6db0ce20a9c18d80671426340466990f303b20ea43d587ad0f2a414c83c918f02df07642c2869718de05ba153c0671986019c06984ed196219c4033922119a633ec29c858d054d13b60338cb100ce12a4215c6712442019c6808cd319f610ac87944a994820804531416981a6019c0b494731a0508a60338d0283ff149c681416981a605a40338cc3033e0f8c1d39211020240fc03385490ce2340c50984a900ce488467d86db1a02161432281ff105e20c48c09079130208a47738cef19ce12848ff8cf683ff1914033922119f643f4276852f19ce12941148cf70faa07048ee81fe8a930fa4259d461142505a60b480671986034c0338d03142612cc293c6db1a0112ce03386710f5e1fc43068cfb085612a61bc8cb088571ebc3f887ad00ce191434682290a5e339a0b4c06702d2105636d8d0282d3019c66180d3033e05a490881010f621c5c3d787f10f5a019c3388d01142630b430694611aca33ec67382290c6e430c8bb8cee845316142d8898102b607fe8dc8cee82d3019c1e68d0281a70f74033816904621c04069416982d2019c0ff870d156d07fe0b485a101a608a403381e503fe0f248a4810102262adc295881d0fea1fdc3fc8ab323023f0c3f88415154e443c8bc92951572076c31b86a5098e16342b7845f253647fc1d28aaf0a6e4d3a20ac6c707ba0ebe94c86ec83ff05a429384b324be15220b4cabb0db605a4033842b156e20743fb907920a615e40ff8aab11d22ae20ffc067193e2ada0b4c16922d62aea0b4c4a900ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x328c65b92951b021b3a178c02700ce340c4b78cb083f70f7c18f82f1081e009c0d78067213233140fd830307ba08c402e8bb68607095465b83a706361b1c15f81af07ba07dc18183e1077e08dc3d18ef91e361d3c16443f780e6025404581b72226062c8e843e18d56079418184c3046e3c021efc02705e220743fc90d5240601cc9a486370fea445433881932672056c18f83dd295e0954151826b069e0bd419f431f804e06bc37942f180ce0bc466143038d560f340f284c310e50bc62078197004e06bc03383dd209a07ec5e18cd3079a079435584c310e6085e11b949c83f706bc1ee8382832f009c0338cb1032b13246804169903a1fe486a80270a661ddc9668cb481a7156c8b040d1903a1fe43f887f720f2414ca4d860d0059031636d8cd6816f1dcc1764027818a034c1bc802701a60db40624027816e20743fa811f01a23e9c40087b5004e331436d8c8f198d009e05b881d0fea047c0688fa7183e074c84e8cc70a562b9c65b86ab10021ed41f183a7004e019c1ee805d04661fe43f8852b097232ec3038d390d15034606980c506da02dc068828102d1034606880c506f2034a0b4c027176d03460138bb9018a034c1b680d1016e207440087b5004e246c1f140d1818a034c1b680b7103a20043da87f90fe214ac01380d3178e1aac1f183e9074e0bc45db8b951aca464c45488db177a0a3404e8e84818b05a406880c5016e207440087b5216a51a41d383b319ae029427d416981a2009c5da8027016e20743fb90790fea42445dc9383265212745e240d1816e03440ca81690db651f485a4195818a034c1b981690db602dc40e87f720a615e406881d303e2032c969815b216a0ecc8a780d319fe30c429c858d02da1394644880b05bd05a621f80c481a303440b486db02d202dc40e87f71f8645e43fc87f10a56009c5e38bc10c9e4a520b7c0dd13c212d45df4169804e2ed4062945d016e14ac0138169221e2f120b4c027178d031606280b7004e4c3c85a40d1804e2ed2062c0b7103a20043da80c5191e034405b80c5103a1fd408f8fa7194602dc40e80c50ff21fc429590b509360e9c5628b8d21f9031605b881d10021ed401383e312360312068c0c50db6126a062c027093a009c05b8bb5178a36145db40b781a605a406280d1209a0ecc0e9866d00ce42241f193b725c602dc2a1869b0d321eac3d684f1032a065c0fd93ab20a6128c0f885db0bea00cc058836d02dd08060338d0081a303140b480d301a20ecc0e9866d00ce42241f193b725c602dc2a1869b0d321eac3d684f1032a065c0ad863703f64eac82984a30bea07c42ed80330162139c100914f129225148eb4201934626948eb416f92ba0ffa068c3b30f96074c03389b11366350c8a794c9245a02dc6f384f102b618dc29c80d1218e37820b4c169042e08040b780c4842f08a410b80c500ce3404033945d282a199c658422380ce2f0a10bc0c500ce50848268d110cce35fa0b7d04d09d903160338027178502661fb8bc280f3019c1fb402781a6009c03c8099018a15e485990b507620db465b4099818a1b1c03383dd013242d41d383b1291e0ebc5034099993e031417390b504464a641bc809881b7170c66240c58af242cc0628ca5018a20743fc87f10a564a5431b866d0fee414c2bc90b52442443c1d38965133e14e42c68971218a07048e440c5818a179c1b980db183a543c50240db903a1fe43f8852b252a18dc40087b50cda488488783e901b6284437b8a1481b7543c28886f718550316062881d10021ed42bc90b322de32da062c81d0ff21fc429592950c6e19b485a83b11946488488788b10dee331204cc3b1183d01e601380d300ce031415f809900f2179c47d8cd3270621643da83e106e6510203cc0990d8e168403383dd08564ebc66983af00ce10ac50993af19a6035415f866d196248841f48cfb0f5a14e483c830306e61a942c68769185a01e44bc4099857e019c49f80991986334c8cb9383196221641bc87b507bd0266033893f057e067c0f280db0c3205bc10d909b0fc6514c4948cc3005205e41bc8099288230b418f8ce681b70794033866d033e0f740b7821b21361f8ca2989291962488406d416f80ce24fc21583e10f56424490385510a86237c50940c5804e034c0b7836d02de0314363819f00ce0f7449f841507a60074115892919a6284c2d6869d2706086c84d8cfb10b2085c9909113223614943da837904be46ac1f08c2d1c62343220ac16f018a067c03381e50c32007411589291426086c84d948d28a60de40148c2d1c620f9e12f8f3882df0314336819f0b42019c1f38415003a24a46588cd3142648849c1821b213633ec42984c70a72024c2d687f106e60d7c616851d0e3a05bc673441580ce0f9c06286c707ba0f4c48f821b239207446618cb11f5a334a1f3c0c500ce0f9c2f38a1287cf0794062866d033e019c1ee801d125232c450992210436426ca2980db99f63e5c25440c581b60314033912104464a6466940c581b60dcc89080db00ce0f9c6698067024619b40cf85a103ca452435283c9073e32c49108cfb098e14e42c680c506b614721f3c067024612cc1f487ad20f20c0e0338cb11a02191440f40db86060de406d422380ce353a06dc30300ce048c25980db0fbe019c09184b301b624fc6618067024612cc1f387ab2122) (ReplayFast.packedGroup 6 0x5a60b48ca2816f07942d0881d10021ed43fb878320a61fe42bc8051004e06bc6c090b502c60fa40ed83a7112a4bcc02c8073063e103c352877b25360e9417a8325049237dc1ab82a280eb01d436d819680eb009c033807509322f5a03ac027035e019c03a82f10452065c35283c903ca01442d080b5a53a1dea04cd16d0a6e4704184405180a21b6c01381af05fa026482a81db0a662b9ca5080b700a240ac66b40998402026405a8bb922422f1a05ac067016e014417e8303192620743fc8579013202d401381af20560dac8bf81db074e05948c18e73112a0a5c3cc42fd85fa0144033914305fa0f740338027035e026411883cb031e074c05b80b50e8e0dac25942fd8132088a05bc0b704031b6c02840b787ba019c01381af013208c417e83cb176a08041ee8067004e06bc04c823105fa0f2c091857900a20afc6c0816303e64f2c0ed86370b1a3edc05b8bf485fb080417e820101321d1485a42fd903a20043da87f720a615e404c8051004e06bc6c087c102c607cc9e583e903b6225402c86370b1a04ac7db89e68403019c04c818d004e14cc6588163297213bc60b418da84a250460b40c5903a1fdc829857920c2009a03ac1db00ea192c658409980a202d40d5818d253208041818c930132031417e83a70426050410c42fd804e20743fc87f10cda4ea4299929522421fdc7e187f5212215e40d7920729121a3c34d85f5217e076c25c816509aa4c2c44a83f5088a25b43e140c5804e080440e87f90fe2026433693a9224201440c6830319261fdc82987f5212215e405a9299035606bc03383dd046e084c1d38e73240e154434790bf03b605940f68895019604ac14b93f313e50266028818d04020c0c649881d0fee414c2bc80b50db606ac0138533035e019c1ee80c5220642c43ec900d003a24dc1d3815b0196076c1098219060e1d9c16f8237021e044404c40c580a2063405a92990189080602880b5031a4a6436d806704f608048908cd28403014401381af00ce367c0ec83e30f561eb43ca9053201a076c85f868f07160e34152820105b6032c07887d90b0633ca100c051004e06bc0ed865b06361acc15f806707ba08dc5328f1d1e42463c2f086210c5620644158650831b014405a86db03560afc01381af00ce0f7410082fd06a20d9c09180b7804e20743fc87f10cda4ea489088010f6a1fdc829857907d2329448689112576058c0c68191112a01640f782970056075c05b4367804e06bc03383dd046e009c890881d0fee414c2bc9099074e084c4b48ca486a3009c187ccd703e632d217ec3dd00ce009c0d780b500a2080436d822884fb09cc151422980ce09ec681802700ce4484a668d1e84031a941e481e52292422c873839f074208dc187830d0ffe1f8c09c811105be00a412b83848133013c01440518452009c028827d1335014617e83dd00ce009c0d780b5081e08041148099103a1fdc8298579201a42c40ed815b003a19f41e781ab246206bc91a885528c6156c2b68237021e0444183836b005230bc028872b19d10bf605a840f22d63354114c099004e42641d3881d10021ed41f481af256a076c20787f921aa1fc43fb907920a61fd43ca85790b2602d415f806707ba0804114823100ba09f417e81d90d2e4b6c8ea88d311a2032c1a6938127520dac263867d0b3e14cc5ca872b052e2ef40db853703161c4217ec067004e06bc1ee823100ba2ee213ec06707ba517c05a42298402009c0d792b503b6026484c881d016a103c3fb90790af2019c1ee916b05fa09f48ea863704510bf642a80b484fb0f740d781ab098e0e9c33e859f06d60bf413e85372616308217ec1ab0cfa0d9c19782288403103c05a867d0132009c84c83a7014a1b620dad3e11949036e66991211a05026606d819701320804013904900ce2f0c01381af0d06076c05a838700ce06d41ee81af10aa08a611b8229066e48d42ad84b5209508a616c93670c2648d20dac0b5070e18dc20e80cb246a518c354915705b5036e04c91210451026603383dd0dda019c01381af07ba036c118809881b7019c05a916b19a502d606d9121036a0a04663869501b606d401391b10c8220743fb90790af21a5c35e9053216205740ec81f100661fe486a87f10a660a0448489050fea164c15f834d27520bf40db84f703221a9c05a86fc869b18e483c84f50d790bf606d81b50502009c40e88010f6a0fa42bc81d90fee414c0f880cb03e6328c34b87f50f2a4e048d886372162056c14b8c1f04aa0cfa0dac067077e330c35980db004e14cc338864d0326530487983a9036a1eac3d791150fe243541a6835123260bf490143bf81b6019c66180270a6619c4326819321e60ea43d587af222a1fc486a835112a2464c901826b051e01cc1df83df004e019c47680b318e10f7e12a82a2877f009c0338d43129202ca181c027035e18dc32d887d03b507ee0c9941b07c506c6013850b0316230486240db83f61b6c0fd830303620efc65b86b3004e20743fc87f10a66331c94a863701b640145db86a50fea46040d7806707ba42fc0ed92c702ca47b40c584fd197612e42528237197e3e944d38f6e877f20743fc90d50636009c0d787792692492c3678cd683630c6c0fd8027035e019c6818cd3198606c481581da860707ec36d8027035e07ec29982f1103a1fe43f88169198e)) (q (ReplayFast.packedGroup 6 0x191489783d4843f016402886e5043d0bfe01382fe843f0acc01393a50cc6087c79040fb857e009c07d8ec905ff035406e8a48843f009c10f8bcd18024df45fe42b3857e264c25d84b101f60b4a100cd030dd6019a02cc2b329ae0c1c02c820105660c0c375830902c607dc3df82fe861334040b1818f03a64fac9ac86370e524a145b0430780b226ac100430385661bac68142ff831e074c41f94b90a864662178c1d328ee330a100c2b300b2080417883711a06120c17ec3ed11890bc61008ab6856702cc100c6e504010a061dd92bc8453131c4e14223804e3372100c0590dd60314013806719c6080401384bb1415080625881d329aa12dc0138da30c8a44bc8c741fb8c0e0bfa068c3bb00e9016602c86e701a201620c3c027199101660c386eb00b232c20cac0cb26fd016602c81870dd606520a7c14f269906c60138cde831b009c671418780b205be06280db81b6009c69884c91b9505b6951885281b7009c90b8ce280b3016437380da82d3340c0b4937b19a505a68cb8cc281b70164068c6e5016502f69e88dce80b3016411540b592ea257c4db9197128d016602c80b5156e0dc405940b5816a02f41b880c5804e329a05ec371004e2eec0138ce300ce087c0d1853d0b3601d425883a7226a0acc81e8567096e12ec253811b001a01ac02f80bd0a3a0ff416f86790396061a05ac6eb00a1016602c80b51986340c658919719a502d605a8059156e4dec5e140b580b202ce0138ce080b3016437580b280eb191403a40b3804e02cc05a8bdf17d6300c8cb8bcc816b0f4c01382b303a2339465c8cc91f5a329a059c02715aa2b04565919715c101e63228bb480eb161488b4067804e339202cc4bb0dd6014402c80271775016601384b123460e9c02c8d09145a35646b08d630b0619143488075240d01668d183a70962019c0138cdb194e338c67285830c8a016203ac98110a1019e0138a51143a294c2c2864520f901664c0885123cd0146556802780ea1b6c013805900f2207440087b507d20f7403381af03ee08c41e594a100a2249203cc0790db601d203cc07500ce009c0d783dd00b207dc118818f03a601441e590d3076650646508a6501aa201439e81db2056351203ac05900ce009c0d783dd03ee08c402e81d300a2321c03a8579103a1fdc1e5905310ae285203ac06700b2009c0d783dd03ee08c403c4059816a207440087b5016601d402c805107d22ea4170836b172902ce06286db0165031605a881d0fee02cc03a8051004e42641d3930f17522edc5e2867126724d2406888a302b618dc5df90c70a1249d205ac075044502ce03a802701660f1c84c40b380ea0f741ec8067004e06bc118818d1e2d01d602c8075016602d406280db103a05b43fb857900a2518c9c2905311021f6406582c281b71b6c0139099103a20043da83e905ca15fc3fb907920a615e406d8cb711d2331206dc81d0fee0a0466a88a3096a3332062c0b50db6014405980b518f2009c64391b10d2e0a0463b81ab0cfa20743fb90530af220043da83e90fb2076447c88f50ff21fc43fa8593069a4ea4062836b1835031634b8027035e20743fb9053201a076c0ec87f921aa15e402885330e560a5c63e81b70f1210c427b8c7f0b72320205ac0b30636009c05a816d213203141b58c21224230c2062c02711e244843bc8cb6816b02cc0288c7922423222059c0b50db602d43558027016642641d381e522d6130ca38881d10021ed41f4801d05ca05b43fc90d50a66031450380db183d031605a86ab004e02cc84c83a703ca45ac261881d02da1fe486a87f523021fdc4f881af2692492c901863703b601cc26381dd185e228c613858b207612840d8856f184a30a4908845f264d02d605981e500ce0f741d7881d10021ed401383e905ca42641d387f921aa1fdc7e1857913e201440d7840f0d4a0e8494d877b03b6059492584d5230622545038445097232ea059c1e5103a1fe486a87f100a2009c05983cd0d5645ac2618c772712480c4388073052e077460d40b3870e0c6c028802700ce0f746448779075e31da03ac059016a1b6c03380b5018a01d40598cc319a607640288027035e340495a869703b64494677878919ce05a41b5944082d30fa43d7836b0fe243548d48c2c8167019c66989271256009c0598526818b02d4363806703fe019c05a916b1986007403a81e5079a1aaca3884c313e2014401381af256a076c26380c5288210ac0b48737108e526c677858b0ade4a6c235830b0e7105a60f294710a66435406dc3f703b9031601381af256a076c299806707d2236432387ad02b618dc4518cef11de431a05bc50f219102d605a806701b502d603383dd075e0e1c01380671986340c49f81fa80eb0144115405980ea01640528027035e42d41d384fb0de5016603a8027016a016484c80b70e89016602c89b906a10166028881d10021ed43fb90530fea42443fc8579004e4aec85a816303e603141f4818b09fe0e9c44a92f322fa01640e8829706a2086409586cb01964e146fc87bd18f102d603a80b5176a02de013881d10021ed43fb90530af201440b183e9112a0164095816f175102d6013881d00a202dc0b4806707ba06bc8458237079207942d087f90fe2103c3528cb50cda4ea405a881d0fee3f0c2bc8027035e076c3b784d5112a11140cbc4b91951) (q (ReplayFast.packedGroup 6 0x1af40668fe08e6f357c0138b568e532c1c0138c028d9705f429c938b0c6e431c36546558c721952257c41310462e0c2578b7c83c70afc0f140c7857e031a393c3b71551197e03e865e885f10bc4e047118a421c42390cbff004e2c0a38cc55d22791c5e3c0946a818f031c784471384422262388c1650e0350cc9ad46b98a561a5c3808dd10c6e1ae2386d46f14d91c262909368848f091c122873912d51c062bb88aa8dfb1cb443e87f71b86228c01646f3805a076440146ef803a432a367c75f10751b2e66d927f085513061fc84c10c99193e32790748d732d4c5168d5d24fe05f429c90c71ab1166617285988d532dcc02e8b028d3715dc78486788d2b3f043fb87cd0aee186c06c92710cf119ae451866a8d27228c32540dd8c3603742c285a90fee1f3483c927126351a3e40e87f921aa1aac1e681e5240601cc0ee838283f307dc0fc442f8b0a10bc7e0467d82fe105e29b84168cf34a1c7e0466f8a6e256220cc58b0831199e7e091b100fa1fe432fc7c921aa3272328c6712441193e856887a8c9b1a5c0ec870a8c97009c66d46499a6e2b944d58c0a8a9315249dc464783be2d722cbcc01004e2c120f3c1e70b2d0e3634e838c8a9315243d6462d8c8a2c9a315c027165518860138b268c272ff40138b008be728f401389d48bb7291c01389d889eb074c5f5416982d213d214ace751e1e0a5477b45d39e1a3a9c0958e7888971a7422545978b2e38046b145978cbe165a2e1d07909e9165e5e88bde8b2319c48c442b3804e0aca2c1c027166115fe2f98b348afb01740138af28a9341e4a2b4527804e448459545118dca144228bc027167514460138b3887670ecc579450f91463562284c1db0e6913d62be92c289e3009c536407780ee3192277c027161113b60138b2e8967063c29691f086c70d841b1417782ee401a107c20f0add128e09b945a893b010413341a5834a516224dc017257d001e0038e3c89333a7c76084d11d910f8631693c687bf3a0c0278339280e0f82006c00d29650ab61ef82ac8907182c28b446b9dc20b1476b443f82864cda218c0bf05aa4ae21e3c3c71e15089e0178709044d10ae505802713a10186030902481eb0afc07a441d8ab648ea20ac19f0431103e67082b9804e2cda10fd4db043e2702156c2b91d7507269ee82ad116506ee0e481bb0a39103692c82e318450ffe8f58218878f0f1c76743fd808237c21fbc10715e50fa6359861c87c70bec58a40e5808e013c24740e381c6000c0724007800e37f21f0cd0b29fe0e121efc3df1cd2049c73743df825204ac74e4235851a3a12106c20d04690f667f7946487ab3fec8a043c7825239da1dfc2cf1f010d46031803d028a0d421ddcef9059e3c721d7c5f50bf63d421d4c43d084102162228084874b17ec3be92a084df051c78e40018bf21824406880f0eaa1eec1378001081904fe02f813e8717183c968876a86cf01a42b9408580621774042933d1bfd0d8e1b1851c86a352d4053845508b652da1a6c5f90c121fbc3b5413f827e029a092c0b1024a037a192cdb31b82100c6d4431f8eaa3fd2184c3090b2e2da41d88b5086132d745ba83b716a50c1e5968b2b07522ca215dcb2d05672cac1d68b3a84d3184c8ab416f82de2a2403f8a7c843f283404089ee82df01ec39d410793a2041c59941698c864efa06dc615201102d601385830b0a36d2059cbf717f101d66c486431b190116012804519621ba40624059857e3edc36282bb0581011605a80b3004a01d40d781850b1a08e402c82bf02de4254022815101b64ecc352826901f7051c1a240db857e38ac160903102d21dea059c05900ea00940b180fb1dda058c0d781db1de2036c16782d1058a163c77480b31f6503ee7768ef1057e0b3c1688ee91d3e46543ac876681b70afc77882cf05a20b147748fb31dd6011c3ac80bf1f6e09a205ac07502c600940d780590dca03ec05a818501b605c205ac05900ea06bc01282bf0b1a02d411c922302df0afc16182d3276605a635282ba816b058c7768ef1057e0b3c16882c51dd202d474f40db9dda3bc415f82cf05a20b147748fb3016b40b4775402580ea036c0128cb0816739ec775402582d202cc02c807501b602d40b782fd074e0fc47858025008a12d475280dd1bc100964da81af004a444c60a873d04030b4478e416f899201d205ac16900ea058c0b740b382d201d40b1805901b606bc15f80b3016a03540b7823924460fc4752416f87e23b920b4c16f00e903ee15f8027149e08dc06a8ee501f63a9206dc6eb004e329c37580da81f708e491140b5a42e298a059c4c91bd501d607d8cb10166087c1b8821f00ea05a405980fb0402016415f80b50cda0dec910830702e2092c29c830b07da0c2479d93f505650c2e131895b04c10c2629c85a1033e50442d6430798a2465c622407581661b9c059807506e2087a068c221211501d605980fb0402016415f8ab726f60c1c06883ed06f6120c75f88ad1e76092c03a8c7081a3080407d80b302d22adc9bd830700b2037425a8de101a235b20b4c0b30dce05a2183c0fb17850ace5f8919717c905a607d8a1301f6340402c821f01f6080415980fb196202cc1b880fb178602cc07d816886071a4496142b3860632c210fc0fb156d02ce05980fb8dd6016410f86e500a2529c01384b105664e9433180fa8607) (ReplayFast.packedGroup 6 0x8dc0eb932103b6196c85f8c930d421a8c10a831922ae0d22056c20f04f1026603b807d0af2009c565882d15c101f603b818700fa1b6c09c407d827201d40d580770b42168c01381f50e5a1fe4400871b04d208dc0eb81db0cb6324c1098211074e04040ee898b131a294c04c8dad072a01f463180ad025d07762bc909283af1cb43fb8fc320a61fd40ec85790b26009c25f887d02ca07b426a86370196100493281dd03ae33ca134c139041f07d403a8077041e076c32d858d217e12d4351936704cb0cdc825420f8e5a1fdc7e190530fea07642bc8593004e12fc43e816503da135431b84011226077467991ed097236b20eec69d0e1611cc66d41d7a272294a09cc07500ee168c4108139046e215209cc855246a518c09c8268818f04f411b40b79fe60b7a03ac26500ee009c0fa852d0e5a1fd43fc91150fe2435403a81e5079a45ac35580230db60bd426180b71ac219c49c4920322d201cc0ee8c60816f01d40f282650d56168405b948b00ee009c1e686db253615bc8b584c303ea1cb43fb8c7b018e1a3c1a740c78e5a1fdc7e1858b2246076a03ac2650db601dc0138c7b03ea01d4263872d0fee414c2d085a303ae162c0c684b5046e0cbc1ea869b03c6031c9368fe3041d0cbe2a886970e7217ca0ebd053004e1a4c0eb8d8c80eb1cb43fb9053004e1bcc03a86fc84cb0cbc03b833b03ea20843528265217e076a1a7c0270a1e358219dc3c90d5d0cbe13c81f500ee009c3968cc90fee414c0138c7b0af2076437981f10cb6163406586c524da0b0a13cc0771041099639687f921aa0896013924b197107d603b805083af1f746da407786ea01da0c8c01d229501de373819100ee087a0c8c6e700ee15e40c883c306d206a455c852d0b561fe43f890d5185e05fc6624191832201dc55c8cd50e5a1fe486a852d0af2076434e8a15185e481439584f719d212b467884a50b7233e20c8c1910bc20da4373807703e906460c8807703ad087e3708d04832301dc80c86e706d201dc2bc81f5157216ac3fc90d5043e28540c88a9f185d06462bc8c470e560b8c03d90731ace06440ad81651ade46e40b8421f8af216ac3fc90d50fe214b4110867921c6242c0b841f5998a15e44168cd483af1b84a6c41919f1e2534457412d819e1adc3c88684819f190431c89228173417432a83d480ef0dd413c83c306d206a4284852d0af23f043fb87f90f9a3f0c3f890d5224605c405c80cf0bc21b84663920302fe27e403b903b0a6e319c35684a501ae10047dd8c68819f1fdc7e1912302e21fe486a87f10fea46041e1836903521b84067812d186205fe90180730c9a0fc4470412d8ff243546248a3b025a3242067c3c306d206a487381e5044208943f190e32696444c2858101021e05fc19d92ef065e105c2178c6918ca4dbc63340b98a123f043fb8fc3224605c43fc90d50fe21fd4848911504f20da429683c321ce07942bc80270cda48540fa82bf0bc202e40c992932712480c43d8637043e056c00e903b082e14dc9519127268a0bd41579169069e0ffc4f78c2706a20f9205ccfc10fea424490a87490fee3f0c89181710ff20f0c29690d50fe20e1c0fb8027140e0ef460f8905121241cc3d087a5072a48140b0815d0ec64a5465d818b03220aa431b90c324221bd465e810103ae119406780b883eb14247e087f71f86448c0b887f921aa1fc43e6827907860da40d4852d0af219e435e92932712480c43d863700e6087c0ad903b082e19bc29b82650d5a12940fa8401185227bc9068c268d7b1fe486a8a07183e31dc096c07b240a062c096467987860da40d490e703ca08843f190e32696444c285818b021e05fc94a81b725de18dc039832b050e13a460d804905a517861e190e704421f8c889825f81da097c16f45098dc20dd455d852b04f20da41e186911f821fe440087f10e361424808817115522a444e091b31aca18dc55790c31562170c08083f12695170e06b852b026222a409745858b861fda284c27906d24bdc4458fc10ff21fc401382210b0a18342844585a1c6142c1e183690352439c889898902fe2a4421783391e7110be20b84e91fe63ce2096c8010e361fdc82980d50e720b8c919812c84f31b841b4831b001610bc2f08cd7256a05c439687f921aa1fc42bc87490e3e0e54263852d0b4232dc2c28ccb2406193413c853700e608849ff88e08bc31cb43fc90d50fe21fdc83c852d06d20c6c00585790d2e3c9c35e889b05fa0b4438f85e1198e193645492028bc31cb43fb907923aa18e42bc86970d7a1784296870102ba164c3fa84c10ff21fc482990910f2a0c6c852866d242a1a2c4828c770c1617d40ca87610e2d10be55583690636002c34b842f0a56193411089c08c9b0fb41218abb0e4e46ac7b08f4d051a2a422c2cc21118e32da217c1d902462aec554842f019906560ec92db0d2e06541c7426984d20b6a206c5850c990f562bb867886a30a2c1ea429f853e0d42092c2bf081900ae0158124810b0a5c04246138bb237fa2dbc2d10b6d00fe0a1803e8ba305c430943fd853a0ff21f9c7df07e50f6e2e8887a838b0f6c0e2473b851e209224fc79d093d1ce62c288568133131c04c4279941243dc50341a99c6209e40d492108de71f74379438d960a059454640cd83b216141db8691233e2144829879720f2463c96d838d103e)))) (q (q (ReplayFast.packedGroup 6 0x294c36d8a5083bb009c03a81370af220743fb90530ff21f243f8805103ae061c0ee931f2162056c0c684e70c6e44a41b98c2283c707640138d2f298646c44b98d2683bb01d406880c483af0344096c089025903460ec807500a2009c06887df03ae07740f194c31b69078e013807503ba0224028881d0ff21fc40eb836d0a5649fc35c8da31aca0de462c41dd80a20db403a80890a5615e401385db145a16a43fc83790fe235944fa41d780a203441b68075011214e43ef817d099e15e4013858b218e139431b81d7103a46c43fb87f91b56358482987f11192359463d8c6104aa22d20ebc07500a2009c8d88a4c81a301d40d88137004e01d42bc87090b521fe43e4805101a233640b4c44f22b50346013807501a2336a09bc02700ea022450540d180ea009c38480510af211c401685a90ff21fc406886db02e637446d58d611aca0de463040d182e601d40684111804e35848888dca81a3009c04ccce5222232e2044c4b900ea009c48b8051043602242558015013214e4295819f2136076403a85790b5a03441e7837d0fae026c0ad84a90222052c06585a924a21fda068c051013212ac00a85ad070e01d42bc802707a600542d683a70436067c84d8539098e14ac2d0837306aa0d7c1a3851d0386109c25494530aba16a43fa87f9212248246d68c630c0e1cc2044c051033e086c04c80930a72131c295909b00ea16842bc802706f20db43ef817d039e022413f80d124ee15748e482110fc60e9c09b85a90fea1e540b491d92236090412282d682d3009c17a832b0fb63ce463040d182fa1f7c1bc8539004e162ca8390c70b3a18dc4be88e303f6261a04cc4b901a201d40d880750a5615e4013809881a3014425a81730a5601d42bc802706f205e420987f90fe203446ae8da71aca3172068c05106f203440b980750db605a20bccda31ab205e462c40d1896a014403a838702e6034401393a70a5615e41bc81d708261fd484881dd1aba467c6e241dd804e4e9c2bc8b470c6e324c0b441d79ab221846db41698af2009c0b48d611b5631840bcc671240105a601386970ffa05a43388f9282e70db40284071813a2ecc29f819f0436426c1bc817902e60db40384189804e34a43288d5a830f009c03a8cd8813316a43fb8fc322f2329a038c09900e104e669890f71a1104b60ec8075004e04b4298816b194d04c644e82de825b15e40f781890a6101c6014901d00e1034610d94c680eb1b8403a40ad8d2204e203ac07500a24dec3738377015a04b437380d0815b01441bb80750dce4dec06786e7015904b66918d551b0a3682068c0d10c7634843b2874881a3354c8a68d06819f32d46828d85198d02b62bc869d105a424c3b29147198902662d08e3110524ffa03ec6150add01d61b88051804e01d405680510e5a01f4296809880fb168c0688075046e422c0568051004e01f2028c07500a102b60c380758dc21b9c03a407784d6164203ac0cf00ee02b439687f921aa01d40b190730e5a1fe486a852d259a33141b78c2e80eb01d465940cf80ee034450a4077815a4f8403b8075196901de05693e100ee075c056807509e61cb43fa9091242a1d2433688ff12021a441c387f90fe21fdc83c852d03ee15e4013834122920ef408087a10f4e1e7c3f9876d019e04c465584a1025a32b2098c72d10021c6c01380d7026204bc03d82ea819f23fc48085790cd6411465580cf094232b20ebc0ad27c2034403a8a0480ef01dc03a8963015901de05680d100ea075c03b80b9a7c21cb43fb90790a5a15e469192b324fe1c048ea81711a6e056c31b858b0f1213ac2508d350802233469d4077a7c23294348872d0fee41e482987f5212214b42bc859324fe1304464939f11fe32ac90a860b094202e4312807683af075c52281f31451075e34891471409066e2638518815b1b8405641678c46475c0cd842d0a0104e62c2881c82273f140b840d1822601d41bf8075054e0342089c6e101a3044c068802703ae04e4296872d01331fe486a8098822706ac06880750b4215e401381390e5a1fd43fb91811f8607740f2914907921f8c0808113018a058c0f186a503ea36fc95d8167279613f46e2863723ba1dec6db845f218647fc6d641f58d4a1cb43fc87f10fea460429681f52486076c3bd845f23fe163431a84c70d4a51c40b18579004e33649e5916d0a6e18dc9a7839c83eb009c94a8c750c6e1bdc6dc41e3804e4f8467141dd81a204e4013807d03af03440c3c075018904e60138aad01a301d411080ad02720344871818b2575034639687f921aa14b496681f301a232da09cc075015a13cc068c72d0fee414c11086e701a242840e8813903e6209c66a4139844242840e8913302020f1484f80d10e5a1fdc83c87f5230214b425580150dce04e46a38d231a76253c388870123aa1c4c0b8815b0c6e12e42758d3508364dbc69b41398e5a1fd484891810fee01dc2bc8ca5120223fc659869d07aa48540f1860b092618948ee80b8815b02b455d86e7157214ac88740ad80ea2a9a04cd2cd197101f60f98cc880ef333c0f98cac80eb01f403a929903ea1cb43fc90d500ee40ac11281da80eb01f403b85a304f2085c13c807700fa01d4355916b090101f603b80271992026436d807700fa07d403a802719c63c9c06593f30705026613c807d00ee168c1e98099015a) (ReplayFast.packedGroup 6 0x4546b08db50b86483463084011f410456028802d0a7215e400a812d0b561fd48c080750132168c09180670e2a040406e802701a21b6c04984ad28ba041609c8d271b0a356206ec12d013200b403386db01a202940f284c700ea1684013854d08be11842b7858b1a4e451c6da4093a8ba47fc6928d571b0a36aa00ac01501320344028802d00e201d401380930db651cc5288a1d1b0a517451640939316024a068c051005a022403a85a3004e1f7c0f1824701321864a3987152916040406180d1022a037440e88010e3612940ee40dd805a026402887df03c6034403a947306da009c516881d06f21fe44fa87f11aca129452340d180ea00b402887df03c6168c04c94730e2a0404355836d03ca009c2d08579103a1fd48c0837901ba034409784c718ae47fc9b7845f22aa05e2068c02d00a21f7c0f180750b460264a3987150202207406880dd06f21fe43e4836d02fa14e48ba8105025f014401687df03c60264a398075095a168c38a8101103a1aac1e680d11a720de4400871b025d041640e88010e361fe43f8852b0af2009c6ab91b30b8618dc863817881bb0144013807506f2316c013802d00a21f7c0f1809906da01d46ad881d10021c6c3fc87f101a2168ca398715020235942e18da5095a36ba068c075005a01443ef81e30b460264a3987150202522c355836d03ca009c0be85a114a228b4525852b103a1fd43fc91810fe2041452384ad149246cc06e863718f619bc2b982b1168a4322016c02d0db6019a016c07501a204dc03a80990b4601440f194730e2a0404013836d06f220743fc88010fe21c6c0af802d1aba170c62e415f813201440f180750b4651cc38a8101026e057c86484a1004e0de440e87f90fe219a41b68169103a200438d87f90fe2009c3068d610b8636d20afc075004e337c028837900ea02642d1805103c651cc38a881d0ff21fc4295836d026e040435583cd004e057c69c816702d318346304167903a200438d87f90f921fc4013807522ea18346b08dab0b86075a0afcd5b065236f209bc075013201440f19473004e284409b8a510a5620741b686430ff22bb451641119b0a28b2082c4c723fe4dbc22f91551491019e033807180a216842bc809903ca05a429f8071022206c4352858d0ef6117c082921f01ae1fdc3e6847b080220d4272410582d212b4082407182d21294038410580ea192a038c075004e337c0388f950fee3f0c3e687f521221fe429084bf036205ac0b4809900a2067c03a8593004e337466d89151232483433691790812102c65392991972061c080810524220e9c90386d10aa21a64964815f02cd061e03a802719b61fdc3e68cdd241a1004400871b0fea4604028853f23ba04bc2138f9e82d70264238802d1f2a1fdc7e181b10ff21fc42908075004e45e4653929903e901c63638075004e245c03841698d8e026408881ef02d205ac0c385290af216ac3fc87f10fee014429c84c703ca067c03a85a1004e245c00e8cdb03c6035c0c486a50c6e195c329877b08da46cc2ea84371971061e2bc802700ea16ac3fc87f10fee014429c84c703ca067c2d0897f12fa368c0f180d703121a9431b86570ca61dec236852b0baa46cc21b8d5682d7131c363846726ea078a0b4c02700ea04440fd85790e1216a43fc87c9030e014403a802719be336c0b4802719be336c653816b23d907ee25081ef83de044409185a3097907be04c81e500ea009c0d886a50b4207bc3bd845f0af216ac3fc87f10fea46040968cd90a5247fc080914903eb32e445f91b283df01d401387090af204442d587f70f9a337c0f7812d004e33643e88cda83df06c42bc85ab0ff21fc404c9165250906c636381e282230264363805100ea009c0d8892110f2078c038866d0af2044437b41b180ea009c48b8099002a1b1c03a8051004e06c403841678c4a059a0c4c53909ce53840ad84012449044631b8b4680e301440388099026e2484088413780ea009c09b4111897201d40138111026f28447e28a1c822301d40288027291a523c2f38101074e04dc0c485411a4a19446ab407180ea014401380990222014404c81e300ea00540f78071085507be013857900ea4a640288cd9104632e43fc87f106f2359461141e38b4601d4376412f8af2009c66e8cdb1846035c2d3812f052e19ea0eec027003a3364014825d06f2336c611807f219d075e2568db48127024c52941b19416024e0f2819f0436426c2f3809328a612a4014809b0c320df20b9cd8f1242294a09cc5790d7504de03a81b0825b01d411141119242282a033c07500cd03460138cdf194e1cbc6714099804e01d466480898132034403a808900a212b409b8111103a1fe43f887f720a614ac0ec85790db6530c67990b102b64594273411183b2009ca61839302210226044809901a201440be91b90fbe14ac03a802719b649fc0c6408980ea009c04c80510fbe0224528852b0d950266096807502e604e401386db013104e604481d900ea14c46e8818c8223009c69787891a4d0346068807500a207740fa81d70a72044436d881d0ff21fc43fb90530a5607642bc8027298607bc0ad81e3263e35846da89732365044602881d7004e01d42bc881d0fee414c3fc87f103ba14ac06893a702724c7c858811102b6442427341f583ba03440448075004e28745169197289a)) (q (ReplayFast.packedGroup 6 0x5be8a68bb482d72a3c2648bda82cb05940b4cab90f8232ca0b3cd470f822bba0b2c81d0ff24354044914d154e4f14502415f82be2c1c57a914d1609057e59c852b0aee3f043fc87f102ba18b494a415d94f604bc4ee407986ee0dc403c414d806a0bf2068c2f31bdd01e603c80cf804a2cda03cc52b027220743fc87f1019e2f1403c929523662fa2067c81d0ff21fc42bc852b020a034433680ce81a314ac34486450a56034209ccb2715e64cb429581390ff21fc43448645167104e629585a91f8215142a18b5905022e4a05cc33706720cac89390c4815b14e405c80ac826f2bc45d28b9714fa4f845d1412f80f601c2096c28b1e05044637586e70222002c1b78b371652361459c4115a4a621ea088c6e70221044e1bd8ab682231b84088837500490446373837b00160dbc08886e706f6002c1b787c1022a14ac08941158c8a2ae2089c7c1202e1fe43f891b31551044600a81110a5a00542bc85a90ff21fc4088816325764ce427f86dd17cd04461938a8c8173202ca0393dd09ca00449059126815b14e4405935d09d2449c0bd87231f1502ae07882d5268a412a044c1d31576044465a405186ee02241b486e100a102261b4837503a600542bc88f700e202ac3708089006902ae1ba86e10af201c40e988f7002a00d404084b919d620dc65d409982fe14dc9ff408980f6285c41b8a0680e314b40c785a480a3250c55d402d805a01c4028802d0131014666a802d815601440168fc10fee414c96d85930fea1a5c1ea808908ea10341f88e10815700545dc805180a206bc05c80ab015a133c00a83711f824c7c85184c507a1014605c919b01561b8498f8050817302b40898539015600b400a81151f8202e43fc87f1194a36140968139145504b632285a30972352c6e7837b05f504561b8811381561b8408a40b99a3636146a640ab86ee1b8418d802d004e02ac34b919b06d2226c17e83b50a563f048d883d50c7235c4569870124fe1fd43fb861b02ba0bbc3ca905319221dc40fe8194815715e41b48112811300545df402d8dc202e466a80b9015600b4044914d103a451c3fa910b09423652044c0b90112329205cc6e1017202ac8ce8d04817302ac044802d015a04b48cd86e10172152a055c015177200545e280ab025a02b2055c089005a02b42c580150f124c7c5e78667150102261bb80890156026466a40ab80e2022601680ab025e0da4370852b0af20222097c0ad0b161e248ce86e106d220748d890a30ff22b4c32f8d688157005401680ab150a04bc2568bec825f1cb43fc90d5002a4c941b48bdc8157168c00a8123045e02b43c48375015605bc73b41138a560222016c11319aa044c016852b202e1fe43f8837706e23294346914d0dc23552089c0ad005a14e4295812f233a405c08987f5023e495c1b886e11b0504be00a8bc5015a00b4096c539006714ac089402d806633540968033025e00b437093e1015a00542bc85a302be04dc6aa903b1b2504de0c792e50cda42f46a5412f806604b41b481b4825b2aac019c033013201c4019c12f0e5a1fe486a87f720f2414c3fa8795023e07cc0ec852b08e215e42c9869723623c9c38084c107aa18e4019815d025a428c0c791f7041602c41c7823f06021dfc37c8055036d04b6056852b025e1c048d884a102ba18e432085930e5a1fd42bc84c10f121fe486a87f103e611c400a85a3025a04dc0a6815f8e56002c17d414d979e2f84901938906ea226c14b878c826f08fc1a083010f020da45e986e117b6248c446412f957214ac23880ad099e1a5c09b901721464c7c8d8870107aa1fdc31c9053025e4b6a09bc52b002a15e409b8a8321ee1b845474137802a4c7c1b48a80825f00cc34b87f720f2414c3fa879503b2082c0a6838e825b07642bc881d0fee414c0f890790fea1e5434b82cb07a904560da8adb229a2afa089d38b0c7e1c02088c8a10e5902b6373806782e2019c9b8817100ce1cbc038406780ce32cc370817100ce02b465a4105998a4aa4682406786ee019a04cd19d043d022648e8cd680cf05c4290808900ce3e5404c8aa702e23e54290808901322ae40b8852101123e541b487f90fe2026437092f70c1902663fc90d50fee414c3fa811f03a605940c791f7036607b2033c01500ce2ed2049d073151902260b88fc501120264502408982261b9c0b880891f2a1fe43f887f50132148425f8593020a024c08881990ce21fa425c86e10a42351c69a8643242647d2088c6e11a29024e7ca87f70a424d840498d12820b1b9c0b8808901321b841b881050af6527c6a341059f2a1fdc82a8093158d0376577936115a1034665a93611945022604c811301110266370837701321b9c0b88f950ff243543fb8fc306d2034455d8165224621ec6c140d19f2a1fdc7e1852126c233148918aa881331b9c1bb806782e200541b480670c8621f453f4067802a019a049d0790af20c0a044c015176901c600a8bc480cf0e34546933917cd01461878ac8805b2ee400ac075004e019c36d8ce300ce026400a805101a202940f2945d00ea00b40cd8089004e01c404985390209024e4908173143a1b6ca2e811114a1005604c80d100a200b429c84c7033e01d42d085790b46009c00a812300ce1b6c38a8101025a16ac3fa87f70ff220048c087cd0fe21c6c06e945d092e024c21384ad0a3a) (q (ReplayFast.packedGroup 6 0x1c65138ac7025e2f62033c9eb0f82273201ac01518762e943e08a94805b0da401681710d66019c1b88034805b0da4359800b00e201d40168b1d263e2c6a03ac36f0dc201c403a800b183602048ca830b0e820984957826309d614e429b80470b16026405c80ab07e2002c1308047061614e43a0919507821acc0a580791cee1e2c4708297025902ae2d1822f09ae02aa03ac00b00ea0262040c0710016306c370809907e201c4370800b06e253443fc87f10fee414c44d8f391df2033c1ab829302b64d1c646852b192901c603886b3015901c603883f1211501c61b7807080f30e6c9a2830d019901c6370837102220fc406d80710a5a4d6c3fc87f1001603dc18587410a6e39dc0408b4300f22df2088c3f1113615dc00580f706160984131851f008e38349ad858b0fee41e44518649273e04161688ea481ef0eec44d40d581aa24e206ec2d3206a0b02066c333019901c60388a7a81b72c5c8a68b0a819f49bc8be914717550336706885e81732ebc64589ab154102ae4df93e113f9026658d914d1649024e2c5935c8027008400980f727f1022629c880b0fd64f749ae407b8fd6461416f40778cda19c4663404581b60af201acf950fee3f0c593923d14d900960e49366801700d4012828306de0dd4005837b0dce011437386eb022214cc3708089017201ec066807681132d440678b6680f71bac2bb8b3680ef4d045ab40258dd61b9c01a8025005a30b43708035004a00b403b837706d2334c55b8d0319860fec0824077806a0094022c6e1005a0112012c089004a01dc11087e304be0fb4453911280ef02241b4803507c60ddc03d809314f22e3c5ac8b050a66495c1da874320661fc43c7807702fd024e59b836906ee29b40498b28811301ec01286e1166e2ce459385770a564ca43c388490cda42dc257407b806a2caa012c0990dd202640128089006a02ac03d83690e3e0bf203dc09900f602ac028402586ea01ec371802481571b8c04c407b813202ac03d86e906f60dbc5388533006a002c5ac86e316b6037497d407b81321ba404c80ab0df60fb41bd800b06ea0dbc01a935102261b8c17b807b1ed9044e5b38a730a661b8c067cb6900f64bea055c0891611026604481130156033c090809906de0dd409b8d7f0db6011209bc4c90015026604c8c4482430484067c0ab0112033c589836f16ad033e0558035019e0dbc0058b51263e1b9c5ac40cf8156022401a8b0d161e0da4585931f0dce2c52055c113011200d405581370dce30b41ba800b02c6033c3278d00819f06bc06741378156048601a86e7005902ae59b86e702420dd401a80aa8243044c04486e7006a2c3c58a86e1162e0edc99a41138dce022401a8111005a044c088802d18590446088837506ee29aa067c0cf1b390446088812114f229dc5378a73289a29c2090c37b161e2c545858b13289a2c32088c37107d502263738088820b0edc8cf8193204604147b040898dd60222082c853051a534a06ec07b1651033e56c84c91a3d0336996878681732e4c5ac8b4d0f2629e2044c0350112033405c809986d20262066c03501122cdc05cc369015b00b4055cb2b16724c7c5934089806a022459b82bf0dc2334c6808a131986033468140998dc20112044c3ed0111024e1048af2811300d401686e1165201ec0448377167243d459d4089805a2ca403d8283070204e4129821d048501ee59583b7167500d6373803480a3168c02240258b46009201ac6eb01120144370803506d2011201ac0511a020144661811100a230b401a80930112014433a811101320f0c0d4937b0702439c00e915102e201ec11083e7222501ee00e819321ce079450991a700f6339c81c85370c6e02e4143867d28da4fa41ff4099a6f62ada049c0510dc2340a044cb3700a300d400a8b3900a2044401a801501120da4049852d26b61fe486a87f1078606a4584817f1651024e00a937b14d9022600a8b39002a02b203cc66d0db901c62bb8a6f0a564f542d54051806a00543708b3a806b1b8401a8b37004a0da40ae4035819e024c3708111006a1b840678067012601e41f883ed02220144038812106d20224033852b103a19b43fc87f121aa1a2c303852b098e29fc5db8099177902262638579151e2fa4295881d0e561fe460387f121aa0262038c6e107da0fc403c8093019e01442bc807102de2a3439584b9180901c60b58c1880a315e4033808906d201446b5852b26322074a2180dd0ff20404038884f0fe201cc0ad86890d16052c31b829701560a52044c08902d215e43489147154e1cac0cb40898112059a067c11116121b8459c80cf06d22bcc0af8b3a819f1b8403c80930aee02b453d872b09722df2056d14d164d024e03c83f107da1b8408884b901260dc40a6409386ee033c1b883770126019c2638539015a034479c409381262bd4582932d288d024e59c80930d222ca484688530fe23594597409396b636145a740798222024c616809302221b8403c8b09006b04141b480350f31041609b8c2f020a453460e4105952e26ac61e40938dc201e40498369020a2cdc0aecbc305e2340a082c6e100f2024c1b4815d06d214ac40e87f921aa041453f89e1153e2eda082c57900a204120aecb3915e615dc0ae815fa5ca2ca2049c0cf02be20743fc90d502ca05cc4f58a8d17b2058c049417382d6) (ReplayFast.packedGroup 6 0x131c256925c807317642fc81ca800f06a419b81a90672396471e8e4d000e10f470480390f723fbc12a8e39048214342818e5310ea380c434845c84ab12b473d4007800e06a613c82550996131c0d485ef0cc906a613488850aae002c13c80410482159426384cd02221b1413f8091125a06a4131427f801609e47098149246d09e6281850d08b9098e72c93a5099a132c18b82630c4109a6286850308ba0a840a284ad008e4ccc71c824110d210f413385bd1c7a0fbc02382670bae380c7198e4f051a3f7a131ce091cb20c84722425f865a500a12ed2ed005908ae19f81f59dde00b20dac6d924ea07d2030c061014503fe0f881f501fe06d2064c6211681031609180f4806b0324096402d818a535c0168035176900b601686e1196900b6972802d1945031e8a480c72115019e3528066843b048c1fb421784b22cb20f9c6e707bd07ae73e812c806300c411541cb858a0e2a0d9c28d0699016602c81f2815b0b4c0d9406b84be02e4056825d004e14442c0826900d6072c321852526ee2cfc223939315e9072e2c0802716922d8c322939527260e9c8d185d080d707ac0918511015a14f412e86e50962166c263858704f2017425384b704fe05ec10e8263042e3a1c0e583e11b8e18bc14a8229033e1474032843b00d6075210ec21d01b909fe2c386bf0d9a4ff47f982d300f509e62c381eb04ba1444056853d050209fc35f807b04f10a56363802715ea09649ca42818d22152213fc1c1015909e60f5812304c509a633681eb0246097428885810d2202b4013938f075a4e0c9ca906910a22d2431b9079287a3a1ca2b817b04c712c425b8ff3026107ae1ee84bb085502b605684f0817314d42c384b1097612dc19e812d042e07ac16940ad8a4e02e413080ac81731b1c05c40ad84be144429a8587004e02b2130c5b32115097e013857f0a21097601384b11661077607981dc81731b9405c40518dbe014212cc02707662cea0eec1dd036502e60138af316762ce405c802716722cec59a941715e502b60568b2884af3a5c74582cf1cfd0956150821284a7357c00a8b5284970cc470d40a9887a02a20dfc1bf046d091e2828515039d090e0e0823082eb05d4496407d879a1b5403e422f9b16009c5b2422b8bba111439d40cd857e205a03dc07b019901c603880cc81bb0afc06e4013802603320c4c189019904c609880cc844b22d4066400b8016033205bc0b70199088e15f924083730afc0dc4221857e1e6a006c2bf0019087e15f8750843b0afc4c9421b8b62033210bc2cd019903be07780cc842b22cc0664213857e1d02108c2bf2571083e15f82b684170afc2ca4209857e1d6a025c2bf0095080615f855283fb0afca6f41fb857e46520bcc179019907d615f926c83e7512c06641f1857e4a6a07cc2bf01f105c60b880cc83df0afc93c41ed857e3f9a0f1c7ff0199077e15f8fce83bb095c06641d785aa0332079c0f30199072615880cc81d703ac06641b784aa03320dac2bf056903f615f80fc83670b7c06641b184b20332073c0e7019903b607680cc83530abc06640f181e203320d1d4751259065e3aa83d8832b3dac24c82d11de23df42688f8681b7077c06d40cf9e3a3be41678f0a803b00740674071803a01c20c4c01d1011061e00e881082ff00748f54179803a19720b9c01d09a505c600e93a082df00747e5416d803a403a0b5c01d1f9105a600e8c9682cf00748604165803a20f20afc01d0ba9057679f83bf1ec905362cb861b02732fe40138afc826f14b4797412f825e009c453412f825e245a074c24504824fe4074412d85b204b2097c2450482002c096c2c10199048600e8245256d03160628b26822740bca0186330d89044616182db019903de16e80e9858e0332067c59f2859033658c80cd1632033c7cd802721f231ea06dc3b908964822067cb19004e31ec016822a819b005411540b9a8924874429863721aa4bc4a1e40ad82da4e1a055c45308b2147204ccdb3004e2e02040c58d283901e61af835b073501d6037836280e30914974406787420d541d14035802a2c9a014c4ef184500960d18539098e0dc401285fd06ba0d5c2af8561073e0cc4724402586e600941f980291c560ba460d402986e600941f9867f006a068c29c858d098e470428e843900520b4c60d8287014e12d44474029806a00941b984c70a72068c8e0867f0a3a10e403386c1006a00942638539034619fc28e84390b9a172c2c680c110de00a40ba848b09c9019e1f985bd0b1a139c9ae8175038643341438c1b0b9a172c16980e901b9009633f85cd0b9616f40d185390b1a131c01284e726ba1b140ba855f29ca470421c90cd10120dcca0482de804b1f7c033802506ae144c91c402586e619fc01285130c01009600585c71c5e0092033c035098e14e40d1867f0a3a10e42e685cb0b8e019c16f82d9017e00a44c18e7c80cf1f7c2c68373011100d629c858d230a1fac16f858d24ce14e41b983710fd6461412e86e50db60b4c1a58c1b16462c845928b1f0aea521a016c6e706de00b403383710016321c1b4803500e21d04130804707e20b0c0a5878b11c2080424f4071805a0da41b880350016321c1f88cb304963be201ac0351629019e1b486e700ce00b459c4067805a002c80c86e7002a168c1b8822f005a15e400a836f006a01c478582e300cd))))) (q (q (q (ReplayFast.packedGroup 6 0xbee1088b6c85ef08445ba42f1842222ea177c21111710ba6108838485c3084465342dd8422336a16dc21119c10b5e1088aac859308445ef42b584222eea143c211150d090e1088382841f084467241b5850e0a8c01440ff80d6145a067c211019e06d42b684b1091602b425681fb0be2013c21190bf0dd9033e15a81b50ada15ac2b085670aba083c30b80ff0422083c0da856d0ad6185c2e785bf0db612c40f28397019e07ec1bc823109160412067c211019e19841bc82d6819f08441158243019d083e0da820f058f122c088420f8ada15842b3855d041d06d6108848b09620b1c0fd80070aaa1224242856f022208440da80cd0dd906d636a86d303690b1e24580ac856b122c0f680ac856705a437781de8563084466e4007898e001c7f8427f9e423be41918ee48133084404c827f046d0a7e10891e48527027411b429184220f2a142ce6d1da21114769424f870e0764013824f167109fe1928403058d09e610886df081d09be1088cc884c708443158cc8849f08440138b2b16521c34207423789da084466c4235842208da014c2110051087e23b8213888a3b0a104ce9308ee39a20ecc21103b107f674582351d2907be01e80410159077e10886ec81c7084465c40d985a23d9405684b91fe63d8c06c81df004e038c5bb41df842203641688f65015a12e47f98f631b46038e2228e8b0292041206cc0ad08e24cc4071409984222db400a809880ab084436f84b100aa0364679806b04c506761088ce282cf0684800413f8422103a092c2111659038e23b82d11ec5037e168800081bb3b0c1688f6481770acc95240b18b7a172413c40af88721474036860080ab1bac36f8a0b004e0ad2025c60b0bf6493c30f400d857a059c864400b8bca3f9412740019f0a002c02582dd00023a5c7b3805502563b140948ee10016011c13781ef00023a5c7b3805502523b8478e800d042216cc070400d9ece000474b91410eae1d8c005805502563b140eb8f5d055200347ba80af075a153a057cf6700020d4474b404b8422003401440018422002c15080b11ea602bc7b3804b1eba1844088800b00820034137813f087a115c7c08f7d0bba00040d9847104fd02c600582410096044405780bb008209bc7298e55053a0ff49e4853f01c502be02581111ca6395414f8ee11ece3d74308800d001609bc2fd85b5054202ba025cf67001a002c06f81d71d8a04947a985fb0542037477089f7024e02c43ab870f00950376137805f01b9049600581d71d8a01047b3800d04de394c72a829d00c60ff49e4853f087a115c7c08f7d0bba37fc3f7877507123b8409080e3833a1cca06fc00b05423d9c006826f015f04944f7404b801a002c13789f5004e037c071803708e24b7c7be400d9ece003416d8e96801b002c7b3826f001a0ff47a9828d1f0100360e6828304de002c0068047296a3d9c7298e551f020a343998f52801b002c0068ee11ece3b1409380af1d2e012c1378f81249a3d4c03180dd91263c72025c46f1d8a3d9c141826f043e012c0f682e10426065450884190422098a006c00d1d2e02be16d8f66801b09bc141800b00824fa402f80a70a7e394c72a84551f023d9c1468f5306c638c2005c0dd1ea602b4005826f03be216ca028e97001a02ba0efcf1d0016081406e8f531e3a002c15880ad025a394c72a8209015e077c46181fc84133a5c10484a281bb002c056812d04de0d9c06e8e970413128449d40dd801609bc0968f1d06ce02b423c88671efa08442d9840f002a12947c08445165d02be7b38f412282407c057408589160124111405584de00fe108842a80173b847b3803f1d2e04a47a08291005e015400581af01061c143a680dd015d002e7708f67007e3a5c056812d04de021400540dd9ece3b8401f8e97015a09bc096808581f23df40428f80801709bc0058f1d276a08da057c53b1f0100fe7b380ad1e82082402980631ea60a1442687570e9a03741288f7d1e3a122c22b9245007e3e047c38ef1015e0b2206ec03d01b90826056803d025a02fc7708f67025e3d04137892d1f020a4c2fa87c71efa08241288e531caa1d2c3aa89f7053f0a7c7a940dd84de037216fc43d09c109be1378f7d05be3a5c7c08f671f0a021477081411e3909be13784b509723fcc0564005a4c20bb40028dd70ee10b7e0a48f1c85bb0a6c7a942db852e3e0216cc46b1db10b5e11880ce85ab4a7c14a421187e208420d4c7fb234105fe0bf9372817700f405d81a884a70a8424e422f8b9217040b4916681f3122c02480f883cf079c1848027002a094c6e483b7045d0b4e0e081c30ba50b36150821e82bf194c32b815e84230b34169800b019e002c05f8211096a39ea169c34500150b3600581059e3a041478540af86463d02049c239012602ba165c60f03650b1e00a873484f709ec67042c38a5641448d041d999c20054596417b82f6076427a417b8c8e2bea0bac17b02e90b062f184770c3e3fac07142bf96a62d7498e8afa856f059c36c42b580d62772158c0c3017603da106c14104190abe78c8f1f1cee3c6c78580851d9d0a9e32b8653004a057a14ac3a709f613e2140cfb70225098e17f826284ff011c1114279804a1992134c6c10d61098e4eb80d916d9096e336825a81fb02fc07e42559c8a38a418e8e08820f389401381068353017c4964007800e) (ReplayFast.packedGroup 6 0x126c02280f6811b0af4096401393be4b7c021805708b2114c00985570b1a346432c80cd0486018419f8183010e028a009d2df0086015c00980cd0485004e02192df08b2114c00984250cb21b142b289df06d6018419f80870306470a030c35b06b1004e85f817722da131c22c89df25be010c02b80cd00260234096824502e202b2009c04300ae004c03082430cfe05a2066c09f026102660a7904a80af015c0568005059a015c05685ef0132015e06680bf000a015c0dc40cd800a07bc02b812d295a03d425682a11e8502ce10180cc80af015c059409981320442059c0b302090336102820702c9026604c80cd0d89037e76080df1ec503567b280df1d85026604c80cb015a16342c7925d0132162400286c301aa0524065810481ab032c06a8b7f032a06fc08240b3828a001204cc58f013203eca5640998b1a163c056925d1d8216242c6815d097204ec2c780990166015c148415d807e02b475d82e300520a84002413b8b1e04ec01f94ad05ca3aea09dc13b0b1e03ee07d8221000904ee0ae80270b1a163c25c82370b062cd48f685eb02b618dc09d415d8b120ae202bc14900ad04ee2c6858f015a49740ca412b831a2ce2094c18f035e07e443f803e81770a5405d40fd9dee39c40948eca81f314fc11b40dd95ee009c16440d9804e29a2043c1450159021678583711ced011e5998027056100e618580271709001601c808700ae001424594ac8073001402b803f0072021424580f905b204a40234087810e015411b4087800a015c25694ac80af12d425c800500ae01247f980fc80af001409d8147055d0016002800103da021c02b8237096a03641098ec0810f001425c80ad019e3fca02bc4b90009012e0958ea4800b0444025803f055a12841b38004809702b40888001007e012c156800501ba0d9c2528056800b07ec000804b000a0a3c06e4057846e3fcc02a844502563b02025c1ed0001011e0008257058a4ccc7444039824652b42568001046e0b3c162803902b900de256823680131a7c3624003800a000c25c84b506ea0a8c7f98147006d000e0da8003096216cc25b82371fe600c2001c0050006002424584ad006f08dc018ce771e36111478c4009807e000c1e38005008e00049998223006210f40258f011e3600dc78f4003800a000c24584ad046e002402ace8b06de3d92004c0050006122c2568237001200e601c84311d1100e62188f5b088a3d62004c005091612b411b835d06c60ebc2388001054a0b140e58039006e178c7bd4003800a011c0009333006210f402580031e8e3d547a88f450c160ebc30985d9047a0b1440687ef1fde1fb43ba86f10552189c17580090d3a0eb42dd86732111000e0018f6506ee3da2001c03f02520154307800280ab00fc0948f5b1ebe3b5c11180368007015c16280551f063b7c8a084830556065c1a8875700061c0c3b18087055206bc1d6820d1ee5015616281b280973a2c7428e951d12176416282ca806308dc7f984bd06ba0d8c248860b075e0e947458e890c521ea4162876a800b00040568055000a00fc0fd803100963d947b493ad006f182c2ec8057006e1eda025c05702563a947618ec70b6617643059141006f120c3ab86c70fe60fa40ef4031807e0ab47458e951d3217642fc860b1cee00dc01880b7087a12946ff94c5101a1fbc74887550fda1dd4136862707620baa018ce770c1617e42ec84710942012c30f94c5102a1bfc74887550eea1b2401840379d32182c2fc85d91d1608ec749820906720fd402588150dfe16ec3aa87750d3200c6136908705d5001609184b509723fcc11b835d06c600c47458e691d26082401b80048063015c1688f6500623d8a168c31f10990156056800101ba0dec11b81ed088a015425a80d91fe63b020f6ce8b05a239a202ac03f0002037422280550256041476085b303d9015675d8f6300aa07b21bdc00101ba176421e84b9096e00fc0f681fb0bf21824406880f0eaa1fcc3db83399d163a4c73485b71d3107ee7428f4702563ad20f6c0ad03da07ec1bc8235020906ce2ec81b280733a2c7428e9500723a22132c33904c90dde2ec85ae8297052c0ea803e851317e4144921a86eb051c1ba81451ced0dd6785802906e30a5c78d415d84ae05742228f3c81fb03f4096436f888a3d8a1b4c7851df10d8e74c8f7f088a3e0a1aece851e9e11147a8434f897208da0d1c1a503450c7612181b706390d3625a8366861b0c340138afe821b010408687330b7a277c13342118b060b7204bc09702610836108820c869708441eb42d584220b5205dc2110175079e10881e686930844465427b842209ea15fc211057d05ee108817a8497084412543478422397214ac21105290636108818c845b084411641078422041a063c211018d032610880c8837f08440df4139842204e219ec2110e410536108814c842f084410b433b84221cda19bc2110e510cce10886a883f308440fc40b5842202d2183c211060d0aee10882ba816708440594331842213e2070c21101c1016e108805a865f08447b7432d8422517a194c2111c5d0c9e108837c84670844119432584222462191c21112290c8610888d684630844118431d84220dfa18cc2111ac50c3e1088b6e861b08445fd430b842236ea184c21115950c0e1088b5c860308446a442ff84222dca17ec21116a5)) (q (ReplayFast.packedGroup 6 0x18431b80150b0e14d425884a7004e0b5c16e80e3008e064c06b84610ce24a8c89b87cf1321019e0308015004e076c16b80e303264414033406180c20db401382d7002a02042fb868304c2098a040c027002a161c29a836d05ae02041b584e300510206040801480c3019c00a403380f203ea00ec5590ad1005600a802705b6076415a82d7019a0b7403085f7003a14e4131919d041e024400e803304c5018601381d905b63e543fb8fc30fea033416e801505ae0ad4030820f221a038c1b69179005901867ca87f90fe214840138fc500c200b41b691b301c5033601381d9056a0b6c2bc801505ae16ac3fa811f019a00a40a285f7003a098c92b837301c5051601382db019a00a400a82d71f8a0de401640cd804e0b6c2bc81d90b561fdc82982b503a6005416b80cd029a17dc86d802d06da0514071414d8fee41e43fa811f004e0074131936b24ae083c07186db06da0674994802c819b053401382db0af207642d587f52302047c15a81d316f601fc0668046829b009c0ec814d028602a20a6c02705b615e42d587f90f9200fc09880470c0e538a00ac13f029a00a400a81af029f08c4054414d827e1cb43fb90530a5a005401382b513fe11346c381630bee00b400e836b066105260e0814080973c2c0258e76828f09fc0a992ec81f702a401440bb817e37ea054cf0b06d20216042814705060bcc1b08e1300c6010407d81cd015202ea0a3cf0b1e020a3478d4145989a1fe43f88d65007d042633981088247048ca5540a78246029a08dc1230235050e09182328283048c11a403f869e00fa09ec293007d03c6078803e827712d401f4131895600fa090c141007d04760a3803e822f12ec01f4113829200fa087c145007d025604a803e8117022c01f410d821e00fa073c0e7007d03b6076803e820f04f401f400d848a0032081c3a705a903ee14e810c816302c46e340f58c5e09a2077c0570299007600a801c81b70d2c12540a7887a029a06cc43d0845034621e841e819b129411b40c188a208da05dc45b046d02de29b823681570c240138a708147036414340a18642009c44f409f8646009c452407d8b3e01f204ec05701dd026e14180d081334de429692ce80870a0c150829b0005007600e802701c60ad4021802d25ca361410780918db604aa021c027056a0c94191801d01c60e1c048812b0fbe010a048c027056a0074071819901223f04a2187f90fe20de40148d65046e129425c81068123009c00e82b5064a0c8c071838700870b5c2d1872d0ff243543f887f5222a12cc0cc857921ae07e40b0803f02060f6a00ec04302563f043fc90d50112168c013801d05c20db416b81f9031e00fc902836b005100762d1802706361f0400e82d68087022401385a3205600b43e0804305ad022601382b4810312dc11b4079813600fa033c6e50255018631b8643025600262c7800880870db400ec02d003a077c021806105fa4b9417b406180c207dc40e8fc50ff20d1c3f8858d1f6e18dc39280e280c307dc0bd81e7057e20743fa811f23960c649b58300808700b402181251f8a17da021c01d03be015c2c6802500861a9431a8fb7010201c41b98214808700740ef80250a721634016812f00c2010c31b94e109ce1b1408981690be20eac9764061905e20e485b881d06064dac17b4043803a077c02b86b3005a14ac000804306060bc417782f71bb6036c9b685230bb2183c7d582f90aea205417d85bb095a180c11b4043804a14e4097852b03ee207422687f502b6047c2ef82b308c602ec945401d805a1b6c095931f04de517436d812b005a36140714013809e49742f88d1904ca202c0448ff30482015c18e80130c6a007403c80670ac207a40b6816f0869007602b809d00e1004e372805701120c741a0925d009e17c468c826510160a6c1418ff3087a004c00e85a10462382c70e8ded04e21d7470f8e210fde184a00ec6e500ae022418e925d009e17c468c826510160a6c7f980070482004c04f81690122010c00b939d086a0074433835f094a12e401f8235023a174c13d80150575010e0098241009e001c92e8ff30be234640448057063a1b9404f81690132114429b8061097200fc114823503aa010c8ec8116812306b4048409fa4ba013c2f88d1904ca202c7f9809d886609d204cd25d009e17c468c826501123fcc29b800704823f1c04c91c1012f05a436240918a2a05bc0d381ab018208b402140898026013c2f8925d1a321f7c044808785360a0c0014043822204840a540138086004c04385f124ba3fcc68c87df01420222043c043010e115c88e4087810e155c2b286c4810f004c0de80130086021c3ef841f084a17042de89df01561b6c1b68680810f04bc0098043010e025c04e8091266e24b407b84cd013e1b1468c80a124560c9c0e18158813f324c2ad855f0d4a011204bc01323fa1634447408780ae021c07380ac810f004c02b8087012e3d0a043c0130386015c021801f0026139c21285c1005a3bbc18b831506aa1a940bc40138086015c96f8013010e10942e085ed030a027c0c2812d03c607d204fc09f087e02b204fc27f0059021e043801305d1021e96f804300ae04c42c6801325be010c02b809f0842447405b85c11f6e050c01692ed04be09fa009d2df0086277c0098421223a47f40408c93098e16343528087292e) (q (ReplayFast.packedGroup 6 0x41c08693211259013ea4e82628093013c024404da116098a024c03f000e00bc0278035823a02b2017c007044a001c0178049015900be01a804d005e0274003804f075217b411582f501a2131c1228401026202b40658867021e06d4135835706ca05ac0378539048e49ac8e28167125901be037833b00f60cf41a981fe80df01bc62687f70f9a01d44228129015501d609c830d0aea3eea037c13f056a04a416b4035800e04b2017c035005e0136003804f01ce02b201ac04d0912137c068402f809e013405b83a90b8202cc04e8007026202b4433810f036a00bc194835727e100be00381b5009a0ea42e2817f025a02b406580350bae17042de80d109b6131c16f8fb7025610040998399016a014c037806d00ea147404d86690d0214bc03d8fd926b6164c2bb8de503a21fd43fb867b0c721f3483c86031cee110405d86b51c223c4c77c870b0d4e1fa411f8227005e08441fc846510b902ee23e8210816f001c112404f800e089402740b3809a001c059848b075248ac09640b583220972059c0070159027608b84b1000e013e056812d009202ea00ec0c300be046a003c01d000e021c4054023825600b40ef80a5065a48d41318231263e01ea00ec0070be2094a009c1430b4202cc2b74007803a4974003858704c9001e0db80fb000e00742f8804f0752050c01f4007800e277c0db801d002649742f8804f075202dc05a819f00524b7c060836d0a3a4ffc19581df0dae008c04e40b981fe018205ac1b7005202a400e925d04ca156c02781b71d0617c4a04943d0486004c11880b1a46a077a00ec4b1003a0d240db80fa81270a64367868a803b013c2f8801d0126036401b4093836e024a04ec0711e9a3d841458e90812f00a425881410151024e7419409218d0236173806081133a442228f70802b000474e8edd0c160052010c0210235005600a82c08103005410e407b802a0cca015c015005501c600a830680cf005415d4051802a2ca2022c01514d900e600a8b3a804b005459a401f802a2bca008c1b1015900260088029001218dc2588037027612843038687017a20e408c80388023005406480110b1e015c01284b102760894028801f29da010a00fc0510022009402b81dd008a00243608225015a128409d80370962007c0978067068605040a8812311860a8c19480da80cf005426e84cf00ae02b407581dd0b1e1b6c258828308e205cc0ba808f054609f40a4834d04ee01bc42080fd053e0cbc28e8411042e396a028c011004a015c0ee8045001202b424384b109421b6c09d80370c6e01441b98015019206140214045802a0324a178254808705049a34025827600242378037003e015c0eb80250012010c36d8637002a0dcc99682c3027d009601280438b66012a00ec0f90a720362004c037003a00a40048607002a04ec2508f6505ce0bdc187866d22ea3f4438e401d8962007401b40258282012a00ec13b002a03248b3855f0aca324c942801f0022163c02b801d1dde01141128092803b00740049285025e007c2c7805703ae03940d89265012e03640218017004a139c0404025802a0aec11c802507f60b4a021c58f003e459c2af856519264a14022401f8086007a030c0150249007e00a812d00c2007400f803700ae202c74680f1019200a425880150c0e3d9417382ff16221cd2030c057042a010e021812c80a30054297932d004e1a24161882f172200e419d90912706098c214854726ea0cf2013c01505fe1cd412d82f6803f007c29c8535025a04ec0a08085008600a200fc01f058e538200fc58f004e04b402193dc802300dc030801f02ae3fa41cb812d0ada00447ee811109160142030c01f00c21a94351869f01e9018600f84b100c2122c24280710336106c3bd85a10276050c0568111101601eca158fe906e60064033407b802a167c2d08391043a397c10b8e0480e3007c2f692ac80c30054008801f0c6e12c42c78057025e04ec36d84a100c213342638563271a09347ee8e8d013a0e440c480710052181c05e8e4105ce0c3a038c01506e609cc1518141018e085c70c40618276007c25880511fba02b446185a10286385a028c6310b1e015c097865709ca01ec8178153066a060405882a700e211a2008c01f0c6212c428185050d820144332853900c200640088157118604ec040c14100cf048c0254061803e18c402886c10a0e1414281858f025e3fa490580611186061c056827503e5018600f920b1fd218c4028866509b21b042c78057025e15ac1cb848f025a03cc0c493dd04e6206c234815e80a3007c36085050a0617bc096805102ae0e5c7f44051918602b200fc58f025e08bc9429167062e0c4c351801100a200dc00f80970a0e09d413381ea80a300dc2c78281218a04bc1179285062e0554008801922ce157c189824d00ae007c04b80d90bfa4994078805104ce0a0c0018373024501460da812306e6029a00fc011003e006402b8051036217c4014926501e2029c03f86071d2901468b386a3250a0232013c7eb230a03da00ac02700a20052013c01509620054253806700c2009c16e94bb008d0186044806100cf045c00a4061802a019c05c8061004e038c2fb8015004e1b9409586710dbe1ff4107844704c5019e00a84b100c2009c0338081287a3a1c0ad840105ae0b7408a80e28103005425886e5016a) (ReplayFast.packedGroup 5 0x408980048003000401a40078db604ac36f800a8003001c089803f023a048400183630422015400080150412087c7bd8ec1052e17a4015400ba63e04fa004c2d700ba028a001c13b000600a401b807f011a3a2c0018009038e03ea004c003012e04ea001c4b1001a005c075813b0942004c00483c702360a0c034800280130064005800d0012121c246806f0276050c01d812d0b4200b41b981c129da198c777938d0622019c02d81e10022029433b807d0db100ee04380138032003400b800b025e0024243848d01e603ac09d808f125a133401d8013014a077a01dc019001a005c07580f300160024246806f025e023c496802d0542051c0e194ed0cc500660068017001600b401b800901e604ec0a0803b024600641a182a1008609fc0119020807704ec0a0803700de00c2005c00d002e04bc01b84a1001203cc075806f027606dc1bc800b06d600ec496811b02820694040828480770a8c0a0806900da0a14040824f004d002e006801702760de40a080f3001206dc18d8037050611c4091806300a6077c3638059001600ec7958f0309063ca201dc6050075016677d8efd09063bd201dc03b04a20a243a98f071e0a1bfc707400989620022005c01700de04ec23881411e46002c3058f248013005c00481b7001a123407586db00b218dc32d80250072096c09f406f802e0122033c39904c501967db826280970e1c0334027a6e6098a010d29104c500768648262803707941314011870e0c4a007c30504c5003609d8037002e0034008802900fe1284007808d02220074745400f815a003c09d84b10282071c156400f801a005c0d8808500510036250800d02760444025801d1d9e3c2c0938ea4801b005c024841d006e003409d84b1028202b4124800f22ce00243ef8637036e0db4297802900ee01fc303809305ce009a007c05b001b04ec25881430b42050400b80490036128401080370db61c64088851b082a040c30a86d7091e155c2b8800d03760ab2006c1430a36518c0888141033e141c0e2800d00ca0ab2006c263025605040a185a10b8e02bc006800f00de086c016915d03b101be01480a700fe07f2010c56d0daa105200dc4a1027612c407080170092006c01b841d022213ec15b809b039201c4037401b8036008200bc00501120104120813b015612c40398075028605040cf809d0222032c062820b002e05941d381352a120182055c2e500c1027609d84b102820804250801d019e07c40a1819f0e32037c24782190ae20e9c25880d5027600dc221813f0b32018204dc13b09420072044c12d040202b203ac1050276031405f834480df02247b9405f80be)))) (q (q (ReplayFast.packedGroup 4 0x10402f816a802b004c000804e800b00fc0028017002a000478c4017800200ba00ac001080200c2009c013017204fa009c003042204c40238001002a004c080801701d2052c01f807323421fe486a8019008a02a401480950116068c0c585fe8033004c0808001002e00fc0a580730a5246843fc87c90892101c1fa91730bba10a423087f523021254848811f002a0064030401780260054230857500c2032c01f91a108521fd43fb811f230242443e684951f760fd42028407002e006612c8039008a007c04f93c320d6042200bc5750196000400a8013020200fc8d087f70f9a3eec3fc90d5008a005c026802700a2062c2ff84451121005e030804b026d005600a81010027004c01f401588c215d40308001007e14a48d084290fea1fdc3fc918121221f343f88495002e3eec23f83f508060054087802b0032067c0139383007100ae000803f00c246843fa87f70f9a15d400b8fbb08c211fc00a810f0852460424a860b080e101400981af021600ac01c9091289100ae00080a90256015c30e88190dfe1c1c3ba808305da39d200cc003025e000405083370ba203bc8e2853901da039c49681a1039e05f4016914d0cda1a2c31e9294802f000406580158066052a009c1a926dd00462c68064801b000c108400b827e01ac13c80388003) (ReplayFast.packedGroup 3 0x1a54295935b0ff21fc402886712366183431b80250092532a003c6db0256002436f8061000a1a5c003802d04f214ac9ad905d100218dc32187b521e6014401280d30161004e00080571d5604aa004c6df000a00040a0804f0012001436f800102822152004c0910d661b7c127800580c2000436f86db0256050c2be400180c20004009800500e6005436f86db025601ec02e8577002e053c00480290132043c06e80ad020a06dc01140178a5601cc09e8079234200a43fc86070f9243a433d40158002001400a80130dbe1b6c00b83cf01f601e41274017800600140008017127600f4097816a802f001400080e9015a)) (q (ReplayFast.packedGroup 2 0x14a0f80388007000c31b8001000e084490f941f0ff24354008802d06d6003c1b680290456233c02240118c6e31d43228025002204aa004c52b000a4a5401c40078072001600286db0256001c004802d04f214ac9ad87f90fe243f4334801c80131b7c09f800304221b6c0958005000e002400d80210002) (q (ReplayFast.packedGroup 1 0x20e485b8c4c80030004006921f10021ed4003916f00a10006000800d000a487c3fb88010f9a41e43da80130012000c0038011005a06dc4e98028800b) (ReplayFast.packedGroup 0 0x30800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32955 : (runProg 6 (evenMask 217) (s32955,get4 s32955 0) p32955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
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
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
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
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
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
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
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
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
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
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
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
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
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
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h60 h64 h78 h87 h88 h92 h94 h104 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u104 Z2874 104) 120) 128)
  have u118 := (R u128 (R u120 (R u104 Z2880 104) 120) 128)
  have u116 := (R u128 (R u120 (R u104 Z2883 104) 120) 128)
  have good : Claims4 f s32955 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z750,Z4802,Z750,Z750⟩,⟨Z1731,Z5275,Z1731,Z1731⟩,⟨(R (R Z2626 u116 116) u119 119),(R Z6108 u16 16),(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩⟩,⟨⟨Z161,Z4048,Z161,Z161⟩,⟨(R Z988 u87 87),Z4924,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1968,(R (R Z5424 u23 23) u87 87),Z1968,Z1968⟩,⟨(R Z3047 u124 124),(R Z6788 u116 116),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z300,(R (R Z4371 u23 23) u87 87),Z300,Z300⟩,⟨Z1278,(R Z5067 u78 78),Z1278,Z1278⟩,⟨(R u43 Z2225 43),(R (R Z5579 u23 23) u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3339,(R (R (R Z7311 u16 16) u30 30) u94 94),Z3339,Z3339⟩⟩,⟨⟨(R Z506 u78 78),Z4560,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R u92 Z1463 92) u124 124),(R Z5167 u78 78),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u45 Z2337 45),Z5701,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3561,(R (R (R (R Z7787 u30 30) u94 94) u116 116) u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3821,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z811,Z4830,Z811,Z811⟩,⟨Z1780,(R (R Z5329 u23 23) u87 87),Z1780,Z1780⟩,⟨(R Z2760 u56 56),(R (R Z6284 u16 16) u119 119),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z187,(R Z4124 u78 78),Z187,Z187⟩,⟨(R u92 Z1029 92),Z4958,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u120 (R u104 Z2078 104) 120),Z5502,(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,⟨(R u109 Z3137 109),(R Z6917 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4396 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1317,(R Z5094 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2243 43),Z5606,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3417,(R (R (R Z7368 u16 16) u30 30) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u107 Z547 107),Z4648,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1516 u94 94),Z5202,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5752,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4854,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1847,Z5353,Z1847,Z1847⟩,⟨(R u60 Z2957 60),(R (R Z6474 u88 88) u116 116),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4160 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1096,Z4981,Z1096,Z1096⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z5526 u23 23) u87 87),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u128 Z3185 128),(R (R Z7002 u30 30) u94 94),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨(R u104 Z388 104),Z4431,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1360,(R Z5117 u78 78),Z1360,Z1360⟩,⟨(R u45 Z2299 45),Z5642,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3462,(R (R (R Z7457 u30 30) u94 94) u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u92 Z603 92),(R (R Z4737 u23 23) u87 87),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1599,(R (R Z5229 u23 23) u87 87),Z1599,Z1599⟩,⟨(R u113 Z2508 113),Z5774,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3980 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z930,Z4888,Z930,Z930⟩,⟨(R u45 Z1892 45),Z5380,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2994 u124 124),(R (R Z6692 u118 118) u119 119),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z270,(R (R Z4260 u23 23) u87 87),Z270,Z270⟩,⟨Z1212,Z5020,Z1212,Z1212⟩,⟨Z2201,(R (R Z5546 u23 23) u87 87),Z2201,Z2201⟩,⟨(R u128 (R u120 Z3299 120) 128),(R (R (R Z7141 u30 30) u94 94) u118 118),(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨Z470,Z4495,Z470,Z470⟩,⟨(R u92 Z1394 92),(R Z5141 u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2321 109),Z5670,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3517,(R (R (R Z7652 u30 30) u88 88) u94 94),Z3517,Z3517⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4770 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5249,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2527 49),Z5830,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3773,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z755,(R (R Z4815 u23 23) u87 87),Z755,Z755⟩,⟨Z1748,Z5290,Z1748,Z1748⟩,⟨(R Z2651 u56 56),(R (R Z6198 u30 30) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z172,(R (R Z4067 u23 23) u87 87),Z172,Z172⟩,⟨Z993,Z4928,Z993,Z993⟩,⟨(R u104 Z1980 104),(R (R Z5430 u23 23) u87 87),(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R Z6809 u30 30) u94 94),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨Z315,(R (R Z4375 u23 23) u87 87),Z315,Z315⟩,⟨Z1284,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1284,Z1284⟩,⟨(R u107 Z2229 107),Z5588,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3357,(R (R (R Z7323 u16 16) u30 30) u94 94),Z3357,Z3357⟩⟩,⟨⟨(R Z511 u78 78),Z4584,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1477,(R Z5178 u78 78),Z1477,Z1477⟩,⟨(R u109 Z2358 109),Z5711,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3842,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z821,Z4837,Z821,Z821⟩,⟨(R u43 Z1789 43),(R (R Z5333 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z6314 u30 30) u94 94),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z191,(R (R (R Z4136 u23 23) u78 78) u87 87),Z191,Z191⟩,⟨(R Z1064 u23 23),(R (R Z4967 u23 23) u87 87),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u104 Z2084 104),(R (R Z5512 u23 23) u87 87),(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨(R u109 Z3145 109),(R (R Z6928 u16 16) u118 118),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z359,(R (R Z4402 u23 23) u87 87),Z359,Z359⟩,⟨(R (R Z1333 u28 28) u30 30),(R (R (R Z5103 u23 23) u78 78) u87 87),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u43 Z2247 43),Z5610,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3433,(R (R (R Z7388 u16 16) u116 116) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u107 Z556 107),Z4685,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1573,(R (R Z5208 u23 23) u87 87),Z1573,Z1573⟩,⟨(R (R Z2458 u16 16) u64 64),Z5756,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z883,Z4860,Z883,Z883⟩,⟨(R Z1859 u40 40),Z5362,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u60 Z2961 60),(R (R Z6572 u30 30) u94 94),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4168 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1102,Z4990,Z1102,Z1102⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5532 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3226,(R (R Z7007 u30 30) u94 94),Z3226,Z3226⟩⟩,⟨⟨(R u104 Z397 104),Z4451,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1378,(R Z5121 u78 78),Z1378,Z1378⟩,⟨(R u45 Z2307 45),Z5653,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3467,(R (R Z7507 u88 88) u116 116),Z3467,Z3467⟩⟩,⟨⟨Z609,Z4742,Z609,Z609⟩,⟨Z1610,Z5235,Z1610,Z1610⟩,⟨(R u113 Z2512 113),Z5782,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3996 u23 23) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z934,(R Z4904 u78 78),Z934,Z934⟩,⟨(R u109 Z1924 109),Z5402,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2999,(R (R Z6722 u30 30) u94 94),Z2999,Z2999⟩⟩,⟨⟨Z277,Z4292,Z277,Z277⟩,⟨(R Z1222 u23 23),Z5042,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2205,(R (R Z5557 u23 23) u87 87),Z2205,Z2205⟩,⟨(R u128 Z3306 128),(R (R Z7193 u30 30) u94 94),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z476,Z4512,Z476,Z476⟩,⟨(R u92 Z1440 92),(R Z5147 u78 78),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u109 Z2325 109),Z5679,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3524,(R (R (R (R Z7657 u30 30) u88 88) u94 94) u119 119),Z3524,Z3524⟩⟩,⟨⟨(R u109 Z664 109),Z4775,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5257,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2531 49),Z5862,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z772,(R (R Z4820 u23 23) u87 87),Z772,Z772⟩,⟨Z1756,Z5301,Z1756,Z1756⟩,⟨(R u49 Z2694 49),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z176,Z4084,Z176,Z176⟩,⟨Z1001,(R (R Z4938 u23 23) u87 87),Z1001,Z1001⟩,⟨Z1996,Z5453,Z1996,Z1996⟩,⟨(R u45 Z3108 45),(R (R Z6848 u30 30) u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z331,(R (R Z4379 u23 23) u87 87),Z331,Z331⟩,⟨Z1301,(R Z5078 u78 78),Z1301,Z1301⟩,⟨(R u107 Z2234 107),Z5593,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3378,(R (R (R Z7339 u16 16) u88 88) u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u43 Z521 43),Z4600,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1503,(R Z5186 u78 78),Z1503,Z1503⟩,⟨(R Z2381 u78 78),Z5720,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z826 u78 78),Z4841,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1815 107),(R (R Z5339 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2928 113),(R Z6356 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4140 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1077,(R (R Z4971 u23 23) u87 87),Z1077,Z1077⟩,⟨(R u120 (R u104 Z2089 104) 120),(R (R Z5516 u23 23) u87 87),(R u120 (R u104 Z2089 104) 120),(R u120 (R u104 Z2089 104) 120)⟩,⟨Z3153,(R (R Z6937 u30 30) u94 94),Z3153,Z3153⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4414 u23 23) u87 87),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1341,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1341,Z1341⟩,⟨(R u43 Z2251 43),Z5616,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3439,(R Z7406 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4701,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1579,Z5217,Z1579,Z1579⟩,⟨(R u128 Z2480 128),Z5762,(R u128 Z2480 128),(R u128 Z2480 128)⟩,Z3617⟩⟩,⟨⟨⟨Z87,Z3882,Z87,Z87⟩,⟨Z906,Z4866,Z906,Z906⟩,⟨(R u104 Z1864 104),Z5368,(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨Z2971,(R (R (R Z6585 u30 30) u94 94) u118 118),Z2971,Z2971⟩⟩,⟨⟨Z256,(R (R Z4197 u23 23) u87 87),Z256,Z256⟩,⟨Z1111,Z5000,Z1111,Z1111⟩,⟨Z2175,(R (R Z5536 u23 23) u87 87),Z2175,Z2175⟩,⟨(R Z3236 u64 64),(R Z7061 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u65 Z437 65),Z4467,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1385 u28 28),(R Z5127 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2311 45),Z5658,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3495,(R (R (R Z7534 u30 30) u94 94) u116 116),Z3495,Z3495⟩⟩,⟨⟨Z618,(R (R (R Z4754 u23 23) u78 78) u87 87),Z618,Z618⟩,⟨(R Z1619 u87 87),Z5239,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2516 113),Z5801,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3675⟩⟩,⟨⟨⟨Z139,Z4001,Z139,Z139⟩,⟨Z960,(R Z4909 u78 78),Z960,Z960⟩,⟨Z1943,Z5410,Z1943,Z1943⟩,⟨(R u60 (R u43 Z3009 43) 60),(R Z6764 u16 16),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨Z289,Z4307,Z289,Z289⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z5057 u78 78),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u43 Z2214 43),(R (R Z5564 u23 23) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3318,(R (R (R Z7261 u30 30) u94 94) u118 118),Z3318,Z3318⟩⟩,⟨⟨Z484,Z4524,Z484,Z484⟩,⟨(R u92 Z1445 92),(R Z5151 u78 78),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2329,Z5686,Z2329,Z2329⟩,⟨Z3547,(R (R Z7769 u30 30) u94 94),Z3547,Z3547⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4787,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u128 (R u92 Z1670 92) 128),Z5263,(R u128 (R u92 Z1670 92) 128),(R u128 (R u92 Z1670 92) 128)⟩,⟨(R u113 Z2558 113),(R Z5984 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z776,Z4826,Z776,Z776⟩,⟨Z1774,Z5312,Z1774,Z1774⟩,⟨Z2742,(R Z6262 u16 16),Z2742,Z2742⟩⟩,⟨⟨Z182,Z4104,Z182,Z182⟩,⟨(R Z1015 u28 28),(R (R Z4952 u23 23) u87 87),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R Z2020 u40 40),Z5463,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u45 Z3117 45),(R (R (R Z6853 u30 30) u94 94) u119 119),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z348,(R (R Z4383 u23 23) u87 87),Z348,Z348⟩,⟨Z1306,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1306,Z1306⟩,⟨(R u107 Z2239 107),Z5599,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3397,(R (R (R Z7363 u16 16) u30 30) u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u43 Z531 43),Z4620,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1510,Z5196,Z1510,Z1510⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5741,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4847,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1830 107),Z5347,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u60 Z2947 60),(R (R Z6414 u30 30) u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z218,(R Z4149 u78 78),Z218,Z218⟩,⟨(R Z1091 u87 87),(R (R Z4977 u23 23) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u120 (R u104 Z2094 104) 120),(R (R Z5522 u23 23) u87 87),(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z6962 u30 30) u94 94),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z381,(R (R Z4420 u23 23) u87 87),Z381,Z381⟩,⟨(R u92 Z1348 92),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2272 107),Z5636,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3455,(R (R Z7435 u30 30) u94 94),Z3455,Z3455⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4708,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1588,(R (R Z5224 u23 23) u87 87),Z1588,Z1588⟩,⟨(R u49 Z2499 49),Z5768,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z922,Z4875,Z922,Z922⟩,⟨Z1878,Z5374,Z1878,Z1878⟩,⟨Z2990,(R (R Z6594 u30 30) u94 94),Z2990,Z2990⟩⟩,⟨⟨Z263,Z4224,Z263,Z263⟩,⟨(R (R (R Z1143 u88 88) u94 94) u118 118),Z5007,(R (R (R Z1143 u88 88) u94 94) u118 118),(R (R (R Z1143 u88 88) u94 94) u118 118)⟩,⟨Z2195,(R (R Z5542 u23 23) u87 87),Z2195,Z2195⟩,⟨(R Z3263 u119 119),(R (R (R Z7109 u30 30) u88 88) u94 94),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨Z455,Z4484,Z455,Z455⟩,⟨(R u92 Z1389 92),(R Z5136 u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u109 Z2315 109),Z5664,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3501,(R (R Z7598 u30 30) u94 94),Z3501,Z3501⟩⟩,⟨⟨(R u45 Z628 45),(R Z4759 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1623 u87 87),Z5245,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2523 49),Z5810,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3684⟩⟩,⟨⟨⟨Z152,Z4010,Z152,Z152⟩,⟨(R Z983 u87 87),(R Z4919 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1964 u40 40),(R (R Z5420 u23 23) u87 87),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u107 Z3041 107),(R Z6771 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z296,(R (R Z4315 u23 23) u87 87),Z296,Z296⟩,⟨Z1261,(R Z5062 u78 78),Z1261,Z1261⟩,⟨(R u43 Z2219 43),(R (R Z5570 u23 23) u87 87),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z3325,(R (R (R Z7298 u16 16) u30 30) u94 94),Z3325,Z3325⟩⟩,⟨⟨Z499,Z4548,Z499,Z499⟩,⟨(R u92 Z1453 92),(R Z5159 u78 78),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u45 Z2333 45),Z5693,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3555,(R (R Z7774 u30 30) u94 94),Z3555,Z3555⟩⟩,⟨⟨(R Z746 u16 16),Z4798,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5269,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6012 u116 116),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z751,Z4812,Z751,Z751⟩,⟨Z1742,Z5276,Z1742,Z1742⟩,⟨(R u60 Z2636 60),(R (R Z6134 u30 30) u94 94),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z162,(R Z4052 u78 78),Z162,Z162⟩,⟨Z989,Z4925,Z989,Z989⟩,⟨(R Z1969 u40 40),(R (R Z5425 u23 23) u87 87),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u60 Z3054 60),(R Z6794 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z302,(R (R Z4372 u23 23) u87 87),Z302,Z302⟩,⟨Z1279,(R Z5068 u78 78),Z1279,Z1279⟩,⟨(R u107 Z2226 107),(R (R Z5580 u23 23) u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3351,(R (R Z7315 u16 16) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z507 u78 78),Z4568,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R u92 Z1464 92) u124 124),(R Z5171 u78 78),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u45 Z2338 45),Z5707,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3564,(R (R (R (R Z7788 u30 30) u94 94) u116 116) u119 119),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z812,Z4831,Z812,Z812⟩,⟨Z1781,(R (R Z5330 u23 23) u87 87),Z1781,Z1781⟩,⟨Z2801,(R Z6285 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z188,(R Z4128 u78 78),Z188,Z188⟩,⟨(R (R Z1038 u88 88) u116 116),Z4961,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u104 Z2080 104),(R (R Z5509 u23 23) u87 87),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u109 Z3139 109),(R (R Z6920 u16 16) u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z353,(R (R Z4399 u23 23) u87 87),Z353,Z353⟩,⟨Z1327,(R Z5097 u78 78),Z1327,Z1327⟩,⟨(R u43 Z2244 43),Z5607,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3418,(R (R Z7379 u16 16) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u107 Z548 107),Z4673,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1517 u94 94),Z5203,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2435,Z5753,Z2435,Z2435⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4857,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1851,Z5357,Z1851,Z1851⟩,⟨(R u60 Z2958 60),(R (R Z6476 u88 88) u116 116),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4165 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1098,Z4985,Z1098,Z1098⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5527 u23 23) u87 87),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u128 Z3196 128),(R (R (R Z7004 u30 30) u94 94) u116 116),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z390,Z4432,Z390,Z390⟩,⟨Z1372,(R Z5118 u78 78),Z1372,Z1372⟩,⟨(R u45 Z2300 45),Z5645,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3463,(R (R Z7459 u30 30) u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u92 Z605 92),Z4738,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1601,(R (R Z5230 u23 23) u87 87),Z1601,Z1601⟩,⟨(R u113 Z2509 113),Z5777,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3981,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z931,Z4896,Z931,Z931⟩,⟨(R u45 Z1898 45),Z5381,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2995 u124 124),(R Z6715 u16 16),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z271,Z4274,Z271,Z271⟩,⟨Z1213,Z5028,Z1213,Z1213⟩,⟨Z2202,(R (R Z5549 u23 23) u87 87),Z2202,Z2202⟩,⟨(R u128 Z3300 128),(R (R Z7143 u30 30) u94 94),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z471,Z4496,Z471,Z471⟩,⟨(R u92 Z1395 92),(R Z5142 u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2322 109),Z5671,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3519,(R (R (R Z7653 u30 30) u88 88) u94 94),Z3519,Z3519⟩⟩,⟨⟨(R u109 Z659 109),Z4771,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5252,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2528 49),Z5841,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3774,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z756,(R (R Z4816 u23 23) u87 87),Z756,Z756⟩,⟨Z1749,Z5291,Z1749,Z1749⟩,⟨(R u49 Z2682 49),(R Z6240 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z173,(R (R Z4068 u23 23) u87 87),Z173,Z173⟩,⟨Z995,Z4932,Z995,Z995⟩,⟨(R u104 Z1982 104),Z5435,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R (R Z6820 u30 30) u88 88) u94 94),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨Z318,(R (R Z4376 u23 23) u87 87),Z318,Z318⟩,⟨Z1286,(R Z5075 u78 78),Z1286,Z1286⟩,⟨(R u107 Z2230 107),Z5589,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3361,(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),Z3361,Z3361⟩⟩,⟨⟨Z512,Z4586,Z512,Z512⟩,⟨(R Z1489 u30 30),(R Z5181 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2360 109),Z5712,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3845,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z822,Z4838,Z822,Z822⟩,⟨(R u43 Z1801 43),(R (R Z5334 u23 23) u87 87),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2902 49),(R (R Z6316 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z192,(R Z4137 u78 78),Z192,Z192⟩,⟨(R Z1065 u23 23),(R (R Z4968 u23 23) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u120 (R u104 Z2085 104) 120),(R (R Z5513 u23 23) u87 87),(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,⟨(R u109 Z3147 109),(R (R Z6929 u16 16) u119 119),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z365,(R (R Z4403 u23 23) u87 87),Z365,Z365⟩,⟨(R u92 Z1335 92),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z5611,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3434,(R (R (R Z7389 u16 16) u116 116) u119 119),Z3434,Z3434⟩⟩,⟨⟨(R u107 Z557 107),Z4687,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1575,Z5209,Z1575,Z1575⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5759,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z894,Z4861,Z894,Z894⟩,⟨Z1861,Z5363,Z1861,Z1861⟩,⟨(R u60 Z2962 60),(R (R Z6573 u30 30) u94 94),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z247,(R Z4172 u78 78),Z247,Z247⟩,⟨Z1105,Z4992,Z1105,Z1105⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5533 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3232 u64 64),(R Z7053 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z400 u88 88),Z4452,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1382 u28 28),(R Z5122 u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2308 45),Z5654,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3488,(R (R Z7513 u30 30) u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u92 Z610 92),Z4746,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1611,Z5236,Z1611,Z1611⟩,⟨(R u113 Z2513 113),Z5788,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3997,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z936,(R Z4905 u78 78),Z936,Z936⟩,⟨(R u109 Z1925 109),Z5403,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z6726 u116 116),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨Z283,Z4293,Z283,Z283⟩,⟨(R (R Z1223 u23 23) u56 56),Z5046,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2206,(R (R Z5558 u23 23) u87 87),Z2206,Z2206⟩,⟨(R u128 (R u120 Z3310 120) 128),(R (R Z7218 u30 30) u94 94),(R u128 (R u120 Z3310 120) 128),(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨Z478,Z4514,Z478,Z478⟩,⟨(R u92 Z1441 92),(R Z5148 u78 78),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 Z2326 109),Z5681,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3525,(R (R (R Z7658 u30 30) u88 88) u94 94),Z3525,Z3525⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4782,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u92 Z1657 92),Z5258,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u49 Z2532 49),Z5868,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z773,(R (R Z4821 u23 23) u87 87),Z773,Z773⟩,⟨Z1768,Z5302,Z1768,Z1768⟩,⟨(R u113 Z2725 113),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z178,Z4088,Z178,Z178⟩,⟨Z1002,Z4947,Z1002,Z1002⟩,⟨Z2008,Z5455,Z2008,Z2008⟩,⟨(R u45 Z3111 45),(R (R Z6849 u30 30) u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z335,(R (R Z4380 u23 23) u87 87),Z335,Z335⟩,⟨Z1302,(R Z5083 u78 78),Z1302,Z1302⟩,⟨(R u107 Z2235 107),Z5596,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3388,(R (R (R Z7344 u16 16) u30 30) u94 94),Z3388,Z3388⟩⟩,⟨⟨(R u43 Z522 43),Z4613,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1506,(R Z5192 u78 78),Z1506,Z1506⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5724,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z827 u78 78),Z4842,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1818 107),Z5340,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2937 113),(R (R Z6366 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4142 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1088,(R (R Z4972 u23 23) u87 87),Z1088,Z1088⟩,⟨(R u104 Z2090 104),(R (R Z5519 u23 23) u87 87),(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨Z3158,(R Z6947 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z4415 u23 23) u87 87),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1342,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1342,Z1342⟩,⟨(R u60 (R u43 Z2252 43) 60),Z5623,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3451,(R (R Z7414 u30 30) u94 94),Z3451,Z3451⟩⟩,⟨⟨(R Z587 u16 16),Z4703,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1582,Z5221,Z1582,Z1582⟩,⟨(R u128 (R u104 Z2481 104) 128),Z5763,(R u128 (R u104 Z2481 104) 128),(R u128 (R u104 Z2481 104) 128)⟩,Z3618⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨Z908,Z4867,Z908,Z908⟩,⟨Z1867,Z5371,Z1867,Z1867⟩,⟨Z2978,(R (R (R Z6586 u30 30) u94 94) u118 118),Z2978,Z2978⟩⟩,⟨⟨Z258,(R (R Z4199 u23 23) u87 87),Z258,Z258⟩,⟨Z1114,Z5001,Z1114,Z1114⟩,⟨Z2176,(R (R Z5537 u23 23) u87 87),Z2176,Z2176⟩,⟨(R u128 Z3238 128),(R (R Z7063 u16 16) u116 116),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4468,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1386,(R Z5128 u78 78),Z1386,Z1386⟩,⟨(R u45 Z2312 45),Z5661,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3496,(R (R (R Z7535 u30 30) u94 94) u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u45 Z622 45),(R Z4755 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1620 u87 87),Z5240,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2518 113),Z5805,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3680⟩⟩,⟨⟨⟨Z141,Z4003,Z141,Z141⟩,⟨Z970,(R Z4910 u78 78),Z970,Z970⟩,⟨Z1950,Z5411,Z1950,Z1950⟩,⟨(R u43 Z3011 43),(R Z6765 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z292,Z4312,Z292,Z292⟩,⟨(R Z1227 u56 56),(R (R (R Z5059 u23 23) u78 78) u87 87),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u43 Z2216 43),(R (R Z5565 u23 23) u87 87),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3322,(R (R Z7263 u30 30) u94 94),Z3322,Z3322⟩⟩,⟨⟨Z488,Z4532,Z488,Z488⟩,⟨(R u92 Z1447 92),(R Z5152 u78 78),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u45 Z2330 45),Z5687,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3550,(R (R (R Z7771 u30 30) u94 94) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R Z696 u30 30),Z4788,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1678,Z5266,Z1678,Z1678⟩,⟨Z2575,(R (R Z5994 u30 30) u94 94),Z2575,Z2575⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z808,Z4827,Z808,Z808⟩,⟨Z1775,(R (R Z5313 u23 23) u87 87),Z1775,Z1775⟩,⟨Z2754,(R Z6264 u16 16),Z2754,Z2754⟩⟩,⟨⟨Z184,Z4116,Z184,Z184⟩,⟨(R u92 Z1017 92),Z4954,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R Z2021 u40 40),Z5476,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u45 Z3119 45),(R Z6885 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4384 u23 23) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1307,(R Z5089 u78 78),Z1307,Z1307⟩,⟨(R u107 Z2240 107),Z5600,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3399,(R (R (R (R Z7365 u16 16) u30 30) u94 94) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u43 Z532 43),Z4628,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1513 u94 94),Z5197,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5742,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4848,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1833,Z5350,Z1833,Z1833⟩,⟨(R u60 Z2949 60),(R (R Z6416 u30 30) u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4151 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1093,(R (R Z4978 u23 23) u87 87),Z1093,Z1093⟩,⟨(R u120 (R u104 Z2095 104) 120),(R (R Z5523 u23 23) u87 87),(R u120 (R u104 Z2095 104) 120),(R u120 (R u104 Z2095 104) 120)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z6973 u30 30) u88 88) u94 94),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u104 Z383 104),Z4421,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u92 Z1349 92),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2273 107),Z5637,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3456,(R (R Z7453 u30 30) u94 94),Z3456,Z3456⟩⟩,⟨⟨Z596,Z4732,Z596,Z596⟩,⟨Z1591,(R (R Z5225 u23 23) u87 87),Z1591,Z1591⟩,⟨(R u49 Z2505 49),Z5769,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3942,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z923,Z4881,Z923,Z923⟩,⟨(R u104 Z1881 104),Z5375,(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨Z2991,Z6604,Z2991,Z2991⟩⟩,⟨⟨Z265,Z4232,Z265,Z265⟩,⟨(R (R (R Z1145 u88 88) u94 94) u118 118),Z5011,(R (R (R Z1145 u88 88) u94 94) u118 118),(R (R (R Z1145 u88 88) u94 94) u118 118)⟩,⟨Z2196,(R (R Z5543 u23 23) u87 87),Z2196,Z2196⟩,⟨(R u128 (R u120 Z3292 120) 128),(R (R Z7119 u30 30) u94 94),(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨Z459,Z4492,Z459,Z459⟩,⟨(R u92 Z1390 92),(R Z5137 u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2316 109),Z5665,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3505,(R (R (R Z7600 u30 30) u94 94) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u45 Z631 45),(R Z4763 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1624 u87 87),Z5246,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2524 49),Z5816,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3688⟩⟩,⟨⟨⟨Z158,Z4012,Z158,Z158⟩,⟨(R Z984 u87 87),(R Z4920 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1965 u40 40),(R (R Z5421 u23 23) u87 87),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u107 Z3042 107),Z6779,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z297 u78 78),Z4324,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1266,(R Z5063 u78 78),Z1266,Z1266⟩,⟨(R u43 Z2222 43),(R (R Z5572 u23 23) u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3326,(R (R Z7303 u16 16) u118 118),Z3326,Z3326⟩⟩,⟨⟨Z500,Z4552,Z500,Z500⟩,⟨(R u92 Z1456 92),(R Z5163 u78 78),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u45 Z2334 45),Z5696,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3557,(R (R (R Z7777 u30 30) u94 94) u116 116),Z3557,Z3557⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4799 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5270,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2588 49),(R Z6016 u118 118),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3767,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z752,(R (R Z4813 u23 23) u87 87),Z752,Z752⟩,⟨Z1743,Z5283,Z1743,Z1743⟩,⟨(R u60 Z2642 60),Z6140,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z164,Z4056,Z164,Z164⟩,⟨Z990,Z4926,Z990,Z990⟩,⟨(R u104 Z1970 104),(R (R Z5426 u23 23) u87 87),(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z6797 u30 30) u94 94),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z304,(R (R Z4373 u23 23) u87 87),Z304,Z304⟩,⟨Z1281,(R Z5071 u78 78),Z1281,Z1281⟩,⟨(R u107 Z2227 107),(R (R Z5586 u23 23) u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3352,(R (R Z7316 u16 16) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R Z508 u78 78),Z4572,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R u92 Z1465 92) u124 124),(R Z5173 u78 78),(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨(R u45 Z2339 45),Z5708,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3566,(R (R (R (R Z7791 u30 30) u94 94) u118 118) u119 119),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z813,Z4833,Z813,Z813⟩,⟨Z1782,(R (R Z5331 u23 23) u87 87),Z1782,Z1782⟩,⟨Z2804,Z6296,Z2804,Z2804⟩⟩,⟨⟨Z189,(R (R (R Z4133 u23 23) u78 78) u87 87),Z189,Z189⟩,⟨Z1042,Z4965,Z1042,Z1042⟩,⟨(R u120 (R u104 Z2081 104) 120),(R (R Z5510 u23 23) u87 87),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,⟨(R u109 Z3141 109),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z354,(R (R Z4400 u23 23) u87 87),Z354,Z354⟩,⟨(R (R Z1328 u28 28) u30 30),(R Z5101 u78 78),(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z5608,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3420,(R (R Z7380 u16 16) u119 119),Z3420,Z3420⟩⟩,⟨⟨(R u107 Z551 107),Z4675,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1518,Z5206,Z1518,Z1518⟩,⟨(R (R Z2456 u40 40) u64 64),Z5754,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4858,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1853,Z5358,Z1853,Z1853⟩,⟨(R u60 Z2959 60),(R (R Z6498 u30 30) u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4166 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1099,Z4986,Z1099,Z1099⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5530 u23 23) u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z3209 u94 94) u118 118),(R (R (R Z7005 u30 30) u94 94) u118 118),(R (R Z3209 u94 94) u118 118),(R (R Z3209 u94 94) u118 118)⟩⟩,⟨⟨(R u104 Z392 104),Z4449,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1373,(R Z5119 u78 78),Z1373,Z1373⟩,⟨(R u45 Z2301 45),Z5646,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3464,(R (R Z7492 u30 30) u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u92 Z607 92),Z4739,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1604,(R (R Z5233 u23 23) u87 87),Z1604,Z1604⟩,⟨(R u113 Z2510 113),Z5778,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3983,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z932,Z4897,Z932,Z932⟩,⟨(R u45 Z1899 45),Z5389,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2996 u124 124),Z6717,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z273,Z4284,Z273,Z273⟩,⟨Z1215,Z5035,Z1215,Z1215⟩,⟨Z2203,(R (R Z5550 u23 23) u87 87),Z2203,Z2203⟩,⟨(R u128 (R u120 Z3304 120) 128),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨Z472,Z4508,Z472,Z472⟩,⟨Z1397,(R Z5143 u78 78),Z1397,Z1397⟩,⟨(R u109 Z2323 109),Z5674,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3521,(R (R (R (R Z7655 u30 30) u88 88) u94 94) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u109 Z660 109),Z4772,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5253,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2529 49),Z5852,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z758,(R (R Z4817 u23 23) u87 87),Z758,Z758⟩,⟨Z1754,Z5296,Z1754,Z1754⟩,⟨(R u49 Z2687 49),(R (R Z6245 u16 16) u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z174,Z4076,Z174,Z174⟩,⟨Z996,Z4935,Z996,Z996⟩,⟨(R u104 Z1984 104),Z5442,(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R Z6824 u88 88) u116 116),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z4377 u23 23) u87 87),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1292,(R Z5076 u78 78),Z1292,Z1292⟩,⟨(R u107 Z2232 107),Z5590,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3372,(R (R Z7335 u16 16) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u43 Z516 43),Z4588,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1490 u30 30),(R Z5182 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2361 109),Z5715,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z824 u78 78),Z4839,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u43 Z1802 43),(R (R Z5335 u23 23) u87 87),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2921 113),Z6320,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z193,(R Z4138 u78 78),Z193,Z193⟩,⟨Z1067,(R (R Z4969 u23 23) u87 87),Z1067,Z1067⟩,⟨(R u120 (R u104 Z2087 104) 120),(R (R Z5514 u23 23) u87 87),(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,⟨(R u109 Z3150 109),(R Z6930 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4404 u23 23) u87 87),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u92 Z1336 92),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2249 43),Z5612,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3436,(R (R Z7390 u16 16) u116 116),Z3436,Z3436⟩⟩,⟨⟨(R u107 Z558 107),Z4688,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1576,Z5211,Z1576,Z1576⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5760,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z904,Z4862,Z904,Z904⟩,⟨(R Z1862 u40 40),Z5366,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2964,(R (R Z6574 u30 30) u94 94),Z2964,Z2964⟩⟩,⟨⟨Z249,(R Z4184 u78 78),Z249,Z249⟩,⟨Z1107,Z4996,Z1107,Z1107⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5534 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3234 u64 64),(R (R Z7056 u16 16) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4465,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1383 u28 28),(R Z5125 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2309 45),Z5655,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3489,(R (R Z7531 u30 30) u94 94),Z3489,Z3489⟩⟩,⟨⟨(R u92 Z611 92),Z4749,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1614,Z5237,Z1614,Z1614⟩,⟨(R u113 Z2514 113),Z5794,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3999,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z958 u23 23),(R (R (R Z4907 u23 23) u78 78) u87 87),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u109 Z1930 109),Z5406,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z6732 u16 16),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z285,Z4295,Z285,Z285⟩,⟨(R (R Z1224 u23 23) u56 56),Z5049,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u43 Z2212 43),(R (R Z5560 u23 23) u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u128 (R Z3313 u124 124) 128),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨Z480,Z4517,Z480,Z480⟩,⟨(R u92 Z1442 92),(R Z5149 u78 78),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 Z2327 109),Z5682,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3545,(R (R Z7697 u30 30) u94 94),Z3545,Z3545⟩⟩,⟨⟨(R Z693 u16 16),Z4783,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u128 (R u92 Z1658 92) 128),Z5259,(R u128 (R u92 Z1658 92) 128),(R u128 (R u92 Z1658 92) 128)⟩,⟨(R u113 Z2556 113),(R Z5968 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z774,(R (R Z4824 u23 23) u87 87),Z774,Z774⟩,⟨Z1771,Z5305,Z1771,Z1771⟩,⟨(R u113 Z2726 113),(R (R (R Z6259 u16 16) u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z179,Z4092,Z179,Z179⟩,⟨Z1005,Z4950,Z1005,Z1005⟩,⟨(R Z2017 u40 40),Z5458,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u45 Z3113 45),(R (R (R Z6851 u30 30) u94 94) u116 116),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z344,(R (R Z4381 u23 23) u87 87),Z344,Z344⟩,⟨Z1304,(R Z5086 u78 78),Z1304,Z1304⟩,⟨(R u107 Z2237 107),Z5597,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3392,(R Z7345 u16 16),Z3392,Z3392⟩⟩,⟨⟨(R u43 Z525 43),Z4615,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1507,(R (R Z5194 u23 23) u87 87),Z1507,Z1507⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5737,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z828,Z4843,Z828,Z828⟩,⟨(R u107 Z1819 107),Z5341,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2942,Z6372,Z2942,Z2942⟩⟩,⟨⟨(R u1 Z201 1),(R Z4144 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1089 u87 87),(R (R Z4973 u23 23) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u120 (R u104 Z2091 104) 120),(R (R Z5520 u23 23) u87 87),(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,⟨Z3163,(R (R Z6950 u30 30) u94 94),Z3163,Z3163⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z4416 u23 23) u87 87),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1343,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1343,Z1343⟩,⟨(R u107 Z2269 107),Z5624,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3452,(R (R (R Z7425 u30 30) u88 88) u94 94),Z3452,Z3452⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4704,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1584,(R (R Z5222 u23 23) u87 87),Z1584,Z1584⟩,⟨(R u49 Z2491 49),Z5766,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3884,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z920,Z4868,Z920,Z920⟩,⟨(R u104 Z1870 104),Z5372,(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨Z2982,(R (R (R Z6588 u30 30) u94 94) u118 118),Z2982,Z2982⟩⟩,⟨⟨Z261,(R (R Z4200 u23 23) u87 87),Z261,Z261⟩,⟨Z1127,Z5002,Z1127,Z1127⟩,⟨Z2177,(R (R Z5540 u23 23) u87 87),Z2177,Z2177⟩,⟨(R u128 Z3241 128),(R Z7066 u16 16),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4476,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1387 92),(R Z5132 u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u109 Z2313 109),Z5662,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3498,(R (R (R Z7536 u30 30) u94 94) u119 119),Z3498,Z3498⟩⟩,⟨⟨(R u45 Z625 45),(R Z4757 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1621,Z5241,Z1621,Z1621⟩,⟨(R u113 Z2521 113),Z5806,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3682⟩⟩,⟨⟨⟨Z146,Z4004,Z146,Z146⟩,⟨Z971,(R Z4911 u78 78),Z971,Z971⟩,⟨Z1953,(R (R Z5418 u23 23) u87 87),Z1953,Z1953⟩,⟨(R u43 Z3018 43),(R (R Z6767 u16 16) u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4313 u23 23) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1254,(R Z5060 u78 78),Z1254,Z1254⟩,⟨(R u43 Z2217 43),(R (R Z5566 u23 23) u87 87),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3323,(R Z7293 u16 16),Z3323,Z3323⟩⟩,⟨⟨Z489,Z4534,Z489,Z489⟩,⟨(R u92 Z1450 92),(R Z5156 u78 78),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u45 Z2331 45),Z5691,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3551,(R (R (R Z7772 u30 30) u94 94) u118 118),Z3551,Z3551⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4789,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5267,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2576 49),Z5997,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z809,Z4828,Z809,Z809⟩,⟨Z1778,(R (R Z5327 u23 23) u87 87),Z1778,Z1778⟩,⟨(R Z2756 u56 56),(R (R Z6276 u16 16) u116 116),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z185,Z4120,Z185,Z185⟩,⟨Z1018,Z4955,Z1018,Z1018⟩,⟨Z2035,Z5480,Z2035,Z2035⟩,⟨(R u45 Z3121 45),(R (R Z6892 u30 30) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4388 u23 23) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1315,(R Z5091 u78 78),Z1315,Z1315⟩,⟨(R u107 Z2241 107),Z5602,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3412,(R (R (R (R Z7366 u16 16) u30 30) u94 94) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u107 Z542 107),Z4632,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1514 u94 94),Z5198,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5745,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4849,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1837,Z5351,Z1837,Z1837⟩,⟨(R u60 Z2950 60),(R (R (R Z6458 u30 30) u88 88) u94 94),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4152 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1094 u87 87),Z4979,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u104 Z2097 104),(R (R Z5524 u23 23) u87 87),(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z6977 u88 88) u116 116),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z384,Z4423,Z384,Z384⟩,⟨Z1353,(R Z5115 u78 78),Z1353,Z1353⟩,⟨(R u107 Z2275 107),Z5638,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3458,(R (R Z7454 u30 30) u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u92 Z599 92),Z4734,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1593 u23 23),(R (R Z5226 u23 23) u87 87),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u113 Z2506 113),Z5772,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3970,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z924,Z4882,Z924,Z924⟩,⟨(R Z1887 u116 116),Z5376,(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨Z2992,(R Z6612 u116 116),Z2992,Z2992⟩⟩,⟨⟨Z267,Z4236,Z267,Z267⟩,⟨(R (R Z1146 u94 94) u118 118),Z5015,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z2197,(R (R Z5544 u23 23) u87 87),Z2197,Z2197⟩,⟨(R u128 Z3294 128),(R (R Z7138 u30 30) u94 94),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z460,Z4493,Z460,Z460⟩,⟨(R u92 Z1391 92),(R Z5138 u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2317 109),Z5666,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3506,(R (R (R Z7601 u30 30) u94 94) u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u45 Z633 45),(R Z4767 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1625,Z5247,Z1625,Z1625⟩,⟨(R u49 Z2525 49),Z5821,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3707⟩⟩,⟨⟨⟨Z159,Z4032,Z159,Z159⟩,⟨(R Z985 u87 87),Z4921,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1966 u40 40),(R (R Z5422 u23 23) u87 87),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u107 Z3044 107),(R Z6781 u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z298 u78 78),Z4348,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1267,(R Z5065 u78 78),Z1267,Z1267⟩,⟨(R u43 Z2223 43),(R (R Z5575 u23 23) u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3327,(R (R Z7304 u16 16) u119 119),Z3327,Z3327⟩⟩,⟨⟨Z501,Z4554,Z501,Z501⟩,⟨(R (R u92 Z1461 92) u124 124),(R Z5164 u78 78),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u45 Z2335 45),Z5697,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3559,(R (R (R Z7778 u30 30) u94 94) u118 118),Z3559,Z3559⟩⟩,⟨⟨(R Z748 u16 16),Z4800,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5271,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2616 113),(R (R Z6066 u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3769,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z753,(R (R Z4814 u23 23) u87 87),Z753,Z753⟩,⟨Z1744,Z5284,Z1744,Z1744⟩,⟨(R u60 Z2648 60),Z6174,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z165,(R (R Z4065 u23 23) u87 87),Z165,Z165⟩,⟨Z992,Z4927,Z992,Z992⟩,⟨(R u104 Z1973 104),(R (R Z5429 u23 23) u87 87),(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R Z6801 u116 116),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨Z309,(R (R Z4374 u23 23) u87 87),Z309,Z309⟩,⟨Z1283,(R Z5072 u78 78),Z1283,Z1283⟩,⟨(R u107 Z2228 107),Z5587,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3353,(R (R Z7317 u16 16) u119 119),Z3353,Z3353⟩⟩,⟨⟨(R Z510 u78 78),Z4582,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1466,(R Z5177 u78 78),Z1466,Z1466⟩,⟨(R u109 Z2356 109),Z5709,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3569,(R (R (R Z7792 u30 30) u94 94) u118 118),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z820,Z4836,Z820,Z820⟩,⟨Z1784,(R (R Z5332 u23 23) u87 87),Z1784,Z1784⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z6304 u88 88),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z190,(R (R (R Z4134 u23 23) u78 78) u87 87),Z190,Z190⟩,⟨(R Z1063 u23 23),(R (R Z4966 u23 23) u87 87),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u120 (R u104 Z2083 104) 120),(R (R Z5511 u23 23) u87 87),(R u120 (R u104 Z2083 104) 120),(R u120 (R u104 Z2083 104) 120)⟩,⟨(R u109 Z3143 109),(R Z6924 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z356,(R (R Z4401 u23 23) u87 87),Z356,Z356⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R (R Z5102 u23 23) u78 78) u87 87),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u43 Z2246 43),Z5609,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3432,(R Z7381 u16 16),Z3432,Z3432⟩⟩,⟨⟨(R u107 Z554 107),Z4676,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1572,Z5207,Z1572,Z1572⟩,⟨(R (R Z2457 u16 16) u40 40),Z5755,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3612⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4859,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1858 u40 40),Z5361,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u60 Z2960 60),(R (R Z6570 u30 30) u94 94),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4167 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1101,Z4989,Z1101,Z1101⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5531 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3211,(R (R (R Z7006 u30 30) u94 94) u119 119),Z3211,Z3211⟩⟩,⟨⟨(R u104 Z394 104),Z4450,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1377,(R Z5120 u78 78),Z1377,Z1377⟩,⟨(R u45 Z2306 45),Z5652,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3465,(R (R (R Z7503 u30 30) u88 88) u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u92 Z608 92),Z4740,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1608,(R (R Z5234 u23 23) u87 87),Z1608,Z1608⟩,⟨(R u113 Z2511 113),Z5781,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3984,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z933,Z4903,Z933,Z933⟩,⟨(R u109 Z1918 109),Z5396,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2998 u124 124),(R Z6719 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z276,Z4291,Z276,Z276⟩,⟨Z1218,Z5041,Z1218,Z1218⟩,⟨Z2204,(R (R Z5554 u23 23) u87 87),Z2204,Z2204⟩,⟨(R u128 (R u120 Z3305 120) 128),(R Z7186 u16 16),(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨Z475,Z4510,Z475,Z475⟩,⟨Z1412,(R Z5146 u78 78),Z1412,Z1412⟩,⟨(R u109 Z2324 109),Z5678,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3522,(R (R (R (R Z7656 u30 30) u88 88) u94 94) u118 118),Z3522,Z3522⟩⟩,⟨⟨(R u109 Z663 109),Z4773,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5256,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2530 49),Z5855,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z762,(R (R Z4818 u23 23) u87 87),Z762,Z762⟩,⟨Z1755,Z5297,Z1755,Z1755⟩,⟨(R u49 Z2688 49),(R (R Z6248 u16 16) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z175,Z4080,Z175,Z175⟩,⟨Z999,Z4936,Z999,Z999⟩,⟨(R Z1994 u118 118),Z5445,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨Z3105,(R (R Z6830 u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z328,(R (R Z4378 u23 23) u87 87),Z328,Z328⟩,⟨Z1293,(R Z5077 u78 78),Z1293,Z1293⟩,⟨(R u107 Z2233 107),Z5592,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3373,(R (R (R Z7338 u16 16) u88 88) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u43 Z519 43),Z4592,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1491 u30 30),(R Z5185 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2363 109),Z5716,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z825 u78 78),Z4840,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1807,(R (R Z5338 u23 23) u87 87),Z1807,Z1807⟩,⟨(R u113 Z2924 113),(R Z6332 u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z194,(R Z4139 u78 78),Z194,Z194⟩,⟨Z1076,(R (R Z4970 u23 23) u87 87),Z1076,Z1076⟩,⟨(R u104 Z2088 104),(R (R Z5515 u23 23) u87 87),(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨(R u109 Z3151 109),(R Z6934 u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4413 u23 23) u87 87),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u92 Z1337 92),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z5615,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3437,(R Z7399 u88 88),Z3437,Z3437⟩⟩,⟨⟨Z565,Z4692,Z565,Z565⟩,⟨Z1578,Z5214,Z1578,Z1578⟩,⟨(R u128 Z2477 128),Z5761,(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z905,Z4863,Z905,Z905⟩,⟨(R Z1863 u40 40),Z5367,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2965,(R (R (R Z6582 u30 30) u94 94) u116 116),Z2965,Z2965⟩⟩,⟨⟨Z251,(R Z4188 u78 78),Z251,Z251⟩,⟨Z1108,Z4997,Z1108,Z1108⟩,⟨Z2155,(R (R Z5535 u23 23) u87 87),Z2155,Z2155⟩,⟨(R Z3235 u64 64),(R (R (R Z7059 u16 16) u30 30) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4466,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1384 u28 28),(R Z5126 u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2310 45),Z5657,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3491,(R (R Z7532 u30 30) u94 94),Z3491,Z3491⟩⟩,⟨⟨Z613,Z4750,Z613,Z613⟩,⟨Z1617,Z5238,Z1617,Z1617⟩,⟨(R u113 Z2515 113),Z5795,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4000,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z959 u23 23),(R Z4908 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1939,Z5407,Z1939,Z1939⟩,⟨(R u60 (R u43 Z3007 43) 60),(R (R Z6739 u30 30) u94 94),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨Z286,Z4296,Z286,Z286⟩,⟨(R (R Z1225 u23 23) u56 56),Z5056,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u43 Z2213 43),(R (R Z5561 u23 23) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3317,(R (R Z7239 u30 30) u94 94),Z3317,Z3317⟩⟩,⟨⟨Z483,Z4520,Z483,Z483⟩,⟨(R u92 Z1444 92),(R Z5150 u78 78),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u109 Z2328 109),Z5685,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3546,(R (R Z7703 u30 30) u94 94),Z3546,Z3546⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4785 u23 23) u87 87),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u128 Z1661 128),Z5262,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u113 Z2557 113),Z5972,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3811,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z775,(R (R Z4825 u23 23) u87 87),Z775,Z775⟩,⟨Z1772,Z5306,Z1772,Z1772⟩,⟨(R (R Z2731 u118 118) u119 119),(R (R (R Z6260 u16 16) u30 30) u94 94),(R (R Z2731 u118 118) u119 119),(R (R Z2731 u118 118) u119 119)⟩⟩,⟨⟨Z181,Z4100,Z181,Z181⟩,⟨Z1008,Z4951,Z1008,Z1008⟩,⟨(R Z2018 u40 40),Z5459,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u45 Z3115 45),(R (R (R Z6852 u30 30) u94 94) u118 118),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4382 u23 23) u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1305,(R Z5087 u78 78),Z1305,Z1305⟩,⟨(R u107 Z2238 107),Z5598,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3395,(R (R (R Z7362 u16 16) u30 30) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u43 Z530 43),Z4616,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1509,Z5195,Z1509,Z1509⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5738,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z829 u78 78),Z4844,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u107 Z1827 107),Z5342,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2946,(R Z6384 u116 116),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z206 1),(R Z4148 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1090 u87 87),(R (R Z4974 u23 23) u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u120 (R u104 Z2092 104) 120),(R (R Z5521 u23 23) u87 87),(R u120 (R u104 Z2092 104) 120),(R u120 (R u104 Z2092 104) 120)⟩,⟨(R Z3179 u64 64),(R Z6954 u116 116),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z380,(R (R Z4418 u23 23) u87 87),Z380,Z380⟩,⟨(R u92 Z1347 92),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2270 107),Z5631,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3454,(R (R Z7429 u88 88) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4706,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1585,(R (R Z5223 u23 23) u87 87),Z1585,Z1585⟩,⟨(R u49 Z2492 49),Z5767,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z921,Z4874,Z921,Z921⟩,⟨(R u104 Z1876 104),Z5373,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2989,(R (R (R Z6590 u30 30) u94 94) u119 119),Z2989,Z2989⟩⟩,⟨⟨Z262,Z4213,Z262,Z262⟩,⟨(R (R Z1142 u88 88) u94 94),Z5006,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2178,(R (R Z5541 u23 23) u87 87),Z2178,Z2178⟩,⟨(R u128 Z3244 128),(R (R Z7098 u30 30) u94 94),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u65 Z449 65),Z4480,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1388 92),(R Z5133 u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2314 109),Z5663,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3500,(R (R (R Z7569 u30 30) u88 88) u94 94),Z3500,Z3500⟩⟩,⟨⟨(R u45 Z627 45),(R Z4758 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1622 u87 87),Z5242,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨Z2522,Z5809,Z2522,Z2522⟩,Z3683⟩⟩,⟨⟨⟨Z150,Z4008,Z150,Z150⟩,⟨Z972,(R Z4916 u78 78),Z972,Z972⟩,⟨Z1962,(R (R Z5419 u23 23) u87 87),Z1962,Z1962⟩,⟨(R u107 Z3037 107),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4314 u23 23) u87 87),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1255,(R Z5061 u78 78),Z1255,Z1255⟩,⟨(R u43 Z2218 43),(R (R Z5567 u23 23) u87 87),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3324,(R (R Z7295 u16 16) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z495,Z4536,Z495,Z495⟩,⟨(R u92 Z1451 92),(R Z5157 u78 78),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u45 Z2332 45),Z5692,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3553,(R (R (R Z7773 u30 30) u94 94) u119 119),Z3553,Z3553⟩⟩,⟨⟨Z724,Z4794,Z724,Z724⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5268,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2578 49),Z6000,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3818,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z810,Z4829,Z810,Z810⟩,⟨Z1779,(R (R Z5328 u23 23) u87 87),Z1779,Z1779⟩,⟨(R Z2757 u56 56),(R (R Z6280 u16 16) u118 118),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z186,(R Z4121 u78 78),Z186,Z186⟩,⟨(R u92 Z1023 92),Z4957,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R Z2048 u119 119),Z5498,(R Z2048 u119 119),(R Z2048 u119 119)⟩,⟨(R u109 Z3134 109),(R (R Z6908 u30 30) u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4392 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1316,(R Z5093 u78 78),Z1316,Z1316⟩,⟨Z2242,Z5603,Z2242,Z2242⟩,⟨Z3415,(R (R (R (R Z7367 u16 16) u30 30) u94 94) u119 119),Z3415,Z3415⟩⟩,⟨⟨(R u107 Z545 107),Z4644,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1515 u94 94),Z5199,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5746,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4851,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1840,Z5352,Z1840,Z1840⟩,⟨Z2953,(R (R (R Z6460 u30 30) u88 88) u94 94),Z2953,Z2953⟩⟩,⟨⟨(R u65 Z226 65),(R Z4156 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,Z4980,Z1095,Z1095⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5525 u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7001 u30 30) u94 94),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u104 Z386 104),Z4429,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1358 u94 94),(R Z5116 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2277 107),Z5641,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3460,(R (R (R Z7456 u30 30) u94 94) u116 116),Z3460,Z3460⟩⟩,⟨⟨Z602,Z4736,Z602,Z602⟩,⟨(R Z1598 u23 23),(R (R Z5227 u23 23) u87 87),(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u113 Z2507 113),Z5773,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3976,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z926,Z4887,Z926,Z926⟩,⟨Z1890,Z5377,Z1890,Z1890⟩,⟨(R Z2993 u124 124),(R (R Z6676 u116 116) u118 118),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z268,Z4248,Z268,Z268⟩,⟨(R (R (R Z1147 u88 88) u94 94) u118 118),Z5016,(R (R (R Z1147 u88 88) u94 94) u118 118),(R (R (R Z1147 u88 88) u94 94) u118 118)⟩,⟨Z2199,(R (R Z5545 u23 23) u87 87),Z2199,Z2199⟩,⟨(R u128 (R u120 Z3298 120) 128),(R (R (R Z7140 u30 30) u94 94) u116 116),(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨Z466,Z4494,Z466,Z466⟩,⟨(R u92 Z1393 92),(R Z5139 u78 78),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2320 109),Z5667,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3515,(R (R (R Z7602 u30 30) u94 94) u119 119),Z3515,Z3515⟩⟩,⟨⟨(R u45 Z634 45),Z4768,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5248,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u49 Z2526 49),Z5822,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3708⟩⟩,⟨⟨⟨Z160,Z4044,Z160,Z160⟩,⟨Z986,(R (R Z4923 u23 23) u87 87),Z986,Z986⟩,⟨(R Z1967 u40 40),(R (R Z5423 u23 23) u87 87),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u107 Z3045 107),(R (R Z6784 u30 30) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4369 u23 23) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1275,(R Z5066 u78 78),Z1275,Z1275⟩,⟨(R u43 Z2224 43),(R (R Z5576 u23 23) u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3328,(R (R Z7308 u16 16) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z505,Z4556,Z505,Z505⟩,⟨(R (R u92 Z1462 92) u124 124),(R Z5166 u78 78),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u45 Z2336 45),Z5700,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3560,(R (R (R Z7779 u30 30) u94 94) u119 119),Z3560,Z3560⟩⟩,⟨⟨(R Z749 u16 16),Z4801,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5272,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2617 113),(R (R Z6068 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32955 ok32955)
