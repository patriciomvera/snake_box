import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s30217 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 211285) (lf 3589) (lf 3589)) (node (lf 59064977) (lf 7259820821862424) (lf 59064977) (lf 59064977)) (node (lf 50165431) (lf 14522662278152) (lf 50165431) (lf 50165431)) (node (lf 124611) (lf 6625951826855956) (lf 124611) (lf 124611))) (node (node (lf 4758337233298133510) (lf 42803216) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 49109675) (lf 24984450076) (lf 49109675) (lf 49109675)) (node (lf 20223499) (lf 15349719267364) (lf 20223499) (lf 20223499)) (node (lf 12814616116631596) (lf 14315683864612) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 2285640201) (lf 13425309676596) (lf 2285640201) (lf 2285640201)) (node (lf 20897309151248) (lf 7260510164118568) (lf 20897309151248) (lf 20897309151248)) (node (lf 6128983214411523140) (lf 9776431897608) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 127609)) (node (node (lf 14433815) (lf 19347290128) (lf 14433815) (lf 14433815)) (node (lf 25683650199) (lf 27696077876) (lf 25683650199) (lf 25683650199)) (node (lf 6237280849675981850) (lf 6274107029604364) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 210207))) (node (node (node (lf 75403) (lf 211297) (lf 75403) (lf 75403)) (node (lf 24338846373) (lf 8949632767390744) (lf 24338846373) (lf 24338846373)) (node (lf 66944695) (lf 14522663326732) (lf 66944695) (lf 66944695)) (node (lf 62245573) (lf 6909076073117716) (lf 62245573) (lf 62245573))) (node (node (lf 3938827) (lf 39863832) (lf 3938827) (lf 3938827)) (node (lf 6051088909) (lf 58769436) (lf 6051088909) (lf 6051088909)) (node (lf 14919441995) (lf 28364529706) (lf 14919441995) (lf 14919441995)) (node (lf 122575) (lf 12941557522470) (lf 122575) (lf 122575))) (node (node (lf 21647138441) (lf 15417633194038) (lf 21647138441) (lf 21647138441)) (node (lf 32664022707) (lf 17065010305064) (lf 32664022707) (lf 32664022707)) (node (lf 42519) (lf 6626087655197704) (lf 42519) (lf 42519)) (lf 33349183)) (node (node (lf 20574972553) (lf 6415394811697168) (lf 20574972553) (lf 20574972553)) (node (lf 31746585) (lf 17479207786550) (lf 31746585) (lf 31746585)) (node (lf 113245) (lf 8315212942824460) (lf 113245) (lf 113245)) (lf 207143))) (node (node (node (lf 18106885) (lf 197999) (lf 18106885) (lf 18106885)) (node (lf 10351222038742022) (lf 30104666136) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 5840188786643076100) (lf 16797519636492) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 118473) (lf 22858981418) (lf 118473) (lf 118473))) (node (node (lf 6047408653) (lf 30115938332) (lf 6047408653) (lf 6047408653)) (node (lf 23264578189) (lf 7260371382986782) (lf 23264578189) (lf 23264578189)) (node (lf 8389164252630158) (lf 16797527500842) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 16271067733) (lf 6909079025907754) (lf 16271067733) (lf 16271067733))) (node (node (lf 47000211) (lf 52512328) (lf 47000211) (lf 47000211)) (node (lf 16017941) (lf 24204306476) (lf 16017941) (lf 16017941)) (node (lf 126663) (lf 7331424369671176) (lf 126663) (lf 126663)) (lf 203659)) (node (node (lf 41760395) (lf 8739487532224528) (lf 41760395) (lf 41760395)) (node (lf 25416259227) (lf 8741142436823098) (lf 25416259227) (lf 25416259227)) (node (lf 130783) (lf 7331287467587596) (lf 130783) (lf 130783)) (lf 201017))) (node (node (node (lf 37556871) (lf 210303) (lf 37556871) (lf 37556871)) (node (lf 12866085) (lf 12530044393500) (lf 12866085) (lf 12866085)) (node (lf 9816541705) (lf 29975199786) (lf 9816541705) (lf 9816541705)) (node (lf 28628523) (lf 14319999819844) (lf 28628523) (lf 28628523))) (node (node (lf 4165213707) (lf 42810398) (lf 4165213707) (lf 4165213707)) (node (lf 62740135) (lf 17063668127774) (lf 62740135) (lf 62740135)) (node (lf 59089615) (lf 16247776401468) (lf 59089615) (lf 59089615)) (node (lf 8742593090398388) (lf 16243326221360) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 28628560531) (lf 17484863044704) (lf 28628560531) (lf 28628560531)) (node (lf 32932981413) (lf 33331146796) (lf 32932981413) (lf 32932981413)) (node (lf 65385173) (lf 6695219986180108) (lf 65385173) (lf 65385173)) (lf 220433)) (node (node (lf 10069198377856014) (lf 12527360030744) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8202770973) (lf 28508203086) (lf 8202770973) (lf 8202770973)) (node (lf 54887) (lf 12938336296974) (lf 54887) (lf 54887)) (lf 204101)))) (node (node (node (node (lf 34311) (lf 221525) (lf 34311) (lf 34311)) (node (lf 22051) (lf 6415945641256984) (lf 22051) (lf 22051)) (node (lf 97975) (lf 15349711927304) (lf 97975) (lf 97975)) (node (lf 117349) (lf 8596276678510612) (lf 117349) (lf 117349))) (node (node (lf 20573393541) (lf 11222520970264) (lf 20573393541) (lf 20573393541)) (node (lf 31590275755) (lf 26863505436) (lf 31590275755) (lf 31590275755)) (node (lf 54367883) (lf 16247770109988) (lf 54367883) (lf 54367883)) (node (lf 62245549) (lf 6626916047021092) (lf 62245549) (lf 62245549))) (node (node (lf 10876100105) (lf 15417364758580) (lf 10876100105) (lf 10876100105)) (node (lf 91699) (lf 12804391203880) (lf 91699) (lf 91699)) (node (lf 32941386389) (lf 7328538151626760) (lf 32941386389) (lf 32941386389)) (lf 33484826840)) (node (node (lf 48050839) (lf 17474107488272) (lf 48050839) (lf 48050839)) (node (lf 16930540709014) (lf 30112006196) (lf 16930540709014) (lf 16930540709014)) (node (lf 128733) (lf 8314800625960972) (lf 128733) (lf 128733)) (lf 218399))) (node (node (node (lf 99987) (lf 220075) (lf 99987) (lf 99987)) (node (lf 24338844293) (lf 26883428376) (lf 24338844293) (lf 24338844293)) (node (lf 97468) (lf 15348370793484) (lf 97468) (lf 97468)) (node (lf 60132005) (lf 7331838297147412) (lf 60132005) (lf 60132005))) (node (node (lf 19682827) (lf 26213891100) (lf 19682827) (lf 19682827)) (node (lf 14641550861) (lf 6555859302240286) (lf 14641550861) (lf 14641550861)) (node (lf 14918915655) (lf 14525087119402) (lf 14918915655) (lf 14918915655)) (node (lf 122577) (lf 7331290957248550) (lf 122577) (lf 122577))) (node (node (lf 28089588361) (lf 51211318) (lf 28089588361) (lf 28089588361)) (node (lf 8527424074368146) (lf 8739903070313512) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 6165082517612825622) (lf 7330049980126216) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 34290392767)) (node (node (lf 11015690987656) (lf 23123220496) (lf 11015690987656) (lf 11015690987656)) (node (lf 95803) (lf 8741141899952182) (lf 95803) (lf 95803)) (node (lf 24422989) (lf 12938067861516) (lf 24422989) (lf 24422989)) (lf 203051))) (node (node (node (lf 51712645) (lf 218023) (lf 51712645) (lf 51712645)) (node (lf 31052354215) (lf 34131213336) (lf 31052354215) (lf 31052354215)) (node (lf 15696547384002) (lf 29967802382) (lf 15696547384002) (lf 15696547384002)) (node (lf 127717) (lf 14316510158890) (lf 127717) (lf 127717))) (node (node (lf 4829408839209325572) (lf 34142485532) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 31855040141) (lf 8949221255833630) (lf 31855040141) (lf 31855040141)) (node (lf 13040393805) (lf 29980392496) (lf 13040393805) (lf 13040393805)) (node (lf 13096641922902068) (lf 8597928898754602) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 11416119827) (lf 28505319500) (lf 11416119827) (lf 11416119827)) (node (lf 30698005) (lf 7260785578898476) (lf 30698005) (lf 30698005)) (node (lf 25473621) (lf 8599298724896776) (lf 25473621) (lf 25473621)) (lf 209815)) (node (node (lf 12803069781130) (lf 37787664) (lf 12803069781130) (lf 12803069781130)) (node (lf 33738815147) (lf 52467784) (lf 33738815147) (lf 33738815147)) (node (lf 30257033889) (lf 6909212438330380) (lf 30257033889) (lf 30257033889)) (lf 219451))) (node (node (node (lf 43851399) (lf 221567) (lf 43851399) (lf 43851399)) (node (lf 22726658697) (lf 14179318126620) (lf 22726658697) (lf 22726658697)) (node (lf 5911824443228325896) (lf 29979918396) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 65919723) (lf 7329778860313636) (lf 65919723) (lf 65919723))) (node (node (lf 21378702987) (lf 13424769657896) (lf 21378702987) (lf 21378702987)) (node (lf 50155151) (lf 28495620126) (lf 50155151) (lf 50155151)) (node (lf 30253879953) (lf 16799286225004) (lf 30253879953) (lf 30253879953)) (node (lf 31780407) (lf 8601228507404338) (lf 31780407) (lf 31780407))) (node (node (lf 28635902613) (lf 65111672) (lf 28635902613) (lf 28635902613)) (node (lf 16792832795812) (lf 7893830477048884) (lf 16792832795812) (lf 16792832795812)) (node (lf 59093657) (lf 8595176093132812) (lf 59093657) (lf 59093657)) (lf 202005)) (node (node (lf 7824008820896910) (lf 6062590089247768) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 21723555584028) (lf 8741145926484052) (lf 21723555584028) (lf 21723555584028)) (node (lf 118501) (lf 8386818906552334) (lf 118501) (lf 118501)) (lf 213321)))) (node (node (node (node (lf 71301) (lf 217431) (lf 71301) (lf 71301)) (node (lf 87715) (lf 7893689279997976) (lf 87715) (lf 87715)) (node (lf 130751) (lf 16247762769928) (lf 130751) (lf 130751)) (node (lf 30722629) (lf 8596688995374100) (lf 30722629) (lf 30722629))) (node (node (lf 27017945737) (lf 13424765463576) (lf 27017945737) (lf 27017945737)) (node (lf 31590274699) (lf 33317492764) (lf 31590274699) (lf 31590274699)) (node (lf 10891856397) (lf 29974093862) (lf 10891856397) (lf 10891856397)) (node (lf 25166254492750) (lf 7331290688813092) (lf 25166254492750) (lf 25166254492750))) (node (node (lf 10884489741) (lf 47212579) (lf 10884489741) (lf 10884489741)) (node (lf 5514450355327091730) (lf 8949634914874408) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 8600134121530516) (lf 13490527963144) (lf 8600134121530516) (lf 8600134121530516)) (lf 66975467)) (node (node (lf 48053911) (lf 21244165136) (lf 48053911) (lf 48053911)) (node (lf 14445097) (lf 7049680686969910) (lf 14445097) (lf 14445097)) (node (lf 114331) (lf 11426236222476) (lf 114331) (lf 114331)) (lf 202021))) (node (node (node (lf 5509637) (lf 202083) (lf 5509637) (lf 5509637)) (node (lf 8033879178167428) (lf 39884824) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 96416) (lf 13075512851468) (lf 96416) (lf 96416)) (node (lf 122599) (lf 22053675044) (lf 122599) (lf 122599))) (node (node (lf 53287563) (lf 26219669532) (lf 53287563) (lf 53287563)) (node (lf 8200149517) (lf 7892865451577374) (lf 8200149517) (lf 8200149517)) (node (lf 6020685853485732878) (lf 14526160865322) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 30729779) (lf 12254897004586) (lf 30729779) (lf 30729779))) (node (node (lf 14313150027912) (lf 14594750326842) (lf 14313150027912) (lf 14313150027912)) (node (lf 13919781) (lf 8951421621282856) (lf 13919781) (lf 13919781)) (node (lf 126681) (lf 14311925768200) (lf 126681) (lf 126681)) (lf 17556546632894)) (node (node (lf 14864921996424) (lf 6556819495873552) (lf 14864921996424) (lf 14864921996424)) (node (lf 8471209515) (lf 34139077686) (lf 8471209515) (lf 8471209515)) (node (lf 58833620) (lf 16236615327756) (lf 58833620) (lf 58833620)) (lf 201009))) (node (node (node (lf 43330181) (lf 205173) (lf 43330181) (lf 43330181)) (node (lf 8104935117636742) (lf 17063668104220) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 15696546595972) (lf 15346493835284) (lf 15696546595972) (lf 15696546595972)) (node (lf 65391273) (lf 25274906672) (lf 65391273) (lf 65391273))) (node (node (lf 23257750149) (lf 13424767036446) (lf 23257750149) (lf 23257750149)) (node (lf 31859235469) (lf 24469072926) (lf 31859235469) (lf 31859235469)) (node (lf 13040393745) (lf 31730751536) (lf 13040393745) (lf 13040393745)) (node (lf 32947153589) (lf 16241715602480) (lf 32947153589) (lf 32947153589))) (node (node (lf 11422413333) (lf 54101582) (lf 11422413333) (lf 11422413333)) (node (lf 15717386773) (lf 26888671276) (lf 15717386773) (lf 15717386773)) (node (lf 25473609) (lf 7328126371634188) (lf 25473609) (lf 25473609)) (lf 198925)) (node (node (lf 9998691925767188) (lf 28491950096) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 8809175004832938) (lf 30117249096) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 7931769028452512) (lf 7331837223405580) (lf 7931769028452512) (lf 7931769028452512)) (lf 205117))) (node (node (node (lf 70153) (lf 13420736819216) (lf 70153) (lf 70153)) (node (lf 22726396040) (lf 12531118139420) (lf 22726396040) (lf 22726396040)) (node (lf 54891205) (lf 32807665780) (lf 54891205) (lf 54891205)) (node (lf 62772939) (lf 6626366291203108) (lf 62772939) (lf 62772939))) (node (node (lf 41755279) (lf 51204136) (lf 41755279) (lf 41755279)) (node (lf 25546017934) (lf 34132786206) (lf 25546017934) (lf 25546017934)) (node (lf 43603) (lf 5779876012365832) (lf 43603) (lf 43603)) (node (lf 65400551) (lf 8390123615475772) (lf 65400551) (lf 65400551))) (node (node (lf 14592728181394) (lf 6062176698642448) (lf 14592728181394) (lf 14592728181394)) (node (lf 93751) (lf 25011713076) (lf 93751) (lf 93751)) (node (lf 8741146621743256) (lf 12253578421260) (lf 8741146621743256) (lf 8741146621743256)) (lf 213273)) (node (node (lf 42286745) (lf 21246262296) (lf 42286745) (lf 42286745)) (node (lf 49638061) (lf 33344778336) (lf 49638061) (lf 49638061)) (node (lf 117411) (lf 12253580518420) (lf 117411) (lf 117411)) (lf 211277)))) (node (node (node (node (lf 71303) (lf 215387) (lf 71303) (lf 71303)) (node (lf 5262036981152760836) (lf 7260508016634904) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 34275686071) (lf 29972568076) (lf 34275686071) (lf 34275686071)) (node (lf 125669) (lf 16787446980628) (lf 125669) (lf 125669))) (node (node (lf 7048439726935172) (lf 26212341784) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 8200149547) (lf 54041628) (lf 8200149547) (lf 8200149547)) (node (lf 5984586550283113484) (lf 15350793537574) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 66969319) (lf 8316590553594916) (lf 66969319) (lf 66969319))) (node (node (lf 9575653213214728) (lf 13425310200886) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 25146780339) (lf 26887622696) (lf 25146780339) (lf 25146780339)) (node (lf 45639) (lf 5992631513925640) (lf 45639) (lf 45639)) (lf 17488499299514)) (node (node (lf 6565385) (lf 7259544870211600) (lf 6565385) (lf 6565385)) (node (lf 31747625) (lf 8949636793922614) (lf 31747625) (lf 31747625)) (node (lf 128715) (lf 6274519346467852) (lf 128715) (lf 128715)) (lf 197927))) (node (node (node (lf 9705989) (lf 203117) (lf 9705989) (lf 9705989)) (node (lf 10347921624810502) (lf 7895888303269912) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 104131) (lf 15352397340684) (lf 104131) (lf 104131)) (node (lf 62770855) (lf 16239850215460) (lf 62770855) (lf 62770855))) (node (node (lf 44906123) (lf 26894700572) (lf 44906123) (lf 44906123)) (node (lf 14645746213) (lf 6556134180149278) (lf 14645746213) (lf 14645746213)) (node (lf 32132404879) (lf 16246161070122) (lf 32132404879) (lf 32132404879)) (node (lf 64874163) (lf 14316489170986) (lf 64874163) (lf 64874163))) (node (node (lf 13380115) (lf 26894702664) (lf 13380115) (lf 13380115)) (node (lf 8201201173) (lf 34135407656) (lf 8201201173) (lf 8201201173)) (node (lf 108183) (lf 7331286930716680) (lf 108183) (lf 108183)) (lf 199555)) (node (node (lf 15481371) (lf 8949356815739920) (lf 15481371) (lf 15481371)) (node (lf 5660817756472759322) (lf 17479744657466) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 65119) (lf 6697281570497548) (lf 65119) (lf 65119)) (lf 199987))) (node (node (node (lf 69127) (lf 215971) (lf 69127) (lf 69127)) (node (lf 5513169417) (lf 13766462820380) (lf 5513169417) (lf 5513169417)) (node (lf 54366919) (lf 29969375252) (lf 54366919) (lf 54366919)) (node (lf 65376937) (lf 31985818672) (lf 65376937) (lf 65376937))) (node (node (lf 23123270282) (lf 14178131155998) (lf 23123270282) (lf 23123270282)) (node (lf 16243074880652) (lf 25005945886) (lf 16243074880652) (lf 16243074880652)) (node (lf 13040390673) (lf 13080613125170) (lf 13040390673) (lf 13040390673)) (node (lf 32943483573) (lf 14318905096240) (lf 32943483573) (lf 32943483573))) (node (node (lf 4974933052512019460) (lf 55674452) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 24340417173) (lf 27693980716) (lf 24340417173) (lf 24340417173)) (node (lf 23368217) (lf 5991532539160588) (lf 23368217) (lf 23368217)) (lf 206095)) (node (node (lf 81439) (lf 34129116176) (lf 81439) (lf 81439)) (node (lf 8809174868251802) (lf 55617612) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 52837) (lf 21512085518) (lf 52837) (lf 52837)) (lf 222127))) (node (node (node (lf 9808654857) (lf 13425300239376) (lf 9808654857) (lf 9808654857)) (node (lf 10492234943190562) (lf 15417615608860) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 56988297) (lf 28362956836) (lf 56988297) (lf 56988297)) (node (lf 8812479994762410) (lf 8596691142857764) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 41754247) (lf 15419380383788) (lf 41754247) (lf 41754247)) (node (lf 31993711758) (lf 24203257896) (lf 31993711758) (lf 31993711758)) (node (lf 124627) (lf 6694669693491208) (lf 124627) (lf 124627)) (lf 66973415)) (node (node (lf 8139287) (lf 20438855696) (lf 8139287) (lf 8139287)) (node (lf 16543271) (lf 14592710318132) (lf 16543271) (lf 16543271)) (node (lf 42571) (lf 16239308101644) (lf 42571) (lf 42571)) (lf 215325)) (node (node (lf 59064991) (lf 7259545943953432) (lf 59064991) (lf 59064991)) (node (lf 17062196791) (lf 15343269451784) (lf 17062196791) (lf 17062196791)) (node (lf 118435) (lf 16239310198804) (lf 118435) (lf 118435)) (lf 213327))))) (node (node (node (node (node (lf 5637) (lf 212309) (lf 5637) (lf 5637)) (node (lf 15414813339792) (lf 7470927055968280) (lf 15414813339792) (lf 15414813339792)) (node (lf 97979) (lf 15347295998984) (lf 97979) (lf 97979)) (node (lf 124579) (lf 6696320571557908) (lf 124579) (lf 124579))) (node (node (lf 4758337233298133508) (lf 51191824) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 45438603) (lf 15418152481820) (lf 45438603) (lf 45438603)) (node (lf 28089931) (lf 15349987703844) (lf 28089931) (lf 28089931)) (node (lf 25028547090476) (lf 16239836553252) (lf 25028547090476) (lf 25028547090476))) (node (node (lf 6581132813) (lf 13770115026996) (lf 6581132813) (lf 6581132813)) (node (lf 40815056912) (lf 7893828866436136) (lf 40815056912) (lf 40815056912)) (node (lf 6128138514200037396) (lf 6624438387743752) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 62069)) (node (node (lf 40185491) (lf 15412515321872) (lf 40185491) (lf 40185491)) (node (lf 33201942195) (lf 8951010915032116) (lf 33201942195) (lf 33201942195)) (node (lf 114397) (lf 6625950753114124) (lf 114397) (lf 114397)) (lf 213279))) (node (node (node (lf 83595) (lf 213345) (lf 83595) (lf 83595)) (node (lf 30781297317) (lf 7261744967225368) (lf 30781297317) (lf 30781297317)) (node (lf 66944671) (lf 15347297047564) (lf 66944671) (lf 66944671)) (node (lf 62245541) (lf 8316450967156756) (lf 62245541) (lf 62245541))) (node (node (lf 11278859) (lf 39880216) (lf 11278859) (lf 11278859)) (node (lf 14641550885) (lf 17484844941340) (lf 14641550885) (lf 14641550885)) (node (lf 10892383759) (lf 29975142442) (lf 10892383759) (lf 10892383759)) (node (lf 66969323) (lf 14315952300070) (lf 66969323) (lf 66969323))) (node (node (lf 28089589385) (lf 15419383005238) (lf 28089589385) (lf 28089589385)) (node (lf 6556824359486610) (lf 44079144) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 48711) (lf 7329775102217224) (lf 48711) (lf 48711)) (lf 6885977045520137278)) (node (node (lf 21649239689) (lf 6556132301101072) (lf 21649239689) (lf 21649239689)) (node (lf 31740441) (lf 27696602166) (lf 31740441) (lf 31740441)) (node (lf 25475669) (lf 8385581687526412) (lf 25475669) (lf 25475669)) (lf 208167))) (node (node (node (lf 37032581) (lf 203119) (lf 37032581) (lf 37032581)) (node (lf 48059047) (lf 8952244107526168) (lf 48059047) (lf 48059047)) (node (lf 5840189336398889988) (lf 15346492262414) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 118441) (lf 12254925841450) (lf 118441) (lf 118441))) (node (node (lf 10342375949) (lf 33328787484) (lf 10342375949) (lf 10342375949)) (node (lf 31855040165) (lf 7893690085304350) (lf 31855040165) (lf 31855040165)) (node (lf 8389164117101710) (lf 29977240624) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 16271059509) (lf 7331291494119466) (lf 16271059509) (lf 16271059509))) (node (node (lf 47003283) (lf 52528712) (lf 47003283) (lf 47003283)) (node (lf 30702133) (lf 6556823253969964) (lf 30702133) (lf 30702133)) (node (lf 102039) (lf 7331836686534664) (lf 102039) (lf 102039)) (lf 205711)) (node (node (lf 49102491) (lf 26881331216) (lf 49102491) (lf 49102491)) (node (lf 33738290859) (lf 30113579066) (lf 33738290859) (lf 33738290859)) (node (lf 114335) (lf 8316449893414924) (lf 114335) (lf 114335)) (lf 205113))) (node (node (node (lf 39654023) (lf 211867) (lf 39654023) (lf 39654023)) (node (lf 6587435529) (lf 12804923349020) (lf 6587435529) (lf 6587435529)) (node (lf 10890807817) (lf 41985584) (lf 10890807817) (lf 10890807817)) (node (lf 29152811) (lf 5992772710976548) (lf 29152811) (lf 29152811))) (node (node (lf 4165213703) (lf 51199006) (lf 4165213703) (lf 4165213703)) (node (lf 50157199) (lf 41457694) (lf 50157199) (lf 50157199)) (node (lf 30253883025) (lf 16247776925758) (lf 30253883025) (lf 30253883025)) (node (lf 16868812368052) (lf 16244131530800) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 28635900563) (lf 65073187) (lf 28635900563) (lf 28635900563)) (node (lf 32932981397) (lf 34136456236) (lf 32932981397) (lf 32932981397)) (node (lf 56994457) (lf 7328538688497676) (lf 56994457) (lf 56994457)) (lf 214291)) (node (node (lf 5155429569463331854) (lf 13764315330584) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8201198109) (lf 30118821966) (lf 8201198109) (lf 8201198109)) (node (lf 58983) (lf 14312731074574) (lf 58983) (lf 58983)) (lf 206149)))) (node (node (node (node (lf 9739) (lf 210263) (lf 9739) (lf 9739)) (node (lf 26147) (lf 7049264343574552) (lf 26147) (lf 26147)) (node (lf 50163359) (lf 15349980363784) (lf 50163359) (lf 50163359)) (node (lf 30726757) (lf 6626089265810452) (lf 30726757) (lf 30726757))) (node (node (lf 22720877189) (lf 13421544225816) (lf 22720877189) (lf 22720877189)) (node (lf 49108619) (lf 52465692) (lf 49108619) (lf 49108619)) (node (lf 16108059722890) (lf 16385209064484) (lf 16108059722890) (lf 16108059722890)) (node (lf 31871060140) (lf 8315765919867940) (lf 31871060140) (lf 31871060140))) (node (node (lf 10884489743) (lf 15419382480948) (lf 10884489743) (lf 10884489743)) (node (lf 7933291059) (lf 7260785042027560) (lf 7933291059) (lf 7933291059)) (node (lf 32939281045) (lf 11703821554696) (lf 32939281045) (lf 32939281045)) (lf 128635)) (node (node (lf 41758355) (lf 5921851526102032) (lf 41758355) (lf 41758355)) (node (lf 16929599868054) (lf 8952247865622580) (lf 16929599868054) (lf 16929599868054)) (node (lf 113307) (lf 8385169370662924) (lf 113307) (lf 113307)) (lf 220447))) (node (node (node (lf 6836920372497540) (lf 221537) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 30783396517) (lf 8950594840072216) (lf 30783396517) (lf 30783396517)) (node (lf 49903776) (lf 14525079255052) (lf 49903776) (lf 49903776)) (node (lf 118375) (lf 8598475701782548) (lf 118375) (lf 118375))) (node (node (lf 37558923) (lf 23128201244) (lf 37558923) (lf 37558923)) (node (lf 8200149541) (lf 7048440515153950) (lf 8200149541) (lf 8200149541)) (node (lf 14918915599) (lf 15349720840234) (lf 14918915599) (lf 14918915599)) (node (lf 121553) (lf 8316453383075878) (lf 121553) (lf 121553))) (node (node (lf 28093784717) (lf 17480967322678) (lf 28093784717) (lf 28093784717)) (node (lf 8527424342803602) (lf 27692932136) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 111315) (lf 12250333601800) (lf 111315) (lf 111315)) (lf 17557085609182)) (node (node (lf 7610840062175368) (lf 12388853114896) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 8471737907) (lf 30112530486) (lf 8471737907) (lf 8471737907)) (node (lf 24422941) (lf 13075507339276) (lf 24422941) (lf 24422941)) (lf 207147))) (node (node (node (lf 39131781) (lf 199029) (lf 39131781) (lf 39131781)) (node (lf 48057991) (lf 11840967949340) (lf 48057991) (lf 48057991)) (node (lf 14595424355460) (lf 15349981936654) (lf 14595424355460) (lf 14595424355460)) (node (lf 117449) (lf 16240655521834) (lf 117449) (lf 117449))) (node (node (lf 4830535838627795972) (lf 12391424747550) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 25412586125) (lf 7049402587835422) (lf 25412586125) (lf 25412586125)) (node (lf 10892384785) (lf 28371355696) (lf 10892384785) (lf 10892384785)) (node (lf 13096848483985460) (lf 8316591358901290) (lf 13096848483985460) (lf 13096848483985460))) (node (node (lf 3898878469) (lf 83532) (lf 3898878469) (lf 3898878469)) (node (lf 8201194005) (lf 7471891813004332) (lf 8201194005) (lf 8201194005)) (node (lf 23374409) (lf 11014211902476) (lf 23374409) (lf 23374409)) (lf 198921)) (node (node (lf 8194894349) (lf 17474107512848) (lf 8194894349) (lf 8194894349)) (node (lf 25145726619) (lf 27701320776) (lf 25145726619) (lf 25145726619)) (node (lf 30257029793) (lf 7331424906542092) (lf 30257029793) (lf 30257029793)) (lf 198973))) (node (node (node (lf 43855495) (lf 199041) (lf 43855495) (lf 43855495)) (node (lf 44388005) (lf 14591636559900) (lf 44388005) (lf 44388005)) (node (lf 11546532115680264) (lf 25543353918) (lf 11546532115680264) (lf 11546532115680264)) (node (lf 62248651) (lf 8596416264948772) (lf 62248651) (lf 62248651))) (node (node (lf 38084235) (lf 13425306530856) (lf 38084235) (lf 38084235)) (node (lf 62750375) (lf 8741138678726686) (lf 62750375) (lf 62750375)) (node (lf 54891153) (lf 5005819820644360) (lf 54891153) (lf 54891153)) (node (lf 33353271) (lf 8317006091683900) (lf 33353271) (lf 33353271))) (node (node (lf 28635900549) (lf 66684542) (lf 28635900549) (lf 28635900549)) (node (lf 16792832795796) (lf 24474840116) (lf 16792832795796) (lf 16792832795796)) (node (lf 65385161) (lf 11291505739788) (lf 65385161) (lf 65385161)) (lf 205077)) (node (node (lf 7824008820894862) (lf 6344065068055576) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 49641141) (lf 30120394836) (lf 49641141) (lf 49641141)) (node (lf 120549) (lf 11291507836948) (lf 120549) (lf 120549)) (lf 214345)))) (node (node (node (node (lf 75397) (lf 218455) (lf 75397) (lf 75397)) (node (lf 91811) (lf 24199063576) (lf 91811) (lf 91811)) (node (lf 66944671) (lf 16385201724424) (lf 66944671) (lf 66944671)) (node (lf 30722597) (lf 12251944214548) (lf 30722597) (lf 30722597))) (node (node (lf 5921439234722948) (lf 13425302336536) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 8245948021818506) (lf 38940) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 14651005453) (lf 15348377609254) (lf 14651005453) (lf 14651005453)) (node (lf 66969323) (lf 8316453114640420) (lf 66969323) (lf 66969323))) (node (node (lf 10884489737) (lf 47269428) (lf 10884489737) (lf 10884489737)) (node (lf 5516420955310679586) (lf 13766463885352) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 8599858840176788) (lf 14315161690120) (lf 8599858840176788) (lf 8599858840176788)) (lf 66975419)) (node (node (lf 48049799) (lf 6415119933788176) (lf 48049799) (lf 48049799)) (node (lf 14445081) (lf 7894105623393334) (lf 14445081) (lf 14445081)) (node (lf 108235) (lf 6274244468558860) (lf 108235) (lf 108235)) (lf 204069))) (node (node (node (lf 9703941) (lf 207203) (lf 9703941) (lf 9703941)) (node (lf 8034428933981316) (lf 17475181254680) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 35395) (lf 14525347691532) (lf 35395) (lf 35395)) (node (lf 126695) (lf 12254120535076) (lf 126695) (lf 126695))) (node (node (lf 40705675) (lf 24470383644) (lf 40705675) (lf 40705675)) (node (lf 14645748269) (lf 22590017566) (lf 14645748269) (lf 14645748269)) (node (lf 6020685853485730830) (lf 15350794586154) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 64875251) (lf 12942094393386) (lf 64875251) (lf 64875251))) (node (node (lf 14315164081292) (lf 15419384053818) (lf 14315164081292) (lf 14315164081292)) (node (lf 13919765) (lf 30108860456) (lf 13919765) (lf 13919765)) (node (lf 111255) (lf 16236078456840) (lf 111255) (lf 111255)) (lf 33354337)) (node (node (lf 14864921995400) (lf 7049400708787216) (lf 14864921995400) (lf 14864921995400)) (node (lf 16524273195) (lf 7261749530628154) (lf 16524273195) (lf 16524273195)) (node (lf 114271) (lf 16374054805516) (lf 114271) (lf 114271)) (lf 203057))) (node (node (node (lf 51718789) (lf 207221) (lf 51718789) (lf 51718789)) (node (lf 86569) (lf 41434140) (lf 86569) (lf 86569)) (node (lf 101959) (lf 15346762271764) (lf 101959) (lf 101959)) (node (lf 127689) (lf 25543343152) (lf 127689) (lf 127689))) (node (node (lf 11839114384516) (lf 13765814292510) (lf 11839114384516) (lf 11839114384516)) (node (lf 12942525941900) (lf 8949358694788126) (lf 12942525941900) (lf 12942525941900)) (node (lf 13040392777) (lf 31733897264) (lf 13040392777) (lf 13040392777)) (node (lf 33484557013) (lf 16791473513520) (lf 33484557013) (lf 33484557013))) (node (node (lf 11416119813) (lf 55617571) (lf 11416119813) (lf 11416119813)) (node (lf 25414690469) (lf 45127724) (lf 25414690469) (lf 25414690469)) (node (lf 31769177) (lf 11015017211916) (lf 31769177) (lf 31769177)) (lf 199949)) (node (node (lf 9998691925767180) (lf 30102568976) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 8809175004832922) (lf 33338486856) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 15491736383648) (lf 8316999649232908) (lf 15491736383648) (lf 15491736383648)) (lf 208189))) (node (node (node (lf 5509489161) (lf 26210220048) (lf 5509489161) (lf 5509489161)) (node (lf 87595) (lf 47212572) (lf 87595) (lf 87595)) (node (lf 28104297097) (lf 15346766466084) (lf 28104297097) (lf 28104297097)) (node (lf 62772907) (lf 6696735035905060) (lf 62772907) (lf 62772907))) (node (node (lf 27824824975) (lf 17480963652648) (lf 27824824975) (lf 27824824975)) (node (lf 31993713830) (lf 6556135522326568) (lf 31993713830) (lf 31993713830)) (node (lf 42515) (lf 5990982246471688) (lf 42515) (lf 42515)) (node (lf 65400503) (lf 8601229849581628) (lf 65400503) (lf 65400503))) (node (node (lf 14592727393412) (lf 6554757911556112) (lf 14592727393412) (lf 14592727393412)) (node (lf 16543283) (lf 7895067427639348) (lf 16543283) (lf 16543283)) (node (lf 47699) (lf 12940773193740) (lf 47699) (lf 47699)) (lf 214297)) (node (node (lf 30241275545) (lf 8947708622027800) (lf 30241275545) (lf 30241275545)) (node (lf 25416001708) (lf 8953903038656608) (lf 25416001708) (lf 25416001708)) (node (lf 120551) (lf 12940775290900) (lf 120551) (lf 120551)) (lf 212301)))) (node (node (node (node (lf 75399) (lf 218459) (lf 75399) (lf 75399)) (node (lf 5263726381306497570) (lf 24467500056) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 50165407) (lf 14521858017292) (lf 50165407) (lf 50165407)) (node (lf 117445) (lf 6626913899537428) (lf 117445) (lf 117445))) (node (node (lf 7048439728771718) (lf 14178129583128) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 6588487181) (lf 15421642156060) (lf 6588487181) (lf 6588487181)) (node (lf 5984586550283110412) (lf 15352404156454) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 122599) (lf 8601226628356132) (lf 122599) (lf 122599))) (node (node (lf 19499129481) (lf 13770115551286) (lf 19499129481) (lf 19499129481)) (node (lf 24609384083) (lf 8950596987555880) (lf 24609384083) (lf 24609384083)) (node (lf 61017) (lf 11288260397064) (lf 61017) (lf 61017)) (lf 130687)) (node (node (lf 6564361) (lf 7892863572529168) (lf 6564361) (lf 6564361)) (node (lf 31747609) (lf 7261748993757238) (lf 31747609) (lf 31747609)) (node (lf 104091) (lf 6626363069977612) (lf 104091) (lf 104091)) (lf 200999))) (node (node (node (lf 18094597) (lf 204141) (lf 18094597) (lf 18094597)) (node (lf 10351222039006754) (lf 8740313239693336) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 100933) (lf 16246153205772) (lf 100933) (lf 100933)) (node (lf 64868007) (lf 11704633152550) (lf 64868007) (lf 64868007))) (node (node (lf 53302923) (lf 51157020) (lf 53302923) (lf 53302923)) (node (lf 14641547789) (lf 7048715393062942) (lf 14641547789) (lf 14641547789)) (node (lf 8389164252632262) (lf 16247771682858) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 8813030826419378) (lf 16240641859626) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 4938833749578622995) (lf 14183098522696) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 7126927893) (lf 12392611211308) (lf 7126927893) (lf 7126927893)) (node (lf 114375) (lf 8316449356544008) (lf 114375) (lf 114375)) (lf 199939)) (node (node (lf 15482395) (lf 12801169978384) (lf 15482395) (lf 15482395)) (node (lf 25685227187) (lf 27697650746) (lf 25685227187) (lf 25685227187)) (node (lf 48671) (lf 8315762698642444) (lf 48671) (lf 48671)) (lf 202035))) (node (node (node (lf 3936775) (lf 199555) (lf 3936775) (lf 3936775)) (node (lf 12866087) (lf 22568521756) (lf 12866087) (lf 12866087)) (node (lf 54365831) (lf 16247765915668) (lf 54365831) (lf 54365831)) (node (lf 17073360179368) (lf 32791128112) (lf 17073360179368) (lf 17073360179368))) (node (node (lf 23122482308) (lf 14594742986782) (lf 23122482308) (lf 23122482308)) (node (lf 16243074877580) (lf 8739489411272734) (lf 16243074877580) (lf 16243074877580)) (node (lf 30253883081) (lf 15349991373874) (lf 30253883081) (lf 30253883081)) (node (lf 17075377129684) (lf 16243057784880) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 4974933053048890372) (lf 17072537792608) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 32930883237) (lf 7895890987624492) (lf 32930883237) (lf 32930883237)) (node (lf 31765017) (lf 10189285632012) (lf 31765017) (lf 31765017)) (lf 211217)) (node (node (lf 10069194215795726) (lf 11565283686424) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 96829) (lf 58769484) (lf 96829) (lf 96829)) (node (lf 54885) (lf 6625951021549582) (lf 54885) (lf 54885)) (lf 198981))) (node (node (node (lf 4757210232804084740) (lf 13770105589776) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 10492233063875594) (lf 17066889341980) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 7614145052117128) (lf 29973569572) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 121453) (lf 12254091698212) (lf 121453) (lf 121453))) (node (node (lf 54345359) (lf 45172268) (lf 54345359) (lf 54345359)) (node (lf 6588486161) (lf 6556822717099048) (lf 6588486161) (lf 6588486161)) (node (lf 108179) (lf 7327988395808776) (lf 108179) (lf 108179)) (lf 66973367)) (node (node (lf 14430743) (lf 8947295231422480) (lf 14430743) (lf 14430743)) (node (lf 14437911) (lf 15417347184692) (lf 14437911) (lf 14437911)) (node (lf 42523) (lf 16789063919628) (lf 42523) (lf 42523)) (lf 217373)) (node (node (lf 42283665) (lf 7470652178059288) (lf 42283665) (lf 42283665)) (node (lf 17062196767) (lf 15343537888264) (lf 17062196767) (lf 17062196767)) (node (lf 124651) (lf 5992633124538388) (lf 124651) (lf 124651)) (lf 215375))))) (node (node (node (node (node (lf 5639) (lf 214357) (lf 5639) (lf 5639)) (node (lf 18979) (lf 7893139524179992) (lf 18979) (lf 18979)) (node (lf 50165407) (lf 29966229512) (lf 50165407) (lf 50165407)) (node (lf 100003) (lf 8314801699702804) (lf 100003) (lf 100003))) (node (node (lf 20573393543) (lf 17480957361168) (lf 20573393543) (lf 20573393543)) (node (lf 61692587) (lf 17067426214940) (lf 61692587) (lf 61692587)) (node (lf 5948486421909898250) (lf 15352403632164) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 25028545517612) (lf 16377276031012) (lf 25028545517612) (lf 25028545517612))) (node (node (lf 10876100109) (lf 26219681844) (lf 10876100109) (lf 10876100109)) (node (lf 40815054864) (lf 24471694376) (lf 40815054864) (lf 40815054864)) (node (lf 6128983214411523092) (lf 7328125834763272) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 65400565)) (node (node (lf 41759383) (lf 17061789054992) (lf 41759383) (lf 41759383)) (node (lf 13081309170838) (lf 28501387316) (lf 13081309170838) (lf 13081309170838)) (node (lf 113363) (lf 6696319497816076) (lf 113363) (lf 113363)) (lf 215327))) (node (node (node (lf 99979) (lf 215393) (lf 99979) (lf 99979)) (node (lf 24337795717) (lf 7472851201331224) (lf 24337795717) (lf 24337795717)) (node (lf 50166433) (lf 28356665356) (lf 50166433) (lf 50166433)) (node (lf 64342725) (lf 8386819711858708) (lf 64342725) (lf 64342725))) (node (node (lf 19667467) (lf 51195928) (lf 19667467) (lf 19667467)) (node (lf 8199099917) (lf 65073180) (lf 8199099917) (lf 8199099917)) (node (lf 14919441991) (lf 14523744937002) (lf 14919441991) (lf 14919441991)) (node (lf 66969295) (lf 6626916315456550) (lf 66969295) (lf 66969295))) (node (node (lf 28093784719) (lf 17066900647990) (lf 28093784719) (lf 28093784719)) (node (lf 8527424343074466) (lf 17477328738344) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 36375) (lf 11700577260552) (lf 36375) (lf 36375)) (lf 34291445487)) (node (node (lf 21649238665) (lf 7048713514014736) (lf 21649238665) (lf 21649238665)) (node (lf 21447738150936) (lf 8951011183467574) (lf 21447738150936) (lf 21447738150936)) (node (lf 25475661) (lf 8596687921632268) (lf 25475661) (lf 25475661)) (lf 197931))) (node (node (node (lf 39129733) (lf 205711) (lf 39129733) (lf 39129733)) (node (lf 44387975) (lf 33325903896) (lf 44387975) (lf 44387975)) (node (lf 5840189336935760900) (lf 14522663851022) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 65392329) (lf 12942120613930) (lf 65392329) (lf 65392329))) (node (node (lf 10346570253) (lf 83484) (lf 10346570253) (lf 10346570253)) (node (lf 25412589197) (lf 8738115021727774) (lf 25412589197) (lf 25412589197)) (node (lf 107089) (lf 28369254448) (lf 107089) (lf 107089)) (node (lf 13096848487663668) (lf 8316453919946794) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 76309) (lf 17481641819208) (lf 76309) (lf 76309)) (node (lf 13912597) (lf 7471616935095340) (lf 13912597) (lf 13912597)) (node (lf 126615) (lf 8317823746088968) (lf 126615) (lf 126615)) (lf 207763)) (node (node (lf 49100435) (lf 8950593766330384) (lf 49100435) (lf 49100435)) (node (lf 25684698795) (lf 33334816826) (lf 25684698795) (lf 25684698795)) (node (lf 115297) (lf 8386818638116876) (lf 115297) (lf 115297)) (lf 210235))) (node (node (node (lf 43848327) (lf 215423) (lf 43848327) (lf 43848327)) (node (lf 10766857) (lf 13766999693340) (lf 10766857) (lf 10766857)) (node (lf 11964549641) (lf 58540080) (lf 11964549641) (lf 11964549641)) (node (lf 28087851) (lf 11429457447972) (lf 28087851) (lf 28087851))) (node (node (lf 10611335695) (lf 17480961031198) (lf 10611335695) (lf 10611335695)) (node (lf 62750379) (lf 17475986561054) (lf 62750379) (lf 62750379)) (node (lf 54894225) (lf 16247778498628) (lf 54894225) (lf 54894225)) (node (lf 17075373451444) (lf 16799258171440) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 24333593221) (lf 65095288) (lf 24333593221) (lf 24333593221)) (node (lf 32930876053) (lf 12531123907636) (lf 32930876053) (lf 32930876053)) (node (lf 59093705) (lf 8313701114325004) (lf 59093705) (lf 59093705)) (lf 198933)) (node (node (lf 7821947101064334) (lf 20421031960) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 11122461266434076) (lf 33340059726) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 58987) (lf 6909075267811342) (lf 58987) (lf 58987)) (lf 209221)))) (node (node (node (node (lf 4650039322884967428) (lf 213335) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 84643) (lf 12389926856728) (lf 84643) (lf 84643)) (node (lf 66944695) (lf 14527762571272) (lf 66944695) (lf 66944695)) (node (lf 28625477) (lf 11702187873300) (lf 28625477) (lf 28625477))) (node (node (lf 27015844485) (lf 13423423281176) (lf 27015844485) (lf 27015844485)) (node (lf 61699755) (lf 27669338140) (lf 61699755) (lf 61699755)) (node (lf 10891859525) (lf 14522670142502) (lf 10891859525) (lf 10891859525)) (node (lf 122479) (lf 8597240898675748) (lf 122479) (lf 122479))) (node (node (lf 6581131785) (lf 17066632212532) (lf 6581131785) (lf 6581131785)) (node (lf 7932765715) (lf 7894103744345128) (lf 7932765715) (lf 7932765715)) (node (lf 8600134121530564) (lf 21510512648) (lf 8600134121530564) (lf 8600134121530564)) (lf 33355323)) (node (node (lf 48049811) (lf 6062589015505936) (lf 48049811) (lf 48049811)) (node (lf 16930540702870) (lf 33333243956) (lf 16930540702870) (lf 16930540702870)) (node (lf 114379) (lf 8596275604768780) (lf 114379) (lf 114379)) (lf 198949))) (node (node (node (lf 68101) (lf 197987) (lf 68101) (lf 68101)) (node (lf 6345029317903492) (lf 15413589088280) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 49903776) (lf 12938077042700) (lf 49903776) (lf 49903776)) (node (lf 29150791) (lf 8601224480872468) (lf 29150791) (lf 29150791))) (node (node (lf 40704651) (lf 26217568284) (lf 40704651) (lf 40704651)) (node (lf 6588484109) (lf 11566098436126) (lf 6588484109) (lf 6588484109)) (node (lf 6020685853485732934) (lf 14525355555882) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 62511312) (lf 8386822127777830) (lf 62511312) (lf 62511312))) (node (node (lf 28093784713) (lf 13770116599866) (lf 28093784713) (lf 28093784713)) (node (lf 92725) (lf 8951009304419368) (lf 92725) (lf 92725)) (node (lf 114393) (lf 12937530990600) (lf 114393) (lf 114393)) (lf 17557085600958)) (node (node (lf 14864921996436) (lf 7893688206256144) (lf 14864921996436) (lf 14864921996436)) (node (lf 8471737899) (lf 33333768246) (lf 8471737899) (lf 8471737899)) (node (lf 24418845) (lf 13487825772556) (lf 24418845) (lf 24418845)) (lf 208171))) (node (node (node (lf 43326085) (lf 200053) (lf 43326085) (lf 43326085)) (node (lf 60649127) (lf 21226339356) (lf 60649127) (lf 60649127)) (node (lf 15694935983236) (lf 15352397864974) (lf 15694935983236) (lf 15694935983236)) (node (lf 117417) (lf 16790411339818) (lf 117417) (lf 117417))) (node (node (lf 4830535840238408708) (lf 13424498599966) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 31859235493) (lf 7893827524258846) (lf 31859235493) (lf 31859235493)) (node (lf 13040393801) (lf 29981968432) (lf 13040393801) (lf 13040393801)) (node (lf 33484564181) (lf 8601227433662506) (lf 33484564181) (lf 33484564181))) (node (node (lf 7121154581) (lf 99916) (lf 7121154581) (lf 7121154581)) (node (lf 15719492133) (lf 25009615916) (lf 15719492133) (lf 15719492133)) (node (lf 31765077) (lf 9776968768524) (lf 31765077) (lf 31765077)) (lf 201993)) (node (node (lf 9996488740972556) (lf 7895474912664592) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 33737762475) (lf 8951013599386696) (lf 33737762475) (lf 33737762475)) (node (lf 30255981217) (lf 8316587332369420) (lf 30255981217) (lf 30255981217)) (lf 199997))) (node (node (node (lf 52252295) (lf 203137) (lf 52252295) (lf 52252295)) (node (lf 44387977) (lf 45111324) (lf 44387977) (lf 44387977)) (node (lf 11546532115679240) (lf 27959273040) (lf 11546532115679240) (lf 11546532115679240)) (node (lf 62248619) (lf 11704335356964) (lf 62248619) (lf 62248619))) (node (node (lf 27821153931) (lf 13770111881256) (lf 27821153931) (lf 27821153931)) (node (lf 62738063) (lf 30106239006) (lf 62738063) (lf 62738063)) (node (lf 59089553) (lf 5216926054750216) (lf 59089553) (lf 59089553)) (node (lf 65400563) (lf 8387374836385852) (lf 65400563) (lf 65400563))) (node (node (lf 12389946041476) (lf 10464695169040) (lf 12389946041476) (lf 12389946041476)) (node (lf 16791892478100) (lf 8949361647578164) (lf 16791892478100) (lf 16791892478100)) (node (lf 56988313) (lf 11703822603276) (lf 56988313) (lf 56988313)) (lf 206101)) (node (node (lf 7824008685366414) (lf 7047752515075096) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 49641133) (lf 33341632596) (lf 49641133) (lf 49641133)) (node (lf 124645) (lf 11703824700436) (lf 124645) (lf 124645)) (lf 216393)))) (node (node (node (node (lf 83589) (lf 210267) (lf 83589) (lf 83589)) (node (lf 84517) (lf 7049401782529048) (lf 84517) (lf 84517)) (node (lf 50165431) (lf 15343538936844) (lf 50165431) (lf 50165431)) (node (lf 26511909) (lf 12939141603348) (lf 26511909) (lf 26511909))) (node (node (lf 7047339141565572) (lf 13765812719640) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 88621) (lf 34124371996) (lf 88621) (lf 88621)) (node (lf 14649952781) (lf 14525086070822) (lf 14649952781) (lf 14649952781)) (node (lf 62772943) (lf 8386821859342372) (lf 62772943) (lf 62772943))) (node (node (lf 9575649051678728) (lf 51210292) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 5516420680164066322) (lf 7261747114709032) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 8600133718083732) (lf 16239307053064) (lf 8600133718083732) (lf 8600133718083732)) (lf 65922747)) (node (node (lf 6414433838244998) (lf 6555857423192080) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 31747637) (lf 8738530559816758) (lf 31747637) (lf 31747637)) (node (lf 128723) (lf 6626088192068620) (lf 128723) (lf 128723)) (lf 207141))) (node (node (node (lf 18092549) (lf 199021) (lf 18092549) (lf 18092549)) (node (lf 8034429470852228) (lf 27688737816) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 101059) (lf 15349981412364) (lf 101059) (lf 101059)) (node (lf 118471) (lf 12941315307556) (lf 118471) (lf 118471))) (node (node (lf 44899979) (lf 26220194844) (lf 44899979) (lf 44899979)) (node (lf 14642600461) (lf 8948396622106654) (lf 14642600461) (lf 14642600461)) (node (lf 28105873095) (lf 14527771484202) (lf 28105873095) (lf 28105873095)) (node (lf 65923827) (lf 13079533871146) (lf 65923827) (lf 65923827))) (node (node (lf 14315164081288) (lf 48842298) (lf 14315164081288) (lf 14315164081288)) (node (lf 30698035) (lf 8952246255009832) (lf 30698035) (lf 30698035)) (node (lf 108231) (lf 7330599735944200) (lf 108231) (lf 108231)) (lf 100727928)) (node (node (lf 79387) (lf 7893825645210640) (lf 79387) (lf 79387)) (node (lf 5660817894048293914) (lf 26892341306) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 49759) (lf 16786373238796) (lf 49759) (lf 49759)) (lf 204081))) (node (node (node (lf 51726981) (lf 209269) (lf 51726981) (lf 51726981)) (node (lf 6587436581) (lf 12529507520540) (lf 6587436581) (lf 6587436581)) (node (lf 20746823) (lf 14522665423892) (lf 20746823) (lf 20746823)) (node (lf 127657) (lf 26348652592) (lf 127657) (lf 127657))) (node (node (lf 19364385924) (lf 13770109259806) (lf 19364385924) (lf 19364385924)) (node (lf 16243074880676) (lf 7471889933956126) (lf 16243074880676) (lf 16243074880676)) (node (lf 10891858449) (lf 32002333744) (lf 10891858449) (lf 10891858449)) (node (lf 33484556981) (lf 13081949796400) (lf 33484556981) (lf 33484556981))) (node (node (lf 11422415381) (lf 55658068) (lf 11422415381) (lf 11422415381)) (node (lf 25414690453) (lf 17477865609260) (lf 25414690453) (lf 25414690453)) (node (lf 25473561) (lf 5780426305054732) (lf 25473561) (lf 25473561)) (lf 203021)) (node (node (lf 5119330265992800268) (lf 8952243033784336) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 8809175004828826) (lf 34143796296) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 15491736379552) (lf 8388193027661836) (lf 15491736379552) (lf 15491736379552)) (lf 197951))) (node (node (node (lf 9804456457) (lf 13421542128656) (lf 9804456457) (lf 9804456457)) (node (lf 14376785419) (lf 24447577116) (lf 14376785419) (lf 14376785419)) (node (lf 52791945) (lf 14522669618212) (lf 52791945) (lf 52791945)) (node (lf 65918635) (lf 7330053738222628) (lf 65918635) (lf 65918635))) (node (node (lf 54338191) (lf 14591657289772) (lf 54338191) (lf 54338191)) (node (lf 31988468878) (lf 23129511976) (lf 31988468878) (lf 31988468878)) (node (lf 109267) (lf 9638992943112) (lf 109267) (lf 109267)) (lf 66973427)) (node (node (lf 14592728181380) (lf 7047339124469776) (lf 14592728181380) (lf 14592728181380)) (node (lf 14444071) (lf 26890768436) (lf 14444071) (lf 14444071)) (node (lf 47691) (lf 13490529011724) (lf 47691) (lf 47691)) (lf 211229)) (node (node (lf 42286737) (lf 6415121007530008) (lf 42286737) (lf 42286737)) (node (lf 97855) (lf 34150087776) (lf 97855) (lf 97855)) (node (lf 124647) (lf 13490531108884) (lf 124647) (lf 124647)) (lf 216397)))) (node (node (node (node (lf 83591) (lf 221531) (lf 83591) (lf 83591)) (node (lf 5263725831013024772) (lf 8738526533284888) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 34275686047) (lf 15346491738124) (lf 34275686047) (lf 34275686047)) (node (lf 117413) (lf 8315763772384276) (lf 117413) (lf 117413))) (node (node (lf 7048439728771716) (lf 14594741413912) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 14642600491) (lf 17070915889180) (lf 14642600491) (lf 14642600491)) (node (lf 106063) (lf 16247770634278) (lf 106063) (lf 106063)) (node (lf 66969295) (lf 11704603792422) (lf 66969295) (lf 66969295))) (node (node (lf 21647138445) (lf 26220206134) (lf 21647138445) (lf 21647138445)) (node (lf 32662973107) (lf 14178781272104) (lf 32662973107) (lf 32662973107)) (node (lf 45591) (lf 6625950216243208) (lf 45591) (lf 45591)) (lf 33355375)) (node (node (lf 9857674860046344) (lf 22586347536) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 13914649) (lf 26891292726) (lf 13914649) (lf 13914649)) (node (lf 128667) (lf 6696731814679564) (lf 128667) (lf 128667)) (lf 202023))) (node (node (node (lf 9710085) (lf 207213) (lf 9710085) (lf 9710085)) (node (lf 10351220159693830) (lf 28494047256) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 11428729413) (lf 16247763818508) (lf 11428729413) (lf 11428729413)) (node (lf 60657319) (lf 22322110502) (lf 60657319) (lf 60657319))) (node (node (lf 72205) (lf 28496930844) (lf 72205) (lf 72205)) (node (lf 14645746189) (lf 11840976345118) (lf 14645746189) (lf 14645746189)) (node (lf 7825252091006094) (lf 16383600024618) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 125557) (lf 16790399770666) (lf 125557) (lf 125557))) (node (node (lf 39660179) (lf 14183106911304) (lf 39660179) (lf 39660179)) (node (lf 15717393957) (lf 7260373262034988) (lf 15717393957) (lf 15717393957)) (node (lf 126687) (lf 8386818101245960) (lf 126687) (lf 126687)) (lf 201607)) (node (node (lf 15480339) (lf 25002275856) (lf 15480339) (lf 15480339)) (node (lf 25685227179) (lf 8951011720338490) (lf 25685227179) (lf 25685227179)) (node (lf 115423) (lf 8597237677450252) (lf 115423) (lf 115423)) (lf 214327))) (node (node (node (lf 10228231) (lf 201607) (lf 10228231) (lf 10228231)) (node (lf 6587436553) (lf 14591099686940) (lf 6587436553) (lf 6587436553)) (node (lf 8106588688450694) (lf 29973626916) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 120427) (lf 12943194355762) (lf 120427) (lf 120427))) (node (node (lf 23123270276) (lf 15419376713758) (lf 23123270276) (lf 23123270276)) (node (lf 50157223) (lf 26885001246) (lf 50157223) (lf 50157223)) (node (lf 54894281) (lf 16247773780018) (lf 54894281) (lf 54894281)) (node (lf 17075377129652) (lf 16380497262640) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 4974933053049678340) (lf 58803808) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 32930883221) (lf 28499290156) (lf 32930883221) (lf 32930883221)) (node (lf 59093717) (lf 6273007517968396) (lf 59093717) (lf 59093717)) (lf 213265)) (node (node (lf 10069198377858070) (lf 11840162641944) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8202775085) (lf 65073228) (lf 8202775085) (lf 8202775085)) (node (lf 51779) (lf 6626088460504078) (lf 51779) (lf 51779)) (lf 200005))) (node (node (node (lf 4758337232222555140) (lf 26210244624) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 5372024290913567754) (lf 47737884) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 104011) (lf 15348377084964) (lf 104011) (lf 104011)) (node (lf 25028547102796) (lf 12941289087012) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 7258857692533894) (lf 51206188) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 20897309151248) (lf 7049403930012712) (lf 20897309151248) (lf 20897309151248)) (node (lf 109141) (lf 8383519566338056) (lf 109141) (lf 109141)) (lf 64868023)) (node (node (lf 14429715) (lf 12526286288912) (lf 14429715) (lf 14429715)) (node (lf 8470160935) (lf 47224884) (lf 8470160935) (lf 8470160935)) (node (lf 63051) (lf 5992632050796556) (lf 63051) (lf 63051)) (lf 218397)) (node (node (lf 30241272465) (lf 7892864646271000) (lf 30241272465) (lf 30241272465)) (node (lf 17062194719) (lf 15346490689544) (lf 17062194719) (lf 17062194719)) (node (lf 120515) (lf 11289871009812) (lf 120515) (lf 120515)) (lf 216399))))) (node (node (node (node (node (lf 9735) (lf 217429) (lf 9735) (lf 9735)) (node (lf 20003) (lf 23125317656) (lf 20003) (lf 20003)) (node (lf 66944699) (lf 15348369744904) (lf 66944699) (lf 66944699)) (node (lf 8530729332999330) (lf 8385170444404756) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 22720877191) (lf 26212317208) (lf 22720877191) (lf 22720877191)) (node (lf 25144153739) (lf 48788508) (lf 25144153739) (lf 25144153739)) (node (lf 61710027) (lf 16246159497252) (lf 61710027) (lf 61710027)) (node (lf 62248621) (lf 16789594464292) (lf 62248621) (lf 62248621))) (node (node (lf 6581132809) (lf 14594748753972) (lf 6581132809) (lf 6581132809)) (node (lf 20897309151248) (lf 8949360036965416) (lf 20897309151248) (lf 20897309151248)) (node (lf 32940337813) (lf 6624850704607240) (lf 32940337813) (lf 32940337813)) (lf 65399513)) (node (node (lf 40185479) (lf 37763088) (lf 40185479) (lf 40185479)) (node (lf 16930540709030) (lf 8741141631516724) (lf 16930540709030) (lf 16930540709030)) (node (lf 113355) (lf 7329638200133644) (lf 113355) (lf 113355)) (lf 217375))) (node (node (node (lf 83603) (lf 217441) (lf 83603) (lf 83603)) (node (lf 30783394469) (lf 8739488605966360) (lf 30783394469) (lf 30783394469)) (node (lf 49903776) (lf 29967278092) (lf 49903776) (lf 49903776)) (node (lf 64342693) (lf 8597925945964564) (lf 64342693) (lf 64342693))) (node (node (lf 11279883) (lf 17480959458328) (lf 11279883) (lf 11279883)) (node (lf 14645746219) (lf 66649116) (lf 14645746219) (lf 14645746219)) (node (lf 14919441935) (lf 15348378657834) (lf 14919441935) (lf 14919441935)) (node (lf 122605) (lf 6909078489036838) (lf 122605) (lf 122605))) (node (node (lf 21647137417) (lf 47793718) (lf 21647137417) (lf 21647137417)) (node (lf 8527149196461202) (lf 7895478133890088) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 60951) (lf 6626362533106696) (lf 60951) (lf 60951)) (lf 34291445439)) (node (node (lf 29167530633) (lf 11839097296912) (lf 29167530633) (lf 29167530633)) (node (lf 21456597051432) (lf 28501911606) (lf 21456597051432) (lf 21456597051432)) (node (lf 25475613) (lf 12250870472716) (lf 25475613) (lf 25475613)) (lf 199979))) (node (node (node (lf 43324037) (lf 209263) (lf 43324037) (lf 43324037)) (node (lf 24606232199) (lf 8953893374980120) (lf 24606232199) (lf 24606232199)) (node (lf 28641168005) (lf 15347297571854) (lf 28641168005) (lf 28641168005)) (node (lf 65392297) (lf 13491876431914) (lf 65392297) (lf 65392297))) (node (node (lf 10346576397) (lf 99868) (lf 10346576397) (lf 10346576397)) (node (lf 31859235499) (lf 24200636446) (lf 31859235499) (lf 31859235499)) (node (lf 10892384841) (lf 29979867184) (lf 10892384841) (lf 10892384841)) (node (lf 6705586425683814452) (lf 8386822664648746) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 3898878483) (lf 27700010060) (lf 3898878483) (lf 3898878483)) (node (lf 30698021) (lf 24472742956) (lf 30698021) (lf 30698021)) (node (lf 8670640303869078) (lf 8388192490790920) (lf 8670640303869078) (lf 8670640303869078)) (lf 208131)) (node (node (lf 49100427) (lf 17061789079568) (lf 49100427) (lf 49100427)) (node (lf 25684694683) (lf 34140126266) (lf 25684694683) (lf 25684694683)) (node (lf 12391577405141072) (lf 8597924872222732) (lf 12391577405141072) (lf 12391577405141072)) (lf 212283))) (node (node (node (lf 52236935) (lf 219519) (lf 52236935) (lf 52236935)) (node (lf 12866057) (lf 23105394716) (lf 12866057) (lf 12866057)) (node (lf 11546532115680324) (lf 29977296946) (lf 11546532115680324) (lf 11546532115680324)) (node (lf 62773995) (lf 6626091413294116) (lf 62773995) (lf 62773995))) (node (node (lf 9505142734590982) (lf 13424501221416) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 62740111) (lf 27690310686) (lf 62740111) (lf 62740111)) (node (lf 59089609) (lf 16386969361516) (lf 59089609) (lf 59089609)) (node (lf 33354359) (lf 8598067411450930) (lf 33354359) (lf 33354359))) (node (node (lf 28628560517) (lf 65073219) (lf 28628560517) (lf 28628560517)) (node (lf 12943601780884) (lf 7260511774731316) (lf 12943601780884) (lf 12943601780884)) (node (lf 65389273) (lf 8384069859026956) (lf 65389273) (lf 65389273)) (lf 199957)) (node (node (lf 7824008820896918) (lf 39860248) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 21723557161004) (lf 34145369166) (lf 21723557161004) (lf 21723557161004)) (node (lf 6381115388755739682) (lf 7331287736023054) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 211273)))) (node (node (node (node (lf 69253) (lf 214359) (lf 69253) (lf 69253)) (node (lf 85667) (lf 7260370577680408) (lf 85667) (lf 85667)) (node (lf 97951) (lf 15352396292104) (lf 97951) (lf 97951)) (node (lf 28625445) (lf 8315214016566292) (lf 28625445) (lf 28625445))) (node (node (lf 22722978441) (lf 13424497027096) (lf 22722978441) (lf 22722978441)) (node (lf 61691531) (lf 30089975836) (lf 61691531) (lf 61691531)) (node (lf 14651005509) (lf 15347303863334) (lf 14651005509) (lf 14651005509)) (node (lf 25168269071462) (lf 6909078220601380) (lf 25168269071462) (lf 25168269071462))) (node (node (lf 10876099081) (lf 17068649934900) (lf 10876099081) (lf 10876099081)) (node (lf 7933290003) (lf 25008567336) (lf 7933290003) (lf 7933290003)) (node (lf 7755433910044820) (lf 12940772145160) (lf 7755433910044820) (lf 7755433910044820)) (lf 66975475)) (node (node (lf 41758343) (lf 7047751441333264) (lf 41758343) (lf 41758343)) (node (lf 8668436843023510) (lf 34138553396) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 128735) (lf 5992769489751052) (lf 128735) (lf 128735)) (lf 199973))) (node (node (node (lf 3412485) (lf 200035) (lf 3412485) (lf 3412485)) (node (lf 8034429471640226) (lf 17062862821400) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 97440) (lf 15349712975884) (lf 97440) (lf 97440)) (node (lf 29150759) (lf 11704364717092) (lf 29150759) (lf 29150759))) (node (node (lf 44898955) (lf 24201947164) (lf 44898955) (lf 44898955)) (node (lf 14642600485) (lf 7259546749259806) (lf 14642600485) (lf 14642600485)) (node (lf 6020121941324106766) (lf 15349989276714) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 124531) (lf 8597928361883686) (lf 124531) (lf 124531))) (node (node (lf 11014615144584) (lf 26221254714) (lf 11014615144584) (lf 11014615144584)) (node (lf 16017971) (lf 28498241576) (lf 16017971) (lf 16017971)) (node (lf 111303) (lf 13074970468360) (lf 111303) (lf 111303)) (lf 17557083503806)) (node (node (lf 14863981684872) (lf 24196966416) (lf 14863981684872) (lf 14863981684872)) (node (lf 8202774059) (lf 8953897401511990) (lf 8202774059) (lf 8202774059)) (node (lf 59095765) (lf 14312462639116) (lf 59095765) (lf 59095765)) (lf 198961))) (node (node (node (lf 51714693) (lf 202101) (lf 51714693) (lf 51714693)) (node (lf 31052353159) (lf 15414394371100) (lf 31052353159) (lf 31052353159)) (node (lf 8036632260609156) (lf 16385203297294) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 65391305) (lf 23932724272) (lf 65391305) (lf 65391305))) (node (node (lf 23257750155) (lf 12528863702046) (lf 23257750155) (lf 23257750155)) (node (lf 31855037069) (lf 8738252460682270) (lf 31855037069) (lf 31855037069)) (node (lf 10892382737) (lf 29985120304) (lf 10892382737) (lf 10892382737)) (node (lf 33484564149) (lf 12943168136240) (lf 33484564149) (lf 33484564149))) (node (node (lf 11416121877) (lf 34142485580) (lf 11416121877) (lf 11416121877)) (node (lf 15719492117) (lf 7261747651579948) (lf 15719492117) (lf 15719492117)) (node (lf 23374361) (lf 6624438924614668) (lf 23374361) (lf 23374361)) (lf 206089)) (node (node (lf 9998687764228108) (lf 27686640656) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 6697975103968410) (lf 28506630216) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 15491736383696) (lf 8598062311177228) (lf 15491736383696) (lf 15491736383696)) (lf 203069))) (node (node (node (lf 6977933276680327) (lf 205185) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 44386953) (lf 17477865592860) (lf 44386953) (lf 44386953)) (node (lf 52792969) (lf 31733923948) (lf 52792969) (lf 52792969)) (node (lf 65920747) (lf 6274522567693348) (lf 65920747) (lf 65920747))) (node (node (lf 38084231) (lf 44123688) (lf 38084231) (lf 38084231)) (node (lf 62750351) (lf 33327476766) (lf 62750351) (lf 62750351)) (node (lf 15421268398224) (lf 11013942417416) (lf 15421268398224) (lf 15421268398224)) (node (lf 66974455) (lf 8388199470112828) (lf 66974455) (lf 66974455))) (node (node (lf 14588969297028) (lf 5569595485728784) (lf 14588969297028) (lf 14588969297028)) (node (lf 16792832788628) (lf 12806001816628) (lf 16792832788628) (lf 16792832788628)) (node (lf 65385113) (lf 21511561228) (lf 65385113) (lf 65385113)) (lf 211225)) (node (node (lf 21650813585) (lf 8736602387921944) (lf 21650813585) (lf 21650813585)) (node (lf 25416264365) (lf 34146942036) (lf 25416264365) (lf 25416264365)) (node (lf 117443) (lf 21513658388) (lf 117443) (lf 117443)) (lf 209227)))) (node (node (node (node (lf 99973) (lf 212315) (lf 99973) (lf 99973)) (node (lf 7125357093) (lf 12527365811224) (lf 7125357093) (lf 7125357093)) (node (lf 25684700831) (lf 15344344246284) (lf 25684700831) (lf 25684700831)) (node (lf 121573) (lf 16237689069588) (lf 121573) (lf 121573))) (node (node (lf 7048438653193348) (lf 13770107686936) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 6588487205) (lf 15420836846620) (lf 6588487205) (lf 6588487205)) (node (lf 5984022775292528652) (lf 15349719791654) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 122603) (lf 8597928093448228) (lf 122603) (lf 122603))) (node (node (lf 9575653213215752) (lf 17480966798388) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 5516420955041973266) (lf 7895065817026600) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 45651) (lf 5851894024521736) (lf 45651) (lf 45651)) (lf 65918651)) (node (node (lf 78361) (lf 11564219387920) (lf 78361) (lf 78361)) (node (lf 14438937) (lf 25012237366) (lf 14438937) (lf 14438937)) (node (lf 108187) (lf 11701114131468) (lf 108187) (lf 108187)) (lf 208165))) (node (node (node (lf 5511685) (lf 200045) (lf 5511685) (lf 5511685)) (node (lf 85543) (lf 8951007156935704) (lf 85543) (lf 85543)) (node (lf 102083) (lf 15350786721804) (lf 102083) (lf 102083)) (node (lf 118439) (lf 13078754262052) (lf 118439) (lf 118439))) (node (node (lf 53288587) (lf 26221245468) (lf 53288587) (lf 53288587)) (node (lf 8199096845) (lf 6415396690745374) (lf 8199096845) (lf 8199096845)) (node (lf 28105873039) (lf 15352405205034) (lf 28105873039) (lf 28105873039)) (node (lf 64349875) (lf 13491852304426) (lf 64349875) (lf 64349875))) (node (node (lf 14315164080264) (lf 51213370) (lf 14315164080264) (lf 14315164080264)) (node (lf 8201201189) (lf 33330098216) (lf 8201201189) (lf 8201201189)) (node (lf 126675) (lf 6909074462504968) (lf 126675) (lf 126675)) (lf 100724832)) (node (node (lf 8141339) (lf 24465402896) (lf 8141339) (lf 8141339)) (node (lf 5660817894048289818) (lf 48797754) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 48719) (lf 6626912825795596) (lf 48719) (lf 48719)) (lf 197939))) (node (node (node (lf 6907426824589445) (lf 203659) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 10767909) (lf 12804386476060) (lf 10767909) (lf 10767909)) (node (lf 27041351) (lf 15347299144724) (lf 27041351) (lf 27041351)) (node (lf 103081) (lf 31717382192) (lf 103081) (lf 103081))) (node (node (lf 11839114384516) (lf 26213914654) (lf 11839114384516) (lf 11839114384516)) (node (lf 16241060825228) (lf 8738527338591262) (lf 16241060825228) (lf 16241060825228)) (node (lf 13040392721) (lf 32807643184) (lf 13040392721) (lf 13040392721)) (node (lf 33484548789) (lf 13494268229680) (lf 33484548789) (lf 33484548789))) (node (node (lf 4973805503337735172) (lf 55617603) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 32932981427) (lf 7473266202549292) (lf 32932981427) (lf 32932981427)) (node (lf 31765065) (lf 5850795049756684) (lf 31765065) (lf 31765065)) (lf 206093)) (node (node (lf 9998691925764108) (lf 33323806736) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 8809037429298330) (lf 54041676) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 15491735330976) (lf 8601223407130636) (lf 15491735330976) (lf 15491735330976)) (lf 209815))) (node (node (node (lf 9808650761) (lf 13424763366416) (lf 9808650761) (lf 9808650761)) (node (lf 10488934528992266) (lf 14592978742300) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 54891145) (lf 15347303339044) (lf 54891145) (lf 54891145)) (node (lf 61707947) (lf 8315216164049956) (lf 61707947) (lf 61707947))) (node (node (lf 41754251) (lf 14594746656812) (lf 41754251) (lf 41754251)) (node (lf 31993713806) (lf 7893691427481640) (lf 31993713806) (lf 31993713806)) (node (lf 108227) (lf 6624300948789256) (lf 108227) (lf 108227)) (lf 64874167)) (node (node (lf 77335) (lf 10464707751952) (lf 77335) (lf 77335)) (node (lf 31223347) (lf 8950598598168628) (lf 31223347) (lf 31223347)) (node (lf 47643) (lf 14315162738700) (lf 47643) (lf 47643)) (lf 212253)) (node (node (lf 30241275537) (lf 11565293129752) (lf 30241275537) (lf 30241275537)) (node (lf 8471211551) (lf 34156379256) (lf 8471211551) (lf 8471211551)) (node (lf 118467) (lf 14315164835860) (lf 118467) (lf 118467)) (lf 210255)))) (node (node (node (node (lf 99975) (lf 207763) (lf 99975) (lf 99975)) (node (lf 5263726380768838660) (lf 25004373016) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 50163359) (lf 15346760174604) (lf 50163359) (lf 50163359)) (node (lf 64346853) (lf 8597238751192084) (lf 64346853) (lf 64346853))) (node (node (lf 71179) (lf 15419375140888) (lf 71179) (lf 71179)) (node (lf 8199099941) (lf 55617564) (lf 8199099941) (lf 8199099941)) (node (lf 10892383815) (lf 16797526452262) (lf 10892383815) (lf 10892383815)) (node (lf 130799) (lf 6626366559638566) (lf 130799) (lf 130799))) (node (node (lf 28089589389) (lf 14594749278262) (lf 28089589389) (lf 28089589389)) (node (lf 25146779283) (lf 15415736571944) (lf 25146779283) (lf 25146779283)) (node (lf 42567) (lf 7329637663262728) (lf 42567) (lf 42567)) (lf 33353279)) (node (node (lf 21649239701) (lf 8948394743058448) (lf 21649239701) (lf 21649239701)) (node (lf 31746601) (lf 47749174) (lf 31746601) (lf 31746601)) (node (lf 8811378329097370) (lf 6907838048785420) (lf 8811378329097370) (lf 8811378329097370)) (lf 204071))) (node (node (node (lf 18098693) (lf 209261) (lf 18098693) (lf 18098693)) (node (lf 5299825683971458054) (lf 8741137873420312) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 11427678725) (lf 16385202773004) (lf 11427678725) (lf 11427678725)) (node (lf 127719) (lf 12941583743014) (lf 127719) (lf 127719))) (node (node (lf 3896777221) (lf 28505319452) (lf 3896777221) (lf 3896777221)) (node (lf 25412589221) (lf 23126890526) (lf 25412589221) (lf 25412589221)) (node (lf 8389164252632206) (lf 16795916888106) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 16271074901) (lf 8315766725174314) (lf 16271074901) (lf 16271074901))) (node (node (lf 40708755) (lf 14595423774792) (lf 40708755) (lf 40708755)) (node (lf 16017957) (lf 7471479496140844) (lf 16017957) (lf 16017957)) (node (lf 114327) (lf 6909211901459464) (lf 114327) (lf 114327)) (lf 201987)) (node (node (lf 41760403) (lf 8949631693648912) (lf 41760403) (lf 41760403)) (node (lf 25416263339) (lf 28502960186) (lf 25416263339) (lf 25416263339)) (node (lf 114383) (lf 6909074999375884) (lf 114383) (lf 114383)) (lf 198969))) (node (node (node (lf 10231303) (lf 213919) (lf 10231303) (lf 10231303)) (node (lf 10767881) (lf 44060700) (lf 10767881) (lf 10767881)) (node (lf 102985) (lf 28364587050) (lf 102985) (lf 102985)) (node (lf 29153899) (lf 16243071440956) (lf 29153899) (lf 29153899))) (node (node (lf 73231) (lf 17064349200414) (lf 73231) (lf 73231)) (node (lf 44912271) (lf 8950595645378590) (lf 44912271) (lf 44912271)) (node (lf 28105872017) (lf 16246165788732) (lf 28105872017) (lf 28105872017)) (node (lf 17075377121460) (lf 16792815695920) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 24333593235) (lf 58820192) (lf 24333593235) (lf 24333593235)) (node (lf 25414683285) (lf 30109909036) (lf 25414683285) (lf 25414683285)) (node (lf 56994505) (lf 6624851241478156) (lf 56994505) (lf 56994505)) (lf 216337)) (node (node (lf 10069198377858062) (lf 12389920552984) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8202775069) (lf 66649164) (lf 8202775069) (lf 8202775069)) (node (lf 51747) (lf 6696457205206030) (lf 51747) (lf 51747)) (lf 202053))) (node (node (node (lf 4758337233296296964) (lf 15419373043728) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 10492234942923786) (lf 17479207775260) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 20748875) (lf 14525085546532) (lf 20748875) (lf 20748875)) (node (lf 25028547102764) (lf 13078728564772) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 74257) (lf 13424772803636) (lf 74257) (lf 74257)) (node (lf 40815056936) (lf 12529513294888) (lf 40815056936) (lf 40815056936)) (node (lf 15725791765) (lf 11014210853896) (lf 15725791765) (lf 15725791765)) (lf 8953906156129462)) (node (node (lf 8138247) (lf 12801165244432) (lf 8138247) (lf 8138247)) (node (lf 5588619561848556566) (lf 7895479744502836) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 38427) (lf 11288797267980) (lf 38427) (lf 38427)) (lf 220445)) (node (node (lf 59064985) (lf 22588444696) (lf 59064985) (lf 59064985)) (node (lf 21869721580598) (lf 15346759126024) (lf 21869721580598) (lf 21869721580598)) (node (lf 120483) (lf 6274108103346196) (lf 120483) (lf 120483)) (lf 221519))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e58f9e39c8e823db8ed27ab82ae1b9872e6a088065794447313819a1069a52104844611784621b286b61b0809a6849a6a69c99f61d79ea9111da521048c4e0669a6210684461449a7216c84fa0269ede1198f4a3d486ca1ad8e723a09a1269a8f5e3dd86067ab81fe1b886ea6918c6e06a8032128451369484466a28cc210486c21659ee667d9a86051892a306934d13eda52313841a1ed875e16c9a6a02686b611944476948c4e106859a69c84461d4875e69a86b67a18026119444716799f61669a72694841206684fa1b2844513ec59e67d859a69c9a521048c4e066841a11980a2111deaa684419b106865a11184fa1d4851241f852a3a28466009869e6a4819a7a185861669a6a694875e69c469f19685121068e8a11980a2684809a67d805a41f852a7b99a862198446308869e69c857e1669a526a2907a051892a13d9e963a84e8b41f8c4e6a48e8a67d85967bd4e8b41f852a1448c463a29a526a2907a304865a7b99a86111981b051892a4d3cd0241a8e723d284f541fc5121969a62106845e1168c460269a8a7c2934d144c44613e8752196841a1449e7269a981a6a4869241f581b1069e6941fda12028828211a8bda194479b1069e61144d81a69a844613e8752196841a1449a8a1669a721a086866849a920a09e85144c79a694852a6069a6a1449a7216599f60518cc2111907d606c44614a879a13e9a521d79a7216599f6051859a6a29a52330907f7b684f51e6c57e69c85127b49a691e5ce9241f451314482827c1451311184fa1d4865a106981d143d0b63cc4447196841a10484166949a6a77f9e6e111857e69c86821a19a126a482827a18d6e14385121e2879a1e5981979bc41669a8412694865a1069e6e68480a20a0846a2f68c4e1949efa6a45dff1049a52196841a77f8e8a31185861175dff1059a6a1049a52106852a7b884593a2c19a4d38e8a6a444fb1969a6210684fa77f852a117845a311809a6a29f0b15a99f577fc65a13e841a77f8c46117846616680a269c9f071a09a1177fc4fa0669a924d38e8a6949a8a3059dfe41a8e723d29edd7b9c41a02a8c52119534f0669a92196841a11680a21a49a1141ec19a6a49a8a1969a621068cbe3309a8e6948e8a7a0845a6a1809a67d85ce3abc92a4d34e8b15f9ef5066da8a196841a313845e119805a02680aa02899f66a19a120668cc27b9419b6a28c1a24a8866340907241e8e823a28fbe3ab888a0aa819a0519ee77b99a5113eda6212984fa69a9ed279c9a5214a9ec67b74f3b3a08f397c0c09a11a5e73196841a199866a6849e726a45eff78d9a857b4c65a106865e199866a69c9a126a4857e79cc0a2313846913ec65a698841a13e9a1202882827b4846a2f68c4631386526a29a927bf853a1599e726945eff12985fe3d78e723d29eea6949efb1df9ef71a19a717baccc213c5ed37ba9a527b78f4a39c8f5e14a9ed17b7c52a7b79a617bac4fa6848282196841a15f9a727ba981f7a1981d7bac57e69c84461e2879a1e5850e1449eea35b981d7bcc5fe7bbcf3242d8f5d7bada72196981a607c6866a4581b1069dee0a080a2606981e12788722cf8a120b9449f30380561278c0e0158dfa0c9871913ec4fa6949e6e7b9c57e1a09a7179bc41a1969e6d7b8c09a67d8022698841a158856a69c9a8a7a6c77e7a65ecb1068c4e35b846a009864d13ec4fa7b25edf7b384f267d8cc21679a8913ec52a1a09a72165859a67d9a8a0518cc213e9edb3d28e727b5cf5e7b4c4a617f9a617b2c6927b29a917b3c14614d84ed7b2c4a61969a621068c4e11a809a67d814614d84ee7b1cf4a7b0ce727afcf5e17f5ebb3cd9eb742e8f4d7acc75a1d89a6a1a99a717abc2721885eab0e5814615287ca13b9ea77a58f95799c41a1a99e657a8c86a02a8c522265e9f21a80aa314889d7a6ccda1494edb3a28ed97a5d0b63d25e9300386297a3d03e3ab5e8b42b8fbd7a1cd6e1945e8310680aa314846179fd07279ed0ae3c85e7733b81761495e731df9a7179bc682199869269c9a6a6a4877e79acc4e35b865200984693a8cea23ed819a0aa8889799c776798c64619280262f684694d3d9f66828262081934d797cb5e2ae8ba1796c41202f8479795d0c63c05e532948f0a42c901d370cd6e1ad8dc1793cd6e30c8db52e6cb7a2e68e562cc89753f6d0923f65e4b2de8ace2e95e472df9e11665d99a6658a8d619d86661a8a8d38bce2e38a8c0d790ddfa0f69e3f0e0805578ec65e1d25e3721a8a1631288a1338cce23378b3d78ccada0d85e2f42f900578acb56281839e789d00a42c8ef1788cb4e0e78b8e787ceee42f9045786c8fe24b5e172448985393cb822a38e4e2cf5e1322c8981783ce263975e0b3c090c63b75e072b78361780cf1241490cd1e8c3721ef87690d9ccee2cf43530d98a660d4479f1e88b3a1e75dff3308cfd77ec3160df83d9487c3860f3521b487921a3035df70c083b9058c15a0588b3d77cc4121d684f177bc2821935deb1028439) (ReplayFast.packedGroup 6 0x798401304f8eda6919a521048016129819a0049a6a1918f4e3d48e7a3a08f363dd90622f19e631ba9e9211c50633b6813e0049a6a1918f4e39e8f3638ada46694841200584a61ba8475191ceda69484122ef9ede13d875e3309a721669a89004c13e3b69a4669484122ef80161299e6279a80126a285b2330815613d9a0a3d48f3a796401379a9e6269c8016110813e0108eda6919a521048bbe129841a16799f679b847611e9e5a1b88012682864619381661d48e2a1ea8d5e35b84ee1779a923d49a8e3a08cc64188bce3089a8679cccae7a85e6f0058eda69484122ef84a66988f323cd8e7239e8f5e3d39ede13d875a3319a826a385de6079a0979ac13e77fceda69484122ef80161299a622f09dfd798c01604f8eda69484122ef84a6698859a6a28cc277fdec613d56df3d28e7277f4edb5b79a823b6840e5b79a822ef80161299a621719a0a7bc90a577fcbbe7b58015607c20617e56df00584d66918bbe12996de698581b10386ea18956df17f9eee42850a742880be6a090a611e56773cc90b63d785f9579c40e11d847a1be80be6a085c66824bbf30e8bbd429cc5e1729a8d428c40e1bc847611c8c5e02f9a8e1739a0941fc09a06d4edb16e9a452efc52a6988eda2ef4cfb39e906e33e4edb14a8eda67d907e02681b605781566949a0a3458cce6a39a6200584a61359a463179e5a426deee182507f14a8eda67d81fe02681b941ec86630889fe2224fa310680a21af84693b6c52a69885363a89a513b4c52a3454017698841a005852a3b4846202699f614d856a6948ea26a24ed3005852a6988c462efda8a15a853a67d9a5202687cb05781b513ed0b63db44471d687c90aeceda429401713e84466a4801667d82ba3e88bb62ef8c226a19e827b98586694814613d8f4a39c8f9641d9a121ac8ed141dd9f669c819a0e587d13e8c2ba311801667d84fa69c84466a4819a1068ed23e8869e11985861ac9a52684841205183961f48f963e78e723a08f4a42784f62f28f9b3e68d913e8c01667d84fa69c84466a4819a02a80a26a19a120e589fe1f48f9e3a0909e3818d953b4c2ba31184fa111841a69a8ed21a7845e02886d53b4c4160ae84fa69c819a161907a6944e870368a8d0aed0767b980aa21a9a6213e9a721119a926a28c3a305801667d819a3a188a227e82ba1ac9a6a3588d92426909e39e8e823d88f9e1f4818618142bb27e9a923059a120e5806e1f494be3e78e823b4909e0ae87463654e8741d9ee613e9a721119a926a28c1600599f6066907e69a86b268483961f48e863e8507f1119a926a28c160668d6241f90723a0909e4d5507f1119a926a28c1634250771119a926a28c1600599f66a1892a41f8e873a19076342507f6a1801667d9a8a1119a9230584fa69c8c3a066907e684841a02884661ac9a6a35890a24d5ce063624fbf3ef8e8241c8d094d3d08a428507f24a80762198c160e589fe1f4888a7a28f9d005c4fa69c819a106809a1a78582694841230e84660059a121ac9a6a41ec75e7b78fb77a987cd005c09a1119a9230e80163e6c9fa27f9a863abc86a2284017026869e16784466a49a8a30585826948cc2104819a3ab8cfe41a907239c8e823d28ed242784f6365800600587460ac4eaf1119a926a28c163309a62363ccfe17f851241b469f106869d13ec41a13e809a165869f30e846113ec4fa1a99a6a1af9a121119a9206699f601b869e7a09a862198c2227f8e8a2228d8e24a9a8a3118ea33368d15363d9f61a79e826a184466a48c2213e86be684806e21989fe06686a669a8e8a22282723589a626948ea239c8eca3d790960ac82b636381861d185f93a8c14613e86be68486a669a82721119a9235884160669a623d28f6e7b384f618a9eb233186ea6a09a8e1759a453a2c27235884163ed8fc239c8e863db8ed64288e8a18a469f13e86be684806e1a99a6a09c84466a48d62105819a15f859a11484566949a8a330814630584f63d28f5239c8e823b2906a4258f7618a869e24a9a8621a88a227e8e8b36387360ac469f3409a8913ec4466a4819a7b99a8630884fa3119a8a3a299f624a967615f869e6944e8b106809a16584591a7ccc2104981913ec4466a49ee66a18c22219841a117846615f8596166805a0289a5267d9a8a68484120518cc224a89fe13d888a3d290b63ed44471068c4e11184fa69c86c215f845d13ec44613e858616099f61a78ea21408e893a8c19a69886ca1ad9a1269a839601b841609c87ca3e58f9a3e78e7239e8e823db8f623b49eae17f872e0ab4e8b67d9a8a0669ee66a1892a5b7469f11184fa16099f61619a8a313819a698841a1d4869e7b984666a1802624a9e8669a87566a085c6682826208193551a7d9f669886b669a87566a085c616e9a0a0989a4608184b61ba88124c9451342e8f6113ec446313819a1069e8211784621b286b6008805a0269a1269a99f60e584fa67d9a86698841a1d487561499a8233685c63ab9a8913ec41609c87ca)) (q (ReplayFast.packedGroup 6 0x2289a6a1d89a52108875219e46fb3c89a822289a6a1d89a521088752698801268f840a69186fa12a87d268285ce6a38c5e11d8f3242d8f1a2ee99f619ede6e6a28c1e15786792eec01268f855a3d247d3698801268f9a4612a88a269a8f226a086fa1d59a721d89a521d4840a06f80be17c84723398f323cd90b642e8f1a39d87d22f2861a3dd99f601c814210e8bba0064f77108815e16285251f4c4220049a3e15687d205799f53d2c8a269a801268f866212b8bc93c8cf22191c0121919a3d3c8c8a269a801268f840a3d29a4616e85d61749a626949a8e682852e5b78f5242b8f2238a467b2289a6a0049a3e2f2867a6a48676684840a10e805a0209efd3d2c8a269a801268f8f761988f4a694801268f8bca3dc8f1a68290b61778f9a6a34f773d29a520049a3e14b9a613d2c8a269a801268f84221729a626a38c5e5798f3242d8f1a3d2855a155855e67d9a726a2877a79b4f4b2289a6a0049a3e38ac6622f2c01268f840a10c8436016808201e8c266a19a1278d9a91228c01268f840a69884c22289df238a9dfe3c690b63cc9e626918f4a6a08bca69485c64299a093d2de6269188a277c8e2a77f8f1a42d8f4a3cc801268f9a62130840a1bc90a211d84726948bc23dd4e2b698801268f855638a9a71798da622289df20049a3e13084261028bca69485be6829e6267d9e6e6a28c1e15785fe1448435798c8a277c801268f9a621309e6179bccda05785921494bcb69888a277c801268f84c214b8bc9798c55a0819dfe3e7c51217e4bcb39c9dfd144c5123c748a30049a3e69887522f29a521df9a7219f85562288f2242b8f9e1f34fc71bc8c5e3f14bcb698801268f84c214b8bca69c8e722284bcb698801268f852e1d484c21028bca77f8f1a3c790b642e8f4a3d89ece7ba85fa67d9a8a07f85a206c4bcb698801268f852e130840a196868a1a39a126a48bca798843a3c690b63d29ece7ba84f267d9a8a32e85a2799cc3e3455e630049e6668f5dff2289a720049a3e69884c277f9e61228c01268f9a62130867e22841bb05c8b3d06cc1b200881b979acade0d75e6730a838e6a15e630049a3e102843610c8c262f29a9177fc01268f840a1ab86aa6a49a12309807a10f5df30049a3e1a2868e6849a9242ac42642a581b3128db93e6ccc63e656df3319075228c01268f840a2284f7302f840a5b7847a2ec8bc210d8f7241d56df1028f323cd90b642e8f1a3d384362ed9075228c4361a684323079a922289a892e6ca5e2988b9942ac2821ae9e8541dc14e13d4f9b3178f99418cb5e2884fc710284ae11d4f97219892a2224f737a58f193b6d03e3f14e931438f193a0c86627f888539eccc677c4e733c7851217f4e2b109801268f852a156852e15799f66949a8a0579e992f2c01268f805a020807a6a19a1228582820b948a330f801268f805a020807a6a19a1221a8a16228469b1028c261a684352efccbe33f47d30049a3e14a852e1499a511e6cabe2a346471309a6113acd0e3034447004866268f40db03684a10e3c0a678d40173a490a9004c01613580110e2c38e0e28055066c93a07e40133b69a4669484122ef8016129819a30e8e820049a6a1ba84763cd8e7a3d38f721119a721d7981a2f284f1111c4463b69a521048bbe066841a3e89a1209c862a2f28d6213d9a9205186c27c099f5111ceda69484127b786461d7814669c859667d401300584a669180126a086f26988eda69484123a084763cc8e722ef9ebd004c4ea3a080123b69a466948bbe00584a60669a6238a9a721e6844a1ac9a124189a8a3308f9a39c8f5e3e585fa11187d1418cd4e6a39a623b680162ef84a66949a463a08cc67b08f9b1048f323d2847a3ddc00a13d479b20488061e64e2b2049e6513ace823b69a4669484122ef801612984ea6a38cc638a847a00296de13d4e2b2ef80161299ef269844eb3b69a5210496de7b78f7613a8e293ddceda69484125b78bbe13d8cc23539a893a9d0ba3a94e836918bc23179a8e3a086f26a096de38aceda69484122ef8e293a0c0166918eda69484122ef84a66989dfe0029ef211c4e2b13d814e3dd444707f839606999f5004ce2a69a80120089a462ef80161299a621068c3a11a86b21a99a1269c8f9a3d28e723d78f9617e81fe3a08c5e6a38446682820606e99f5111ceda6948bbe066815617799f66a083961114e8338a9a6a008841a004801630e846a1a98eda2ef84a63e68f4a39c8f961ac9a123a09a466949e5a682815641d4f9b3a0813e3b69a4669484122ef801612984ee13d9eb22f08cc66a09e5a6a38f771779a093a0ce2a69a801204f80223b69a521048bbe066841a3cc8f3639c8e7a4258f4e13d8bb62f28cc26a28c4611a86b21ad9a123e69a9138ac01204f8eda6919a521048bbe0668e2a3cd8e7a3d38f7213b84f61d78bca3309a726a28c463e89a1209c86ea18a4e2b04f8e823b68e293a0ceda6919a521048bbe00584a60668bc22f184f63d38f5239e8e823cd8f76) (ReplayFast.packedGroup 6 0x3a6d0ae3a6502b42e90293eed0ba3ee4ecf42e8ecd3c7d0ba3c7501f42e906d3fad0923fa4ebf4248ebd3f7d0b23f7427742c8275406d0be4064fe742f8fe53ebd0c64074f8b4318f89242cfae242503b3eb908d3f2cfae3f24eb340f8eb13a7d03e3a7503742290dd3e1d08a3e14ed74228ed52f3d0b62f3503342d90813ead0b63ea4bcf4168bcd40bd0662f3502b4178bcd2c0d03a2c0502740c8b01408d0362c0501f40a8b01406d02e2c04a534088a513f7d01e2944ec74098a513a3d01a294490b3f7890909dcec609d401b3a3801939fce7e006447f103847d7f7c3020eecb760ee5fdb2aa8b8f2da8b8d7d1c0421945e1326e9e1119ecb8619e5f271009f2541ec07e41e56df10496dd370cc4e3705e871099e857b2c6b67b25e0f2e09e0d785cb7e785446b1068469119c41a119489321a8891227c86a2274d7727c8d75117c41a11744631068461116c41a11644a310784a12eacb7a2ea4ba72de8ba52e8cb7a2e84b9f2de8b9d28ac9ea28a4a1f27a8a1d289c9ea289491721c8915225c86a225489b21a889925ecb7e25e4baf2de8bad22ec86e22e4527108852525fcb7e25f49772df8975260cb7e26049872df8985395cb823954e5f2e08e5d194c42619446571098655193c426193464b109864977bc42677b5e070c49e050f5cb860f543cb2e183c90f3cb860f343d32e183d1396cb823964e632e08e6120bc82e7d15e6f1089e6d79dc42279d5dfb2e19df90d5c3060d543db2e183d97f5c7ea7e65fd30ed8afe2575fcf09681357f2cc6632d5fc72d79f0d7f0cb7e22c8a8d7efcdde3848d9a3d35fbb3e38f057edcdde04e43832e183817ecc8de2a35faf20b83221c45a532de8ad66945a3f22a9e1a2349a3e3f95fab0c4835d7e9cdde3848d9e3d35fa340188cd7e7c3e60d65f9b2dd82f20ee5edf2669f813f5c41a7b74fb342c8fd53bfcfb23bf534b03c9349784cd427845f9738687f27c15f930619aed7c2cb7a0fb9f097e3cfee3f35e132e181f67844a072788a057e2c1860e95f8703b82317e0c8aa2355f3f2d69f3d7dfcade3844f9b0aa8f997decdde3845f7721e88cd7dcc2aa0e85f6f04889d609a5df72dd87fa77d462f2e0862d7dac9e20a28a097d9c1220d45ecf22c9ecd7d8cada048826e09a815606d809e02588f62a183553aeceee3ae4ec33ec8ec13fbd0c63fb5f172de83e67c55f5b2e09f597d7c9e22a682aa3618b562825f5b34f8e5d7d5ca662a28e117d4dd562499b29074c30a2e183de0f283620d681d20af9f217d3c29e0e85f4b0b582c60155f472e183220e183d97d0c3721ef829a0e85f3f061839d7ceceea0e9470f0aa8b563618f991c2c70a2a2870d7cdc3122b183597cccb122c587a57cbcb7a7c55a8f2c58b066a35f2b0489e317c9cb7a7c25f23044810a0154f8f42f8f8d7c7c9e221e8a017c6c08606b5f172b48ba5351cd467c4501743190162945f1337a8df23035f0f2de89ce2b28b9d3fed0923fe5f0b2768ba97c1c6161e85eff38b9efd7c0c9f22cf5eff20a87a61ea864269a5efb27289817bdcde63845eeb29283397b8c0ea0ce5edf30e845d487cb864875edb2a889b22e3521f202921d7b5cd1a17b506327a90613c5cfb23c54f7b42c8f793b9d0b23b95ed33788dda303509f42b909d7b3cd3a25d5df32e088260f38b3a3964f0377c8f017b0ce223878c0d7afc0960b6804206d5eb32da89a62e34a2327a8a21286c9ea2865ea70e89e9b3bb8ee17a4c36e0bc8f220ee413b2e0884634f8e6104dc13600781393d3cc923d35e633678daa3035e5f0a78f9b2788f9978dc8262154d273498d3334c8c0d77fcade0d65df343190416a4cb862059a8f0c883cd6a2cade3d248332de88310e0c38207483c9430d0c64305a87080839d6a0c6321c45a6b1468c0d20ccac22d78ba518bc83218b5a6306180ea6775a532738bad691c8da401d00668fd0be3f44f6f2b78f6d402d0b24025a131ab8711682d00642f8ee1579ce2637790a72e0880e39650a340190be3c14f9b2828f7740290b23bc83a13dbc3e20c283593d3cdde2e08c7e3038e223498e553d2c3120d64f134148f113ccde1e0e84eef42f8eed3c8c3a239dcf024318ee938acb7a7974c7b3778c7736b8bcb2b08e1119ec3820f3443b0208439191cc7a31d8a8d18bce2637d8e59036c41e31e80d9111c8a269a801268f840a698867a111852a14b855e1569a526a299f6336815e1f49a1201e867609c86462f2843e3c690b63db862e3589e666a44bcb698801268f84461579a8a14b9a5214a8cda3048d152eecc2e34547d302581b5111c446698801268f84c239c8bc9111c8a21119a691d8c15e06946fb3d390ba3d8860519eda620049a3e1309a622289a6a19e99f60049a3e1568e2a6988f226a088a269a876269486fa16f9a0a19e99f6081801268f855a3e7467b3c89a822289a6a1d89a521088752698801268f9e6e6a2855e19e8f1e42e8f6219185fd19eda620049a3e1309a620049a3e3c89a82))) (q (q (ReplayFast.packedGroup 6 0x2a357d3861897951dd4762aa97d1861c5de25d6183311859e11a616f5fb87fa5775fb721e8a057cccd864d75eb7072956d7a9d3b239993a52eac9c22ea5bb320185021ea59ff361947955ddeb63d8556f6a599fe0869bb14c6d6ba4c6940d4d2c8021f586327cc53433bb83a54c6d3420fc84024c694d94d1dea60ce531b4d1956e4c6957e2a7a16e0db829e2d593525b08d865a0934a7e68f063bba1820e7534b1fda1525a6531b2a7829e6a18d7a3298caa57a934a4c6957a55d80e626a9a454d2ca9e0a78b560bc96924d29a0955bdfb6861a17e55b61870a78b560db968e83c8f063bb839e4d4a18306196a54d1d3465b1a13b37d881a55ccd3e398534755c96c22b393465b142eb3c0a1210b8c2ea00982e17fec9ae061906d502de5683c53435369342503940a5afa13a5af829e2d58ca65a89ffa4d483ea55fa1860db82f21fa83ba3c28caa8605ffb03a905a26c9ff9861c29e2d5957e0db82f221487b60e88caa3bca18357a8ee603c833985fc72e85eccaa57a617732996a14d0d40e50294da2d593425af96c62da8df618b881a3968e625a68e1634e83725aca1762e389925a961772d589e24108fae23f96a54d0d3427edd5725b053435af94da50293421019fb65b161731f588514d0c1fe0fa934255f829e2d596c65a395e65a6a0823c18f0a7959e2e3b990423298a060ce8b8e23196a185bc36e0a78b56282908a40087b67959fd77f5885185ac64218c8dc581ac02204a5a872b39ef55a4c2f20db8a9e0a78b566828a0a40090127958efe6a183b5428c3ba4288a094d1ca9e0a78b565798dde4d1a06a38455731cd968d4d1d002795934655fa0825a3534755c96864d1836e0bc83b60729691859c16a01561632008851857c1f6261615b1ed8851855c7ee42361531f5a125853cb0e2e7614b20488517fedffa412614721c8b3d84fe13e5af61433138db584fd6c684ece665b061372038d3e783613326b96a584bc7ea214612b0bb8711849c80621461232d18b8d847cd3a25d56938209692846c8223528e61845de5682061132a283d9843ce5a3989f7a3888e1e3188c32303610b2998a622009a81841c09a11a448b12284e1840de565ad60ff3338c0d40bd02e3b6888181fc1ca81f896183ec1ca08a606f07283b55adc37681b53430bd82f24d083ea55b540b50294062aa96b5502ca9e2a494093f2cfca3cb60f721e82aa41d60f30db9df583bc36e0ee60eb22e8a8d839c1ca8054937280a00224d60e32d49e1a8008a01837c18621e9ae9836cfae3f860d73ba9e563fba08782183b52facbea36e60d30c48361833c8b225d60cb0db83a1831c8fe3eb60c3027889582fca8a0d660bb07283bd07cc8aa7a441ef07b81f201560b73c08b8d82cc11e0d460af3778e5582ac11e0d8490b2978a860d7401b2428019328cca230360a73148ead828c9ae2e35e4f1b39e4e1b7609f2a28361826cffa41360970c28361823e08e2826093281a08f78ba08b4118b8d821ca4a25760831fb83767f7607f2bf83b5431caba431607b2b289ce2eb60773bb839d81cca82261603b061a039691c87a2d49a46281606f1fd9f9981acd7a28260670278899818c2f2072833a3b9a01d817c15606b605b2a283cd7bac8aa0729eea8075a0b6828a097bacfb223548db23688d627f9ee9815caca2e960532348fb280750930bc81ca424604f20ea041812c12a811c0360b660433898e5980fcffa3c35f6b35e9f6980ecb5a3bb8fe60e78afe24b603702581a57b6c83e7b660332948fda235602f303a02b2438d2a25d602701082d9808cbea36d50074018a01807cf0a3fd9091806df1239549733388972245601722a895d804c092225600f05581b542bc32642b600b0bc836e0ed600739d83b5800cfea4035fa32d4887a7e88a05432cfde4328e457ffcc4a2265ffb3ec8ee60ce8dcb29288d536fcdca2f68dbd7fdcace2eb4f9f3e79de97fccafe2575fef40188d17fade7a77a5fe728a9ea21b75fe337d8e597f4caca2e75efb30d8899682da0a0ce5edb12187197b3cb5e2ae8b9d7abce062825eab02a8c5211a5e9323f8959797c6b21358715790cb4e7f65e2b18c8709788c4861c250df30d8891431cb5e2e950bf022809228750bb0c990b70338a8d42cc0a228950af0c68055424cb6e7f44f9b2d58f99423cb767a4508b2d59e5d3a2c66a3a244131049ea9420cb8679050772789e2941bcb6a788506726e9ecd417cb7e7be505b2da9ed910ecc2a10e505310390753e5cc1a3e5503f1059ead0efcb760ef4473103847118ac41618a46271058625188c416188447b1038479120c40e1204477103847513dc41213d44ef10484ed13cc41213c44ff10484fd220c86622048872198885222c86622244371028435257cb6e2574a0b2788a09280c9e228043c72dd83c50edcb760ed43c32dd83c1391cb7239149672db8965256cb6e25649632db896110fc40a10f44331028431408d0524084ec74148ec53bed0523be4e7f42b8e7d) (ReplayFast.packedGroup 6 0x29f8a5a4c553335fc8a7e29686b24c5d55e60b4f0360c84422c88b1e2de85966238f02663931658093321eb99861d79619580cb862de95622df964e09393360729892055a2814c5cf02165988e60c84422df8b864c596024cc824e55999c64ce56036638b7e2c88b1e1eb99861d7996e585932a095999e57fc99258453336028a7e2969331557c35e4c953173c0931660c53331ac835e62c93270cd93fd4c5d892055823a11481a9434d0424754f03165983211098c23c090d24c5a14a4c9532f20487194c5d55e4c58b7e0c087fa39983c23c39e563fe90424cb9332594963a095823a62689a632996294cbd5fe4cb98e22d288fe2e38a3225755ff095823a626899a26496263299641557cb7e2e0965a4cf825608e994e59253172df8b865579316095823a65395594c9cb7e4c99602095823a57f994f2649899434c4426734f0363085961678442106994e3c0960e43499cd848ca7a2969661673cb7a59950d30dd87f60ef8f164348e1a2c78b1a29e8a5a852960a3758e663918d1a33c91e259b96633848c7e798560f2e09671475ca928484f0316584422df8b222c78b822de8b0629691d659a965a58889a21eb87aa18c86b21ad87ea5838a220c08f0259851d71108b7a59985961678442115841a2c88b1e2c68a7a29f99ce1fa87fa1ea91d657d87121c6863a1268c0e8a2cd2e33c59cf5878b7e2c88b1e2c18a5a1eb86321ac86b62889656582965e26883023c0ca928488f020f0594f1109ec5630d88e60c8442653824e63099ce7b1cb8655959cf2df99c7072965565bcb7e2e195520729615630c59616798c1653d88e0538596167852a65381fe89b85fa2f08cc23318f663d799c26738f3a7a59e5a13b993a1d685d6671594f623814e165859e110852a630820e6088cc27b184f5630c14e14a8b222c7a26e17e9bb22f08cc23318f664ca99c23ce875a79698c267158df0839339623d83211098d2637996e601994e623820e0fd9339653cb7e29e8a7e2e18a5a08e815607e80d2647835e1ac994e1c5a2871ba960965bc442114824e06aa25200c988e04b88ee65b8216638628303081f9638cb7e2de93364cc89924cb58df1108b7e2de8b86101825665b9666595899259158d365198cb160984d630d9ce175993960cc52a60c8582167859663098de63498ca33085fe3d78f627a5901e13c875e63386b66388c1633f627f01c843174bc6821a29d2d89ecad62b7813189dc06677a62730518cc689bc60255d84f589ac6027bbdeee11e41e320781e1899c8aa266895d898cad20ff8359078c3ea078625f07d882d896ca8a39585d6396625735b864d894c08608da1fd893c68a1999cf5892c68a1999d15891c8ea80460fb265a0f924dca9624d416709f8166015624328c8a4a2e38f020ee623f6d49cfa15d9db5024c09230d88ea226507f160907d88ec08a04c62371b78282195623300880420b7622f00780360b7622b012802e06d62270d28125888cc46118608f2a4a08d540c3e20f342eb2a482e94ddc7be3e642330618231117cc4e11752ff4bf818e06093754bfd2fe06295014d0d3423c1621f081822282d83b5886de1e0e9608b3bba08974ddcf274d853a74362176c69d3615a9d0d737dcde8859da214b9d15885c53a1519cf5746c0420b95cdf75f9d621579cdd70fdc3e74686926ff5c3f1a3868a70f620f8839b0214b9b4d884ca9a1c3620f150853673d620b6cc9d621569cdd0ebcc4611743ab2d6818e0ea439b0e68aee0eb62072588aeb2ba8b8d37ccdf27b06203027a1ff05581a987ec15e06a61f70288a2987cc0a202a8a1d2bccf0e3fe8f0a2dd81ca22a8fde2bc895d81de0763c161ef3c181862d6a07587acc3e36e61e70e18405860cd3e3988e5e2988df22c48a1e2888c4a7b05e3f06189aa08a5cbb260897e2a18b360f643d3025809e287431f0c583d60f4831e78f50a77c48e61045c1d60778055043c1160438055351c09a86046973968d46397467738990a519cc55e739466f1a5866e19d867271a46976f89cba1a59c65878dfba1da43170df83160f361df1fa88593f2cfca22061db275826d875c80a0f461d3063906d873ca922d38f067958eee78b90420e78a062488b8d7fac60e3079fea3d961cb02181a9871c5021e761c32cc8e5d078c1e20f4544b2a68aae51261bf20781e20f561bb86e8ba62988a6677c61bb2c58b12209a05a2098e5986dc7be5cb61b32b289d22eb60332db88aa80c5be70db9f9924dcb5221e893519bdbe619b9bd551cc8aa51c61af6da854275e61ab79e8ea9869d78e3999785868c7f21fe95ad865e196869a1a2759856e6cb61a714b855a1559b35868c53e1509b51865e19673e9afe1529cd9865e1966be8562738619f14b855e1559d89866c53e1519db5865c53614c9b05864c52e1569b49863ddbe6da854a75e618b0289733313846931acaa631a57275c98e665cc61870298ead818c1ea09a50cb22a90c951cc0ea8184c6b2a68ab651c4c6731a8c66)) (q (ReplayFast.packedGroup 6 0x2de932a24a83965479522315ce6654a4507024848312d84ce5ff401700187e25de8456106852a1968b1e29e8b06296982627e90862868a2235d886a0b48016214850612087cf12d9939141cb1e2c685ba1758cf231b8c0d120d5fe30584a613384b664997fe35888ea36481364d381fe3da8605005ca5a2c18a1a21a8a7a2c78d7628889fa1f880065fc8b226ec852a19699ae66999863058d626048d926649096005850e3e987ce1d79946142850616e8c0e7d2992231580b21ba8481609c7e25de88521fa96120018b1e2c887e26ec8b65608e1a65e2581f39995dd2d9cb7e2d98b822de8b861cc978a5fb95de5f897ca5f6a0823868dd60dd83022d18a922788f063c2901a3f7893e890581709581a9604cb822e198125cb978e1fe95b1604cb822e198125d887ee57858131fd87f256857f3129998e13384b6604962a64b577b1f8a1495d2d2d639992bd596cb1e2c6a289594c4b664c564f353964217a964b31b84a1590c0ca03085e958fcd4e17a563b58e98f612b992158ec4b613098e558acc6e03284a1589ccc213d5623552954e3999541586c4b662956177a993ad584cb822de960f5d69756399976157fc4b664f55a709088611bed7f2609980608186fa5b7532b12d983d3dcd66e3999665285c0b603d45137808e45001c7e2001817a14485a6110841a16c8d0e4ca44ef661875e3ed84ed144c00614a865a1418f72569844257f85c616e85ca14498f6624992228599a957fd9922df8b86641a27e3c78f6260785fa62581fe08681fa0309815144c5c616e85ca14495fe17f98e63d99e7a89f4513645989e89f851260755ff17f8f6679e8f3a89f8bc262155a714295a552ac6ea52a555302f9551569c4224cacb822de96664ca9671421cb0629686b21ad8a213dcc7ea39ec7e22144d8f07f8405285e27e3a48bc11c7c0ba3c040071f880051a6c0ba11f438f2df8b860558a15001c52a1c7838e1a6865a00185fd304cf2e1e58cfd285c2368a04007102852a3d98f5e79e9e9610e843210d8006019807a3048bb63098c1e421859213d996662b9982285a1851a6c38e1c7852a196869a3638e7210c4d8f309988230a986e019807a5fc8d8e60b469b1968e7210d438f1a6871e14a865a663999239e99460e38f1a1439e9656999aa17585de6488f7262455a733196de13d989200285d23c0992139ec69a664984e1c7852a19685926698c1e10d8f1a14385c616e85ca624992266a8bc302f8f011a6c69a1c7852a196984e16499a630784363c6850e2f099221bc847611c8c5e02f99aa17398912f0c52a19685926698c1e10d8f2e1e585c266a852a2ef469b1c7852a196998e651875a0e38f1a1439e9639e99aa13c84ee2f0800a053847a62485da648438f1028a7629e8a7e296843a10c869a665807a66b838e62c508760898b667499ca363ca16891471f1c7983a36390866458d4e1f885a9421d8ee14a8cc61f8990216a98f657f99065698cc62df8b8605585d26398c5e58381fe07e80b2421560f89b85fa0029eed57fcd1a2df8b861fa8e7a17b85e67a581560348f5e07e81fe17e55a7621814e89b821635599093c0cc5e11e4d8f1c7983a14a859264498f63c08d8e63985c216e99163909905363d5fe62195a62ec8bc2363560331795a557fc15e2df8b86173991631785fe3d98f3a11e80b202e81fa08d97f9569c0be421def211e4f031c7983a63d8592644858a057852a29e8b8229f8b861408f02421991617285c264198e61c686f2569508714a8cbe42198e64ccc5ba2144f0363d991260e815e2df8b824cc977a58895fe6458cbe42198e616f9886072894e62e8f024df50872df8b8642155ff2df8b825de85ce170988607298ba4df955f09384e14ccd91260e8b7e29e8b8229f960e4cc991617285ce170990662198e61fb80be11c850e3d785fa072871a5d253330578b7e2e18cbe4cc98e6421cc5e347908640c8f3a3d7847a18080b202f81fe07e98854cccb7e2e085ba16f848664198861fb974a62e81ca25393723c0c256642471f110960e14a84423c08582632858661e871e7b18a7629e8a7e29687f661985c616e85ca60a983e61f80be317847a32f8f4689a903a0728d211c7cf021108b7a1c78502586471f3c098ca1609832110852a140871d4cace66478a12259b471f55795fe4cc95fe5fc871e07f824a60a80b64ca85ba172983e61f9553317a2694cacb825888b865548a7a29f986a1fe871257d471f2e096222e1955229e8a7e4ca820e60a85be171871e61a87fa57d55ff2df8b86096932a65b982a05aa281557cb7e58595fe61c53170db8b4e0e74f033c087e26179316611983214a8a7629e8b7a29f8b86296955e10181fe090984e60a814e89b85fa2f08cc63d98f5e61f8f3a7a59e5a13b983e1d685d6619555f11098323c087e20fd955e61c8d5616c555f2df98e255789a226b9639557cb7e2de964e265963d4c5c7e23c098461108b222c7985e4c586b21eb98521d7961d4c5d7f2) (ReplayFast.packedGroup 6 0xd8586f76b9dbe27f9c2961addae76c891e76d5867030808604b517b2788b52406500745e917e01548cf45a9166015410740188cd040c1020008105617c31282a51a31b786ce35b8655467d19e4688055614d1c24718055613cd427914ba337d8dea1934b372718ba22978a6625e8b360f258472d49fb560fcb5a7e258332a59a4560bca967e8582b022a225609cb4682358131a49d2d603c52e866547731a9475279cb4e832427727982755fccb825fc55030c29501512cab6512580b0faa1bd419cace7de443b2e09065102c40a10e4f9701d8f95601ca922d1a09125cc30a25c534f2ae934d5ffc3f286e57fb1b2a189244c312898444f18c844e1128911487c3fe43149730f8921d1e6c9ea1e6495b26688aa256416f2cf816e25c43df0f7830a0d883827c857f723fa2655fcc9ee21b8ade3778a8d5deca621c5572b5ca92295d7cbee2f795fe32d572b36192b15c9caba2d78a195a1c7e2218565306390f9593c86a3008bde2b18a1e28682d236e563b38c8b3d58adc3e1989c1157fc9d657f561b0a79abd584e102400478f1e38b3d24dc9aa24d50a32d590a14a3c7f682e527b4a3899226992794a3d28e266927157fc86a21b81222b688f5567c9ca21c886e847553b2d1a21a475552b0dd82e9542c37242254ff2b08a1d53ccade27b886e37983122a354ef0c29dfd528c7be0dc83a1523de427879f410bac2ea0ee50a30aa836e428543b0ca8a8d4dfcade7de53732018859244c70a12384920e287a738b87a5076c1da24489794d3cb5e287532b121882a1c64ca33238ca1422ca9e4224cdf3188cde30350872b38dde8434a170838a1541fc7fa1fd96852c6d07e2c6995615598ed2c6c5322c6507f66398f614f99453edc80679b4fa70278c423ab4f7334d8d2e3034d77057907d31cd37e1fb93712d9cf7259c4b2333c8c0d2c7c4221498bfa0154b1b14b99012c1c02a06d4a7b026a22129dcc3a0268461296ca5a611854661e4a5b150857665d47cf60e98ee15499111d6c6c638446fb0dd9f9913ccc3a13784830238461104c4da58a419314da271005cc721284007104841a29e8a5a00580061298b1e2c68e7a204848231b85ba17584a200f81921678cf27988e11064c19212080061298e7a2048c6e12880ca17485d616e852a13386f9064c48200184a639e881231b84a2032803e17485d616e87e25fc8412115841a005852a29e8a5a602994666a989205396de3d48f564279e8e13c859e613820201781920e598b21b28e1113cce021968b1e2c699a633c9e6230399ae3578c16362448313c992200184821f88e7a20497f210480162df8a7a2de8a5a2188e1236b86b61b2a24666186ea1f38a761d6825a2774a77104801629e8a5a38486b666186ea00187e25fc8b1e2c89bb205e98d21d7972d1f3cca6005475b667999a62c984e0e5892253a44f300184821f88e7a2048412114801612984f21618d4e59396422188242141cca604b44f300187ce12087e210484521068a7a296801612988623848dae891965232984f21418d52096812e00f9642142a121141c4b664d44f32df8b7a24797ae5ed899a5e44483120980a12f9921104c7e200184a610440171f880061298016104d63a31b841203284ef85284a1104c41263d84ca602441313384c25fe438f23b812d005c38e005859e16180061f8977a129852a13384121d68851104c4ee0e380161678006586932a001838e12087e25de97f200584a616184ce12d8506196a12e10483961d784f242186b657fa24659489fe53b873254e475b35385d259386fb1be97f5141d80658a991d13bc0060e384b6133801616187e25de97f21ac84ee1cca12e2c78b221f89bb200184a62e08b7a14184f21d7972513bc6b2001838e12d84ce00585861f8977a5fc8b1e2c89bb21298b822e184ee5ca959e5d787f6141875e13c44ef1ac80060e384b6133801616187e25de97f22c78b226ec8b822e1872e13b87ea1b9a1a2213980e0d2948d13bc0062c78b221f89bb2129850613c875e13b44f366d980e13c9925141d95e601991e13cc5d259344ef001872e50e82d22d9438f005859e16180061f8977a5fc852a196994661381460e386b213b438f005859e613858665180061f8977a5fc8b1e2c89bb219698b210483961d6875e66190861ad99ae3818b6653d401700187e25de97f22c78b226ec852a1968b822de80161ad86ca0e399a666198b213c99466348396141873253c8e6653f45072e194a253d950a1fb86ea66485ba64844f3330875e3ed84f10e3c0160e3850629d965a31b886a11584521068c0e3688ead29dc38e1f89331141c38e1f885064cc85b1141c006115977a00586ca0e38a5a2c18a1e129858214180ca80884a1141c0061f884565de80161b28b220e38a5a2c18a1e2c79bb21298a7631b84a232d80d223d8d523e985ed0e3c0161b280061f8977a5fc8b06296961a1418a1e35d84822c78b226ec85820e385e23e9c7ea2d9961135dd6521f38b82)))) (q (q (q (ReplayFast.packedGroup 6 0x66985b2116416777c8a620d8835a030808a0596313023846730e84658c3c3e2217630b82c811e3e884e18b3c9f627a82e5844ce665c75bb30f89bb17c8d8861c4464b35b86496ecc81621743830c283820f2826a0df9f21584c3760c087ee0f14dcb35085ed1e7c6ca6ec456f7d782aa4048efe0e6452315ba2cd05bc16e844449328e8dc9123ca9e2d58e065848a09113c80211386321e7870a1b386d2124848e7d28db23688522303444f200844d8c1ccea149552b0c0952988fc81621554ff37194fe36e4143050819515be30615b85561569b8515be3066d8856e88f630715c85761579b518b3e3068b39afe15ea23d8b3c5668b363077419b121589d258c0c64683a62ff0a6908d8bec30a0f89e318bdcb6e2d2a0c58bcc9ea27c8dc5254ca3e25490192cdc1e62cd83ee2c38b1625e8a860f262ef2bd83c50f0d0420f062eb00980221df857e1498bf619462e70aa87c66af53770dc9375850c9da7fd41d3074837e0f7585f0fd985d61ee1421b54c9f0a7908d322c31237998792bbcc9e3229ec10f0c3c20ef8a3a2bb62bb3fb9e568ae62071ab8dc528ccf0e8818ffa28c896581fc1ca7958fee7bf87ea3988d1a81f4b370fb8b357d6c8227d658472a59845619c23661948db2ac88d9113c41a1134af32678af183dca9683d5a0b2a79a0968fc98e68f62e33779e4581ce07239862df12183192bacaa226c81ca2ba62db35b8dc5434c9a28b590d1889c1ca88989612bac8aa2ba62d72689efd8b4cd3e82b62cf15a9b056f1c7761c65aa36a8821a6f15ff327d89f21935eff3fb9e560728a4b0f083be2929ff126fc82a1269efd076c9be0764c833258c818b2c09a82f449f20a848604584e21c285e21908c3a1274c833208c0d851c9ee85162c726696b1850e1421b362c37799d9214e9dbd42ed0ba04b58cb10998c98afce66524449b12685f18aec1ca81fe07e29289652bacf0e7958ffa4108aea25762b72688b4a2e390427958fee82160a32d2a0a12bbcaee2e362b35cba2af37d881a398608723f81ca82162ab03a8229881cf0e7958ffa410a2058a9c93e406611f272a11d8a8c8b2413629f1f183a98a6c36e7f75e0378083c58a5c7b6279609f298a09d282c29e282425f05e825d8a4c7c28664a2b2888a2a2af9ea18a3c0a20b9628b03888d58a0c57672b503b1388c9a11a489f314889d3d1d03a3d1627327d8b3d097c25e09b81be262895d1f7c6321f7505f12e871d413c1ea350905d3f6cfda413626f22a898e234626b17985ee899c0d212862633108c3e286623702582dd889cffe3c583b5888c81a2174a032468a017eedfba1db61db0308055871c9d623d61bf0bc830250d61bb54f951621e95257e8d76a7e8976d868d3a24e1887a4e4619b2d6818e0e9618b042819e099528f0dd928d861ceee848c1820e947df20a87de8715eef21e9eee07c61030f481a9839cb9a34e89c22c38b1225d8a8239541f326381f138ac9d238a581b287981a2885fe321d9fe1835c1ca23fa0d60e95eef7bb8a01832c87a280ca9a2d48a01823c1ca23fa08d82fc5821d860bb35089c225f60932709ecd7f9cd4225f489b7a89fe6226608f0f0a03e808491733b8915818c9967865fff0389ffd808c996257601b26a88fe83950632ae90617ffcaca22c89b623d5fe731085a908bceb608b58b312198b17f8c28a4d35fb72ae83d26725fa321e977d2eac4861384b9b34e89c22ea8b9a2e7484312188417e2cb7623f81ca26598b60ed8a3e4068f057bec8fe45e5eef3fe900d7a4c8fe3fb8fae28f9e917b1cbe23018db97a9c09a6514beb2f48be97a3cbde3008db958ecc022fe887258e5e5b1cc96d1791c82255c5d37048a1d974bc0aa8295bf33f790256ecc0a21195a47028994d68ac4421b759d388d86d1673c28219459cb2ae90627ff934d239c8e642f8899671ccda14959b7106842216959af11085b566ac8e27be59a73118465667ca622998711666cd6a38c53632f58bf636e4c7331c87f61fe9361665c0c204959932069fe1660cbd62fd8db557bdbf20cd9a294fed5ee508873e4fe431b1c2871a0c6865165dc2f281b596f8929c0a1c1c66270e47031c187022a3596712185e1657cd6e638594f3118469651cc4e11955ef1d0874657b593f30f8db5649cd3a649593b35081ea25f59372df88b21e6593326a88aa62d592710e8b322438c9680659232039e0d647d9fe509584f26e984d645c81a214590b3e2876d641c80e2155903206885563bc80e21441db22c81d9639c0ca04b58e33138db9634ca222af9fe5632c41a1b3449f146851612758c32988a664ca58b723f81ca0eda03e25758b320a9e29210cd3e21085f162bdd066039d75629c442138589f1498bd611a589b21b89ee2a3419f06781a201543572b182c20d5589774d9896157852e7665897772854675e58936da89fe6ad588f2958a720d65887298a0bd620c9ca818587f6b29aaa1579ab561ec426107871561cca6e27c86521c5577b0c4977a) (ReplayFast.packedGroup 6 0x6f680620cd80fe3a5919672186a63a2519709c91956bdd39a717852a3148fa23a2dc8a1599c813a0c6be1b09bda7268e821b09c9a27f86a63a29c856b6c52a4e69c5e72085667229ada6b9cc3a3e85adb4e69c5e6b69a166f69ae67a89c8d6bbcc3a8415ae7018852a4e69c5e33da34e8d2809a7208566722a3527268c1630e846a19686a60cd82ba7215adb4e69c5e5bcc52a13c539b1578546720532b00c81a54c2c6e21954f9727f80763a28f953d4cbf63714a67299818a06392d9299d2ee06093c913fd36234542b72998182062952101be35a0ad8f523f0806e02384fe14d9a16086930e3b5c18e4e44a674e3818e4c244ff8d682b63f08f528d58c4614a84fe6bd86c2117a36234544ff8d682b63f08f5201b808e67780aa6ba852a8d58c463e89aa635e89fe3b58a664e8822613f4a670eb8d7a3118fa202a802687d8a262c48b161f98a622998d162fd939a6b8932a193539b18488061ec4fc33f09ada14b9ad53f0c55a14d9c5d3d4cf5215885367224f536b985326b6406f14aa3563118462653a35a8d4806e79c8ed76bd86a66b88c4614a8fa26a99aea01f89fe3088e8a41e8e823459af66ba9aa627f8cce3358ed64d38a262978d5625d9aee26a898e26993993b5d3a226a84ff3559aed01be35614a994e3118fa28d484620ad85367269bda01b89fa27fa0a501bc2b614d86a6721a356311852a3e89bda726806e32b9ea27238c223a2907a2488d5672442b78d6a35614a9c826b7854271882b67a88cae7a042b714a854a72885427188c463e89bde01b8d168d99cb63339cb232e8be672a89fe13f93a2060818a41e8fc23b582b61a496f10adc65a1a982b609c9c9d13fdcb672a8c221509c621529ca214a8c463e89bde27f806e0518a262af8ac213f994e1a99c9e3a2907a062818e381930913fcc4613f844a32d44ff0239a1a0eb87e6129875213f8f523ce871e1359c798d9c6c2117a36332a93618d7cbf6345635b14a81b18d5c52a8d381b28d263531b09731829e0a6723634f8d3856a1549c818d3dc9614d9cad8d2dade6bc853a6b6508307b90818d1de8228959070ff99058d0c3fe2174a4b3fc8f0629261c3870984587dc0aa87d425f22a88fe0979e198cfc82221743c70c08dd61fe83c58cec29e28161c34008fee07c60fb1009e49282cb562826073352a1c281c4eb70618b363ada0f98cdc08604aa33300c81a98cbcb560a7839d8cacace0fc8bad818cb5a061a061074cade07460c30fe8ead730c8be21e89aa6bba0c273062bf8af9f7d7e1c5f67e160d70db8186265a0d58c9cb363ba59071f59905843c8222b7a10d8c8c56a69d5fd70db9fd51e7cc4e1e7631b109841e1c262fb2f1847d002cc5e33180098bbcde62b78e1230ca2d90afc3060af9dfd8afd886827828a0389831213c80221362530808339879c66277461d7875958d2bccdd20c087ee2ab81ca0dd83c72bc83c5878c616878572b5ca92d1875d5de36195d1871dade0809a1942dc30e42d609b8269c6185ac552736609b72085426b75f334eb9f324e85e07107842217a5a533798c7542ec18668f4b0b781831277f808a3798ad22dea1427928caa6948b0a42e5a8307c8aa22d29a81603e09a867980e759609b73e9d2614e9ce1821ca9e0bca2fe7f4c686428534383c81824d05f7330c937d7dbcb567dc5e3335492b578ac77e1945df30fca1d55d7caae2678fb27e04dab37987111e9c8025d7831278a863284287d67bd885636aa1e631b87a574dda8a781808a0b95c7f37988020c487122b79ef630ca1690f5c822214416720983e20c2950205983d56a0e09a2e3577b2dd8ff63ff8fde3c5a2ed5d7cde66a052b73d38e1e82b50bf2d790be672502f219902d492c80614952433778e612c8c9ee27c8b262ca8b213abcad22eb48eb23a8ead056c1a605683c9486c032008812d46fdca212a9c7d3d5e2be5224eb300c80220494c2776b9d1e12a9d4d1a8cc261a8807a10f41cf05396de0738eb23d551971ba9df1461c4ae10f400b11e800a13d5167880a25223d515f2ce83d93abcc3632d49d32749fd10e0cb4a26b9fd9079c1e627283810f7cd42356437f0c283620f782460df83c938ac3fe7cb4b373fb9e560dba085271c9c62cd4d931658a750aec27227f8d620ac82ba36442af09c82ad2fccc323828db92a1c90e261466f09f83910d5c3f6217419f32b83560fd975e19b83060c3819e74d466f0fd9f290d5c3560fd8be200a8eae0488ada78c8a8687143570fd81220d584261079d367db817a06f8e2a78c83528be977a0bb828a0b4866e2fc91c2801872a4594bf3465a006457466f3018bfe1068bf22f88426492921a46f91860db83022d383b68018f060a28eee19b87b60e94e2b0fd81220d58e2a4ad841e10983525de82d2490872a484435757f835545ad16e45a87ee45443570fd81220d5a31a067830e7ca631f2d697b5801c36e80193158c6c3f674d63171f688617d9c3f67d95df314384fa1a68bc618a435b)) (q (ReplayFast.packedGroup 6 0xb888561f586c66a1907d2e6caea7b38b5e7c389c25a748e707f81b20cb8aea2b38b9a6a99ac62e5931a4d3906231288e6676820e6ad4b9b2ba8ace0a68b9a7b3906236b89c259e4b9b0a7832e2ba931a2e696965a2934a2e956830618eee60f9f3e8cb87b60a2829a2ba96ba5a08b5e36b98d128fcb5a0db8b7223f899662da06e8898a3e3c18e3a4064fff3298ffd500c36e8c99f3d3ffd6a207f8ffe06c94da0619401227caea2279ff5500caea50083fe4879ff647a9aea270887a5ab54032ba940227096bf7b3931a7fd54c72ba94c32709ff53ffe01a3ff8f163fc8eee3fd81ca22a82ba4a394c20db983e0ef87b684b54c32ba82ba2dc93ba531921e71f94d653089e22a594df37583023f754cf2ac9ee147dc4024d451ef0ffa33d47adaf68048351456c1866a551572ac80ea7ba4f4f2d59f4d0aed1ea47b8aea4198ace30c8b7a456915632982ba32a8f4e7e994ce53294d257a845e27c898e60c403b00e804607e9e0547bd4de47ad6a65b18aea0ae8aea41996b25af8ca65a8898e47d8c7a36791ee47a8f4d47dcaea2b38caa57a906630c8b7a8bc845e47e91f660ccc7e3779ec278c9cd28968e873a1a3015afd6b22ba906635e8b5a85d81072a5887a26388aa041569b0db90895a3c05200b82da67240a77b390625c980a666a565b0db89e639d83b9502de1e60f53170db818683c8f063bb93161a0983d0d9c3661ec532f42a87152bacaea5af4edf14785e933cc8062174c9f204885d2bacc9e3b7a13e5b19a0a6849c922ba8ade31f96a247d91fa33c968e12884120c383620fd94da4d48b4e5024cf33548d563248ade31f83123799ef620484961c4885235b86ae303a2f21f98e2e1df85ee5968cf225ba3012badc925a8969a4d48aea5368b4e502968e0c48de64cb4aeb5a89c925a6935221787ea57a96a203b898a7ef957e5a98b4a41690424129e563ec94da124a0ed0f0c1ca2baa2d60f0569b26283f6218885e5a9969a7dfa2be62196ba0b498315a6c9ca5ac83f621791fa47d8ade0df957e2188aa235487ea1ed83f626288065a68e1a0dd9a160d480e20919f8217a8fce1399909724cc7e5a895ea72493520fd9e2a218885e751a04a8169cd1812c3f6204a049816c6c2117604b12885d2042826978ad6a226996a5751c86247d91fa2b79f7e7bd8c7e2a08dda621a09e3248c0e3e8841280aa2c67345c935a895ea2b789b203b9d467bd9c9257a9cd21048445751d5ea5a880ee26c81fe47d91fa3248e0a724844673484121258312204812e1c488520098d6e1ab9e2a5368f722d385ee41681be5a990563b09e3d734dd4674084b67345d4712b84c27515c9313c8011684cc9e329a13d682cc9e32aa13d60cc8061f9540b0f8905a536957e50290413b7cc9e5af940e84fa04a5b196823b7a17e5a34edf2aa8de63298c765a896ba2d19a0a684957e60c8edd684c0f285e5a0b3798c764c688160c8a23e6849c913b7c2f2682833a35e8ede7bd9e5684296b65a65e9b7a68339812cc9e503a13e32a873a57a5fbf207885d724cde62058bca7245a6b69a85ed79cc8162145cb70fa885d727c08a8125c9b1fda2fd723c3f62184c9f5af8c9e72358330a794d9327c9fa72d931a327983255f4c9f327935284e9c9a5a34c9f27e9cb64c6940e2d19c9e21887ea20987b655f8c9e5365cb784e968e47d91fa059957e726935272cc3f68cf5c9b72683021fb837684c82e9727c85e0d59319724d31a2175c8f84e96ba47d91fa5a39c9255f81667279c8e5035cab2c49f59727d6825a391f647e81661c9940d724e33e53696be5a383022d396ba47d91fa7249c9e31e82d25b08aa60fd935272a9042795a0ee1faa18172ae1322e35c9f5ae968e7248ac647d91fa5a09fbe1ca96c1724dc92726e1365a65c935af940e5368b4e5aea0823c18eee7d09682723cc7a1cd96c1722c3f682a5c8736b82d9720c03e014832a6265c7b0ed904228e8b8d71dc3f68885c5f377a10d6f6c87a68f5af702988950fec3fa8505a1b81e9f0e2d7931960cc8267d6813a2cea05959fcf12820539b01280520e4a1453b2c9ba8334e8b03c829e60c4b9b0a68b993a0cb563274c532d6a0d52e6c29e59f489f27096b10aecb9a34e8b1282b42b32d28b8d03fc98a35640634e68e8214e806271840ab30da065018c2ba3a0853a72a8e8a3a0853a14a8c5202a9e823e8846a129865a1a99bde727827213784d66869c7a0cd806246580ba3a58eca03f82b222f89fa2275aef02a99a90aece8214e939a0ae9c616b6c02619442bb6b68e8a3a0855214e8cf68d2852a30e8fa201a8c1a026a1068d4865a1a99bde72d9c9e0cd82b96b6ce8214e9ada5bc9a196b6d39a3a0853a7185a171b187e53a2ce8214e854e7284e833a2939a7179a167238c1a6b688be3a08cf614aa34e6bba3493a0ce821af807e6f65a174e69c5e14a9af613c9a156bdd39a717852a7a09af61359c756bdd39a71780aa14a8c5211a865a7a084a66b688be02e9af6) (ReplayFast.packedGroup 6 0x8bd0ee0fe92464a8802e014804a00f81fa467822e1fda2e2495422f07289a26efa2d612f84b608b43c304883fa4a8802e014804a00f87ea204924643b89a2256830a329919e0f09235256c12220490ee0fe92461fa92a200b8052012803e5fc9256386923a250881e46749432d288fe2688b6e0dd81ca292a2b628b9019048c1220fd8c9e49446ef82da0ed048c3f6217886a04886ee32a894224492b1250c942208922d250c8221c891e51bbc6ee57f92851bbc3fa60c8ec646392a22a8899a2078afa82da0f1048c1220dc918d048cec61fa83fa60c86ee386989a04880e227e83f600b80525a589420b9928621886c68af9299250ca9227883f64a89dfe0bb895a25094ed626c3f62b7a0960d882ee2568afb00b8052012803e614495b5a582e91bbc6ee4b589fa00b80520fd83520b9937e1b188611bbd2a23b181221bba2e24a246ef1fa86ee0bb83025fc881e47246ef26680e22a489e20fd949680c8fce3fb88621ed86ee2be8e162568d1a82b969d1bbcf8a1bb87693b1c3fa4af494337588aa2dba0323b18fde43390262508e4560cd8324af54ef0fd835253b812246a58332d3918d5acc3760dc91510fed29a5ac83fa4a896b20ff8e2a2c5982e00b8052012803e06a81fa614915b4639106072915960bc81e54056b359e92b25ac802e014804a00f98524a896b22b3929a60b802e014886a012803e5ff94ca60c88ce46487f20fb8ca6439812a45c887a03a881e69f58335ff969e2d489e223f8b6e0dc829e409900a611968960bd1165b1c3f27ef56b34a896b24a656c323f83762db8b5245e96ae3c196b644256bf23f83762db913a438914e45e8f064a356b345296ba014804a0ec87520e488fe0dd8b7a27b96b25a7963a2d096ae44156b30bc83760ec8ace2de8dde5ac9c822c4a2ae2e78d1a262a22644156bb100a1415accace2de8dde6649c815abc2f27e256a7792840244156a310090f95a7ce1a4b556974a8899a5a2cca64a1523f48f90ee3a392395a0d29a0acc9920ac495f03a895d59ec86a00b80524d39c865c954db37994d958acac23799899244cdae3fc484f0ff802e014891221382e555fc7e266b4ff32b18ff155edc3e1999629536cb7a2b39899535c4de8c454d30ff8861532cde62e1832262654c70dba1ee83b54972a89edd503ccbe3078cfe79fa275501d406156854275a54076d5852e6ce54031f0a1214f4c7e20ae53bb2d3948d455c2f2455535306381824e54d1309581b113acd1213a52e308e81b13aeceba08c51f715f86a61df989d3fec5c62144fe708199dd257c8aa21e88fe89b9f8e2574e8f0dc8ab221e81860a79075294cb6e097c98e22a89e22d4887a3a390162948fe63f38ffa09750bb68e84ba733509318487a141fc81a37d8aee3964fff37b86421c44ff30b48a253adc9963ad49333f889313b8ce9289d484f1f5884d2bac9c22eb42bb0ae8aea5a89a1a312c3fe81e42bb2ba82ba3128ee20cb96b282493193b8cc4a2ba83fe5034c4b5368ee25a98aea43188be5038c4a41f91ea07f81863f4c1b26ba4ee35a98aea53682ba5ac90c62708ee24d489c621788621fa87b655f8e825ae4ee307f81b226a9f91234c0ea2ab82f27ba42bb22a82ba2ab8ffe3fc90ba26780ea2348fce3f49e563fb8fe64248ee27ef949681895793b8cee22ba425f89b80e209750bb3fc8aea536935210090c65a996ba26388aa0a7982d3fccff2503907f2ba83fe3ab89da4d45063276a0c13fcd6a63fc828a4188ffe0ae8aae2ba8e2a0ff8b420d494da03890b9418c1fe5a981b223f8ffe22a82ba2ab8aea4ee8b5a061a06268f8fe20388fee806a0223b8820e8714ff32ba8ff241890c641f83f24f4507f4878ae9418d6a63ff82ba2ab90622ba8e2a2d094da5ae8a06800a061418c99e5a988aa60b94053fccffe41896a68068ff23f99e2e818984653550632ba8b5e2678ffe5a9a01a38a8ff280e93b93ffcaea21d8c4a4318b5e7b3934e262828a5a9840238a8ee23ff93ba50092e13ffcaea31290c60ae8ee210088764d3828a7b3898a2ab94724d44ee30fc957d312d6ba21e96a52e9c29e2d58aae7e08fd278b9ead2e6cb562ac9fee8ce489f67da0126e842bb0ae96c22ba83ee2e98c4a2ba9ff626290c632996a653696a24d496ba227940e8af81862e64c4b2ba8ba60f9940d0fbc3ee8504ba72e9832e4c69fbd2e9caea0fc90c52e6cd7a21e8a968384af70c88de67b642bb5b0957e0ae96a50f1c1ca0f142bb0ae8aea2bd8b9a2e983fa4d44ba74c6a1424b84b9b2bd8aea0cb931a85093512bdcaea47d90c5239cdae02942bb0ae8b722ba8ffe0bc88e62e68b5e7b3898a2e981ca7c394ca2ac88aa82398b68078e3e2bd8fdd2e9caea7b389c25344b9b2398ffe0bc832e2ba931a5359ff65318a9e26294d207289ce53280ea22a887a81448e73ff832e2ba88e626296bd239c2ba3ff82f228f81860db96823c18ee25ada0f20eda0ee0ae87ea0bc832e2ba88e60a294ce2e6931a))) (q (q (ReplayFast.packedGroup 6 0xe892722a8927a438cb8a201835685c983245d91324828b8e41090467958eee3ad43a3329927a0e892a13b1c8060d5a17244b92067f690424119e563bb91723adc29a8a59fd50e8cd1a6a09689097d25e49681f32a881f23fb83a104ac1224a8804a00f910604a81fa3ad8d1a4a8825e2be4eb7471926e4a68b4a20185ee85c850248a91fa46387c68354ad74158ec208a412b4b4929a38c8972452880a4a891062688b4a7f690423fb812a494a1721c9922908bccb2049412b2e192a244189a22e2802e00f94ca20b94f22b581be277812a32a844608b91325fd912d393c7da214425f097918d38cc12249b4ba71faa0ed28cc80221748cf0e19df1097cb4e0db89a20728a328ae9c79048c12209792d11c0c40243146c72d39f4d097c25e4af86c64a8918e1c0914a2a996822d3837241090467958eee7d08e6648a92d623387b61f882ba8669299233d916494a08247183ea78d4703441918e1b192a23998b4e2a989a22e39042795914a466948e38c92d6471922a0ae882639e46c746387021b192a272c88ce2d38aa657f8b9239991ca4a29256820899a82d4b930fd8c9d233c6c60c298091c0c25e4af46c709792be1d492a2441895a1c088ce1b1a13a45a48cf1c089a22a98b4e2e3904223391c61fba07e37d9251233ce664b547032688aa64638b4e2e390427bf91c51b1ce6646443fb2099501097c02e012825e0ff8eae27681aa4a68e2a2c583fe4a8804a00f982e07e915a471425f4a8802e014825e100a1b227690c60b7914a4a692b24a1886a263887a714829e463425f09792a22db8ec61b1910e445913244b90e20dc8b5a5ff83f223f914e4318e1a44e89e221e83f91b1cec600b804a06a825e1d492a21c088ce0fc915243a91aa3a386c646d48cf00b803e04a886a014804a43182de233917240190e621e80ea68848cf23393a2698927d233c86a0a79bea6a9887a06190f51c0d17646b927243e83f203a899e4318ba64a4425f2de81221d492a20ec825e1008ec61b18702233939a2d0914a4a682f20dd8b9246791712e4e15a8359105233d14a38588ce4a683762db88fe2e4917a3c1a13a43b48cf44888ce5b08b9345f93a249f80ea3ad48cf45d929e12392911c0c84a1fa84023b187520ec86c6512802e01482de01283920dd8b7a30089ee21b803e233991658e8b422e4870261e972a3939f9a3c18eee78b91d245c91768329005474ca0a7d0920d233cc02512802e01482de1d4865661e972a2338e4f443913a4dd911d233c02e014804a00f8736233923e48d46c701280520e48b7a21a887227b886e00f8aba4d397262d7968e1b1963a214881a0ca8e4d467d932439425f467802e01490c60b7a07a0ec92a221a804a00f825e07e812a7ad90e643890fa43d93a221e91bb0a79be9097d19e81e90c6512802e01482de04887524a88c022f7803e276826e36d8132217881219584de1b683c209791fd467c02e01490c60b781221d48c022f7a22a36d88621ed85961f8865221783c21fa91624478e8248351235af913143be0824488e3243b425f2db8dd20c0929a4ac825e4a14f337619d721559ce93b1c86a00b886e00f8aca32b89ce3b147671d98fad3b1c12623d4d8f4d397fa5c943fb836a06108bc0ea03991d9048c22e04883fa4a88f323b1919e0ae87e221888522078d8d467c9a2452918e466c3722d39e4206087c2886502345280ea4a14f330fe92be4a883fa048822e268922a4529832523918d38cc37665d422f08ba2e24b54a4b2099cb50f0d57a19a9c3d0e8d0420ac422f38c8a4a0f0822e0fe92a260c802e014804a00f8f320e8881e204919d0e8c02e014804a00f9cb65ac91524678de6329885246a87b62669e4252390464668eee31d83a20a791b53ccd0ee43a90e620483223298b860dc885258a90f61ed93a2266829e3cc91d538cc22e29283c24418e32185915138cc3fa4a88e1a2aa8dd61fc98320bd8b6e0dc96967f6904241190c239189524058afa0fa8a7f20798d5292c3c20fe90fe46e86170fa9fbd0f0c22e0fe98325ad9e5641092be5a59fd908bd14a048c95a08b83c20fe81224a8910660c8a4a2be83025ac92be268a24262d92990f0c3d68b883c21ed87525ac83fa60c822e04892a2292969e1858a7e5a18afa820a1e248a4a7f3008bfa38c804a014839221a87e624486c677f8a7e2d8a145185cc021d4969e29287b601496b21b886562db884a47487e248a86161da99b23e490223c488fe82091ad474c75200b8bfa0128526069a3520ae8bef5019cfe73985366c243c37d581222fb884a0f04bef4df969e08b8a4a1ed96b20fe98321d4805230086e21958bee1f8922a185876a7738f921a48efa3c483a282091512fbc752012822e00f812207e86e22fe8bee1498caa12885e1292c7ee1fc91c90f0cade00b803e32a8ca604b836108bccaa0488ade1d4802e300805200f83c2256822e0c48de63299ef61c4812e19486ba0d7422f2fb803e47484a208b495b0f89fbd) (ReplayFast.packedGroup 6 0x6468a72295828a0cd835e11d9962231996a188820e62285da65e907a503997141ec5a23444623231996a09589ea4e8887a4bb442b65084c201e800e646984201c855a10c8f1e3d8842a600821a17e442b31b9942610855a107842a27c89ee13695ea13a85ad11dc9ea027889666a88be040d96a089810102fc5ae0ae407b196868e65f8c328bc400f11b800e01e865a19f866218890fa6548776652407b12b807a00380be1ba994a27c86e227d86561dd99523c78f62650855617f40bf01e8f1a143800e12b847611c8c5e02f997a17798893f1c08a8b3407b01e84ae27a9079003c4ae11b89ea29b8a721c686220038f363c78fc641ecc2a307996265c8fa6610a27e15699413f1c00e3cd8f1e29b8a7211b871a188807b461805a019807a60098aa1a8d17662f400f29b8a7211b871a188995a1bc84ae27a800e13e8f1a1a8847e2ec91860208066658a24660046a327a800202e91866008c2a189e246658462319686627fc9949003d95a1bc84ae11d8622654995a1bc84ae2f18626652862a0038471189d95a3f1997a1bc8a6e29c846e1c684ae27c89f6109864e1aa86ae62a997e35386a265c8f2a3b6847227a80be02e988a600a24645f9962610892a41e462365686f229b8a7211b871a12b8b2e2ca89f227d87b619f87aa195994a1d58622189800e8be517f02189ee27d8156876517727a89f60d282dd45cc9ea27da23545bc5326e1516b14a856614e9b363e89ab1458d16245a9b2e1539b5145ac57a1549d65458db6275d854a76d515b456855a15a853673b515b4549b1214b9b41454c53a1579af9453c55a15a990d44fdea21e78a1944ec68e879513333187760f050072a59f1d331ccc66049c021a39c4d331d81219f86867044793102900677544f7331871e7ae84f51e3c7921e3512f0a082dd449d8926d64fc33f0a099291cb56821495329189513f2c0823f241072d481052becab22be51232a7a33942fcaba42f50fb27d90f9053c53a053511f44591f5446c23e8804a0b2a78a09445c6a68ba4bf33598bf129ecb4e8c749171678a7905dc176245510f567812126fde0626f510b2db9e9143fc99662d50fb29c987143dcb5e7ed50f339d983d43bc81210446ef2d386ed43ac30259650e7021a05d438c1be1399ed5408c52216d82b93f2cc2a3f28409401cc1e77a414f05396253d4c55e15a9ad53b1ccda7994e8b2f58f5138cdbfa6aa9c0a15a82b92e6dad219a9ab9287cc1e89d484f1ba96d50e7c7b621842a72b783e2825417f2d5817e0a9839d1f7c3122b19c8904ac7d600b8c022f7934a18c964e36d86d262c87de118412304a81225d2a13638c428f1109e4d08bc28e39f41233008bde04a8e020488dba8548e31048c22e21a97264ac886a5c9918e38c92a204a8122287884e2db89e22a6928622a925237483024058fde4008f0a7d7a0f248a99064b54a1f4a1929a21a972600b80520b7886a4ac887a287914a10091b92bec99e51c48f70609651048c8f604892bd287d14a441918e4ac929a4a1902226588aa21e8b9923dd6c647148cf28686ca287483328386cd097c86a00b80520b69e8e2894123048926e04a8e6684d92d508bcaca21a802e21b803e81e8cae27388f610083fe049412b04a8afa20c8e3209792d24a895e6464836e2338ca64a7822e4a288aa62d96ba44248cf0bb8302536925520cce3209792d220c88ce2d78c022f79a864d28dc5233d2d238c88323b188ce09783fe2d792a208ba12600b80520b78c022f787da1f5846a371864e0f08caa447916248292064838e8a4734ec733c8e31257c40286c48cf32992d108bcace21a802e21b803e2629ff610083fe233822e23d48cf23396a22679271233c99626390f520cd2d209792a283e8e2a59e88324e8913a0bc917e28f929120cd2d20978ace2e7898a38aa0fa4a8883244390e62a781ca45d8ca6257917120cc25e4b496a60db825e4b48e2a2b38b9e26292a24a68b360618eea8cb9149144c36e0ef43ef1fe8dd6144a0f104ac3ee4b4812a32981224a8802e014804a00f83f28ca88322628ec6439916e45d917240188ce25c8a9606f895e4434ec70fc883200b804a06a8ca6048886a2d2925e43c925a83792612d2c3f233c412b04a8122499880a393812a0fb90fe46091f2060802e01281a604892664b4897244f880a0148bde2d2a17248582da11a829a61f8d4e6b34b4b46095e64b0913e00b805285c92160b6829a2d243ef4b483ee097d2be04ac12249b812a0e8825d2d2ce426b043a32029cb5097cafa4a881224b4812a329927a0978ca62d292720e892592d2caa22d2925e0ac90424119e563fb8eee5fd81be3b1912645b82f22fe804a3ada0ee48087ea21485ee1f885253b1c35620487ea48ca29a45b4b4b2a88b4a0ac9042411904a3fb8eee3ec97f606f8ec6201835617b910e84985020db87b686691193b1ccaa52580f24784b4b2a890e10e8cb4a3b1425f329927a04892a2346825e0e891ae6a091a90e8cca6)) (q (ReplayFast.packedGroup 6 0x5ba859618994260bc8ab210596d61fb862a5c486ee26697028478d3a2a08e6118ac402217462772c85970ee96ea5398e265b88b124d7859638a971215f89b24109e5682096d637da11a81f9701176c02604b45970ec8822165859b101885d165c3ba5ba94264d780ea0bc8822489922a839970226788aa072a01e5d790865c643bb38996e253983723858b120ee8aca2748e2a5be8b9e4d794262d696ae26d970113ec3f60c49f290eece265b883ba1fba13a5b543bb5c483d65398b4e208922648a8e1e2c487b60ee935e0d594263a0908e5c2828a2af8aee60643bb38996e20dc8b2a13e86fa82085120ee94265b581ca0bb8ada37d9fc25c0457f2d3905913ecf063bb84d360f96f911fcd3242944772b19819115c30a0f983cd10dc5a610ce1960ae442b16a980e0ae441737d95710abd67e3e442732b79ef5040ce861c640d315a99bd020c5860ae407b15f82b9003c6ea57d400327a800e63a800201e84f2535a246165859a1b086be1a99962610997265f98aa6528c223e5407b600800e63a800203498aa0cd8a5629c835e65084ce27a807a610808213593f604086c265f89fe74b9961040d842000800e63a8fd67b9859a658997224a93ed034c9ea27d80a21af82e5020d91a02e805e650821a13380020cd80f63a58082034994a1999195034c9f227d8a6e29c86526f1864d020d942133800200398ea19686a6465994901ec00e63a8c3a600994213380020268596364846a3e884d619686a662a991a652833646586ea3df8749000c00e63a841a2cb8b2a65480d204080021ac87ae01e859e110845610a843631b85d62c8407b00398ea03480021b2997e381807a020827265482ba1f0954901ec08200398ea03480021b2997e04089ea0ab8fa66588c2221986b26528d62105865a10689f227b8e023288d8a135807a32e9096646997a3178bcd0abd952650997215982b9020c082000427300398ea03480021ac994a2ca8b2e1eb8a6e29c84d6797991a1ba972d000d8aa00398ea04080d227a8a7229580021ad997e09c82ae65889fe11d859e10c835e51e447762a800e63a80d200086b665f82720ab996227f810265499421068b2627c89ee27a8a6a29c8a5665c856651e82ba0d7988e0f883f6115917e57493a262281ca5f08f7226142af00398ea27a9d2d09cc9ea0cd980218998be0408336600824e0cb997e00398ea02680d2654994227a89fe09c997215982ba110812659780ca12d991909cc00e63a81020cd980216784f1000d8aa11d800200398ea0cd84de600400311d84a613498aa6528272034865a176991a1ba874a3df8f8214384fa3b3862a0ab8bc6000847d176c47600384d663a44d311d800e63a80d211098aa654994a0ae87c213486ea1359919134c00e63a80d211084a6196995240f84fa3df9e3a0cd84f260044772ca8b2e1eb98aa654994229c8a5610a843643b98020d784ce4c94437652994229b8a72646871612da28510ad94a29b8a7265687121b987565cb435b0a7943d040c00e63a8102650841a27c89ee10c85b20d6810227aa246658842a61080d2654800e63a8b2e2ca8a6e29c847662a839652e89fe65f86b665287ae52b875610d995911dc00e63a810202386a110dd0ee646871652a443300384f263a442b040800e13798e9040d942654984215880d200398ea04084420ae41036109802650821a654856210a85b265084ce650800e63a841a353810265e991a59d905d040c9f227b810110ad94213395e90d6c4b6646810331b84e9034c9f627c8b2a2cb80d21eb864e20087a9034c9f227d8652040842a610994a654800e63a8a6e29c865e1c580d2600808e134835910ac00e63a8a6e29c809a1c584d6119410327c89f6194994a654865e27c89f6194994a040984200398ea026846600398ea135884e646410327c89f6194994a654800e63a817a0409802023835a134991a1ba865e6548fc662a8396538410327c89f6194994a654865e034c0e2654800e63a8a7229580d262a835e0e583364ef40d327a89f68a3408300398ea028869d01ecc62034400f00399526508556130807a3c78f6202040d327c89ee30ba0fd020c5fe650407b65084c20039952155807a10c84360208c1e65c408327a808201c99623e99841003d8be650842a034824e8d6824e003991a02180ca13089ea04084da89195ea04b996216888ee3f299722479969040c00e64680ca021824e22f84da04b40d310a9942130807a60080d201989ea14a855e65c8fa641e996265a8c2a231843e3ca8e9e18892e262240d36008066130807a003991a10789ee27d84323ca8eda3a78476188988a0348156015809662a85da0cd8101176c9ee27d841e0348156015809662a8c6e41e9972307911a17699622c8888630c89fe65f462302d820e03e4477600806601e84c210c8f2a3a7800e64689ea22f847662a9172025832e2259962231996a41e9972503997a1768a166224477600806601e84c210c8f2a3a7800e) (ReplayFast.packedGroup 4 0x7db828a11d97da1ca974d0f3c79a0f3865234f813a1ea92423878e261d0873a1b2966e37da2dd1eacb4e0a68e261fa881a1ea908e1c9a1b51eac726568479b04e865234f879a1c9a2ae5d5479b34fa2ae0f3813a1948b821e68dde2b39c821c9924e4ad479b8ab87421b2c7265d643cf19497fe04e8d3e0f388261b2475760f97b51b2d2425f8a2ae1a8c7365d543cf3898b4e0f38eee7d087268ac43cf4118726790898a2ce8b32209a2ae3988a8a2a083ce25d83ea5d189a24db465334f813a84e943619493e220992421a7c72a5224653389943e385a2ae50d82af1fb82ae7c146275f8872a5d5443b2a98a925f644175f2872a5d143db35297c10eee31a493413b3898b3a3858b825b89222539922a489837220883ba56395025ff94265c48b4e105935e04e8df60c883da06f862634686525ba907e5c6843a5c089a279090424118fee4428eee78b896625888a622b89061e6970a05f8a0a4488d7e360902d10ed4e620883ba563841604e8b3a54094265ff97124d783220f686525ba8b3210e465306f80ea15f90563b09e3e5be46278ab813b2ce950250996d604e9242165c7365c6413b3928139105cb3a0ee81e256343bb20894e638996e22cc83ba))))) (q (ReplayFast.packedGroup 3 0x105c022809413b84e81390f3cc327bd413b0f384164f3813a1c994f9105c8220f3918e462841604ea13a552872a53e441738792427dc8cdd0f3cb3a0f383fa0f38d3e04e84162c4a2ae38a86264af92ba7174417208813a10583ce34f924257784761b2c72a568465330d8c32286447749095de2a98e2656c83721ef8e1e2c48df60c4871267384761c395d1105c3ce34f813a8ab88224908b4e3898b321948eea3bb9e5641186ca2e3898a3988a8225d84160ac8e26385973e0ab976d1b2ca3a2a9a0ee5e287ee5d646534908e1e3898b1219487be5e2872a5cb46530db89e6) (ReplayFast.packedGroup 0 0x70f1078422179447f3878e2211f4477007a045)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,58550957),(2,5378642594998538279),(3,3357093231153926183),(4,14315832778760),(5,16448426692230),(6,256661320673644413977103364),(14,16382927125648),(24,22859012653),(27,22859030573),(30,25412061740),(32,31854512684),(36,101001),(41,64078549),(42,52529805),(47,16240656586796),(52,4258834878076049933),(54,26757124263),(63,62511185),(64,1163753641891093775216278),(65,7982888557129),(67,3500750621911618697),(69,6836920374337156),(72,105667),(74,8739149722774169),(77,13766483845257),(78,66975412),(80,4830535838628321796),(83,20493046666767),(86,1589307898742986840708),(88,8811378329066123),(89,17549547355801),(91,1182874106877835323457178),(93,54105771),(95,9998206727889413),(100,3908838338076685),(102,5569045624065103),(103,17069453423249),(108,45162637),(110,4511425704497862283),(115,2002345645007969798),(116,4492423457056567953),(118,27835835019),(120,41759889),(121,3735817413719831185),(123,6836922119429764),(124,7572182309449),(139,1875388849765298486119428),(140,4902736442195976712),(151,8740596324591768),(156,33484271257),(157,14816060118673427),(163,4475042860834837140),(169,33461973640),(171,4296555239849501),(172,24202298039885),(173,17061789063693),(174,88108),(175,17135485137555),(184,28501422229),(186,1750392832935080982),(197,25543392915),(198,4440069733091207334),(199,3501489495608204420),(212,21515020424),(213,49885841),(214,6554749992712725),(217,1182763120097559780877466),(223,1996020206171370369681),(224,24202295128593),(226,6838640511356036),(227,7365098001992836),(230,19524392069132),(231,81981),(232,49102481),(234,5118802502559740948),(235,16310720352421),(237,19657937923086),(238,49890870),(239,19662099985422),(240,16791486146613),(241,1172956300338697876497),(242,11016497343630),(243,33480356023),(244,15147331820165),(245,130748),(246,17555600222286),(247,61972687),(251,4476813809827357),(254,34267280537),(258,20075359784997),(260,47795849),(261,24199113355),(266,16243074091068),(268,12942391724172),(269,25277581452),(270,33341620825),(271,10280715587439108),(273,27952979976),(275,1968079664698010981026),(277,15487425393817),(278,12392635386500),(279,16860476166309),(280,15691170269828),(281,24203315844),(282,15692245060228),(284,20210784423430),(285,24199113351),(286,20217226874374),(287,8989294123908258),(288,15691170269833),(290,22725857415),(291,2292091768809470489),(292,22550744935944),(294,16386289659534),(295,917867170839841321848964),(296,15829951401606),(308,5122426493824414737),(314,8530935482505890),(315,15830756707974),(316,45173385),(317,2001149307240846345),(318,27025814161),(319,8742592419293356),(321,8772472885546116),(323,199463),(324,19662099986958),(328,16243072505901),(329,16105367230090),(347,4263158245243404),(351,24202294082065),(357,17066603866137),(358,15418705653904),(374,7048439057683078),(389,81553),(392,4758337853920645636),(393,17072542761013),(394,59079825),(395,66942647),(401,8142874722520726),(402,16861284100275),(403,16654588274322),(404,30793642197),(405,16655125669522),(411,12803069782666),(412,1755508912484799240746),(413,66972859),(414,13078217174155),(421,8989225404431522),(422,10351222039006729),(423,17062845770264),(424,15417622183961),(433,5119507910001701913),(434,12528182913566),(443,1750498386051349014),(446,19662107328025),(448,59091601),(449,4257671051461544468),(450,25549431974),(451,62487715),(455,20218434833929),(469,5123977081171227665),(470,8777842682063509),(472,11842739051140),(473,1951206014611502379324954),(483,4006951489216804523),(484,1381111266239533025348100),(485,208749),(487,32927468181),(488,5660817893912503325),(489,2300661701086299899024),(498,23130348164),(499,4259255867573033508),(500,23124581002),(503,14661854769809),(523,25146769038),(524,4421177306095379620),(528,34273579662),(544,11406618723912196),(545,11406619797654020),(546,11406619798702596),(548,30657319109),(550,7050437433054340),(551,1959108913209084483592),(552,14317711826952),(558,15833181032070),(563,7755433906367141),(564,2182562408059122193),(566,3030314182094467904008),(569,33479305909),(570,17073352036489),(573,13419637127693),(578,26749511816),(580,17139789556377),(581,31853726349),(588,7425738431041672204),(589,2093475990794936844),(592,1127001570016834108945),(596,7516304312079519258),(598,81561),(599,59085457),(604,49102489),(605,16383207118022),(606,14321487285390),(607,16383207117966),(608,16383207115918),(609,16383071587470),(623,2199276666344192160910),(625,30253334161),(633,9999035523676692),(640,6129160785135704651),(641,11969020535539732),(642,23380213643801),(647,10281332988987913),(648,16797136956052),(649,16796599290004),(650,16797136145044),(652,49114784),(655,2290613471667301393),(657,2994939356789273),(658,66928273),(660,756918155005587818320406),(662,8318859110013477),(665,10464699625485),(669,23129574029),(670,58767901),(671,21516559934),(673,16386830994574),(693,12425583190874120),(698,30255718048),(700,2182526809497419281),(701,33468273311),(702,2784586084132881),(704,7786519121491432474),(705,23128251018),(706,17141396750489),(710,15349720893485),(711,3356741605425482884),(717,7442766773364734481),(722,59078303),(729,17488091893800),(739,24202299093072),(740,48050833),(742,4401786243832358924),(743,30256771280),(744,17556665624210),(745,19679414073878),(746,24606230664),(747,30255718560),(750,62248108),(751,25028816324652),(752,20218434833935),(754,33484826837),(762,33350340276),(763,6696735056362541),(764,64875188),(772,20149464254508),(777,3537448199273871401),(786,59085465),(788,2784864855931409),(789,17471012902940),(793,15904052192406),(794,15421656855129),(796,4582214040905596432),(797,33484810933),(798,34290903733),(800,16661573108898),(802,33468270233),(807,93856),(817,16792828323893),(824,8425243860378778),(828,95904),(830,27021411928140),(836,28096676493),(841,8988677133927586),(849,31856872077),(861,44911245),(867,15490522110117),(874,17136699139222),(879,33350330548),(880,17075369240229),(882,27832964238),(892,8989296682960034),(906,59095193),(907,8847113526539938),(908,4257461050132154388),(913,13449173917031486),(915,49903277),(917,34291182830),(918,34291182782),(919,34291178686),(920,34290130110),(924,39338661928),(925,147229),(926,49900205),(927,7154040715702963204),(928,2994940296313369),(929,2272956331818542517910),(930,32945055924),(931,1533938094405071377),(932,151333),(934,203529),(935,207625),(936,31869458603),(937,201485),(939,30253596825),(940,11565311006345),(941,5162117008296000025),(942,5136923622819242504),(943,217873),(944,221969),(945,32945559723),(946,31998186697),(948,31871060013),(949,9901652058125),(951,16386820217995),(952,10386267629963785),(953,215833),(955,213789),(958,219933),(959,221981),(960,20218434833926),(964,219935),(965,221983),(967,201509),(968,10104245042033684),(972,3753621256268700202),(974,203559),(977,188199),(978,14868010840724),(979,9998210889430041),(980,5781250957926957),(981,17488072983064),(987,33461973652),(988,16662251275426),(989,12004201134830612),(990,215863),(993,204601),(994,211771),(995,213819),(998,2092772301066222106),(999,1803166914215944196),(1002,199487),(1003,7444245549811274778),(1004,215881),(1005,31859758733),(1006,201541),(1007,22348485924908),(1008,11704364767277),(1012,6907978192029708),(1013,24204365989),(1014,181065),(1015,7588219999861902358),(1017,2887238926039522824),(1018,217933),(1020,16796192172697),(1022,49370767),(1023,16724383329942),(1025,11970670339856969),(1026,215893),(1029,7444104811786046486),(1030,7516303143849202714),(1031,201581),(1032,31724750988),(1033,7570346339377648666),(1034,7083676930625537058),(1036,199535),(1037,204673),(1038,6345029452370052),(1043,54365329),(1044,10492233063878159),(1046,24202299085329),(1047,20218437193225),(1048,59060881),(1049,34290919649),(1051,1750498381620848652),(1053,1588262417285523468),(1056,1792762621681474276484),(1058,4087236378506265),(1059,1659510221278818836),(1060,5662827526694398493),(1062,39607095312),(1063,203637),(1064,1071499418283345197590),(1066,32932193941),(1067,6838365632402564),(1068,8599858836490885),(1069,4439367835569164935),(1070,1736990112672209195556),(1071,15490523146377),(1072,211839),(1073,59091616),(1074,157513921144741622433232223254),(1076,3418735867608593),(1079,55677125),(1080,25530488335),(1081,11839114910345),(1082,1749582217047980564),(1083,50155145),(1084,10103214249882641),(1085,15490523146381),(1087,1425851493430864913),(1090,3811454284453059009050),(1091,66946705),(1093,13012050987653),(1095,13012050987658),(1096,11969020128410137),(1097,4402419562538360844),(1099,14592593963652),(1100,8598137351514165),(1102,8601228505279013),(1103,3970782160593439381),(1107,8318033647131149),(1108,3068227619003849228),(1109,2820188411802129),(1110,8315216172442157),(1111,17274131786894),(1112,8316453928329261),(1113,3898442266670341773),(1114,1078270508649607589013516),(1115,2180107440857894114828),(1118,7516303142908367898),(1125,7009434117609368073),(1126,1750215465683399185),(1128,3393263744272378002),(1135,6626090876424741),(1141,47270111824),(1146,14595424338073),(1147,66962073),(1158,13766481745545),(1159,59091609),(1170,16106038318730),(1187,10071468409634321),(1197,17556949271714),(1215,12801165253133),(1218,16655124866103),(1221,1173118358319320021521),(1222,14591656800300),(1226,11839114382980),(1227,4440175010922441877),(1228,49370791),(1232,600590176353983160136721),(1233,435270455049298007042056),(1234,29711232693),(1236,8946743038458381),(1237,25579378755636),(1240,33350342324),(1244,49378976),(1245,4087445900257821),(1247,34290919577),(1262,3418389583510041),(1268,49637932),(1278,7893691442197088),(1280,5119330199421596689),(1282,12425382807745553),(1294,595841864647957296680346758),(1309,8741145934869076),(1317,22553028235784),(1320,9998691797842452),(1328,33479302816),(1329,1389292250501490705),(1331,9856644067895313),(1332,59078809),(1333,47270537),(1335,3885330769515879362079),(1340,17140997254809),(1343,4422057950488651924),(1346,4087236386372121),(1354,1750392832942435871),(1358,1750392832666121228),(1364,2001325297820770319),(1367,5957588370137741),(1371,5639276526051854),(1372,66972862),(1373,156459),(1375,16242135356044),(1385,25271017097),(1401,66974395),(1403,8314526829172761),(1408,3908838472306191),(1411,17488091900982),(1412,19661703626254),(1413,17488091881488),(1414,1736665005569409823244),(1416,34156429340),(1423,31854251150),(1424,31988454023),(1426,24471752326),(1427,17072014067353),(1430,1749582213826227220),(1432,4494256693794400930),(1438,17141404632728),(1441,47536800),(1444,4087232486191633),(1446,4087236379032089),(1451,1126911498020117295633),(1453,19670831480345),(1454,65389201),(1457,115359),(1463,20493313791503),(1468,43323949),(1484,16860476164740),(1490,34150123129),(1502,3091958432413905595406),(1524,14321487285439),(1534,32928516757),(1535,66962079),(1537,6677218756628),(1539,8316453934626861),(1541,14384016725124),(1543,17063669973534),(1544,17488091903034),(1545,7984500744212),(1546,5922058382938758),(1547,41759897),(1551,9997661133616145),(1553,23376050819604),(1555,54366862),(1556,5569182390880286),(1559,14868013200017),(1561,13766481484425),(1562,4258729891902814256),(1563,4402422312391178288),(1566,4476100042206569620),(1567,4257178474545162252),(1568,27825087112),(1569,33193800340),(1573,8601227446249517),(1577,12461489343624),(1579,4258024414541537325),(1584,29174361769),(1586,25280464532),(1591,5920876702735881),(1592,17075377105061),(1593,7048441742037636),(1595,66943163),(1600,34274897568),(1605,66943159),(1607,7471476821518872),(1608,66968763),(1609,17551302427810),(1613,16933634019990),(1614,27971654801),(1615,17075377134292),(1617,16860475116164),(1619,16310720350852),(1623,17075360851621),(1625,13081307075214),(1627,8315765930383413),(1632,33350342356),(1636,66974903),(1637,5921439236297348),(1638,17488500085946),(1639,29175148210),(1641,16310719302276),(1642,54889092),(1645,25278367372),(1649,16311525660298),(1652,4404040798633028260),(1663,7469548514339352),(1674,8597930390147732),(1681,16310720350869),(1684,33476144821),(1690,1145012002746276724425870),(1698,17135753573012),(1699,15212553781407),(1700,24603868826),(1704,3752000702277491721),(1718,16655125145221),(1721,25412323989),(1723,54889125),(1772,48053913),(1782,850138490570293909512),(1785,19662099986969),(1788,295536007888346133676176406),(1821,34273571473),(1823,17139652980377),(1827,49361553),(1830,1173027688467325008409),(1831,7049264363806857),(1834,130781),(1836,66925201),(1837,49888913),(1838,8388202041261710),(1840,1959107502054228369932),(1844,14315974336553),(1847,8315766739854381),(1862,14592727389828),(1867,55675557),(1869,4493056915609301650),(1914,10280714513697284),(1915,16654588274325),(1917,19670830431770),(1918,25543124622),(1919,17132664728724),(1920,13479879285156878),(1922,147225),(1923,34288008379),(1924,54366879),(1925,16383070510219),(1926,5984022775561750540),(1927,181021),(1928,25549431977),(1929,174877),(1931,213845),(1935,4902630611648519176),(1936,24202295917081),(1937,130806),(1938,33479309472),(1940,5174290599591316502),(1941,211743),(1942,4041641207615481897),(1944,4494221511301360290),(1945,32945591468),(1946,17131724417160),(1947,31858448013),(1948,49376927),(1949,27295045803),(1950,203557),(1952,26486067365),(1953,16861283575442),(1954,203589),(1957,199467),(1958,10033596720490504),(1959,28506688165),(1960,52529829),(1961,16860475116173),(1962,26488166565),(1964,12391577135651401),(1967,12392631184013),(1968,8989294401258658),(1969,33350314147),(1970,16860746438821),(1971,59091664),(1972,8777913827689634),(1974,16929597505174),(1979,2183831177381321289),(1980,39607097384),(1981,33484288183),(1982,7516303142908893722),(1983,14536653850295825),(1984,8812821709165722),(1986,30256742033),(1987,59095241),(1988,8989020060222626),(1989,30256742041),(1990,11839114384521),(1992,3429186710475713684),(1993,59095185),(1994,13834129845393),(1995,30256742553),(1996,8740317004098064),(1997,14661852410516),(1998,14502291553137676),(2000,9998691797842457),(2001,16655125145227),(2002,3843905110712587398),(2004,2180108357854895044646),(2005,65398935),(2006,130810),(2007,23380884744733),(2008,7332185136771729),(2009,27017947281),(2010,11979542804607061),(2011,9998210895723034),(2013,5911824787767071302),(2014,34290919640),(2015,33484826777),(2017,4902736166918562316),(2020,3752634020990827025),(2021,11056628142729757),(2022,19662099985433),(2023,7931348507765908),(2024,14595421407802),(2025,8989155074337442),(2026,14868009003144),(2027,16930138055839),(2028,4439367835581754505),(2030,5174429134292276250),(2031,82079),(2033,59091657),(2034,17075641880744),(2035,7367300252774537),(2036,813190148746605509142),(2038,24202299088921),(2039,19662106279450),(2040,30254860821),(2041,27971654798),(2042,1965296500801282052),(2045,33479303328),(2046,1750498175462418449),(2047,15489718126601),(2049,1748489366777371660),(2050,19657938711054),(2051,23123008132),(2052,28506688137),(2053,11757088458445326),(2054,11757019470249489),(2058,31595798214),(2059,2236207380934359090338),(2061,11839786261130),(2063,171807),(2064,34290105531),(2067,34290103967),(2069,30256763552),(2070,16861684125861),(2071,11839114910340),(2072,11686650724760081),(2073,30654171789),(2074,7047339142091398),(2075,10068163423644689),(2076,34279881870),(2077,10104240880494604),(2078,59085472),(2079,7448935515048132113),(2080,38401764895),(2082,19598094151760),(2084,59091663),(2087,33193800328),(2088,24202298038801),(2091,34291184366),(2092,11635106588817),(2094,30253356174),(2095,11773214268036),(2097,3811453721503374023194),(2098,11971017158466121),(2100,14868010840712),(2104,1071499419523797518348),(2105,66962127),(2106,1163827537165161588665478),(2107,19662099986966),(2108,19670830431773),(2109,1533938093599765516),(2112,7755433892715146),(2113,15692245060237),(2116,17478938051124),(2117,55447416351),(2118,66972879),(2119,17551302691985),(2121,96443),(2122,16930540708887),(2125,130747),(2126,130743),(2128,33479278737),(2130,96439),(2131,30255718603),(2132,95925),(2133,849633170962901119508),(2134,97341),(2135,16383071587487),(2136,49378999),(2137,3500820990655270020),(2138,3068225480511735821),(2139,8953894178684471),(2140,49903285),(2144,8986678219326612),(2145,7515245269902177297),(2146,503830878624697415509548169),(2147,4402139599398264877),(2148,4401504215877573157),(2149,12942121703469),(2150,9997661137811994),(2151,8316453904472613),(2152,14595410397712),(2153,17484860682810),(2154,150285),(2155,4401504215877311013),(2156,30251761809),(2158,28506622492),(2159,24467488279),(2160,3876132708717076),(2161,5639138527158799),(2162,19364385929),(2163,5173551107811849236),(2164,896255174690961896468),(2165,8740317007768094),(2167,49365055),(2170,17075377134260),(2172,15147331832453),(2174,22989052548),(2175,19364911748),(2177,8636831932447411),(2178,3212555566740691498),(2179,6274107029609003),(2180,4263158245243418),(2181,4403828036941666852),(2183,458919686058983091085837),(2185,1016014860589587770385),(2187,28494080647),(2188,28494080651),(2190,7048439730082438),(2192,1750639124755791386),(2193,55675529),(2194,8315765919869461),(2195,12254092484629),(2196,2584130318511991168525),(2197,16860746704530),(2199,27832184479),(2200,16317309628629),(2201,15829951401615),(2202,8389711585957032),(2203,5911824375046506504),(2204,8811378326975635),(2206,8775843361131652),(2208,8314513383508493),(2210,11549900445618758),(2212,9997661003594266),(2215,5118802021523403796),(2216,54366865),(2217,1970353771341206349712922),(2218,4902736164227914764),(2219,66968759),(2221,1750498319345136657),(2222,14538715573272081),(2224,4403829690235648045),(2226,22994559117),(2227,28367202948),(2228,66974969),(2229,14537822081400337),(2230,16866929109171),(2232,130809),(2233,1736665005568474495500),(2235,8775501788309145),(2236,32943220404),(2237,7444245754626742810),(2239,1659510224232135193),(2241,17273598334602),(2242,2106339609069093991057),(2243,49888921),(2245,49109664),(2246,49901219),(2248,2180107296821870860808),(2251,9998206727893516),(2252,19364384388),(2253,13764334262921),(2255,130720),(2256,59079833),(2257,4403127721062910612),(2260,16861684124292),(2262,37820973),(2263,32677152940)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30217,get4 s30217 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30217 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dc83f223f92323eb8e4229f422f7e4a33668941c35ec8b5a05b8b8a1ea92a64ab947a5df95d20bc893a38096ba39b93a2436818649697c283997de5ad87f63c394c63af8ca65e789aa03a822a07181c208b525b0bc88fe5ab89968898e1648d8d1a82b493b0bc8b5a5f68ab649e93a224e97c283997de5ad87f63c194c63bb828a0a6983e49087465c287b60ae828e597493b5f6893a496874632b965d49ec4027c989da86c8b0e2c48bae5e78a5e49e97c283997de373925d49ecb7623f88aa26398da7d697de48d8dce6fc5267377a11948cc99644247ab0db837256a43a307a9e7617b416f54f947a1ea97b22d897d648c880a05b83a24e8818626b83824158ec2499974e1c9a1725c2526747f882e32981be8aa979d48cd7d61ea92660a595d25d3923249ea1721fa8aed499d7d62aa87aa5ec88024818ca685c95d2214979e5c2836e1f689a60a6a1d20ae47ab54f977e51e97d61ea926649f97b24a2974e1cb8caa597527b49e97b14a2c8163298e7a72d979e0ae93a22699199499d7d61ea926649fd7b25c28ca64ee89a65e7527b269923d499d7b25748ca65e789a67908aee41187ea3bb8e7a49882b91ead53e5df87aa5f6947a1cd974d1eac7aa5ec97d649991fe49cc13a664526747f8372206a2ae39e83da0ae87c20ac52630dca291496d79e49697c1497c37638687f6288525b0e197d9495c29a533469706fa00911fc47e1a551cb2048da9074d2aa4ac81d129bc3f61f988611dac13a7d645438208f063e38eee1fb83722d388625a187b60ae8ce227983a61da924215085360a286124e89c6247286c229b52475d3a08257452430dc940148fcca65e7523b101886148dce1a5f752331c99709488c8120c48ade36a9ef621483ce35ba205485c13a82b520f8bb8711482c986048520718b91fd480c80e0d5429784d91fd08bc29608b51ff5f78e665f651fb7b48a8d47dc1820e64e2726c91992bec1821f183a5286d0563b08a1905bce2605b48d3204a34120ec29a2be438726788d105bc3862e1883a813816e783513f2b39fa5233c8ce44f51f305d878d233dea223346473a1864637f51e70b3811144fe1f244f994628a51db0268465456c26a021826520dc8363509cb93ccc9a64ee49772a886ed14fcf32456853e25d515b4569d2144ed1d2473855e44e51d3198866a88551cf6c09cf615a9d152f3cbce73751cb0fda0b146ee20e8824bcf1998bcd46dc962198866a3df51af0959c6946ac01e00c81b5467c24e2185193696853e6925187696833670a51836ad833667a509721c909545fddae6d6854a75b51776939d8e45cd05e74f516f67b9b8a4179b29458cf72179515b3cc85327404977761852e76c457321b887225d8121153d80e15c854e14c856673b454f741854e7364573603a19e15c98ad40bd02e0ae4fef0578fed44bd24a214511b1728851445cf520ae4ba70bc8a0a40088527958ba5401cb5240150fb3188d5943cdcc6732853273350a74299d3e14b9d41429c55614f9d39425c86e25e81213dccd420488f712c1c0462c150873c18eee8cb507f541953654b949e55183765ad8e1a3c1951e2db9ef941ec9a61bb503f863903e6e38536764503f15885326d245cf09885ce356502f458902e40f853645b503f40b9d8a1589b4140bc56615a853a6cd4fcb010802606d4bcf2cc8bce3b6ceda6fe497b27289793f1c9d67d8471743b8715364c03600782e50c7c1ee0c7467319c8d91018c0623f28fc672b4fef02181b53f2c0627254fc714b9c713d4cfc63d49c721569af13f1dc628a09add056c0864398159151d15a1514fa7709866a70c4fa315a9d613e5dd7a6d2856a7664f833e085361549c2d3e0dab614e9ac934ccd324458469274c7f63a042870a18391151c9d2151857685a45476bf85466cb4d933649cfd3dfdb1a14d9cf13b6cb3214e9c093b3cece3b698391c1c55e89287053cac55e1989b753b6ceda157866266e4edb19899853b3cece644856a63d4ecf198857666e4e973198cb5392c4c213399e1388ce221a286627094e238939bf9387c04200981a50ace19a78782b12cacb2a6d54d93770854675a4d8b0089d191f4c15e1f44d830d2808a0b64bcf139852e2f34d7f0c48da934ccbd62f69f461494ce30dd9fba820467319c9d3214b9d9519cc53a19c4cdf313a105328c4d63f54c6b7d58da930dc87a26998052f3c68a7068b831519c2d2ccdc1e706855e6fd4b2f089820e6a84b2b6e6855e6c24b231f682b9140c5020ae4aef0bc8aaa1bb4adb377813a39641130fd81120d44ad743ca0f12afc7e20f54a6f7d586d61b68c9279a87e21204a570fd811e8c28c3a1384a2325d897a34681be7808e45286c1827e14a170c086ed27bcad647549d34569d0675d85426d849670b8912e1b4416f29b816d258c962769866274349631a3866a73d490729b8ce27b448af7899845225cc1a01d8881213c53a083814e55d86011ebcdb228847ab51d8c6a2a48a9e51f479b1ca93dd) (ReplayFast.packedGroup 6 0x958252687409f0e2842a408815e1d8852a06a805a021809e68e9a761e48cbe3078c111d8c2ba1d880863cbda3a1579a753c7d3167534cfb33e8f350e2d0220e28d593c0c2260839bcd143c23a218438b0e2850e3448f2e0ae855e46b450f02e919614a8f1e73e9dba01987923c6850e3c04f1f14a8f463a44a1f4178f361438f1e3d78a1e4ac9bb53a4dde2749905e0198e921e44f4714a8f467479d2a3068cbe4178f364078cfd3d1c52a0198e721e449bf26f9ccd0e2c38a3d191af46b81b13d1c38a34482ba1578f2f06c825672f4d133449ca126fdd421579d550e2d2e214a919610a815e3d193260e28c2a1028f2e1e589be2ef53276f29bc24c5ce721024bbf76d8bbe76e530387e84294b8c52a10a85be4b0dd427339d5639c8a1d3e7c5fe6f04f4773e9d1e6ed820e01a92b202d8f663a680f60cd9c0271a8096605438b0199dd676b9bca307838926fc40a3c78f624ac438b0838f9d032cc2e10880ca10485be0219e6e0e289bd091c0c2091438f03284da02182520e348374178f4620d52b30838601091c24604b4c43310a0652b2d30252d80ee5444a532a58a510e7caca0e7437f0c2837d3b6d5ba21e95d12e0cb825ef4ed74e3887a4e04b835db87f65714a2b0608ed51b0c6c21af8a292ccceda2cc852e2e052af2b4830a7e752ab14a87e5116c45e42c84592f6cbda8d752a767f94893c8c6626d345e33c8a009005c5ee00585e11c5c312379a0d225ca2ee1c545af08f85ad4a8ca120d9529f0a78d494a4c7da858528f36197ed42bd0ae64d528b6969db22319dad49fc45202b515369682026f04d1f317847a3d18d1d43fcd5239550f72d5927d2a2c29e2a250e723e81be82e50bf86282690dfc37e7c5441772790bd0f4caba2d783d206a841643d4fe70db90fd20dcc5e34841f707d88353b1c56a45447d31998fe50b5c86e0b5458b16287d1225c92a225423708d90e5163c58e3b146b71ad995d448cb56448519702799a9455c9fa7304fe712f919513fcc3e13f4dfb267915516dd56e871820e3f945ab2d78aba16d85aa057a10137bcdfa37b520b1cd9761126cf72126924537bca8237ba02d241c28a52848477aa8d8d07bc84634fa18207b89052d2c8fa2c042d72f78c022d242c726b919907bc2d60b181ed38bc86e21c92090d9ce2e0d98c0d49fcb5a5ec527b0b489120248351496c1222728571491cf7269a520f36b9f56483523f03980ea48dccaa58d4d273499e8548cc42e6bf52231ce9671483c2d2244809279a52071cb967142cdeaa42c51ff10784221784a8b2d58a89457cb6e3ba5083061a0f52dbcb6e8314b3b2ce86d13ddc36e0dc95ad288c9c2288482b0c48de620a87113dbc77a1df87113b2cd564084ebb27083dd3a1ded25984de33788dda13a4e633248891397c29e22b4d4b06188ad349ce8607d9df92d2cf7221ca15e048423326a80ee08c48af22b839920fccaa599449716e84e10d8c83e1c4871a18d8496420410b0c3810a0d844933ec84912cedf6a1b34a8b3dd984529bcdd62dca0f20c09e5125ccde60c4920d250c9ae061953924cc5360e949073988e5e2a2915d1eac99624c462b021921a06a445716a9ea616c40bf15180bd10ed0463bb94a107cd41e50581f250643fb04ea2d10f6c42600a804e10682de1b643cb3528122349437f2c583c90b9df162c584550a5d26226a8eb9074c4aa748416f54f829605b81d225c95d10a5c2e605b81d25ec837e0a595e65d383da4e8a1525c293165f743db0df974e0db83f6218885e1ed87da1fa82ba7f78e76866429707482960b9437f71f92050b9c16e07497d60ff8cf109fc8060d541e7110957e87e85a9074d77e0dc816e0f697b210e83fa3db828a07493a206189ae41b8aa248f41d305b8f6e0a9808a2b78c7e2e28b620f8830a2e19f2a04281d20b98a6e8b3804e014827e079837e22e8a8e3248dda24184ea35643fb10e816e0f683fa47f45430b2811110ec16e0f683e260b8b167cb97d50fec3fa2098b3a3978d3a04892aa05943db5df816e5ec83da0ffa07a3ab89da27093a210e95d25f7979e5f0a01a80f928d10ed1ee05b43db1ea97b22d6816e15093a20f6923657497de5f58b761fd89ae25097c210e974e49183020fb8f161bb8d1a28b8aa22c0979e23e8ec910ed22247f43db15093a21ea97b22d697d68b889ae574843a8ad8b8e0f690428ab9e56491454305b83f618a923657497d647f8c9e150974d2cdc9ca64e45430ab85425c2462b72c816d070c3f65a1416f54f947a05b81c22d28b360708806214816e2708d423568c2e18a93a25ec818607088062d687b61f695d2345836e14683a617b8eea06f9e568024b3718a93a207088065f088525ec87b631495d129fc7da849493b007a33118ac1c2201862a05b49330618b5a23f8b3624c439f26d8bad08bc7be72641c35ec816e07083f251e977e81e979e07893a226a80ea08b89c25f097fe48d83725f783f22d6893a3ba839e60f41e37c28b16078493b)) (q (ReplayFast.packedGroup 6 0x347478b01f8789019c0667fa405b0169a3a3cb8c1e39c9de91e2c85259b9666399882259c443f01980260259c2a0cd868a10f8f1a3c987d23e19d9e1d28d6e1e293090d3ce0a383834d12bc4ae73e434f7ec90b901fc07e0d388eb75084ce69048975be829a518434f40b807f01f8852218824e09685b2033c5ca35640c739997bd01fd02a01f80ce690808e64b992a7558c1230e84f2535852a19680c63808ca604d812e42e920e00f8e0a7b4a2467578cba3058cfe41c909e4d58d9635893161ac9d49031d02a01f9d4230e80ce690808e64b992a0318852218834e23b88de23c8d5a7548a8e394961608585de6ee434f04d834e3a540cf01f84ce750407f40a807e12d998a663902e02388625358ca604d90ba483834a382816e891986d01fd02a40b807e12d9b5276d8c3a13c80ce14a90fa76c88ea32d892676b88be3068fbe225407f40b902a12d9db629d85827598cc214a8c3a02388623ee90fa76c88ea32d9dae22f8c1a2478d0241a90727a59e8a41488826f0807e665834a70a40cf662998e0238c3a23b813604b9fca03383467284fbb0238fba06a502f12d84be696502b40a9d421309ccd40ac4ae12d9cf912cc38a12c9cf903ec0ba03e4fbb23b92193d6cc922b791f93cdd6de6ed49d72759a793acc9aa26b962d2efca8674486667004a87198868a70d49d769396de6814893585979226c97b5103caba233409f2a1809e3549ece275840e3248ca62248eb1103c09e2758a8676d89de3549ece76c8bbe103930276b891e5494bbf32b84de7a79a5a76b88c65454a87304809e34b8d420488bbe3249ed23dc8ca62a189d634d9e9e3ace1ba76b44b312c9a59357d1526d44c570849bc10d1c34e0d18a8d304c41a10884292c9c2565a1408702181a9275cb2631594be02789d644685b229d91da5a1885209385d630449d710a89d621645cf17385b1275c42a40885c22754d373668bc92c9cb260278c563ac8ace2a1888b1068d420488d2e34d885217285b22228d5e3844eb30278c562c9930e52f85f60ae89de1068457350812234b8d362148862172881e11584067df8d5f3249ed1318c5ca10a4c5732a8b272a1809e2c98c562ef840281e840d2efcbbe0274c572c98a860278bbe4c3885221885ca17783fe16c809a35482523ac81a92efcd3e5884b272a1809e34f962221884024c388521778d5213782512b2c7964ac4a8710a911a02749df4468429021c08613849d70938389242dbba12a9bb5216c5ca216488b1069e627a944577988455219d9c214e99551e5c2260869b8118ad9be14e8001103cc6230e8cb5094cf0269c8216681424724a892676b9aee76c409f1038ca632a809e30e8d5a0949db6663841a6bb9dae18a89da1e59b5224a8aca696808e091479776d8c1a76e809a35d879629d462b027825276d8d5a6bb9dae219809e1038d5a32a8ca602688622148256277862a06a81567858a5e2a08e12207879e2428405103c2520278d5a6bb9dae1039db6218888a6d4892a52d95221d187324f294ea0ff9916315951d222c8620949db60278d5a6bb9dae306840e76e809a35d8a76095879706a9d6614a81566f096de3d687962ef440f0278c3a356825276d9dba32f84a632b84de1359ea26969d4276b8c5e30688622229b5224a9522381840e76f488b095813d219db5224a952504fc09a35d81b206a9d6614a813e13d440f01a886610386b676786ea1a68f363ee902a2228d5e27e8db5119d34e21443e75778e6657840fb01780f9031c0c604983462184253027825213c94d600184de0238c3a1068d5a091825a5a1424723b824638b812e04d886203380c60d383fe2778a862618b2642d9ed23a5437f0f9837d094cd5a40b89da027825230e9382106925a16c89d67a8938e4ad952672393ce272885221883ea4b8828a028879e1198462001939a2d8816e0b789f647c907e30d94b216e8c114e6cbca1429ed14e3cc3a1069622208847d12edb7e7769a6e7759bca15a84ba55452e34e383364b8538f7119abe24a9c414e0d02e214886232a84024d3c8225885327171820d4c5dd5e75389fe705530374b88e27b352e367b9a7624a9a6d4acd9ee088801140bc25216c8852171930e083c20e67b820668145b316c902d46be32267b420f083821a6a750bb04b81362b790b5094c2520278d76027809a356825608f8f46119968629d4f4713585e9094c09e026a0be0948d7306a815617a4c1313384b669044cb35c86d5002da4e69e9a4217f8f663d78f3a7a580090e3def24174253027809a82f81aa00c815609485ee2049649094c4d6027414f6939a760539a05027c09e0e3902209490221e4809f0e39cfa02784ca696438f0279022304838e13084b6733438f0e38d59304c09e30484ce68e4c13130809d0e2d0ba13184aa69042530939ca1027cd5a408838a0279a5a021842a0578251027c09e356479302193011d8cbc26f2409f0e2842a408815e0279a7a021825309481a9027c38a408809e) (ReplayFast.packedGroup 6 0x3e819276c879669c41930878222696415779b8fb64dc823a17c412f08f8b6503edb521e599ed02eccda3ed924a05a814d021c81e101400b021805a02e800a53584f2137808e311841a3558d0e15c8e86590a27902ec0860028caa01680fa7238916496841a07f80ba3788d5609b83ea05599a60288c7e13a852a04b8d364ff94be05b829e7059c4a683838e70a415732a88521fa812e31d93fe52f816e051ce8255940bb32a891631182ba11880a204b93fe02e918503ec05a021800a32a8916355845604b933903dccaa14140c376b892276c400b05580c217a805a021850e5698009017dabe6df89fe6e3400b355925a07f812e2d98cae01780ba002860e3d99ea23ce8e9a45b80f67569dda03e88c677740f7064917102ec60a3d98f3a45b853645d405f04b85ea07f841a7509d6676e9a5a6d480ba051805e1c784f607581de3d0852a3a780fa03d928a0cd9eaa7a79f4a70a412f40b88e9030c0c210f805a02184de355845658540c3016808617a843e1068d5615c8b665858252343845602394d666580c2001812e21888de320982a27c834635984c9115caca6969b520879db110fc05a021859e026a05e17a42532458c460ae846217d808e6969b520878d5676c40870948436021955e218415720885e5021c25210d85ea0558085094c25210d850e17a400363f998a14b8001094c43609485ea17981562088b6610fa1ca4ce9666016852a3558ca610a9db21119d520e39ddd10fc1b210d442b26c96310e2ce424ea425310d823e094824e46f9c69094c43608f805a35585ea61988f22379165091c4ae75041d376c81d2754423f12c838a750421b23b9fcd07ccd66638409f76e9d666f09db225381cd016c05a02785d6214409f0168d5a07c84d6027821a16c9332016421b29d8b26476420f1748851027c05a4cc81f201684d616ca14a02741f3016933210a4163094823e69640cf16f8e2e10785ba11f409f24e964901fc01e4ca405b01f805a0279d567509b2a15a902212984de690821a1838f6240781627d4892a0339d522389d4d027c1f201f9d4201684a61379cce26f885202791963c741f301f9a427559d4201684a6138886221481f2095823a3569bba21385ca74f41f3016809a01f9d5675084a68b29d3e213a1fe6ee40cf24a9ea2753407f01f902201684de03341633418bb634240cf01f9022016885203385b212985c607f82623549aee058845612e85821828f623a981f2681838e6f441f301d9602050892a778416376d9b526f09dae76e82463068bc232f8cf9033c05a32a80cd053c20e35740cf01f85b23fe805a01f902221484de053820e033414f40888521379a5a6d49bc208080cf208961501fc05a32a807e467807e01684de1e4409f033842901fc09e01684a63268cae02a807e35d886221487ea10f81fe0fd825608e83ea35685ce1828f663d78f3a4279e9605380ba11e84722ec8bc61bd816211081f21c9872a517944e4f7947e0cccaa241e41f329e833234683d635081f10ccd70e1cd942107ce11207c8332562416335d809a30482ba40e81b618a886619693568b08f7235a8da22d8816110fc05a01f8d760268cae02a84a606c81aa14a815610f85de35485e9177c5ce3c083d658545cf61a928a5e445834268581115d09a115458311591ae15a905e778445767b905e6e2443f69685fe3d79e9687f814d08fcc5676c407f138805b016807e08f843e13c94d62149686172824e16c443f408842a093885908fc05a1e2807e32981362148ade2228c6101fc78a016807e0278d5a08f825a218423f2628ca604d886221483e21fa8812559966658296320c08975019c08e651405b01f823e0168d52754809e6909d4208980664ce88522189c8e4ff845617285b1019dd4275589be0199ccd08fc05a750807e0278d5a1e28e0208f9c8e1f493fd08fc07e0169d42690843e26f92c104fd6562668aed016c07e1e2805a04f885221889de08f9c8e354809e4ff85ce115c7ea0fa81fe29d823a14a85821838a7a3d79e9605395660ccc336423423f04f809e69688521fa9c8e21883ea4ff83320cd9666596956504fc9de04f8d523308c12277845629d413f696933a2148d5276c82121779bc1016c78a380807e0278d5a016813e72393fe29e823e1f4c1fe262886221483ea1fa860a3da90365598aee39b423f0279db66969dba02e87d2218823e0cd83ea6d4908e091955904fc05a01f813e10fc07e214933a10f932616c443f0268a761608d7104fda5a76e9db602e87d276a813e16c9b523059339016cd5a408805a0958861016c07e10f9022214805a2498a1e637891d287c5c610a491f6ed9bd21578a1d016d02210a815e69d805a06a443f408842a0578d5a6969cfa10f891e0688d1110fddb602e9dba1f49daa73e8c1e10a902287e809610f86de33195f1330caca4ce423f08f8d7617a4c1708085c66f0492735691968d68e91247ddb63079dba356823e06d9bc214a8ee22f047d332f8e42))) (q (q (ReplayFast.packedGroup 6 0x3b6a0e2573437f03e816e0f6841211c87e20ae81fe06c83fe2b48bae1ed89c20df97ce31495e111cc0fa0f6816e1048c4a0ff91ea1f882ba07f81b21f5818605b8ad22eb8e2a2d089c211c437f0ff8ad22eb82e60df92ae17186be355854511cc9e26ba887a7e8979638683724579261104c3fe2b48bae2628a9a38a8b165ef84125be9f5e27090025eb982e09a95c5104c3fe2b48bae38a8b161f5976e0dca07a27097925eb982e57188d20f1973d0f6c0fa0ff8ad22eb816e54983da5398d8681e89c2545810654c43db54983fe2b48bae262816e2a687e20ae818a81e89c286e95320dace0683840fb0da8412061816e1ed80fa0f6843f05b856e50943db061843d03ec0fa11c949103ec7e20ae84121f5816e278836a06190f61ed847250f8e1a0dc80fa81e945221e83da51a89c245540fb50f83723868b720fca19a4f880fa3ba8c527958fae51a90e61444473104836a061816e10fc7b60a7839a3bc900a3818a09104d54e05b836a0358a9a2dc81fe1f587e24f3950e06c82ba386818a0e3a07a27383f221294a65ad87f60dd8f066e5917a78b8e06280438f545a1ba03a89aa02c889e27095310dad7be54997b21ed836a0dba21251896fa27487d65db436b54987b651895c60fc838e0da9a921cd973d102c1863ba8fe20e69fe281843db2db8fe2818438f05b8e0642243472dd83023749e52820431f38196990c5d76a5e283865dd426b8ae8e427bf42532118ba9091def66948d7a5a6816d08fc1822c84223514946a4f8943e0ae899e2bc924250d8eea37da07d087d49250f945251a82ba4f880fa0dc899e0609efe7ce41b70db82f206d420f05b87b60fc93b208387d67cc87425a6958d083d3222749379081c7425ba41df386876d075d32257495ba57195ce2a6818a02c41d32a7829e0ce41b72a78f4e0a79e99064c11642f41635e2948a27495dd055c1be0db85120ed87ea84a41472f88c0636d83d9050d5de5d6a1565e2412f00488a21b640fb50f87f64f840d753987424f340cf07690ad032c3160c740c31aa871102dc6aa78840b32d49bd902ac21608899d5002c21e6a64003002820e000409f2f480a901acc461678d15016ca6219440030168d4e38b8d5601a8c2e0028c6e000809e32d80b258580c205880ca43b85ed02cc0ce20885ed027c05a3538d5601a800a000a14a592841202c81624ce80b6245809e01f40b701a800a016a14a592801e30b80b611880f902dc06a002841e0168d4e38b8002852964a035801e0368c6e13a89f202d80fb4cc843502dc05a3438d4e38b858666985ee001881e3d6923901ac00a136800201688522088d5632a8162585400303e909601a8002002841e0168c6e30b80b684e9ec25928e56007803237a84ea06d40b70168c2e03e806a02d881217b8cda1648d1502dc00202d8b66016800a35580fa01a891607f964a10480b204b40b7002a14a104800a31b800285284a202c805a35580fa01a891607f80b604bd1aa027c52a164809e1818f5e7a589d6131815502de14a002800201a80fa07f805a3298d5631b891612891aa02c801e14a8592226809e06485f902acbe6345406b002805a2148d5643b8261000c00a136805a355826a05180b603e81fe0fa83f600284d60168d560ae88523ed853e32b8caa30b8c6e05e80aa3458fca46a8bf6335897e04b88ba2c6800221487ea129800a016848684988220ca865637f9622191814227e81d2381806a76f883287a406b1828f667a28e9a075806a23186222218c2a6ed41d7693852e68e41d329e948a3dd83a63ba9e567e695d657089a656d412f747812e76b414700284da051805902dc00a136805a03e80b60024147355826102dc52a12981fe214886216e8146167825632b80aa06486023e7809e02d9a59064cf663d79e7a7a581561029dda6f296de760415774a8f3673841471358435030c0c223b814d050cae250e400b00280fb3538059030c0c207480f904bc52e76040c30309a9d002c3d600240fb6f0820a76c40c36d482166e040bb00ca06901cc96e05d400b002805a01c858604b407302e800a0168d56055852a164809203e84a632a8cae3fe819205181fe01c86063d99e7a3ce80c21029cce74a8bc26ed40c37538762776407373e80c26f09dae01c840a86a8141051d61605181d308882066f34147030889276c40fb0759c8e00284220168cda355857230b80ba055852a164809207580fa31f8c0e7b481fe0028ffa218885234d81920fa87ea05b81d24ff814652f40fb07f800a2d980fa074c1d2309892201d8ffa09186063d88ea60508909075c0ba0168156024800a164852a3558ffa06481d64ce94be0619645075c1d2309892209182224e441936d49b8a6ca80fa5809a9d055c05a30b8ea2002412f3368bb903edb526ca84aa6c140bb08f812e016800a32a8d5602e859203e933a0988ffa00240bb002812e08f805a3558cda02e8156098816a44b40bb002805a32a933a02e885104bc4e204b40fb) (ReplayFast.packedGroup 6 0x352828a0aa82324f595820d480e202c423343180d61f88e623f4420f05581ca0e3818607f80fa03587b60ff839e0db8c522b5983e3bd8ebe083812e05b9ece2d788e610583d22708caa10393f2392823104bd83e3bc900a26a818607f8ace352a0f6401828a35e9ef632a941250c81364fa89c203b812d0e7c3fe5b193e2083c84a0ff8156072838e06181fe03e80d61ed80ea4a7816e7b388e610583d267c8e4235499f9055c38e07280fa5b180d61ed815643194c208383c60db8c522b594462c29735083c16e0618ace0a7839a3bc900a2828d7a7bd8caa0e78c520839735055c38e07280fa5b180d62b387b60ff83aa0f693da0db8c522b5983e511942a3ba89c27bd8de60f39e567b38b9e3718b0e35b81567f943db0358ace31f884a0ff838e07280fa1ed83c60db8c522b5983e3ba8ef2795900a80296b606f83da05b9ece59e89c25d9973649d9ef60f38d9a49143db28281b635e80e67bd8caa57e43c703e96c656e43ab0ff81ca0e3818603e96c60358ace1ed87d6239816e514829e0e68ef24028a0a35e9ef632a839e08389d25c8439f565872e555438f07281e2035838e431816e0a88a960e7836e53097ae51883c62c2973d0e7d6c6571438f0ff946203581e20e3816e7b389c223981ca5b197ae571883a5be438f0ff81ca51882a35b187b603a81b657141e303e9791072c0d607296ba4c341cb07880d60a890c605b9ff626280fa5b181ca53089e22dc95164f394a654c8a962c288aa80694fa5378ff5072d4c24f29512526951a2c28a9607288aa53a8dd60c087fa0f1977a2bfa015078c39e03596c603e82a27fd898a431816e2a794c20e3951686e953203a81e10e7d6c6529438f544949a37e95190a8c0fa549951626a96c6529839e0ff838e5398dfa54c89c27b390de05ba1ba0b882a2714438f03595162ac952607f87e223981b20ae816e062838d0e7c3fe4f3436b7b3816d0b9ce42618426f0db85e109ad24239da0f1083c7fa3a0420732a94bd041cd7a04141e309a8fce89b40fb32980d703e81e2418948a03580fa418870209b82e210089da2eb8a5e7c98b0e083816e25781e20a797a608198464009e565f289c625e8696577426f03e906208380d61c0816e25781e21ed87d61f882ba52297a608783725e2420f07897b903ec1e203e93ad081c98e21e89fa4379c51078c20e41881e2035820e1c0816e25797be5ea949208187425c742071ed87d61f8978e0ae837208741e30839062035820e1c0816e100895e1ed81e20b98dbe0b88206509991e10f94520aa817a276887a09ba0127154207035820e078870205b829e25782e608182e210089da7c98b0e0da8b361d097010dac98e6fb42e71c0816e27890f625787b61f587e20ae818e0b9943e51483723869f2621e8b0e0c58b3651a43172638b6e3f89e190b9c18e0a782e621e821e6118afe0db837240395b23fa89c624b898e5dd42e70a789e25da8372386848e0ea95ba3ba89c62db9795078d462078976e1f58315078c70205b848e07895c5083c0fa4ec80fa0358dce4e4820e4e89ece431921e27389c20fc884a4bc93864e793222ad88fe22a82f20b987424d742e70db93922d68b721f587e24de82ba06c8e1a1fd818e6189bf1083c0d603e93922d68b7227889fa083a07a4e1836a7cca0ca402839e2b48aea0b9939e4c888fe7bb836e38e90250e7d35e1d092f10dac9fa81ea1a24e18a9a4e487b61f587e24de82ba0dc818e08792f22b48eae2ba898a0da939d083c0d603e83fe08392f1087c87a0a7912278983a9035d54a03e930e0879062035421f55280fa08787d64c394a65539526543839e41893cd0e7c70254f895e5458dce10082f22769f262eb8b0e2948a5e4979531087c0fa078930d03ec7b603e921e43183f2212839e102821e0f687da11cd48a57797ee5ee971a5e28b5a72643db7b38b5e2ae81fe06c88460ae82b60f681fe52295de5ee971a85b8c521ce975a5f2966e26d84162ea44132709705102c39e08780fa43183f27b3921e1ed840a1048c5227097021d09469104d58e1d093e1102d4620c5c7425be421f07f80fa43187e206c8b5e1b087d60e7884a0fc8aba7b3921e1ed82ba06083da2e08b5a26289ce270821e1028c520c587f65f3440b2d695ce56c95e210283723868e4244243db2fb8b2a8988ea10e7d54a03e839e48780d50e7c0fa431884a0fc8b5e1f587e21b0952607f81b2529954e54382ba1fd818a2ca8bee381858e6e740fb03e954a0e797ba0ff8ad21ed82e65778c522ba97c90e7c0fa552816e43d87b60e7816e43d948a5ee971a0a78a9e061839a3528ef25e9900a1c98a0a281975a21d83da87583f22059a8e81543db0a78d4a5e98c5206d9ffe5f2439f27887b61f587e252297ee5ee81625e282ba49883f238683723a38eea5e98b6e0e797c90dfe07a27095be314979903ec3da1ed837e03e816e10483fe2b48bae11c82e720782e511cc1862628a9a81e89c211c8c5215b970111ce1d6)) (q (ReplayFast.packedGroup 6 0x72d2625ef418b21282721ab8d7d061cd7a36b950a05b416703c976902ce2e202c414370b9dc627f9dc9041c84a01840b31f882ba02c81064b292d205081665774143041a13a5d6954a1f5978a0dc87b68208f063bba19a5ee410702c87d6041950e0509cb24c34143462918e05994a684e94fa1fb803a550a0827959042463918a038816e2d190d241695326499515041c0b21f5814284e9cb22d387b604181864de926e49a972e56c81820c0836e0e98eea3bb9e56411a06e41697766499769061c1062a98b4e06193224908eee4118b8e26b95c5061c7b60dc8b4e038816e055a0823c18eee86692424e441574db89425cf414302c87d600e92ba4af8166576814272c93a5050c03a4af92ba5e1a13a5d5a0823c18eee4908b56016816d041c8268c340e37d6812e2c4964d02cc0b24f3954a84e873653e4093138809228940b302c87d6038948a0418a4a4f8410750f803a52088220dc8aa62d38b6a452a13a7d6812e041943686f8e1605b946a1fba08227886ee3c1a2a60d140e302c87d61ed80e24438b4e292a13a04b816e0a781420c781471cd95a1038c03a03897e104bcd3e208870e016410707aa071016df5a208957211f8b1201640d71aa999d02cc7e20ae80d652280d602c8b5a1f5803a52092f250f8aa626ba08a49840d702c87d600e80d64eb97e20b19789035c0b22d687d600e87b62ad80d64e991064de91020dc92620ac8eee4e790467f689a66499385035c18e1f587b603889ae0e0919a411926e49a8eee60f839a0db829e03595b1038c03a84e86a102cc7e20ae94624e480b21f5976e4a5929a46689a25eb89b26499791035c1ee05b40b35ed803b02c803a1da40a70db9f6e39d851100ed3d202c876a02ca0e6029803a05b812e0358ace03881867de8ca60ff912a0419135035c0d6055812e05180a602ca0e61ed948a41897ca31493ad055c12e02c97fe05580e206183fe444415705180b25ff95dd04bc146035803a05b80a602c87b6055969a0f48d7a419812e5e9415700e816e02c97fe029a0e60558ace0619f7a32991a604191b1055c146035803a05b87d602c97fe02987b63dd812e08795b5051c0d600e816e1f580a602c87b6380812e05191ee5ffa0e60559caa7c941572d6852a08892f1051cb5a0a781460f4826e1d1873606f96322109739051d7fe839829e0519f2627684022c48bae2988e5634695ce87095b9051c9fa0cb8e02051412f04ba07900ec0b25ffa0e60488aba2d7870234f9f5a791865200e8df1029c0b2839812203587b65ff95c64a581865ee91ee029946205590c636c884a11f418702ca0e6048913d029c0b25ff95c603587b647b9462029815743d816e0a7826e1d1873606f9646210973d051d3e24c895ba57780ea07540d7035a33e02c40fb062930d038c0e202c40d710080b2839812203583b234f80fa00e92b503ec0b203ea0e603583fe55295324c395160e193cd04bc0b27f1a0e604883fe2128146325847d03edf0e2c49f5a02c40e33779e4a7fd8b1243f40d752997fe02cc0d603ea14203880b203e812e05597be431816e061836e4ec90825c741875b180b2578415703580fa85080b24ec80e203e90c605b812e055887a22f818608c41571f887d604b80e203e90c643d816e02c96c657293960a897725aa946649088d23baa1165d0412f02c812e25797a904bc0b24ec80fa07880e202c80d67fd96c61ed837d03ec0e202c96c603587b610080fa04b93b20ff97be07281860db8c52083815651ba09205b420f0618b5a0db83a63bc8ee631482f24a794ce05b829a1049ecd072c3fe4f995921ce8caa55a412f03e88be21284020ff80e202c96c603587b61f587e223981b24c6816e3989352072887a22b9b920a792f64f99442314836e1fb812d072c0fa10083fe03880b251982a24e540fb0ff80b203580fa32994565bb873a48d40fb10083fe03880b25b180d61ed88e605b8ca656f94564e2923e06d40e355380b31ed81ca08380d603890c605b825203e83d20db824602c8ace85092f24d787160aa936e61190024048f8a3bf9f968a78b224de40fb03580e202c80fa8509385094c0d60e780e3072838e0db831610083fe091820e2d680b21ed92f24d78ab20bc9c9a8bf83d20a693464de87fa05b873a03887da4db82524ce438f100838d0c5c40202c80fa4e1424707280b208387d61f880d6239816e27883aa0db80fa09183c621e96ba53083150f4c36e2a243172d6939e4de82ba28a8e1a0c543c75ae93850eac0d6091839f850838f5b180b24c8424703588e605b80fa39887e21f5820e02c81ca5b18ace1ed83fe100884a06c931a063838e0dba19a3ba9e5683c824621e821e6e487f64b942474ba82464d9438f4c78e5e4b7420f02c80d65ae9391055e0f650940b307f81ca03e80d61ed838e061815608390c6530816e21e929e02c836e3148ad683d82325b38b0a50740b31ed81ca0e38156035820e431816e4a7887a2a594c206181fe03e96c6) (ReplayFast.packedGroup 6 0xf895da036803a01880c202483e2576884a1f895420ae87d65e1837202c97ea1ed818a5f88dce02d8eea04f40b71fd8e1a7958f8a43083be07790e2391409300e806252080925d5872e5998caa1cd97e1024c0ae00e80c2101884a01887e255082ba4e981821f597860dc80b25fa8e1a0249e125f197b606c8a7a49889963ba8b6e0b99109024c0ca05b80ae00e80c21018322018948221287e24e995420ae87d65e197a203a97b60a585f65999eda788848602d8a621ab86a602440cb02b803a01894824e9954203297a232997e21d18cae59940cb1ed803a4a797b5030c03a01887e202b93a602c97ea1f5978655082ba4af92ba035948203095da03280db5d58a7a09a40cb018803a1f5978602c97ea4ae92be1f882ba02b80d652080c257687f64e988120c48222729848617d9665030c81e0c280ca19e82ca05680c1035c03a01887e255082ba1f5978602c97ea7ef815657640af00e806255087d65e187e20ae80b25fa861657680ae0fd815652040af018803a1f5978602c97ea1f8861657687f6550837238682ba2dc92be4ae87b607294820458fc65f897a23738aae0359756036830283c8ce25f18f063c288aa3bb80ae3f740d700e806207294821f5978602c97ea18595da1fd8812729823271b80d61309665072c06200e87d65e180b25fa87e218595da55082ba055d6b63c18eee04fd2625ed40af2b98932631406302c80ae1f587e25e382ba5538b4e01893b24908eee411905a5ea8ca6055406302c80ae04f95e255387d65e387e21ed80625fb8aa607294920fd8b925d880da0c087ee5f3965a1bb828a26681d5072c0b202b80625fb8aa655387d65e383721f882ba1ed81ca3279209072c84a08397ce0ac97bd018c0b202b813e578954e2d387e20ae87d65e380625248caa07296723298eea5ea9e5603c821e1be97ce1fa820d061de125f3413f02b80b21f587e25e382ba5538b4e18593b24908eee411813e055d7ee2a9a0a25ef413f02c80ae55386164ec8b4e1f5978e1f882ba4908eee411905a047cca65ea40af04f80b200e87d61f882ba04780ae588981e081836e2d3803a1ed87f6399961609a92425d68eea2049e563e2a2d614481de09d97c902bc13e04787e20ae80ae1f587b6062920e094816e2128156543930e52994fa1fd83760c082ea26b9525055cb46061836e055937a4d0972d055cc7e38687f605583ee3388d1a13985e617b8caa89941570db8155061d5b24c8837225095c5047c0ae02c803a018962202b813e01883f61f882ba1f5981e0db8e66217978a204832e5d640630fd87e20ae87d62b7818a0918c7e04280da04784a20488116108806104fc95a02b40c30d4808e08d40af02c803a030962203087d608180ae1f88186030813e0ae83720b18e66577832f77d8f063bb92625ee42c7399975904fc7e20ae87d602c803a185813e081ce665e2413f399961646689b226897a678497c9030c18602b80c204cd4fa1cb8205030c7e20ae87d602b87b60b1813256c972e0db9df60308f0504cc2c62d381861f882ba02b8caa329832e1fc81321cb956609a933904cc7e23298caa1f58346212813204f4347329820e04fc72e559813e58c432f568973a86f87f60c7c3325cf42c706187d602b86160b1972e1cb8caa58742c71f882ba32a8ca60b18316466872e10a43171cb93390b1d36e3899739061c7e20ae87d602b943e50d93ce0dc81864f89df63c18eee4989461061c7d650f87e24f38b4e399948a0ae86164bc92423bb90464168ca651440c33bba19a5db40af02b80b200e87d660880b200e96221f581860308aaa1f882ba204803a1ed8372166820e39997ba0ac97c9061c7d602c803a60880b200e80c2588803a1f886160ae80b21ed8b4e0dc8a2a0e98eee4118e6658583825ee40c3399948902bc7b61f58ca6694816e02b80c254395b250f976a0f4976d030c7d620487e200e8c9e02b84060838122694816e8c68ca638680c2061951654c94a626683761fd82f20ba40c31f588121f8803a32780ae101820e694816e2a482ba1ed93e24f3946a0dd82b251840af69488128c687e23298de618583222bd82d647280c204d83621a98e6206c80ad0afc35a54340db6208b3641381ea350811e79d80da17a41e32a581e10a8c7f21fd9599045cade15083f60d582be042824643b8c92045427706f84e6372411701581163a18d2e3b74133272904e07a988245688b604c41e30c08dd62788b7207890c9062c18a327425314a824632a8ca613c921a7c6823714a8fc26718f51018c52a13c8fc2018823658f42472b7a09e1d6835108cc3121af86a67c840d70fd985e035a0b1056c30a056a0360d442231c2871a1aa9885087c99a5258fda7f64187694816e379881221787b60dc81861b19f5631a8eea3bc80c2324861218d86a618e8f8a40287723dc912213985ee21d823a045824202b420f35083a22cd41ef1878275078c30227883762a588aa3f79bf23c2895658441d77d997a9)))) (q (q (q (ReplayFast.packedGroup 6 0x29e15200640772a49436329829e448973a2318339006c0761da807600680a64de80620a59c8e5e2943e1cd972d01dc01a08f811200680764de816e2da96e20aa978e04e943e72382820d587b65cb87ea43a413b0db82f229187fa38f972e8528ca61ed80925da4113006823e029c16e00680764de80622a49c8e09a87ea50f82be0bc9be63c28caa3b9961e32981660ce407703a95b1006c13a01d811205b876a0dc8a9227880ea2d38b8a2da837a58582aa1ef93767dba212000928e3ba8ef23bb8efe4b392c60838e1a1fd81623e2900a4118b0206787a21db965a0298a06475891a5e9861a33281520bf894621f801904ec07604480ea064813a66481f61b2958d07dc0ea577407701883d601d81122e296162e283f607d40770b1811205b83c601d440b10181f50f1c0620f540772e280ae3d580765fb80623818ba50b1c06204480ea0b183c672393210f1c0ea0a595de05193e10b1c112064c0ea0f941138b884120b1840a0dc816e10581121ef9f6e3ba9e56329a0825ce83c65cf41132a489e22e280ae4d792260ae9c8e0d587b61fa811238696d60c083ee29b86ee229894a4139701044c3f648b96da0c0965a1bb828a262811277f8306064441705b8a9209c828235e93764d744130b1840a05b84122b687ea04e99924858d3a10582aa1efa1be59644171fa94265c08aee2668385104c16e10282c62e2841200087be1f0942601d971d104c3722a48b4e1ed820e14a84120aa9f6e3ba8ef23bb8caa402904628191d6105922252444170dc89e22d38b6a38680763eb891a518441350989d25c742c7102816e0b1a2e20189c8e0dc8a922788b4e2e28b6a1048c7202b936e0aea0820c08e7a4ec8f061bb8e1a29b901a26288a624f88fa5f4939d104cade31f806272383722a48b4e2e28ca63798312322827235e8d9e02b91060ae966213a8e7a4e187ea10491d68909826412828a3eca28a79a4413262899a3568d2a4e742c78b882c50ddd4520cc94610c7c31e5ce42c72e280ea102816e0f482c62e28a9209a87ea02ba1be83b86ee3c18412105949232a8375105c3722a489e22d38b6a386807629b901a229893e4139469104d43601d97610b1c4060b1440b05b840a32980ea563840f56e83c657143531e780660d4440b01880ea4c89c8e4f883d203a95a20f6ccaa1cb95650f4c06285241971f182b9052d4367d096d501dc7f638683722a489e22d38b6a0a796b60bc8aee3c18f0a8738eee78b901a3b9a32e448814a0ce807623181963aa9e8a2828c2222042830fd831274d9a8a0a091c90e8c2aa0e843c70aa8c350ead40a82843830b48dae2449ea208d4233109841a08c43632d389b2286905903ac95a03a41f75a181f50b1c0625a180020ae82931f0937908fcb8a60840eb0d8876a03a41f70ae80af0b580ad040c2c65d840eb04081f603a829a0a4880a08f872639382ba0e88eee41183825cf423f04081f603a8616061c7264db410307d80ea0a68292185810208fa25e06190463bb83a20ae87da79c41872d39fda15f89a2061838f39997c908fc1f60a6880a3298af639382ba0e88eee411873a15f9631040cb8a58581022e29616329938605b8c364e440eb0a481f618583624d7837a03a822b5b5872e32a95f103acb4e20b8ca606f96ea03a89b241690563b09e7208f8229040c9ea2b081010a4c1f618583620ea83c60e382920e643c72e296161c9936e2bd873a4ce43ab20781f618583624d796e20dc83aa79090463bb88521ed84d10eac9b226896ea78497010e6c7261ce8caa582438f1d0829a2aa978a0dc9ffa5ee42930a68b4e0e68ca605b838e0a497690e3d3ba26c873a32a96310e1cca65ba41f70d8876a0e183623d581f627a8ac204094365098caa1c893fd0c8ce426c541032028b860c88de6329a25e04041f718592f20d894260e1880a05b82aa07d838e0e8c7c647d41f73bb904607d91d50e3ce4e0ae41f726289a207d94690e1c3860d887690e1d43e0e1838e52486160e7c7be0dc92f250d9f963e48efa60f94610e3c38e0d88f560e6c32220589ea2e18ac23798daa329871a3498bc90e3d43e0e1816e18583720aa8a924bc9ffa51843870d894250dfc7c6000437b84497190a4c9b203a905a609904a3ec8ee623641ef0a481ed061c1865ea437748197610d8c81e09a435b27e92a504fc56a04f434701899d10cbc06246841ef0de81ed0c2cb5e10342e719f8a850b5c0624aa42cb4c09ea10acc06268a429701899150a3c06213f427700e886109ac06221442533768d35091c0621b5423701886dd08cc0621b4422301886cd083c0621f9420730282d5079c06263241d747f8499072d1fe491418b01881e5056c0620a341570188b3904fd16a3b141170189879036c06211340d742990f1032e1923df40c33238be902cc06211486de02585a502bc7c200040932ac8f4e3ba8ef23b9900a278829e44890162308339018c03a02c80625fa87d61f897860ae954202b93a60308092) (ReplayFast.packedGroup 6 0x41090467958eee3ad943e0c48c9e0fd81ee044d0aa7a1813a0d740ff6948075031c0762e2811207d80fe48380c605297be5d887ee0c08332047414b14a87f6386814a1ef82ae329973e38687f60dc8b4e0c7973a28e8a4229382fe2698b8e41090467958f8a430a2f63bb83be0778e4660f81cd052d6fa5b583020cc838503fc1f604480fe052971e52487265d8414b86f8b4e1fd82c683b83323c18eee3e3814a7e5838503fc1f6044a1be01d80ea2e28dae31d80ae08c82522a082ba0d18c3a329968639e84061fa904e0dd8f720488aee37880fd07dc11201d80ea56881f6483958e32a872255941f703a95a20f693e1044c0762b08b8a694825203182be04481f65c787be0008ca60aa41f72e2807669480c60af81122b082521fd8e1a3298caa32783f60ba82ee08b87be07d800108bc9ae2d396ea57c833241680ee08b42ef0fd80766948b4e2e293864d78aa226987be2e38002410884a3e2909235f42eb2d3939259197922a889b241680ee1bb822f1249049044c52a01d9a52329811208b97be5c794923cc97a908bcb4e1fd82c60ba82f208b83325ba42eb2d382c638687f60dc94260dd94521ef8a3a2908a4e0bf89a62e390427958f8a430a2f60ef81de0738e450b1d6fa08b94610afc0760949a522b080ea2e295c65638ca61ef95ba00089a64ee93e20aacc9e0fd81f721281f66b68d7d0a0c5ae17a41670bc9255044c1fe05981120e6839e52441132e280ea07f8111059d4265c796ea2aa82f21fd816508fc66671941f70c48de67bd8caa327884a35f831a42a98e60d740c708380c607d422b0fd9c767cd89065c741ef0c491c9065c9ae28541930be81ed04ec03617640c7065800101dc0c6201816e2a480760aa801a03a865a04e81920db9ffa856a2125ee419387598260f989a26488d3a573413b031807600681fe05b80ea2e295e6064880604e8e4e0ae8ca60db82aa2a481820e8906e3ba89b2795973a83c97a9064c0c605b80760068a9203a880639382ba0e88eee411a0a257140c701d865a1da816e006807603182aa2a4823e0dc93767fe8d865ee40c705b8a9201d82aa00680c60db9ffa196822a064976e0aa8b4e5288eea3bb9e564118ca6820905a5ce422b031836e05b80760aa865a00681fe2a480ea2d38b8a10182e23279bde86fa21e801821641b40c705b80760aa801a2a480ea56c83727fe95c5029c80225c407700680ea2d380a601d80c6563836e08a96d684d88065c7a0f28498e4e3c187b686182b908ac62e71f8379031e15201dc0a6006816e03a80765b8958e0dc876a0de971e1fd8ca65ba89b20ba82ee0c080c65b541930c480c78bb91c901dc16e0068076029806221487ea20883d22a4819204083021bb89ae03197b906dc38e5f3419305b801a01888521fa90d2208836e2a489e22d381b6329819106dca9241689b241282ea8908fb20c09f765cf41932b7836e2d397aa5ce92864a0979629b88a68908c92262a02a3a1416726c86ed058d7a639997a901dc0a6006816e03a8b4e01d95b20dc8abe47091c656c80622a489e22da83e65788ade3868c923298caa3a195ba5598d0e34b850a41689b203b85b2410904a05e8fae3ec89ee23e88d652581be229898657340a700681fe05b8a9203a8b4e2e28406058819202994260599e4206d87b64dc4193058836e006816e2a4819208a829e7fe96f906dc29e06d821209b422b064942507dc2ba02b96e1064c0620588b8a03a801a07f840605b88561fa96860db82ba06080ae50f90866f941674128ee64118eee4109e560db829e0bca00a894a32d058c0ea56380a700680930188b8a03a81fe48e407703a8b8a0ae80ae56c401b02480760068b8a84d9615024c09200695e601d80a605b8a924d782aa4ec816671f81624db41674ec8b8a03a84064bc8a46054c7fa327936d04edc7e044c406327409301d80ea4c84077006816e04e8076044809205483f628ca1360db8a924a381023e683021eda1de428415305b801a04e807604480920db816618b880e054975a1d09435059d7ee1d08f55024c2aa2a48e360248f560fd8a3204081631fe83024288686596409329187ea8568e36399836e2918b8a38f82f22da80921ce97a632b8b65044c07600680ea0f9920204e80ea01d801a0f9862e04487261e6407705b813a0aa801a579816201d81665d883021c9949272383561ed87ea5964167058816e04e8e0201d8e6a4358faa00695e602987521b8828252487fe2914077058836e05b813a00680a62a4816609f82aa2a4a1be01d81921fe9fd1064c7b650d86862e9407786f89e65968ef23bb87fa3b9900a4118076475416705b82aa200828237982e221487b61f68f9a0ae8d7a32a9f563db8fd61a38b327018d4e3909c0d058c16e04e80ea329840d054c16e8568a923e687260d6413b006a13604e80a65c7413b00680a605b813a09f942504ece360de80ea5638b6a08a82f20db880232996ea21487b63a08e3e024411303a95a1)) (q (ReplayFast.packedGroup 6 0x2d808603b80e602d8442001968639e83e21fa8a7e02497864ae92be5f8975657683028208f063c29e2e3de812a27a8ac60b482b20cb8da2009830631984ea062412b374844205b8b562a6815618486fe11b98a60d2815903bc17e03b40875a1808639e40ef02d8062852954a53e80ee046c7364f340ef05280ed03fc3fe5a140ef02d806211940b705f80b603b80fe04680b604a942616596d504ac12a00e88620fc95a21ca95dd04ac03a86f812a21487ea04b829a53187425ee412f1a7943504ac1864bc411b0398caa02d803a852819103fc14a02dc0e604a81c602d81ce03f95425c493a65e197ea520811a32c97a204b8af6576412f5ad9e0a059411b03f971202d94821d097e103fc0e632a81c602481ce58840b7071812a039831207381de55093a604680b637982722b7812d02dd54203f9bb257697860dc97ea5f88dce20480b5077c092074ccaa58841cf49c8129071d29204ac17e29f812a5888092071971104ac0e632a8129071c626024819104ac19204a86265c4419353e954a1ca94e5047dece110803a04740b3110896602c808a125417f32a80e5052c03a534412f04b884a35f871a42a84da7ea412f0c4a0d23d284da4cb412b0778091039c0e604a80ef00ea149039c0e607394be4ce960a04a803a0ff83f221493fe55987ea0bd873659b80ee591816e0a794c504ac0e652f9666044ca7e02440ef329803a04a822a05240e7044803a85281ce04483f200e81f621487ea03b812e05b80e61cb95a1039c2f26f9872e3c2936e3b980e6074412f044803a2ae8b5e7b39f0e233811f35585a903bc11200e885229f81ce0fc82961fa83fe2e281f650f94364f892f24519142524837282083022dd8e1a3758f063c28f0e3c58eee3af811e05b89e22d5812e064817e2c0948a39b8ca64369462514890203b9e3e0718e7d047dece270946228f9469044c1f6073811210180ea047881639e9482076c73a5c4411f07d81ce044840603a9482047881e39e411f0769755044c1f607381e24a4811e0f48092046884a044411f07d81e24a4829607383d202497ea5f88dce0f895da047837258580fe046884a02dc0b63ba8755078c29607383e207d8a7e02497864ae97564af97ea5768e1a8208b720a88dd60fb83023c18f0a3e39f965c482aa3808ade4838e6e05b8c9232990d62788b563a197a240c8cba0788a963488c5a3f742ab29f81f602497561cc97e10a5cabe1da41f707d803a85281ce07d83fe08c422b31f967a09484e907dc1f6073822a01887da21294e608b8112091c73a4f342334f3872e53e422f539872253e422b8528852073808607d88524c381ce0f88806529954254394fa8209e564108ca65458aa2828952507dc1ce079962200e83fe85293ce1d1872e53d41ef00e83d5079c3d60188769077c7da63b41132b7831235f82723298111076c7265c441cf09d81ce21887da06841cf09d8c9e073886201887da02497561c89711073d4fa5a1872253941b72b7835238494d682741a3599809252f419f1cf9e59065c092046414b0c285a904be0f23c58f060fb8b722788b562a68a6e2c088a625488fa288946904ac04600a81aa66d411f8699781046c00203fd7861ef9711038df1281040db03382d20798ac618c934a04a9faa08887ae0368481033c2d22b18dae0e08cb208d82461aca345024c0ea02480c657791c64708076399805a5784093031807602480ce03f811a39980e25d8872a5c740ff03380fe0dc92720478aa6399971e5ef87be04b83aa4ec412f033927203f8b4e0478e665ef8aa602480c601d822a13e8eee05890467ac411f033927203f83720318b8a5ee971a5fb87be1fd811e585983e3ba8eee795904683b8a3a828411f03180ce5c697ba02480fe01d8b4e13e83f65e99f362a889a60a2843a2e340cf02480fe03180762e280620f480ae72382ba39e87ea0338aa639980e204097be06593b1033c0922e280fe02b82ba39e87ea0189c8e0f480760b481e60dc80c62d38b6a4b497ba5d693ae820830226b8f160cc86ee89097a628b8a363f997ca64989ba22c97ee4978e1a2d2409303f80c6024876a03a837a3d587be1d08471024c0fe03a8b8a10280ce0f4a1be0248aa601880c601d88521fa83321bb8992047910e04b411f058a2a206d40cf0248e6601d92964a6805a5ef409303f80c65ee948a2aa82f2033975a1fb83321bb80925e989924eba2a25f240cf031948a5ee806203f80ea2e280ce10193ae64089ae5fb87f62bb40cf031948a0bc8aaa5ee92ca4b480fe01d8b8a0a597ee1fd80ae0cc86ee0ae8162262899232597ca37b80cd046c0fe0dc80c65ee975a5c687ee82083021ef83323c197a63bb926260f82ba06793ad03fc0c65e2926a49b8076399805a5e340cf64d81da03383267d2811a22381a249f40c701d80c631e83f9031c0ea03195b25e3976e03f972e0c087fa0cc8ca65da40ff03a80c656c976e01d8ac22d380fe5b89ef63298caa5da8aa22698b8e) (ReplayFast.packedGroup 6 0x1c980c60b8810a5d44207093825613885c235641db1519ebe2cc405b016811e599405b018811e071948204781d900bc02e01641cb00b81c907dc02e0d941e300b847d077c02e1e941d700b8c0d015c02e01541cf5ef811e39997b5071c3f600182ba09f82d621841c31de87762f341b714c9a3106cc5461df806d06bc77a21741ab0018d15064c1921a2823d064dbe21989bd5059c4c21339a2d014c04e01486921a39dee06481666fe41a7198868e6de418746e8e221988666061419f32885e5064ddee1939c22009868e6539bf5062c37a5c441876fd816714d9aa904fc166061866604f9c19061cfa26cc41673e0853a15486666d340e300b802a2038ada4d880e1056c166199815905fc06234c414705186921999dd1059dda26dd853675f41631999b75056cf827074147716866a70e41331569dc104bd1ce768855a6dd4123538818e5b2410f1b99cfe15a8b29031c02e00a80060ae80c63b391ce19991d238c82e20948da64a840ff1df80c903bd8fa19998a1032c0ca16280ee03f85763c840ff1989da103bc55a3ca40cb1c18e21031d8f2453983502dc006083406f44e8961014d1b646e404f032a1ae743404b02d8bbd011c42210699b610c402b489806e014804a001804e00a8046107842603181a629582da32a80ed031c41a10780060ae8c061088be210991ba19886ea19a8caa36e9cd501bc0521c891dd014c04a0ee80064938802083404b00182ba2ff84221068be2345854d00fc02e108a16500bc0fe0018c0201b8bde048802e21c8bfa0148c0a21b804a00f92d25d2a11e0f281ae34599222c7810d01bc86e048904e001802e01281a60ae80c60488bfa2f78d420818572270840601b924a09a8d1611a9115043c0060ae802e2f785b2151806211a40c704b813200182ba04b810e0488b7e53c802e3008052012803e46392be441925201d80ea031818249e98524b5864e48a83021fe9ae21f186665964133530812104bc3e204892660ff810e0488b7e53c812e21a89124af8076463412f2f780062fe8d160ae802e11a812e212918e23d8b2a49492d600b8052012803e1fe985104bc5220ae40ff04889c203f8121043c02e01281a903fcd4215c40f316487c9031d5e603140db29687cd029c0a6024862e2e280f203f80da0439615036c0a6024807600180f2036862e03f837a03a83e60db8b4e0ae81822be8eee411905a04b8cae058412f07f837a2b180060ae8b8a116812e2d940ff029809220080f201d80060368ac63298caa32783f6856800601d845a2d380ea0ae80fe4118eee04c93220db8a2a0e941332d380ea06083a60db95ba0d8956503fcb4e0ae80fe060905a58c96ea04bc42e17d81b26bf40ff4e18aa22e389a64e440f30298092200a31a18b8b4e03a807600182ba21487b601880fe04a8ca6324825231f80f24f894522a8812e3bb90462e389a6518412f0db8b4e044c1120e940f30248b4e03a80f204b873a55940f33298b4e00182ba57c922a5ba8c0e0d880f24d7821e5c0890e2cd412f200829a09b873a06f91e2075412b2e2837a3d5873a2d940ff2e280a603a8092200885201887b618b8b4e01d8006217840632a83e60de8f560a6826e1d081be4b4810a03f9965029cb8a029812a214806249c81d104ac0a62e2881a07440a72048b8a04a93ce214831252f918a00182ba018820e49c94e63ff954e588842e2b780a60f3845a32783f64c385f63dc9d0a3909cfd04ad4be1ce826a53941130638896279410f0fd8a31042c7de20098c27888baa09786423268c8609081c903fe31a6309e22145863e1ad810e42c849d021c6b687a8545001c08609a881203f800604a8086042806272394825d5872e20f410b021806285280fe04a800602197e25d581c21cd948103fc08609a80fe201809103fc086018a14a0218006044806272381324f3408703f812a5c4808632a810a03f812a00197e21d08b92520410b03f812a021975632a80fe04a872a5f840ff0218a7e02482965538e6632a9549021c12a0519712051812a5998086051812a1ce9481021c08604b80060fe814604a9c8e0fd8ade06d8c9e31f810a59984a2329816604880fe5bf92125b497165b9958605696f503fc0060fd812a0518c9e5d58a7e04a80fd056c3023758159059c9ca35081ea35685a2099415b32480062638a52734816e3548d560948c0e1428281051ca7e0248146055d4be09194e5051c00629f80920fd8c9e08b94bd021c12a04480864fe97e104bc6160014087044812a00183f6217a31620480860684113044812a0a5962104ac006047c40209d40ff1c881a103bc41a7b183c1039c36e81d9be502dc2e61a0865e6ff40b34c480764ea4087067970e1c89751001c17e02d8062852800602d80860fc9685021ca7e021800603b80e602d84420188e7a047816e05680b21ae8d7a03f93ae577969252240ff2d580622a681564009e5603f8ba605140ff50f93e28209435021c0b603f800700183d202d4007))) (q (q (ReplayFast.packedGroup 6 0x2de851e33a9982006a22e028866e89c805500cc20605f8196001820a07f81120ffa35a053902210d80323b280a900cc21e008803233680ba04940ab05f811208281fe001a35a053843617180a9053c20a07f8196001a35a05f83f20ff81120ac82e2084820e0078022023821e05381fa27084560309425053c17e044820a0658212001820e008821e0238cf60ff82b20b881fe8d683f2002814e27080c250793d650687aa4ef421f3368159084c3fe00182b20b8816e09181fe8d685b20068c4e08785c6008808e002815a2e58bf653f40bb16e815a1388cae02e420b4d7811e065c112539a12606542070448861080c1da001417f044885101ec17e01e41eb097800505ac256001415b08b800504fd19268d40df16c820686540130378055002c00a004813e0829a0102ac00a111820a02a9a01020c9c23508082056400b0808009020c1ea020800607c8cda3508c2e05a41f300ea35a148416b2708ed235641630488d59020c16a35089c20588d5a0a08081058cc3a140851a3b48eb9056c98225f8a5e853413f02a8b2e00440870bd802f02180620a3826609a81421ad8dbe4d8825e008811200e841a056822e788802e04f81621ca960d058c16247982b5058c11200e82fd04fc1626b24087021826632a8266135826a00880624d8911e09980ee1de9e2207c82120be828e044814204f830207182b66ab86666c9413f044872a04f42fb09a8022018811211b808644782fa380872a2fc936203b822e1c2813f00e8676583408733d80620a381120508c4e04f8d6e0bd80850bec26632a82fa11b826a008911e0b5877a1c280622fc82120c0c11200e8e5a0bfc2ee05542fb11b826a008911e0b5877a1c280622fc82120a3803a0718e5a0bd82b658386ea1bc9b710bdccaa09940ab2cb80a90bcccf20b5412330b81210bbc72658342131e18229069c1a608442271e780660d7421762e866263342136c0866a6c6420b085820a67a42030848201002daa20898009059c4b605941233368ed1044c03a04480625c4411302da13602980625b580625c782f60bb82f20db8b4e001806204881c61eda0f23c18eee044412301894e604880624d782f60bb836e2d3830200180621ed81820e98eea3bb9e56411a0f20eda06e15f81be5c1984e5bb412302981210bdc06203a94e50bcc06253942ef018958d080cb2e6a882026d742eb3e59dca1549b690b9c7c25e142db73a9b0e14d9d01014c52a014417f14a817d0aec52a2f6419f14a819d033c52a033400700182b9027c52a02742d314a9f1901fc52a01f42c714a84810afc52a80d42b314a88450abc52a80342ab14a8b050a8c52a46a429b14a8d8d0a5c52a6b9428f14a8cdd0a2c52a387428314a99c509fc52a3f5426b14aa351099c52a816425f14a828d095c52a799424714a9ea9090c52a117423f14aa10508bc52a492422b14aa305087c52a5cc420f14a994d081c52a69141db14a8a75062c52a0eb414314a97f904cc52a7af412b14a9e81043c52a79d410714a9ec9040c52a11a40ff14a846103bc52a14940af1d480ad016c0060ae8a2601640c70319b4e14c9b31031c5621529d61030c0c2017c05e158853267940c3031856215280c1031d18214c83366ac40c30cd9c19017d9ea1529a49016c16e006c01a01685621599ba66eb89fe6b2405b050857a449401b61b805e15a9c4677589fe779401700680060ae810600182ba006803a01885463f280c203191aa062885e08e8caa01680a600540c700182ba49c880e19d86722e89cde1b996d5030c0060ae801a1518fca031806203086762e8866673740c300182ba00685463f280c601886661a49cde625a256029805a029803a32a80c2588401b031828a01881c6001877a1df81da0438fca46aa136040805a03f801a0f080ee2179cb6095832a04a90fa3568e0a3248ca63838d428bca0e9006c77a03181da043a136040805a018802a07f94e60de885e006825231f820d03fc77a07180c6076810e0018fee1df80620ae80fe04c94260a2806207195ee0cd820669984c206c413301881c600182ba15796d650981320cd9a5504cc6e60cd9a5d043c77e1de806200182ba04380fe04c857615796d62ca86e66d3413300182ba018810e04b81321b9812104cc1326e6412301896d5043d1ce199810e6c49d321b98121043c10e5b541db01880a649c810201641b357c93fe0a694bd06bcd9a36981c9055cf56520410b11da239031c1c6018a13604080c605540cb4f3873a52f40c71ed803a01880060ae81c6076a136040805a04283ea06b8ca600a8a7a01d825231f820e031958e2798eee41180ca26281b1032de422e38aa250540c71df87821de806200182ba03280c5083c25606ccd5a3248ce607541af0718129042c1c600182ba01881ae076410332a806200e81c6588818a04280a63d58726040410b0168caa030c06200e81c6062948200182ba07180620a681da1df80ca1e0877a00e805a217820606c8e320308742) (ReplayFast.packedGroup 6 0xfc8861017d30e4c880ea4e940570158052001805e4c38a7a1f181528bf405f196803a43193a20b8a35a4c380ba8b9405701483b2101803a001a14a003a35a00e865a001885240887ea0ac87264e88a464be4053001805201580ce01a80a600c805e4db406b015805200180ce48793064d6837e0b5806a0c48de632a8f6e09f8083003a35a02f406b014921e0018056033935a4da805f32a87224ce4057014921e015404701193ad015ce365854053014814a4e9405301d930d013c04e61598761599849013c04e0349989013c56215e99a1003c00e00180ba013800e015809601a80060718402020818e01484363118102023800603780020df80c250640530038006020818e025804e00a884a0148c4601781e20354053001809621282d6003808206381c6013805601a8bee0148c3e05a81ea0388cce32a8ca6591810a086814d014c00601a805602582ba044800e020818e100804e01480a65ed40830258402013805601a800602082ba87a803202782d602a805218b962102ac096027884a0138082100802a31181e2588409f01a8096015808210081c610d8c4606a8cce0274083071804e00c8caa032405f32a8189013c00e015809601a8006018843601781c6100808201380024f38caa5bc80fa030404f0208096003804e0178402071809f588a2ae552811a53e4083025806a015800e00180620178402063808200180ae5ee976e63b81cd020c06210d8006000856215283967068caa03e405f02e8005013c06a015806210d8c460138005003c00630b800e013ccce3b4401f1999b79003c04e001800e01880962128056067400f852885204f801e01a805600187ea027804e00384a632b8caa5bc84d67a8805e03980f2317813a031810602a808104ec006017865e1ba869a3cf8f861d2874e0308e06050903d03cc0f26c740ab40f8e061a197e25ee954a5e9803203a89a62328ff2577a1be1bb4083001806a015801e013800e32b9ea20398caa05b808202a813904fc01e01a8056001804e00380463558cae0da8caa0b280e604ed7ba21e97a5039d17e14c9b3d027c0e66d1401f01a8096003804e000840235580460018cae0da8caa5bc82ca1158ed66df400f30b80060138ed232e80fe008801e062809e0b18056025806a0039b466cb99e613383d212885e617a9b1e207880620d813a068400f01a8096015804e0018c2e03f82c6027818a0188ed232e8026008801e0ae84ee00180e617985ea2078812201865603c800e6d499ee000883604ec402066400f01780c612f875e00340f36c885326ca40e76d985326e2404f01a80960158c2e001843600e8062044884a00a809e3b48bee0788cce01381ea32a80f20428d56329813603980a689a41373929231042c00601a80560258436212809e0fa8ca6042824a17b410b07180062fb8436018803a1ed826205381be89a94be4ff81b20298a7a09b956103cc06a025805630b84360018ed201381ea32a8cce018802a21281e203c81c60968ca6042817103cc06a025805630b84360018ed201381ea32a8062333802a21281e22fb811200e8d56329813604e834a061a25602980e610b9afe6c585f60e240e74cd964659a8eb2039404f30b8006025806a01584363b48cce018802a21281e22fb82ba0b5811200e804e06980521a4868e38180a618f9afe6aa9b163608e4a39097e632a9669039ce426ea40bb02e8a2a549409721882f2001406b001806a8d6824e05f886101ac0060258d7602689160ab806a3338f45035c1ce5ee4097001a35a07182aa05f82a205e811e02782ba02581922188caa21480020fa87ea04fa14a12880d612f93fe52f833629e80e6559409733680f2075809630f8125064c0068d6817e0f5811e2148806001800258887c2608413f04f855606d9a3505fc062351800604482d68d681c604c817e1df858e0f0417f001a35a0ae82d604480620718132351817e44c885e08e809e30b81c905fc0060ae82d68d680620718132351811205a936230f8cd23298c4253f8b1605f87b2212819105fc0060aea35a30f82d60278776217823a07241730188bee053964652f81b20639ab26ad852e6aa414f044803a10b87221ce82da4f3814e029942e2699429053d45a521818e0c8412708d8cc600c412308a8b3d004ca7229a89f600440fb31180a203f40bb28a80f9011c04609d40830ae993d011c402001a35a0ff8e0200e88520118cf6849881202084365bc8d560b29ece0da80ba35e8142370812204990f6053943e0309619053c9e210d87c20dc83a61159b366169b7e6e09b6e5428eea4bb891a1d941278d684365bc81264be93c20308455049c7361cc92da4f293b624d8cae4f141238d684365bc8a664bf80c254284561cd92f902ec03a8d680ab381903d020ce0201180570488005011c3f210080068d6803a16c808205d902221483fe2de82ca30e829a05b85ca84988223568b96011815a05ca2320068db66669f01011c03a408829a16c8046)) (q (ReplayFast.packedGroup 5 0xb89ea01b885e0278ece2838a122cf876a05d83de35089ba30c8bf225a807217c8cb62a384da121848a09e833e0ca811200e83e2055873a2d99e220bb406f007802e005a359007c01e01b407b01e801f02280061df81120a5801d022c03e001407b001806f1df81120f0858a01b407714080b5015c0ee666810e06e404701193b100cc27600180320ac8055019e35a00140330ff82e200c80760198006040802208f824605b803a01e80660018102008803a3a28083056885101ec006214821e0064077019800600c823e01ac03a00385b100cc3fe0b8803a04983fe0b8806600ea2da00c406730e8057003800604781f100fc06201a403700f80620158ade32a80360c4822602d80061df805f0718081015c1c600d8caa018803e8958026651864a1df80060a2805300380bd00fc1c602d80662b78c7e00d8caa018882a201803e128a2660c3835e06b8d9100fc0b6201882a018803632a800609080660a9805e2b78c7e00a803e0c3835e0148d9a369916214681d500fc0b620a8066017803e018803632a800609080ae044403f201806200d8caa00182420a98c7e00a80523668da60b082ce072803e458405300181120188d8a0af805201594be17d842e01e9a35014c16e001811200e807601483a20608eea04d9e56558966a83c9605019c06200d8caa0198112022800602be35a003809d014c05202c408b018803632a806604483420d2808a8b382160d3405f01883f900dc112018800632a827e00d805e4df81c625885f68d68052015935206940377df8dda7d581c609c8ade0188035017c06232a9f7e3769f564df81c609c8ade01780371939dee00d802603d835d017c062001827e044805e00194be060a35a06940ab1e38121026d4be03a966501ec4be732404b0218112007804a1df8079023c1123b3877e036406b0268c3a040401f051801e15a808d012c086044804a01a409f0278e21007c01e2e6409f027996e473856a199987d027c55e198812d023cfa61a48666769406b0ba86923e09c19007c692007404b0218112012806a3e0853a1a49bad01ac08601281123e586926ac404b044853615a9d9a1a482967074033012822200c405f011933d002c00a2e585b5015d312011ce3601780560119615017c0524bc4057015805e01a83f2081406b01780564d79322239930e4e8829e2a7836e00180ba41d8ca6868405f0158112001930e00080320a49102077936e32a8315015c056017805600e9322) (ReplayFast.packedGroup 4 0x182ca0a6816e0ff881e0b7801600fd6f200785c600b8b7a00f851e013805500fc01e0438b7a0e4803e013c00a011403f0a0802e02a401b00f8001005c016006404b005805900fc016849402f005804d000c016000803e00b950d00fc1e6005800200187c2588954e00f94be218804a329898a00187c255080a653e87f21ee94e601483e20e094a654a953d014d5420298231012c01600080061f0886255080a653e954e3758e1a1fc804a3918d1a0038d59012c01600080061f0954202994fa4338f121cba0824f383e2529403f005800200187c207981d1004c42202a85c6004402b8d6802900ec0160204037005885100bc00602482e500ac016408401f16c80170038006005802a007804900ac296005401f00f801700180b6005801e0174017005802a0188131005c00e04481c2217802a00e80160faa35900ac052007c076003806e021802e0078036018802a04480b61df877a1e0808e02782e227a82522848da631f81f501bc07a02d402f00b877a02d402f02d802e01e4017005840500bc0b60218016018801e02d80362178caa2fc80861df815e044803a0af807e0b484063889fae5928166026401f02d8112018877e1de87821e1801e36f8bea))))) (ReplayFast.packedGroup 3 0x6811e003800200a8005000c016002800630e80fe008801200d821e07680a2006812a2b3804a02583f22de815a00b8cee339800200981622e5878e00f4017002820201a8019004c01a001800a8d68012003800604a829a313998203f802200e801d004c006025a35a003800a04a829a05b83fe005801e028a23203f80362f58159000c1ee2038001002c036019800e00785ba1718806001810e000803211280962de882220782ca5bc829a013804203b8bf6011800a004828619b8caa045404f2018822000800e))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1062:=zu 20 0 [28,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2474:=zu 47 1 [45,43,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  intro h16 h28 h62 h64 h78 h87 h88 h92 h96 h102 h116 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u52 := (R u116 (m.sepC 51 (by decide)) 116)
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30217 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 41 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u96 Z823 96),(zp true [11,21,38] [] 0 0 (by decide)),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u96 Z1599 96),(zp false [3,20] [40] 1 0 (by decide)),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨bk113.1.2.1.1.2.2,(zp false [9,17,29] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z166,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),Z166,Z166⟩,⟨(R u87 Z1070 87),(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u102 102),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨bk45.1.1.2.2.2.1,(zp false [17,29] [46] 0 1 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R Z2757 u56 56),(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z354,(zp true [25,28] [32] 0 1 (by decide)),Z354,Z354⟩,⟨(R (R Z1224 u23 23) u56 56),(zp true [19,26,38] [] 0 0 (by decide)),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2176,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),Z2176,Z2176⟩,(m.sepC 59 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u78 78) u102 102),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1398,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1398,Z1398⟩,⟨(R u45 Z2312 45),(zp false [5,17,24] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 47 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z920,(zp true [11,28,62] [] 0 0 (by decide)),Z920,Z920⟩,⟨(R u87 Z1616 87),(zp false [5,20] [40] 1 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk113.1.2.2.2.1,(zp false [9,29,33] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [11,61] [16] 0 0 (by decide)) u62 62) u126 126),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1101,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1101,Z1101⟩,⟨Z1999,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),Z1999,Z1999⟩,⟨(R u120 (R u87 Z2823 87) 120),(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z384,(zp true [26,47] [16] 1 0 (by decide)),Z384,Z384⟩,⟨Z1293,(R (zp true [19,37,59] [] 0 0 (by decide)) u102 102),Z1293,Z1293⟩,⟨bk43.1.2.2.1.1,(zp false [3,18,29] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨Z593,(zp true [7,21,26] [] 0 0 (by decide)),Z593,Z593⟩,⟨(R u28 Z1429 28),(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),(R u28 Z1429 28),(R u28 Z1429 28)⟩,⟨Z2329,(zp false [5,20,53] [] 0 0 (by decide)),Z2329,Z2329⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 54 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z962 u23 23),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1754,(zp false [5,57] [46] 0 1 (by decide)),Z1754,Z1754⟩,⟨(R u120 (R u116 Z2660 116) 120),(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),(R u120 (R u116 Z2660 116) 120),(R u120 (R u116 Z2660 116) 120)⟩⟩,⟨⟨Z261,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),Z261,Z261⟩,⟨Z1127,(zp true [14,25,38] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨Z2047,(zp false [20,57] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨Z2960,(zp false [20,29,33] [] 0 0 (by decide)),Z2960,Z2960⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [35,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u28 Z1319 28),(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(m.conC 2 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,35,59] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1500,(zp true [28,47,59] [] 0 0 (by decide)),Z1500,Z1500⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [5,29,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 27 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 62 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u28 Z1000 28),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1841,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z1841,Z1841⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z302,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),Z302,Z302⟩,⟨(R u87 Z1187 87),(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u120 Z2083 120),(zp false [29,53] [46] 0 1 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z2996,(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),Z2996,Z2996⟩⟩,⟨⟨Z489,(zp true [47,62] [32] 0 1 (by decide)),Z489,Z489⟩,⟨Z1351,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1351,Z1351⟩,⟨bk107.2.1.2.2.1.1,(zp false [5,9,30] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 7 5 (by decide))⟩,⟨⟨(R Z749 u16 16),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1527,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1527,Z1527⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 33 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 41 5 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,25,26] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u96 (R u87 Z1603 87) 96),(zp false [3,29] [46] 0 1 (by decide)),(R u96 (R u87 Z1603 87) 96),(R u96 (R u87 Z1603 87) 96)⟩,⟨Z2522,(zp false [9,17,57] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z178,(zp true [11,14] [16] 1 0 (by decide)),Z178,Z178⟩,⟨Z1077,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u78 78) u102 102),Z1077,Z1077⟩,⟨bk109.1.1.2.2.2.1,(zp false [17,53] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u120 Z2773 120),(zp false [17,24,29] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z360,(zp true [25,47] [16] 1 0 (by decide)),Z360,Z360⟩,⟨Z1254,(R (zp true [19,28,37] [] 0 0 (by decide)) u102 102),Z1254,Z1254⟩,⟨Z2200,(zp false [3,9,39] [] 0 0 (by decide)),Z2200,Z2200⟩,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1409 u92 92),(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk109.2.1.1.1.1,(zp false [5,17,53] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 10 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z926,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z926,Z926⟩,⟨(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128),(zp false [5,24] [46] 0 1 (by decide)),(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128)⟩,⟨bk113.1.2.1.2.1,(zp false [9,33,39] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1105,(zp true [14,19,28] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z2008,(zp false [20,29] [40] 1 0 (by decide)),Z2008,Z2008⟩,⟨(R u120 (R u116 Z2872 116) 120),(zp false [18,29,39] [] 0 0 (by decide)),(R u120 (R u116 Z2872 116) 120),(R u120 (R u116 Z2872 116) 120)⟩⟩,⟨⟨Z392,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),Z392,Z392⟩,⟨Z1305,(zp true [19,38,59] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨(R u43 Z2225 43),(zp false [3,20,39] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1466,(zp true [26,47,59] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk45.2.1.2.2.1,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 9 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z971,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z971,Z971⟩,⟨(R Z1778 u102 102),(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u120 (R u116 Z2665 116) 120),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),(R u120 (R u116 Z2665 116) 120),(R u120 (R u116 Z2665 116) 120)⟩⟩,⟨⟨Z268,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z268,Z268⟩,⟨Z1131,(zp true [14,25,62] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨Z2051,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),Z2051,Z2051⟩,⟨(R Z2971 u62 62),(zp false [20,29,57] [] 0 0 (by decide)),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z466,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),Z466,Z466⟩,⟨(R u28 Z1323 28),(zp true [21,28,38] [] 0 0 (by decide)),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(m.conC 5 (by decide))⟩,⟨⟨(R Z665 u78 78),(R (R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1507,(R (R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1507,Z1507⟩,⟨Z2474,(zp false [5,30,33] [] 0 0 (by decide)),Z2474,Z2474⟩,(zb 28 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 62 5 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1018,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1018,Z1018⟩,⟨Z1859,(R (zp false [15,29] [46] 0 1 (by decide)) u16 16),Z1859,Z1859⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,18,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z328,(zp true [19,26] [32] 0 1 (by decide)),Z328,Z328⟩,⟨(R u87 Z1191 87),(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2093,(zp false [53,57] [46] 0 1 (by decide)),Z2093,Z2093⟩,⟨bk43.2.2.2.1.2.1,(zp false [24,53,57] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z501,(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),Z501,Z501⟩,⟨(R Z1355 u92 92),(zp true [25,26,47] [] 0 0 (by decide)),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk107.2.1.2.2.1.2,(zp false [5,9,57] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 9 2 (by decide))⟩,⟨⟨Z774,(zp true [11,14,21] [] 0 0 (by decide)),Z774,Z774⟩,⟨(R (R Z1545 u32 32) u62 62),(zp true [41,47,59] [] 0 0 (by decide)),(R (R Z1545 u32 32) u62 62),(R (R Z1545 u32 32) u62 62)⟩,⟨bk113.1.1.1.2.1,(zp false [6,29,54] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 35 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 42 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,25,47] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u96 (R u87 Z1607 87) 96),(zp false [3,53] [46] 0 1 (by decide)),(R u96 (R u87 Z1607 87) 96),(R u96 (R u87 Z1607 87) 96)⟩,⟨bk49.1.2.2.2.2.2,(zp false [9,20,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z185,(zp true [11,26] [32] 0 1 (by decide)),Z185,Z185⟩,⟨Z1088,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),Z1088,Z1088⟩,⟨Z1956,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z1956,Z1956⟩,⟨(R (R Z2810 u23 23) u56 56),(zp false [17,29,39] [] 0 0 (by decide)),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z369,(R (R (zp true [25,61] [16] 0 0 (by decide)) u62 62) u126 126),Z369,Z369⟩,⟨Z1275,(zp true [19,28,62] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨Z2204,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z2204,Z2204⟩,bk109.2.2.2.2.2.1⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u28 Z1415 28),(zp true [26,28,35] [] 0 0 (by decide)),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨bk109.2.1.1.1.2,(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 48 2 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z932,(R (R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z932,Z932⟩,⟨(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128),(zp false [5,30] [40] 0 0 (by decide)),(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128)⟩,⟨(R u116 bk113.2.1.2.1.2.2 116),(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),(R u116 bk113.2.1.2.1.2.2 116),(R u116 bk113.2.1.2.1.2.2 116)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1109,(zp true [14,19,47] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z2020,(zp false [20,33] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨bk49.2.2.2.1.1,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z402 u88 88),(zp true [28,41] [32] 0 1 (by decide)),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u28 Z1309 28),(zp true [19,41,62] [] 0 0 (by decide)),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨bk107.2.1.1.1.1,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩,⟨⟨(R Z616 u92 92),(zp true [7,26,28] [] 0 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1477,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1477,Z1477⟩,⟨(R (R (R Z2381 u78 78) u102 102) u126 126),(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),(R (R (R Z2381 u78 78) u102 102) u126 126),(R (R (R Z2381 u78 78) u102 102) u126 126)⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 57 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z986,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z986,Z986⟩,⟨(R Z1782 u102 102),(zp false [9,17] [46] 0 1 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u116 Z2669 116),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88),(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z285,(zp true [14,26] [32] 0 1 (by decide)),Z285,Z285⟩,⟨Z1141,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1141,Z1141⟩,⟨Z2058,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),Z2058,Z2058⟩,⟨Z2982,(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z475,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),Z475,Z475⟩,⟨Z1327,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1327,Z1327⟩,⟨bk43.2.1.2.2.2.1,(zp false [5,6,39] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zb 5 0 (by decide))⟩,⟨⟨(R Z694 u16 16),(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1514,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1514,Z1514⟩,⟨Z2483,(zp false [5,33,39] [] 0 0 (by decide)),Z2483,Z2483⟩,(zb 29 3 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [7,11] [32] 0 1 (by decide)),Z141,Z141⟩,⟨(R (R Z1036 u88 88) u92 92),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u116 Z1875 116),(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),(R u116 Z1875 116),(R u116 Z1875 116)⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,20,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u87 Z334 87),(R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,5,17] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk107.2.2.2.1.2.2,(zp false [29,53,54] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z508 u78 78),(zp true [7,11,21] [] 0 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1360,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1360,Z1360⟩,⟨Z2294,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),Z2294,Z2294⟩,(zb 11 1 (by decide))⟩,⟨⟨(R u96 Z809 96),(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨(R u96 Z1556 96),(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 37 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 44 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z904,(zp true [11,26,38] [] 0 0 (by decide)),Z904,Z904⟩,⟨Z1611,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z1611,Z1611⟩,⟨(R u116 bk113.1.2.2.1.2.1 116),(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),(R u116 bk113.1.2.2.1.2.1 116),(R u116 bk113.1.2.2.1.2.1 116)⟩⟩,⟨⟨Z191,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),Z191,Z191⟩,⟨Z1097,(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1097,Z1097⟩,⟨Z1967,(zp false [18,33] [46] 0 1 (by decide)),Z1967,Z1967⟩,⟨(R u120 Z2818 120),(zp false [17,30,53] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z379 u16 16),(zp true [26,28] [32] 0 1 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1281,(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1281,Z1281⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,17,20] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨(R u28 Z573 28),(zp true [7,19,38] [] 0 0 (by decide)),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u28 Z1422 28),(zp true [26,28,62] [] 0 0 (by decide)),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨bk109.1.2.1.2.1,(zp false [5,20,24] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 53 2 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z957 u23 23),(zp true [11,41,47] [] 0 0 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [5,39] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1113,(zp true [14,21,28] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z2038,(zp false [20,53] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1313,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1313,Z1313⟩,⟨bk107.1.2.2.1.1,(zp false [3,29,39] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(m.conC 0 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,26,62] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1491,(R (zp true [28,37,62] [] 0 0 (by decide)) u102 102),Z1491,Z1491⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [5,24,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨Z88,(m.conC 8 (by decide)),Z88,Z88⟩,⟨Z992,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u116 Z2674 116),(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u88 88),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(zp true [14,38] [16] 1 0 (by decide)),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R Z1145 u88 88),(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2067,(zp false [24,30] [40] 0 0 (by decide)),Z2067,Z2067⟩,⟨Z2992,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z483,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),Z483,Z483⟩,⟨Z1341,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1341,Z1341⟩,⟨bk43.2.1.1.2.2.1,(zp false [5,9,20] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 6 4 (by decide))⟩,⟨⟨Z724,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z724,Z724⟩,⟨Z1518,(R (R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1518,Z1518⟩,⟨bk49.1.1.1.1.2.2,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [7,28] [32] 0 1 (by decide)),Z161,Z161⟩,⟨(R Z1064 u23 23),(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u116 Z1883 116),(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),(R u116 Z1883 116),(R u116 Z1883 116)⟩,⟨Z2731,(zp false [17,20,57] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R u87 Z343 87),(zp true [21,47] [32] 0 1 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,5,30] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk107.2.2.2.2.2.2⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u28 Z1365 28),(R (zp true [25,37,41] [] 0 0 (by decide)) u102 102),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨bk45.1.2.2.1.1,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 13 2 (by decide))⟩,⟨⟨(R u96 Z813 96),(zp true [11,19,38] [] 0 0 (by decide)),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1585,(zp false [3,5] [46] 0 1 (by decide)),Z1585,Z1585⟩,⟨bk113.1.1.2.1.1,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 41 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z825 u78 78),(zp true [11,21,41] [] 0 0 (by decide)),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u96 (R u87 Z1600 87) 96),(zp false [3,20] [46] 0 1 (by decide)),(R u96 (R u87 Z1600 87) 96),(R u96 (R u87 Z1600 87) 96)⟩,⟨bk113.1.2.1.1.2.1,(zp false [9,17,30] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z167,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),Z167,Z167⟩,⟨(R u87 Z1071 87),(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨bk45.1.2.1.1.2.1,(zp false [17,30] [46] 0 1 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R (R Z2758 u56 56) u62 62),(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z356,(zp true [25,35] [32] 0 1 (by decide)),Z356,Z356⟩,⟨(R (R (R Z1225 u23 23) u32 32) u56 56),(zp true [19,26,47] [] 0 0 (by decide)),(R (R (R Z1225 u23 23) u32 32) u56 56),(R (R (R Z1225 u23 23) u32 32) u56 56)⟩,⟨Z2177,(zp false [3,6,29] [] 0 0 (by decide)),Z2177,Z2177⟩,(R u64 (R u28 (zu 59 0 [57,63,27] (by decide)) 28) 64)⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1399,(zp true [25,38,62] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨bk109.1.2.2.2.2.2,(zp false [5,17,29] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 47 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z922,(zp true [11,35,38] [] 0 0 (by decide)),Z922,Z922⟩,⟨(R u87 Z1618 87),(zp false [5,20] [46] 0 1 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk113.1.2.2.1.2.2,(zp false [9,29,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [11,61] [32] 0 0 (by decide)) u62 62) u126 126),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1102,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Z1102,Z1102⟩,⟨Z2000,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),Z2000,Z2000⟩,⟨(R u87 Z2828 87),(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z386,(zp true [26,47] [32] 0 1 (by decide)),Z386,Z386⟩,⟨Z1301,(R (R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1301,Z1301⟩,⟨bk43.2.1.1.1.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z596,(zp true [7,21,28] [] 0 0 (by decide)),Z596,Z596⟩,⟨(R u28 Z1433 28),(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨bk45.2.2.1.1.2.1,(zp false [5,20,54] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 54 2 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u87 Z967 87),(zp true [11,47,62] [] 0 0 (by decide)),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1755,(zp false [6,17] [46] 0 1 (by decide)),Z1755,Z1755⟩,⟨(R u120 (R u116 Z2661 116) 120),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R u120 (R u116 Z2661 116) 120),(R u120 (R u116 Z2661 116) 120)⟩⟩,⟨⟨Z262,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),Z262,Z262⟩,⟨Z1128,(zp true [14,25,47] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z2048,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),Z2048,Z2048⟩,⟨Z2962,(zp false [20,29,39] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u28 Z1320 28),(zp true [21,26,28] [] 0 0 (by decide)),(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(m.conC 3 (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1501,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1501,Z1501⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [5,29,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 27 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(m.conC 6 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1001,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1001,Z1001⟩,⟨Z1850,(R (R (zp false [15,23] [40] 0 0 (by decide)) u16 16) u88 88),Z1850,Z1850⟩,⟨bk49.2.2.1.2.1,(zp false [17,18,20] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z305,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),Z305,Z305⟩,⟨(R u87 Z1188 87),(R (R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2084,(zp false [30,53] [46] 0 1 (by decide)),Z2084,Z2084⟩,⟨(R Z2997 u126 126),(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z495,(R (R (zp true [59,61] [16] 0 0 (by decide)) u62 62) u126 126),Z495,Z495⟩,⟨Z1352,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1352,Z1352⟩,⟨bk107.2.1.2.1.1,(zp false [5,9,39] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 8 2 (by decide))⟩,⟨⟨Z750,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z750,Z750⟩,⟨Z1536,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1536,Z1536⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 33 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 42 0 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,25,35] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u96 Z1604 96),(zp false [3,30] [46] 0 1 (by decide)),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨bk49.1.2.2.2.1,(zp false [9,18,29] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z179,(zp true [11,14] [32] 0 1 (by decide)),Z179,Z179⟩,⟨(R u87 Z1082 87),(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z1939 u102 102),(zp false [17,54] [46] 0 1 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R (R Z2785 u102 102) u126 126),(zp false [17,24,53] [] 0 0 (by decide)),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z363,(zp true [25,47] [32] 0 1 (by decide)),Z363,Z363⟩,⟨Z1255,(zp true [19,28,38] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z2201,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z2201,Z2201⟩,(m.sepC 60 (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,14,19] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1410 u92 92),(zp true [25,47,62] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.1.2.2.1.2,(zp false [5,17,54] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 14 5 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 47 5 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z927,(zp true [11,35,62] [] 0 0 (by decide)),Z927,Z927⟩,⟨(R (R u96 (R Z1674 u92 92) 96) u128 128),(zp false [5,29] [40] 1 0 (by decide)),(R (R u96 (R Z1674 u92 92) 96) u128 128),(R (R u96 (R Z1674 u92 92) 96) u128 128)⟩,⟨Z2575,(zp false [9,33,57] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1106,(zp true [14,19,35] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z2012,(zp false [20,29] [46] 0 1 (by decide)),Z2012,Z2012⟩,⟨(R u120 (R u116 Z2878 116) 120),(zp false [18,29,53] [] 0 0 (by decide)),(R u120 (R u116 Z2878 116) 120),(R u120 (R u116 Z2878 116) 120)⟩⟩,⟨⟨Z394,(zp true [26,62] [32] 0 1 (by decide)),Z394,Z394⟩,⟨Z1306,(R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1306,Z1306⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [3,23,24] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨Z613,(R (zp true [7,25,37] [] 0 0 (by decide)) u102 102),Z613,Z613⟩,⟨Z1467,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1467,Z1467⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 57 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u87 Z979 87),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R Z1779 u102 102),(zp false [6,30] [46] 0 1 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u120 (R u116 Z2666 116) 120),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R u120 (R u116 Z2666 116) 120),(R u120 (R u116 Z2666 116) 120)⟩⟩,⟨⟨Z270,(zp true [14,25] [16] 1 0 (by decide)),Z270,Z270⟩,⟨Z1138,(zp true [14,26,35] [] 0 0 (by decide)),Z1138,Z1138⟩,⟨Z2053,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),Z2053,Z2053⟩,⟨(R Z2972 u62 62),(zp false [20,30,53] [] 0 0 (by decide)),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨Z470,(R (R (R (zp true [37,61] [16] 1 0 (by decide)) u62 62) u102 102) u126 126),Z470,Z470⟩,⟨Z1324,(zp true [21,28,41] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 3 0 (by decide))⟩,⟨⟨Z688,(R (zp true [7,37,62] [] 0 0 (by decide)) u102 102),Z688,Z688⟩,⟨Z1509,(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1509,Z1509⟩,⟨Z2476,(zp false [5,30,39] [] 0 0 (by decide)),Z2476,Z2476⟩,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 63 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u116 Z1019 116),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1862 u52 52),(R (zp false [15,30] [40] 0 0 (by decide)) u16 16),(R Z1862 u52 52),(R Z1862 u52 52)⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,18,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u87 Z329 87),(zp true [19,28] [32] 0 1 (by decide)),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1192 87),(zp true [14,47,59] [] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u120 Z2094 120),(zp false [3,5,6] [] 0 0 (by decide)),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨bk43.2.2.2.2.2.1,(zp false [29,33,53] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z505,(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),Z505,Z505⟩,⟨(R Z1356 u92 92),(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 9 3 (by decide))⟩,⟨⟨Z775,(zp true [11,14,25] [] 0 0 (by decide)),Z775,Z775⟩,⟨(R u96 Z1546 96),(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 35 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 42 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u96 Z1608 96),(zp false [3,54] [46] 0 1 (by decide)),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z188,(zp true [11,28] [32] 0 1 (by decide)),Z188,Z188⟩,⟨Z1093,(R (R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u102 102) u126 126),Z1093,Z1093⟩,⟨Z1959,(zp false [18,24] [46] 0 1 (by decide)),Z1959,Z1959⟩,⟨(R u120 Z2815 120),(zp false [17,29,53] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z372,(R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u126 126),Z372,Z372⟩,⟨Z1276,(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),Z1276,Z1276⟩,⟨Z2205,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z2205,Z2205⟩,bk109.2.2.2.2.1⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,19,26] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u28 Z1416 28),(zp true [26,28,47] [] 0 0 (by decide)),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨bk109.1.2.1.2.2.2,(zp false [5,18,24] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 48 4 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z933,(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),Z933,Z933⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [5,30] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u116 bk113.2.1.2.2.1 116),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R u116 bk113.2.1.2.2.1 116),(R u116 bk113.2.1.2.2.1 116)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1110,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z1110,Z1110⟩,⟨Z2021,(zp false [20,33] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R Z403 u88 88),(zp true [28,47] [32] 0 1 (by decide)),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u28 Z1310 28),(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩,⟨⟨(R Z617 u92 92),(zp true [7,26,35] [] 0 0 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1484,(zp true [28,35,38] [] 0 0 (by decide)),Z1484,Z1484⟩,⟨Z2382,(R (zp false [5,23,54] [] 0 0 (by decide)) u88 88),Z2382,Z2382⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 57 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z989,(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z989,Z989⟩,⟨Z1784,(zp false [9,18] [46] 0 1 (by decide)),Z1784,Z1784⟩,⟨(R u120 (R u116 Z2671 116) 120),(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u88 88),(R u120 (R u116 Z2671 116) 120),(R u120 (R u116 Z2671 116) 120)⟩⟩,⟨⟨(R Z294 u78 78),(zp true [14,35] [16] 1 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1142 u88 88),(zp true [14,26,62] [] 0 0 (by decide)),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2060,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),Z2060,Z2060⟩,⟨Z2986,(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),Z2986,Z2986⟩⟩,⟨⟨Z477,(R (R (zp true [41,61] [16] 0 0 (by decide)) u62 62) u126 126),Z477,Z477⟩,⟨Z1338,(R (R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1338,Z1338⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zb 5 1 (by decide))⟩,⟨⟨(R Z695 u16 16),(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1515,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1515,Z1515⟩,⟨(R Z2484 u128 128),(zp false [5,33,53] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 29 5 (by decide))⟩⟩,⟨⟨⟨Z158,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z158,Z158⟩,⟨Z1042,(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1042,Z1042⟩,⟨Z1876,(zp false [17,18] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z335,(zp true [19,62] [32] 0 1 (by decide)),Z335,Z335⟩,⟨(R (R u87 Z1196 87) u88 88),(zp true [19,21,28] [] 0 0 (by decide)),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [3,5,20] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk107.2.2.2.1.2.1,(zp false [29,53,57] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z510 u78 78),(zp true [7,11,28] [] 0 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u28 Z1361 28),(zp true [25,35,47] [] 0 0 (by decide)),(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(zb 11 2 (by decide))⟩,⟨⟨Z810,(zp true [11,14,62] [] 0 0 (by decide)),Z810,Z810⟩,⟨(R (R Z1570 u78 78) u126 126),(zp true [47,59,62] [] 0 0 (by decide)),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 37 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 44 4 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z905,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z905,Z905⟩,⟨(R u87 Z1612 87),(zp false [5,17] [40] 1 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u116 bk113.1.2.1.2.2.2 116),(zp false [9,24,29] [] 0 0 (by decide)),(R u116 bk113.1.2.1.2.2.2 116),(R u116 bk113.1.2.1.2.2.2 116)⟩⟩,⟨⟨Z192,(zp true [11,38] [16] 1 0 (by decide)),Z192,Z192⟩,⟨Z1098,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z1098,Z1098⟩,⟨Z1969,(zp false [18,39] [46] 0 1 (by decide)),Z1969,Z1969⟩,⟨(R u120 (R u87 Z2820 87) 120),(zp false [17,53,57] [] 0 0 (by decide)),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z380,(zp true [26,35] [32] 0 1 (by decide)),Z380,Z380⟩,⟨Z1283,(zp true [19,35,62] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨bk43.2.1.1.1.1,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R u28 Z579 28),(zp true [7,19,47] [] 0 0 (by decide)),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u28 Z1423 28),(zp true [26,35,38] [] 0 0 (by decide)),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨bk109.1.2.1.1.2,(zp false [5,20,29] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 53 3 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z958 u23 23),(zp true [11,41,59] [] 0 0 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1731,(zp false [5,53] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1114,(zp true [14,21,35] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z2043,(zp false [20,53] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨Z2942,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z429,(zp true [35,38] [16] 1 0 (by decide)),Z429,Z429⟩,⟨Z1315,(R (zp true [21,25,37] [] 0 0 (by decide)) u102 102),Z1315,Z1315⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,29,53] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zb 0 1 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,28,37] [] 0 0 (by decide)) u102 102),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1493,(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1493,Z1493⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [5,24,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(m.conC 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u28 Z994 28),(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u102 102),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨bk107.1.1.2.2.2.1,(zp false [9,53] [46] 0 1 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u116 Z2678 116),(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u88 88),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zp true [14,41] [32] 0 1 (by decide)),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1147 u88 88),(zp true [14,35,59] [] 0 0 (by decide)),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2080,(zp false [24,30] [46] 0 1 (by decide)),Z2080,Z2080⟩,⟨(R Z2993 u126 126),(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z484,(zp true [47,59] [16] 1 0 (by decide)),Z484,Z484⟩,⟨Z1342,(zp true [21,41,47] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨bk43.2.2.1.1.1,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 7 0 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1519,(R (R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1519,Z1519⟩,⟨bk49.1.1.1.2.1,(zp false [6,17,29] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨Z162,(zp true [7,35] [32] 0 1 (by decide)),Z162,Z162⟩,⟨(R Z1065 u23 23),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1885,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z1885,Z1885⟩,⟨Z2734,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u87 Z346 87),(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1213,(zp true [19,26,28] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,5,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk107.2.2.2.2.2.1⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,11,62] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u28 Z1368 28),(R (zp true [25,37,47] [] 0 0 (by decide)) u102 102),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 13 3 (by decide))⟩,⟨⟨(R u96 Z820 96),(zp true [11,19,41] [] 0 0 (by decide)),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨Z1588,(zp false [3,6] [46] 0 1 (by decide)),Z1588,Z1588⟩,⟨bk113.1.2.1.1.1,(zp false [9,17,20] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 38 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 41 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,21,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u96 Z1601 96),(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨bk113.1.1.1.1.1,(zp false [9,17,53] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z172,(zp true [7,62] [32] 0 1 (by decide)),Z172,Z172⟩,⟨(R u87 Z1072 87),(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1913,(zp false [17,39] [46] 0 1 (by decide)),Z1913,Z1913⟩,⟨(R (R Z2760 u56 56) u62 62),(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z357,(R (zp true [25,37] [32] 0 1 (by decide)) u102 102),Z357,Z357⟩,⟨(R (R (R Z1226 u23 23) u32 32) u56 56),(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z1226 u23 23) u32 32) u56 56),(R (R (R Z1226 u23 23) u32 32) u56 56)⟩,⟨Z2178,(zp false [3,6,39] [] 0 0 (by decide)),Z2178,Z2178⟩,(R u116 (zu 59 1 [58,57,51] (by decide)) 116)⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1407 u92 92),(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk109.1.2.2.2.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 47 2 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z923,(zp true [11,35,41] [] 0 0 (by decide)),Z923,Z923⟩,⟨(R u96 Z1654 96),(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨bk113.2.1.1.1.1,(zp false [9,29,54] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1103,(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1103,Z1103⟩,⟨Z2002,(zp false [20,24] [40] 1 0 (by decide)),Z2002,Z2002⟩,⟨(R u87 Z2833 87),(zp false [18,24,29] [] 0 0 (by decide)),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z388,(zp true [26,59] [16] 1 0 (by decide)),Z388,Z388⟩,⟨Z1302,(R (zp true [19,37,62] [] 0 0 (by decide)) u102 102),Z1302,Z1302⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zu 62 1 [60,58,54] (by decide))⟩,⟨⟨Z602,(zp true [7,21,35] [] 0 0 (by decide)),Z602,Z602⟩,⟨(R (R u28 Z1434 28) u32 32),(zp true [26,38,62] [] 0 0 (by decide)),(R (R u28 Z1434 28) u32 32),(R (R u28 Z1434 28) u32 32)⟩,⟨bk45.2.2.1.1.1,(zp false [5,20,57] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u87 Z968 87),(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1756,(zp false [6,20] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨(R u116 Z2662 116),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z263,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),Z263,Z263⟩,⟨Z1129,(zp true [14,25,59] [] 0 0 (by decide)),Z1129,Z1129⟩,⟨Z2049,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),Z2049,Z2049⟩,⟨(R Z2968 u62 62),(zp false [20,29,53] [] 0 0 (by decide)),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z459,(zp true [35,62] [32] 0 1 (by decide)),Z459,Z459⟩,⟨(R u28 Z1321 28),(zp true [21,26,41] [] 0 0 (by decide)),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,39,53] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(m.conC 4 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,35,62] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1503,(R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1503,Z1503⟩,⟨Z2435,(zp false [5,29,54] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 28 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 62 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u28 Z1003 28),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1852,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u88 88),Z1852,Z1852⟩,⟨bk49.2.1.2.2.1,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z309,(zp true [14,62] [32] 0 1 (by decide)),Z309,Z309⟩,⟨(R u87 Z1189 87),(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u120 Z2085 120),(zp false [33,53] [46] 0 1 (by decide)),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R Z2998 u126 126),(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z499,(R (R (zp true [59,61] [16] 1 0 (by decide)) u62 62) u126 126),Z499,Z499⟩,⟨Z1353,(R (zp true [25,26,37] [] 0 0 (by decide)) u102 102),Z1353,Z1353⟩,⟨bk107.2.1.2.2.2.1,(zp false [5,9,53] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 9 0 (by decide))⟩,⟨⟨Z772,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u78 78) u102 102),Z772,Z772⟩,⟨(R Z1540 u32 32),(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨bk49.1.1.2.2.2.2,(zp false [6,29,33] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 33 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 42 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,25,37] [] 0 0 (by decide)) u102 102),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u96 Z1605 96),(zp false [3,39] [40] 1 0 (by decide)),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z180,(zp true [11,21] [32] 0 1 (by decide)),Z180,Z180⟩,⟨(R u87 Z1083 87),(R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1944,(zp false [18,20] [40] 1 0 (by decide)),Z1944,Z1944⟩,⟨Z2787,(zp false [17,24,57] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z365,(zp true [25,59] [16] 1 0 (by decide)),Z365,Z365⟩,⟨Z1260,(zp true [19,28,47] [] 0 0 (by decide)),Z1260,Z1260⟩,⟨Z2202,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z2202,Z2202⟩,bk45.2.2.2.2.1.2⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,14,21] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1411 u92 92),(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk109.2.1.1.2.1,(zp false [5,17,57] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 48 0 (by decide)),Z35,Z35⟩,⟨Z930,(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),Z930,Z930⟩,⟨(R (R u96 (R Z1675 u88 88) 96) u128 128),(zp false [5,29] [46] 0 0 (by decide)),(R (R u96 (R Z1675 u88 88) 96) u128 128),(R (R u96 (R Z1675 u88 88) 96) u128 128)⟩,⟨bk49.2.1.1.1.2.2,(zp false [9,53,57] [] 0 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1107,(R (zp true [14,19,37] [] 0 0 (by decide)) u102 102),Z1107,Z1107⟩,⟨Z2017,(zp false [20,30] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(zp false [18,29,54] [] 0 0 (by decide)),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z397,(zp true [28,35] [32] 0 1 (by decide)),Z397,Z397⟩,⟨Z1307,(zp true [19,38,62] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩,⟨⟨(R Z614 u92 92),(zp true [7,25,47] [] 0 0 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1468,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1468,Z1468⟩,⟨bk45.2.1.2.1.1,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 57 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u87 Z980 87),(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1780 u102 102),(zp false [6,39] [46] 0 1 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u120 (R u116 Z2667 116) 120),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),(R u120 (R u116 Z2667 116) 120),(R u120 (R u116 Z2667 116) 120)⟩⟩,⟨⟨Z272,(zp true [14,25] [32] 0 1 (by decide)),Z272,Z272⟩,⟨Z1139,(zp true [14,26,47] [] 0 0 (by decide)),Z1139,Z1139⟩,⟨Z2054,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),Z2054,Z2054⟩,⟨Z2975,(zp false [20,53,57] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨Z471,(R (R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u102 102) u126 126),Z471,Z471⟩,⟨Z1325,(R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1325,Z1325⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 3 2 (by decide))⟩,⟨⟨(R Z692 u16 16),(zp true [7,38,47] [] 0 0 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1510,(zp true [35,38,62] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨Z2479,(zp false [5,30,53] [] 0 0 (by decide)),Z2479,Z2479⟩,(zb 29 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 63 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u116 Z1025 116),(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1863 u52 52),(R (zp false [15,39] [40] 0 0 (by decide)) u16 16),(R Z1863 u52 52),(R Z1863 u52 52)⟩,⟨bk113.2.2.1.1.1,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z330,(zp true [19,35] [32] 0 1 (by decide)),Z330,Z330⟩,⟨(R u87 Z1193 87),(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u120 Z2095 120),(zp false [3,5,9] [] 0 0 (by decide)),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨bk107.2.2.2.2.1.1,(zp false [29,33,54] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z506 u78 78),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1357 u92 92),(zp true [25,26,62] [] 0 0 (by decide)),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 9 4 (by decide))⟩,⟨⟨Z776,(zp true [11,14,35] [] 0 0 (by decide)),Z776,Z776⟩,⟨(R u96 Z1547 96),(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 35 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 44 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z883,(zp true [11,26,35] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R u87 Z1609 87),(zp false [5,6] [46] 0 1 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z189,(zp true [11,35] [16] 1 0 (by decide)),Z189,Z189⟩,⟨Z1095,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102),Z1095,Z1095⟩,⟨Z1962,(zp false [18,29] [40] 1 0 (by decide)),Z1962,Z1962⟩,⟨(R u120 Z2816 120),(zp false [17,29,54] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z375 u16 16),(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1278,(zp true [19,35,38] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨Z2206,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z2206,Z2206⟩,bk109.2.2.1.2.2.1⟩,⟨⟨Z559,(zp true [7,19,28] [] 0 0 (by decide)),Z559,Z559⟩,⟨(R u28 Z1417 28),(zp true [26,28,59] [] 0 0 (by decide)),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨bk109.1.2.2.1.1,(zp false [5,18,29] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 53 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z934,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z934,Z934⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [5,30] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u116 bk113.2.1.2.1.2.1 116),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),(R u116 bk113.2.1.2.1.2.1 116),(R u116 bk113.2.1.2.1.2.1 116)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1111,(zp true [14,19,62] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z2023,(zp false [20,39] [40] 1 0 (by decide)),Z2023,Z2023⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z404 u88 88),(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u28 Z1311 28),(zp true [19,47,62] [] 0 0 (by decide)),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R u64 (R (R (R (zl 63 0 [62,61,59,55,31] (by decide)) u32 32) u56 56) u62 62) 64)⟩,⟨⟨Z618,(zp true [7,26,47] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1489,(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1489,Z1489⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 23 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 57 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z990,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨bk43.1.1.2.1.2.2,(zp false [9,20] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u120 (R u116 Z2672 116) 120),(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),(R u120 (R u116 Z2672 116) 120),(R u120 (R u116 Z2672 116) 120)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(zp true [14,35] [32] 0 1 (by decide)),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1143 u88 88),(zp true [14,28,41] [] 0 0 (by decide)),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2062,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),Z2062,Z2062⟩,⟨Z2987,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),Z2987,Z2987⟩⟩,⟨⟨Z478,(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),Z478,Z478⟩,⟨Z1339,(R (zp true [21,37,62] [] 0 0 (by decide)) u102 102),Z1339,Z1339⟩,⟨bk43.2.1.2.2.1.2,(zp false [5,9,17] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 5 2 (by decide))⟩,⟨⟨Z696,(zp true [7,47,62] [] 0 0 (by decide)),Z696,Z696⟩,⟨Z1516,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1516,Z1516⟩,⟨(R Z2485 u128 128),(zp false [5,39,54] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(zb 30 0 (by decide))⟩⟩,⟨⟨⟨Z159,(zp true [7,14] [32] 0 1 (by decide)),Z159,Z159⟩,⟨Z1062,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u102 102),Z1062,Z1062⟩,⟨(R u116 Z1879 116),(zp false [17,20] [40] 1 0 (by decide)),(R u116 Z1879 116),(R u116 Z1879 116)⟩,⟨bk113.2.1.2.2.2.2,(zp false [17,20,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u87 Z336 87),(zp true [21,41] [16] 1 0 (by decide)),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk107.2.2.2.1.1⟩,⟨⟨(R Z511 u78 78),(zp true [7,11,35] [] 0 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u28 Z1362 28),(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 13 0 (by decide))⟩,⟨⟨(R u96 Z811 96),(zp true [11,19,26] [] 0 0 (by decide)),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1572,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1572,Z1572⟩,⟨bk113.1.1.2.2.1,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 37 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 44 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z906,(zp true [11,28,59] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1614,(zp false [5,17] [46] 0 1 (by decide)),Z1614,Z1614⟩,⟨(R u116 bk113.1.2.1.2.2.1 116),(zp false [9,24,53] [] 0 0 (by decide)),(R u116 bk113.1.2.1.2.2.1 116),(R u116 bk113.1.2.1.2.2.1 116)⟩⟩,⟨⟨Z193,(zp true [11,41] [32] 0 1 (by decide)),Z193,Z193⟩,⟨Z1099,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1099,Z1099⟩,⟨Z1996,(zp false [18,53] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨(R u120 Z2821 120),(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z381,(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),Z381,Z381⟩,⟨Z1284,(R (zp true [19,37,38] [] 0 0 (by decide)) u102 102),Z1284,Z1284⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,17,29] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R u64 (zu 62 0 [63,60,54] (by decide)) 64)⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u28 Z1427 28),(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨bk109.2.1.2.1.1,(zp false [5,20,30] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 53 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z959 u23 23),(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1742,(zp false [5,53] [46] 0 1 (by decide)),Z1742,Z1742⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u88 88),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z247,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z247,Z247⟩,⟨Z1115,(R (zp true [14,21,37] [] 0 0 (by decide)) u102 102),Z1115,Z1115⟩,⟨Z2044,(zp false [20,54] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨Z2946,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),Z2946,Z2946⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [35,38] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1316,(zp true [21,25,38] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,29,54] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(m.conC 1 (by decide))⟩,⟨⟨bk45.1.1.2.1.2.2,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u126 126),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1494,(zp true [28,38,62] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [5,24,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z995,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨Z1833,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1833,Z1833⟩,⟨Z2681,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),Z2681,Z2681⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(zp true [14,47] [32] 0 1 (by decide)),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u87 Z1185 87),(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u120 Z2081 120),(zp false [24,53] [46] 0 1 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R Z2994 u126 126),(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z485,(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),Z485,Z485⟩,⟨Z1343,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1343,Z1343⟩,⟨bk107.2.1.2.1.2.2,(zp false [5,9,24] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 7 1 (by decide))⟩,⟨⟨(R Z747 u16 16),(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1524,(R (R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1524,Z1524⟩,⟨bk49.1.1.1.1.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨Z164,(R (zp true [7,37] [32] 0 1 (by decide)) u102 102),Z164,Z164⟩,⟨Z1067,(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1067,Z1067⟩,⟨Z1890,(zp false [17,24] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨(R (R Z2755 u56 56) u62 62),(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z348,(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),Z348,Z348⟩,⟨(R (R Z1222 u23 23) u32 32),(zp true [19,26,35] [] 0 0 (by decide)),(R (R Z1222 u23 23) u32 32),(R (R Z1222 u23 23) u32 32)⟩,⟨Z2155,(zp false [3,5,54] [] 0 0 (by decide)),Z2155,Z2155⟩,bk107.2.2.1.2.2.1⟩,⟨⟨bk43.1.1.2.1.2.1,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1371,(R (R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1371,Z1371⟩,⟨bk45.1.2.1.2.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 13 4 (by decide))⟩,⟨⟨Z821,(zp true [11,19,47] [] 0 0 (by decide)),Z821,Z821⟩,⟨Z1591,(zp false [3,17] [46] 0 1 (by decide)),Z1591,Z1591⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 41 3 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u96 Z1602 96),(zp false [3,24] [46] 0 1 (by decide)),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2521 113),(zp false [9,17,54] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z173,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z173,Z173⟩,⟨Z1076,(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1076,Z1076⟩,⟨bk109.1.1.2.2.2.2,(zp false [17,53] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 Z2764 120),(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z359,(zp true [25,41] [32] 0 1 (by decide)),Z359,Z359⟩,⟨(R (R Z1227 u32 32) u56 56),(zp true [19,26,62] [] 0 0 (by decide)),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨Z2197,(zp false [3,9,29] [] 0 0 (by decide)),Z2197,Z2197⟩,(R u116 (zu 59 1 [57,51,43] (by decide)) 116)⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1408 u92 92),(zp true [25,47,59] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk109.1.2.2.2.1,(zp false [5,17,39] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 47 3 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z924,(zp true [11,35,59] [] 0 0 (by decide)),Z924,Z924⟩,⟨(R u96 (R (R Z1672 u88 88) u92 92) 96),(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),(R u96 (R (R Z1672 u88 88) u92 92) 96),(R u96 (R (R Z1672 u88 88) u92 92) 96)⟩,⟨bk113.1.2.2.2.2.2,(zp false [9,29,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [11,62] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1104,(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1104,Z1104⟩,⟨Z2006,(zp false [20,24] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨(R u120 (R u116 Z2867 116) 120),(zp false [18,29,33] [] 0 0 (by decide)),(R u120 (R u116 Z2867 116) 120),(R u120 (R u116 Z2867 116) 120)⟩⟩,⟨⟨Z390,(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),Z390,Z390⟩,⟨Z1304,(zp true [19,38,47] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,20,29] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zu 62 1 [60,58,30] (by decide))⟩,⟨⟨Z609,(R (zp true [7,21,37] [] 0 0 (by decide)) u102 102),Z609,Z609⟩,⟨(R (R u28 Z1435 28) u32 32),(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u28 Z1435 28) u32 32),(R (R u28 Z1435 28) u32 32)⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 54 5 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z970,(zp true [11,59,62] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1772,(zp false [6,20] [46] 0 1 (by decide)),Z1772,Z1772⟩,⟨(R u116 Z2663 116),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨Z267,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),Z267,Z267⟩,⟨Z1130,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1130,Z1130⟩,⟨Z2050,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),Z2050,Z2050⟩,⟨Z2970,(zp false [20,29,54] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨Z460,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),Z460,Z460⟩,⟨(R u28 Z1322 28),(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u107 Z2241 107),(zp false [3,39,54] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zb 0 5 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [7,37,59] [] 0 0 (by decide)) u102 102),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1506,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1506,Z1506⟩,⟨(R Z2457 u16 16),(zp false [5,29,57] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 62 4 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u28 Z1006 28),(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u102 102),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R Z1858 u52 52),(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),(R Z1858 u52 52),(R Z1858 u52 52)⟩,⟨bk113.2.2.1.2.1,(zp false [17,18,29] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R Z323 u23 23),(zp true [19,25] [32] 0 1 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1190 87),(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u120 Z2092 120),(zp false [53,54] [46] 0 1 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨bk43.2.2.2.2.1.2,(zp false [24,30,57] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z500,(R (R (zp true [59,61] [32] 0 0 (by decide)) u62 62) u126 126),Z500,Z500⟩,⟨(R Z1354 u92 92),(zp true [25,26,38] [] 0 0 (by decide)),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk107.2.1.2.2.2.2,(zp false [5,9,54] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(zb 9 1 (by decide))⟩,⟨⟨Z773,(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z773,Z773⟩,⟨(R (R Z1541 u32 32) u62 62),(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1541 u32 32) u62 62),(R (R Z1541 u32 32) u62 62)⟩,⟨(R u49 Z2505 49),(zp false [6,29,39] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 35 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 42 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,25,38] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u96 (R u87 Z1606 87) 96),(zp false [3,39] [46] 0 1 (by decide)),(R u96 (R u87 Z1606 87) 96),(R u96 (R u87 Z1606 87) 96)⟩,⟨bk49.1.2.2.1.2.1,(zp false [9,20,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z184,(zp true [11,25] [32] 0 1 (by decide)),Z184,Z184⟩,⟨(R u87 Z1084 87),(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u102 102),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1955,(zp false [18,20] [46] 0 1 (by decide)),Z1955,Z1955⟩,⟨(R (R Z2809 u23 23) u56 56),(zp false [17,29,33] [] 0 0 (by decide)),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z366,(zp true [25,59] [32] 0 1 (by decide)),Z366,Z366⟩,⟨Z1266,(R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1266,Z1266⟩,⟨Z2203,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z2203,Z2203⟩,bk109.2.2.2.2.2.2⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,14,35] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1412,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1412,Z1412⟩,⟨bk109.2.1.1.2.2.2,(zp false [5,18,20] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 48 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z931,(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),Z931,Z931⟩,⟨(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128),(zp false [5,29] [46] 0 1 (by decide)),(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128)⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1108,(zp true [14,19,38] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z2018,(zp false [20,30] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨Z2893,(zp false [18,29,57] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R Z400 u88 88),(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u28 Z1308 28),(R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1471,(zp true [26,59,62] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk109.2.2.1.1.1,(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 57 2 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z982,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z982,Z982⟩,⟨Z1781,(zp false [6,54] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨(R u116 Z2668 116),(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u88 88),(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z276,(zp true [14,26] [16] 1 0 (by decide)),Z276,Z276⟩,⟨Z1140,(zp true [14,26,59] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨Z2056,(R (zp false [23,39] [46] 0 1 (by decide)) u88 88),Z2056,Z2056⟩,⟨Z2976,(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),Z2976,Z2976⟩⟩,⟨⟨Z472,(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),Z472,Z472⟩,⟨Z1326,(zp true [21,35,38] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨bk43.2.1.2.1.1,(zp false [5,6,29] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 3 4 (by decide))⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1513,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1513,Z1513⟩,⟨(R Z2482 u128 128),(zp false [5,30,57] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(zb 29 2 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 63 3 (by decide)),Z139,Z139⟩,⟨(R u116 Z1031 116),(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1873 116),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R u116 Z1873 116),(R u116 Z1873 116)⟩,⟨bk113.2.2.2.1.1,(zp false [17,20,24] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u87 Z332 87),(R (R (zp true [19,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1194 87),(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2097 u102 102),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨bk107.2.2.2.2.1.2,(zp false [29,39,54] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R Z507 u78 78),(zp true [7,11,14] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1359 u92 92),(R (zp true [25,28,37] [] 0 0 (by decide)) u102 102),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk107.2.2.1.1.1,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 11 0 (by decide))⟩,⟨⟨Z808,(zp true [11,14,59] [] 0 0 (by decide)),Z808,Z808⟩,⟨Z1550,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1550,Z1550⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 36 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 44 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z894,(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),Z894,Z894⟩,⟨Z1610,(zp false [5,9] [46] 0 1 (by decide)),Z1610,Z1610⟩,⟨(R u116 bk113.1.2.2.1.1 116),(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),(R u116 bk113.1.2.2.1.1 116),(R u116 bk113.1.2.2.1.1 116)⟩⟩,⟨⟨Z190,(zp true [11,35] [32] 0 1 (by decide)),Z190,Z190⟩,⟨Z1096,(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),Z1096,Z1096⟩,⟨Z1965,(zp false [18,29] [46] 0 1 (by decide)),Z1965,Z1965⟩,⟨(R u120 (R u87 Z2817 87) 120),(zp false [17,29,57] [] 0 0 (by decide)),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R Z378 u16 16),(zp true [25,62] [32] 0 1 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1279,(zp true [19,35,47] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨bk43.1.2.2.2.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,bk109.2.2.1.2.1⟩,⟨⟨Z565,(R (zp true [7,19,37] [] 0 0 (by decide)) u102 102),Z565,Z565⟩,⟨(R u28 Z1421 28),(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 53 1 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z936,(zp true [11,38,62] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [5,33] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u116 bk113.2.1.2.1.1 116),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),(R u116 bk113.2.1.2.1.1 116),(R u116 bk113.2.1.2.1.1 116)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1112,(zp true [14,21,26] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z2026,(zp false [20,39] [46] 0 1 (by decide)),Z2026,Z2026⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z405 u88 88),(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1312,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1312,Z1312⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,29,33] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u64 (R (R (R (zl 63 0 [61,59,55,47,31] (by decide)) u32 32) u56 56) u62 62) 64)⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1490,(R (R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1490,Z1490⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [5,24,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨Z87,(m.conC 2 (by decide)),Z87,Z87⟩,⟨(R u28 Z991 28),(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨bk43.1.1.2.2.2.2,(zp false [9,20] [46] 0 1 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨(R u120 (R u116 Z2673 116) 120),(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),(R u120 (R u116 Z2673 116) 120),(R u120 (R u116 Z2673 116) 120)⟩⟩,⟨⟨(R Z296 u102 102),(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1144 u88 88),(zp true [14,28,59] [] 0 0 (by decide)),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2064,(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),Z2064,Z2064⟩,⟨Z2988,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),Z2988,Z2988⟩⟩,⟨⟨Z480,(R (R (zp true [41,61] [32] 0 0 (by decide)) u62 62) u126 126),Z480,Z480⟩,⟨Z1340,(zp true [21,38,41] [] 0 0 (by decide)),Z1340,Z1340⟩,⟨bk43.2.1.1.2.2.2,(zp false [5,9,18] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 5 4 (by decide))⟩,⟨⟨(R Z697 u16 16),(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1517,(R (R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1517,Z1517⟩,⟨(R Z2486 u128 128),(zp false [5,53,57] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨Z160,(zp true [7,26] [32] 0 1 (by decide)),Z160,Z160⟩,⟨(R Z1063 u23 23),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u116 Z1882 116),(zp false [17,20] [46] 0 1 (by decide)),(R u116 Z1882 116),(R u116 Z1882 116)⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u87 Z340 87),(zp true [21,41] [32] 0 1 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u87 Z1198 87) u88 88),(zp true [19,25,47] [] 0 0 (by decide)),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,5,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z512,(R (zp true [7,11,37] [] 0 0 (by decide)) u102 102),Z512,Z512⟩,⟨(R u28 Z1364 28),(zp true [25,35,62] [] 0 0 (by decide)),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 13 1 (by decide))⟩,⟨⟨Z812,(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),Z812,Z812⟩,⟨Z1584,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1584,Z1584⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 38 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.conC 4 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z907,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z907,Z907⟩,⟨(R u87 Z1615 87),(zp false [5,18] [46] 0 1 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk113.1.2.2.2.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z194,(zp true [11,47] [32] 0 1 (by decide)),Z194,Z194⟩,⟨Z1100,(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1100,Z1100⟩,⟨Z1997,(zp false [18,57] [46] 0 1 (by decide)),Z1997,Z1997⟩,⟨(R u120 (R u87 Z2822 87) 120),(zp false [18,20,29] [] 0 0 (by decide)),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z383,(zp true [26,41] [32] 0 1 (by decide)),Z383,Z383⟩,⟨Z1292,(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),Z1292,Z1292⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R u64 (zu 62 0 [63,58,30] (by decide)) 64)⟩,⟨⟨Z592,(zp true [7,19,62] [] 0 0 (by decide)),Z592,Z592⟩,⟨(R u28 Z1428 28),(R (R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u109 Z2328 109),(zp false [5,20,33] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 18 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 53 5 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z960,(zp true [11,47,59] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1746,(zp false [5,54] [46] 0 1 (by decide)),Z1746,Z1746⟩,⟨(R u120 (R u116 Z2659 116) 120),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),(R u120 (R u116 Z2659 116) 120),(R u120 (R u116 Z2659 116) 120)⟩⟩,⟨⟨Z258,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z258,Z258⟩,⟨Z1126,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1126,Z1126⟩,⟨Z2046,(zp false [20,57] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨Z2949,(zp false [20,24,53] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [35,41] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u28 Z1318 28),(zp true [21,25,41] [] 0 0 (by decide)),(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,30,33] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zb 0 2 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,28,62] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1497,(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1497,Z1497⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [5,29,33] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 27 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 7 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u28 Z997 28),(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1837,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1837,Z1837⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z300,(zp true [14,59] [16] 1 0 (by decide)),Z300,Z300⟩,⟨(R u87 Z1186 87),(zp true [14,35,62] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2082,(zp false [29,53] [40] 1 0 (by decide)),Z2082,Z2082⟩,⟨(R Z2995 u126 126),(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z488,(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),Z488,Z488⟩,⟨Z1350,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1350,Z1350⟩,⟨bk107.2.1.2.1.2.1,(zp false [5,9,29] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 7 3 (by decide))⟩,⟨⟨(R Z748 u16 16),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1525,(R (R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1525,Z1525⟩,⟨bk49.1.1.1.1.1,(zp false [6,18,30] [] 0 0 (by decide)),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨Z165,(zp true [7,47] [32] 0 1 (by decide)),Z165,Z165⟩,⟨(R Z1068 u23 23),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨bk45.1.1.2.2.1,(zp false [17,29] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R (R Z2756 u56 56) u62 62),(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z353,(zp true [25,26] [32] 0 1 (by decide)),Z353,Z353⟩,⟨(R (R (R Z1223 u23 23) u32 32) u56 56),(R (zp true [19,26,37] [] 0 0 (by decide)) u102 102),(R (R (R Z1223 u23 23) u32 32) u56 56),(R (R (R Z1223 u23 23) u32 32) u56 56)⟩,⟨Z2175,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z2175,Z2175⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨bk43.1.1.1.2.1.2,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1386,(zp true [25,38,47] [] 0 0 (by decide)),Z1386,Z1386⟩,⟨bk45.1.2.1.2.1,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 13 5 (by decide))⟩,⟨⟨(R u96 Z822 96),(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨(R (R Z1594 u23 23) u32 32),(zp false [3,18] [46] 0 1 (by decide)),(R (R Z1594 u23 23) u32 32),(R (R Z1594 u23 23) u32 32)⟩,⟨bk113.1.1.2.2.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 38 5 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
