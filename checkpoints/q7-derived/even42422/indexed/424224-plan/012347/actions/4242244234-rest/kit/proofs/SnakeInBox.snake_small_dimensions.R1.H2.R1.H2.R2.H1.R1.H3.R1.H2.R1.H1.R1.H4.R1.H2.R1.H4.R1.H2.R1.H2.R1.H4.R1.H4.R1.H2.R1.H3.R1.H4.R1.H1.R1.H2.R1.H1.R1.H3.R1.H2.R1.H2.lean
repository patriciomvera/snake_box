import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s27816 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 213335) (lf 3589) (lf 3589)) (node (lf 31321313929) (lf 6132958833949720) (lf 31321313929) (lf 31321313929)) (node (lf 29180138121) (lf 61921375) (lf 29180138121) (lf 29180138121)) (lf 62772939)) (node (node (lf 27017941637) (lf 47744566) (lf 27017941637) (lf 27017941637)) (node (lf 32392961705) (lf 8948808938970142) (lf 32392961705) (lf 32392961705)) (node (lf 32401365705) (lf 8597238751192084) (lf 32401365705) (lf 32401365705)) (lf 9023792654438608)) (node (node (lf 41759383) (lf 13770116599866) (lf 41759383) (lf 41759383)) (node (lf 17068585) (lf 8951009304419368) (lf 17068585) (lf 17068585)) (node (lf 48733) (lf 8177090283216934) (lf 48733) (lf 48733)) (lf 66975467)) (node (node (lf 18949) (lf 44101672) (lf 18949) (lf 18949)) (node (lf 11267803901882416) (lf 32262647872) (lf 11267803901882416) (lf 11267803901882416)) (node (lf 124611) (lf 67174462) (lf 124611) (lf 124611)) (lf 210207))) (node (node (node (lf 83603) (lf 199017) (lf 83603) (lf 83603)) (node (lf 12867109) (lf 7260508016634904) (lf 12867109) (lf 12867109)) (node (lf 54367883) (lf 9018487536109576) (lf 54367883) (lf 54367883)) (lf 122479)) (node (node (lf 44899979) (lf 58820192) (lf 44899979) (lf 44899979)) (node (lf 16655125669538) (lf 8949633572697118) (lf 16655125669538) (lf 16655125669538)) (node (lf 6128983214411523140) (lf 7329778860313636) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 30729813)) (node (node (lf 24870465173) (lf 17482178690124) (lf 24870465173) (lf 24870465173)) (node (lf 24878076056) (lf 13217524908078) (lf 24878076056) (lf 24878076056)) (node (lf 128715) (lf 23936918576) (lf 128715) (lf 128715)) (lf 6886012574028586078)) (node (node (lf 23532490375) (lf 28501911606) (lf 23532490375) (lf 23532490375)) (node (lf 5840188786643076100) (lf 8952252160589908) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 61196965) (lf 32811051116) (lf 61196965) (lf 61196965)) (lf 211253))) (node (node (node (lf 100997) (lf 214393) (lf 100997) (lf 100997)) (node (lf 8468059687) (lf 7191376222523416) (lf 8468059687) (lf 8468059687)) (node (lf 58038981) (lf 31711090696) (lf 58038981) (lf 58038981)) (lf 34288819887)) (node (node (lf 23529856651) (lf 20432569880) (lf 23529856651) (lf 23529856651)) (node (lf 21181182789652) (lf 8951420279105566) (lf 21181182789652) (lf 21181182789652)) (node (lf 60951) (lf 8175440747327524) (lf 60951) (lf 60951)) (lf 31780455)) (node (node (lf 95899) (lf 25004373016) (lf 95899) (lf 95899)) (node (lf 8740697647) (lf 16519565709366) (lf 8740697647) (lf 8740697647)) (node (lf 113357) (lf 24742752306) (lf 113357) (lf 113357)) (lf 17347428929)) (node (node (lf 7661178377) (lf 28504533056) (lf 7661178377) (lf 7661178377)) (node (lf 5876288089845695494) (lf 16787447004692) (lf 5876288089845695494) (lf 5876288089845695494)) (lf 62770855) (lf 209815))) (node (node (node (lf 52240007) (lf 215423) (lf 52240007) (lf 52240007)) (node (lf 23533014671) (lf 17486999256088) (lf 23533014671) (lf 23533014671)) (node (lf 8389164252630158) (lf 37256206) (lf 8389164252630158) (lf 8389164252630158)) (lf 34557255401)) (node (node (lf 76309) (lf 15415754145832) (lf 76309) (lf 76309)) (node (lf 33200369319) (lf 16517682983976) (lf 33200369319) (lf 33200369319)) (node (lf 8670640303869078) (lf 23665860646) (lf 8670640303869078) (lf 8670640303869078)) (lf 16271069753)) (node (node (lf 15277104901262) (lf 27421874206) (lf 15277104901262) (lf 15277104901262)) (node (lf 17062194735) (lf 16521177376826) (lf 17062194735) (lf 17062194735)) (node (lf 17622443339984) (lf 32797419576) (lf 17622443339984) (lf 17622443339984)) (lf 206083)) (node (node (lf 31317118629) (lf 53538892) (lf 31317118629) (lf 31317118629)) (node (lf 14112033289) (lf 46179888) (lf 14112033289) (lf 14112033289)) (lf 16524007557320) (lf 216397)))) (node (node (node (node (lf 69253) (lf 212315) (lf 69253) (lf 69253)) (node (lf 8175441434724488) (lf 7188490004479000) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 7614145052117128) (lf 64077428) (lf 7614145052117128) (lf 7614145052117128)) (lf 8812479994762410)) (node (node (lf 13766479907972) (lf 51213370) (lf 13766479907972) (lf 13766479907972)) (node (lf 32258743464) (lf 7190140077239326) (lf 32258743464) (lf 32258743464)) (node (lf 16520780028104) (lf 38829076) (lf 16520780028104) (lf 16520780028104)) (lf 9023792653377712)) (node (node (lf 48049811) (lf 17479754382394) (lf 48049811) (lf 48049811)) (node (lf 31748633) (lf 15415742873640) (lf 31748633) (lf 31748633)) (node (lf 42523) (lf 23935345706) (lf 42523) (lf 42523)) (lf 17488499299514)) (node (node (lf 15690632610948) (lf 25815449646) (lf 15690632610948) (lf 15690632610948)) (node (lf 67207864) (lf 16520107300936) (lf 67207864) (lf 67207864)) (node (lf 117349) (lf 31995255876) (lf 117349) (lf 117349)) (lf 197927))) (node (node (node (lf 5509637) (lf 209257) (lf 5509637) (lf 5509637)) (node (lf 40293654570) (lf 12527377345560) (lf 40293654570) (lf 40293654570)) (node (lf 14649955909) (lf 22852686856) (lf 14649955909) (lf 14649955909)) (lf 12886153764588622)) (node (node (lf 105099) (lf 123075) (lf 105099) (lf 105099)) (node (lf 14968357) (lf 8950045889560606) (lf 14968357) (lf 14968357)) (node (lf 32940337813) (lf 9018903611069476) (lf 32940337813) (lf 32940337813)) (lf 16271067733)) (node (node (lf 29173822089) (lf 17483252431956) (lf 29173822089) (lf 29173822089)) (node (lf 8471209515) (lf 15416548180014) (lf 8471209515) (lf 8471209515)) (node (lf 113245) (lf 26352846896) (lf 113245) (lf 113245)) (lf 34560929519)) (node (node (lf 8104935923207842) (lf 34139077686) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 30789702341) (lf 17487018130528) (lf 30789702341) (lf 30789702341)) (node (lf 64342725) (lf 34423767156) (lf 64342725) (lf 64342725)) (lf 220469))) (node (node (node (lf 3936775) (lf 221561) (lf 3936775) (lf 3936775)) (node (lf 14914706987) (lf 7473126079240216) (lf 14914706987) (lf 14914706987)) (node (lf 106063) (lf 9020686559381512) (lf 106063) (lf 106063)) (lf 34288291503)) (node (node (lf 27829018247) (lf 17480959458328) (lf 27829018247) (lf 27829018247)) (node (lf 7664848407) (lf 6415535471877160) (lf 7664848407) (lf 7664848407)) (node (lf 111303) (lf 26349701156) (lf 111303) (lf 111303)) (lf 33353271)) (node (node (lf 49100435) (lf 27688737816) (lf 49100435) (lf 49100435)) (node (lf 8740695583) (lf 16521176328246) (lf 8740695583) (lf 8740695583)) (node (lf 48671) (lf 27963990066) (lf 48671) (lf 48671)) (lf 17345856065)) (node (node (lf 6587435529) (lf 34141699136) (lf 6587435529) (lf 6587435529)) (node (lf 60661447) (lf 55396388) (lf 60661447) (lf 60661447)) (lf 119401) (lf 198981))) (node (node (node (lf 70153) (lf 83523) (lf 70153) (lf 70153)) (node (lf 12118160657550) (lf 6766965536346142) (lf 12118160657550) (lf 12118160657550)) (node (lf 13040393805) (lf 31981100046) (lf 13040393805) (lf 13040393805)) (lf 34557255345)) (node (node (lf 40184467) (lf 13218609922102) (lf 40184467) (lf 40184467)) (node (lf 16929735402646) (lf 7261197358891048) (lf 16929735402646) (lf 16929735402646)) (node (lf 31765077) (lf 24739606566) (lf 31765077) (lf 31765077)) (lf 6777925770117427256)) (node (node (lf 25461273) (lf 62995486) (lf 25461273) (lf 25461273)) (node (lf 5733016363415919646) (lf 8952248670928954) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 118501) (lf 8598480533620792) (lf 118501) (lf 118501)) (lf 201993)) (node (node (lf 24874667657) (lf 63020110) (lf 24874667657) (lf 24874667657)) (node (lf 5912387943877872648) (lf 15972895346736) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 16524007542952) (lf 216399)))) (node (node (node (node (lf 99973) (lf 213345) (lf 99973) (lf 99973)) (node (lf 5372024291182003210) (lf 8947708622027800) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 8177645701662856) (lf 67223168) (lf 8177645701662856) (lf 8177645701662856)) (lf 32408721101)) (node (node (lf 11279883) (lf 52528712) (lf 11279883) (lf 11279883)) (node (lf 91699) (lf 12528182651934) (lf 91699) (lf 91699)) (node (lf 43603) (lf 34398601236) (lf 43603) (lf 43603)) (lf 64875251)) (node (node (lf 6414433838244998) (lf 15418975371328) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 5624718865320136728) (lf 6556823522405422) (lf 5624718865320136728) (lf 5624718865320136728)) (node (lf 113355) (lf 27961892906) (lf 113355) (lf 113355)) (lf 26130613069932)) (node (node (lf 7392742919) (lf 28499814446) (lf 7392742919) (lf 7392742919)) (node (lf 35395) (lf 16522791665736) (lf 35395) (lf 35395)) (node (lf 27576869) (lf 31729965136) (lf 27576869) (lf 27576869)) (lf 207143))) (node (node (node (lf 18098693) (lf 205711) (lf 18098693) (lf 18098693)) (node (lf 6589011471) (lf 7260782894543896) (lf 6589011471) (lf 6589011471)) (node (lf 11687544482993220) (lf 24731742216) (lf 11687544482993220) (lf 11687544482993220)) (lf 12886153763527726)) (node (node (lf 10611334667) (lf 66668158) (lf 10611334667) (lf 10611334667)) (node (lf 30696997) (lf 13765133242398) (lf 30696997) (lf 30696997)) (node (lf 7755433910044820) (lf 8174890991509540) (lf 7755433910044820) (lf 7755433910044820)) (lf 64349412)) (node (node (lf 7612489329617032) (lf 30115950688) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 33737762475) (lf 6768205708162102) (lf 33737762475) (lf 33737762475)) (node (lf 24422989) (lf 31990012976) (lf 24422989) (lf 24422989)) (lf 17626476174558)) (node (node (lf 86569) (lf 28502960186) (lf 86569) (lf 86569)) (node (lf 28642216581) (lf 15346759126024) (lf 28642216581) (lf 28642216581)) (node (lf 29151847) (lf 9023993147353156) (lf 29151847) (lf 29151847)) (lf 220471))) (node (node (node (lf 10231303) (lf 212349) (lf 10231303) (lf 10231303)) (node (lf 14910508559) (lf 7473263518194712) (lf 14910508559) (lf 14910508559)) (node (lf 6020685853485732878) (lf 22048950286) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 8460704723606702)) (node (node (lf 14179603649670) (lf 14594742986782) (lf 14179603649670) (lf 14179603649670)) (node (lf 5586648824694721558) (lf 6556822717099048) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 126675) (lf 31986867236) (lf 126675) (lf 126675)) (lf 66973415)) (node (node (lf 57750676) (lf 39907352) (lf 57750676) (lf 57750676)) (node (lf 17062723103) (lf 8952248134058038) (lf 17062723103) (lf 17062723103)) (node (lf 114335) (lf 34406465586) (lf 114335) (lf 114335)) (lf 34557248193)) (node (node (lf 14103628297) (lf 30117249096) (lf 14103628297) (lf 14103628297)) (node (lf 10890808901) (lf 17622159654948) (lf 10890808901) (lf 10890808901)) (lf 6489412817325690920) (lf 209221))) (node (node (node (lf 9293627404848132) (lf 42810398) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 16378903743630) (lf 11566109970462) (lf 16378903743630) (lf 16378903743630)) (node (lf 23102650358860) (lf 9023985899595790) (lf 23102650358860) (lf 23102650358860)) (lf 32408720049)) (node (node (lf 28628560517) (lf 15417633194038) (lf 28628560517) (lf 28628560517)) (node (lf 17068599) (lf 13216719601704) (lf 17068599) (lf 17068599)) (node (lf 31765065) (lf 26350225446) (lf 31765065) (lf 31765065)) (lf 128635)) (node (node (lf 22051) (lf 24471694376) (lf 22051) (lf 22051)) (node (lf 17331158585) (lf 7895343916161088) (lf 17331158585) (lf 17331158585)) (node (lf 117411) (lf 9023441780922424) (lf 117411) (lf 117411)) (lf 218379)) (node (node (lf 23800924809) (lf 55636052) (lf 23800924809) (lf 23800924809)) (node (lf 31327621831) (lf 114238) (lf 31327621831) (lf 31327621831)) (lf 28628555) (lf 209233)))) (node (node (node (node (lf 99975) (lf 197987) (lf 99975) (lf 99975)) (node (lf 16105367754402) (lf 16516068170776) (lf 16105367754402) (lf 16105367754402)) (node (lf 5948486421909898250) (lf 5851894024521736) (lf 5948486421909898250) (lf 5948486421909898250)) (lf 16524545476812)) (node (node (lf 79499) (lf 55674452) (lf 79499) (lf 79499)) (node (lf 25146779283) (lf 7190414955148318) (lf 25146779283) (lf 25146779283)) (node (lf 124627) (lf 9023986704902164) (lf 124627) (lf 124627)) (lf 65922739)) (node (node (lf 7656974857) (lf 17480559688768) (lf 7656974857) (lf 7656974857)) (node (lf 25952604825) (lf 8949635720180782) (lf 25952604825) (lf 25952604825)) (node (lf 114331) (lf 32793749546) (lf 114331) (lf 114331)) (lf 26130611492956)) (node (node (lf 5299825134215644166) (lf 25012237366) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 102083) (lf 15420574711884) (lf 102083) (lf 102083)) (node (lf 26511909) (lf 32004693096) (lf 26511909) (lf 26511909)) (lf 212269))) (node (node (node (lf 43324037) (lf 212339) (lf 43324037) (lf 43324037)) (node (lf 14911036967) (lf 12802255254552) (lf 14911036967) (lf 14911036967)) (node (lf 31864494789) (lf 35683336) (lf 31864494789) (lf 31864494789)) (lf 34288819943)) (node (node (lf 9505146761122822) (lf 13421544225816) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 30700053) (lf 8950870523287582) (lf 30700053) (lf 30700053)) (node (lf 48729) (lf 23933772836) (lf 48729) (lf 48729)) (lf 64342228)) (node (node (lf 15482395) (lf 21246262296) (lf 15482395) (lf 15482395)) (node (lf 33603540122) (lf 7894517940256822) (lf 33603540122) (lf 33603540122)) (node (lf 59095757) (lf 17615841950768) (lf 59095757) (lf 59095757)) (lf 33881697)) (node (node (lf 14103629349) (lf 34140126266) (lf 14103629349) (lf 14103629349)) (node (lf 8036632260609156) (lf 15972884860936) (lf 8036632260609156) (lf 8036632260609156)) (lf 62771943) (lf 215355))) (node (node (node (lf 43848327) (lf 221565) (lf 43848327) (lf 43848327)) (node (lf 32124526251) (lf 8951419473799192) (lf 32124526251) (lf 32124526251)) (node (lf 32132402831) (lf 23659569166) (lf 32132402831) (lf 32132402831)) (lf 32409246441)) (node (node (lf 39660179) (lf 21918969886) (lf 39660179) (lf 39660179)) (node (lf 24878343847) (lf 12529524829224) (lf 24878343847) (lf 24878343847)) (node (lf 114327) (lf 8177090014781476) (lf 114327) (lf 114327)) (lf 17345867369)) (node (node (lf 5155429569463331854) (lf 24469072926) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8471207455) (lf 8950049647657018) (lf 8471207455) (lf 8471207455)) (node (lf 9022690991124688) (lf 27965562936) (lf 9022690991124688) (lf 9022690991124688)) (lf 17695059853504)) (node (node (lf 14107824649) (lf 27702369356) (lf 14107824649) (lf 14107824649)) (node (lf 14112034313) (lf 15972892725286) (lf 14112034313) (lf 14112034313)) (lf 32407670441) (lf 216393))) (node (node (node (lf 22722974343) (lf 45696558) (lf 22722974343) (lf 22722974343)) (node (lf 8737021481) (lf 7048852832017438) (lf 8737021481) (lf 8737021481)) (node (lf 30253883081) (lf 9018901463585812) (lf 30253883081) (lf 30253883081)) (lf 34557252305)) (node (node (lf 8139287) (lf 17479217511478) (lf 8139287) (lf 8139287)) (node (lf 8739122713) (lf 7895340694935592) (lf 8739122713) (lf 8739122713)) (node (lf 56994457) (lf 31987391526) (lf 56994457) (lf 56994457)) (lf 63035)) (node (node (lf 91811) (lf 27692932136) (lf 91811) (lf 91811)) (node (lf 17068593) (lf 14594330372160) (lf 17068593) (lf 17068593)) (node (lf 118435) (lf 60870718) (lf 118435) (lf 118435)) (lf 206095)) (node (node (lf 31317117577) (lf 34150087776) (lf 31317117577) (lf 31317117577)) (node (lf 28104297097) (lf 60925544) (lf 28104297097) (lf 28104297097)) (lf 65919723) (lf 217429))))) (node (node (node (node (node (lf 5637) (lf 214359) (lf 5637) (lf 5637)) (node (lf 6486041818646664) (lf 6414433812757528) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 31327621769) (lf 61980268) (lf 31327621769) (lf 31327621769)) (lf 62772907)) (node (node (lf 27022144137) (lf 51211318) (lf 27022144137) (lf 27022144137)) (node (lf 32397157039) (lf 6556821374921758) (lf 32397157039) (lf 32397157039)) (node (lf 32405562061) (lf 24734887956) (lf 32405562061) (lf 32405562061)) (lf 9023792654438576)) (node (node (lf 40185479) (lf 14594750326842) (lf 40185479) (lf 40185479)) (node (lf 17068569) (lf 7895890450753576) (lf 17068569) (lf 17068569)) (node (lf 63069) (lf 8390120662685734) (lf 63069) (lf 63069)) (lf 66975419)) (node (node (lf 22591915140) (lf 34135407656) (lf 22591915140) (lf 22591915140)) (node (lf 34544644785) (lf 17487009741888) (lf 34544644785) (lf 34544644785)) (node (lf 124579) (lf 27968708676) (lf 124579) (lf 124579)) (lf 218399))) (node (node (node (lf 99987) (lf 201065) (lf 99987) (lf 99987)) (node (lf 28598827) (lf 7471614250740760) (lf 28598827) (lf 28598827)) (node (lf 8247326714725514) (lf 6203875186985992) (lf 8247326714725514) (lf 8247326714725514)) (lf 17074804303)) (node (node (lf 53288587) (lf 122915) (lf 53288587) (lf 53288587)) (node (lf 16654588003474) (lf 7050089782607902) (lf 16654588003474) (lf 16654588003474)) (node (lf 6128138514200037396) (lf 8174203796737060) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 30729813)) (node (node (lf 24870465161) (lf 15421668114516) (lf 24870465161) (lf 24870465161)) (node (lf 13219017609368) (lf 8950597792862254) (lf 13219017609368) (lf 13219017609368)) (node (lf 104091) (lf 24742228016) (lf 104091) (lf 104091)) (lf 6886012574028577854)) (node (node (lf 24607805063) (lf 30112530486) (lf 24607805063) (lf 24607805063)) (node (lf 5840189336398889988) (lf 17487014984788) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 64346853) (lf 34421669996) (lf 64346853) (lf 64346853)) (lf 212277))) (node (node (node (lf 43330181) (lf 215971) (lf 43330181) (lf 43330181)) (node (lf 6319525391) (lf 7472851201331224) (lf 6319525391) (lf 6319525391)) (node (lf 62233285) (lf 31979527176) (lf 62233285) (lf 62233285)) (lf 32409231023)) (node (node (lf 27824823947) (lf 21917397016) (lf 27824823947) (lf 27824823947)) (node (lf 93751) (lf 15414400696350) (lf 93751) (lf 93751)) (node (lf 6165082517612825622) (lf 8597653215539236) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 31780407)) (node (node (lf 41760403) (lf 25809682456) (lf 41760403) (lf 41760403)) (node (lf 8740697631) (lf 7895342573983798) (lf 8740697631) (lf 8740697631)) (node (lf 49759) (lf 8597655094587442) (lf 49759) (lf 49759)) (lf 33878625)) (node (node (lf 14107824679) (lf 30115151936) (lf 14107824679) (lf 14107824679)) (node (lf 54366919) (lf 15346766466084) (lf 54366919) (lf 54366919)) (lf 64868007) (lf 215361))) (node (node (node (lf 43855495) (lf 217471) (lf 43855495) (lf 43855495)) (node (lf 32123999911) (lf 17475181277208) (lf 32123999911) (lf 32123999911)) (node (lf 8389164117101710) (lf 26343933966) (lf 8389164117101710) (lf 8389164117101710)) (lf 32409244369)) (node (node (lf 22293011) (lf 15416559452206) (lf 22293011) (lf 22293011)) (node (lf 33199842983) (lf 8949634914874408) (lf 33199842983) (lf 33199842983)) (node (lf 111193) (lf 7330466323521574) (lf 111193) (lf 111193)) (lf 17345860185)) (node (node (lf 17055257) (lf 27690310686) (lf 17055257) (lf 17055257)) (node (lf 17062194719) (lf 8951424037201978) (lf 17062194719) (lf 17062194719)) (node (lf 52837) (lf 34408038456) (lf 52837) (lf 52837)) (lf 208131)) (node (node (lf 24876765863) (lf 34144844876) (lf 24876765863) (lf 24876765863)) (node (lf 14114132489) (lf 55402544) (lf 14114132489) (lf 14114132489)) (lf 16524007557288) (lf 210255)))) (node (node (node (node (lf 71301) (lf 218459) (lf 71301) (lf 71301)) (node (lf 8175442375035016) (lf 7469964983286808) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 8177095005538440) (lf 67174483) (lf 8177095005538440) (lf 8177095005538440)) (lf 121453)) (node (node (lf 13766483841670) (lf 50415168) (lf 13766483841670) (lf 13766483841670)) (node (lf 32262677166) (lf 7260508821941278) (lf 32262677166) (lf 32262677166)) (node (lf 16522794081484) (lf 26345506836) (lf 16522794081484) (lf 16522794081484)) (lf 9023792384942256)) (node (node (lf 41758343) (lf 13770118172736) (lf 41758343) (lf 41758343)) (node (lf 16257413673) (lf 8952246255009832) (lf 16257413673) (lf 16257413673)) (node (lf 63003) (lf 24740655146) (lf 63003) (lf 63003)) (lf 33879661)) (node (node (lf 30644978820) (lf 26889195566) (lf 30644978820) (lf 30644978820)) (node (lf 67207856) (lf 14045648296008) (lf 67207856) (lf 67207856)) (node (lf 28627557) (lf 32800565316) (lf 28627557) (lf 28627557)) (lf 200999))) (node (node (node (lf 9703941) (lf 197999) (lf 9703941) (lf 9703941)) (node (lf 89647) (lf 8949357889481752) (lf 89647) (lf 89647)) (node (lf 14651005509) (lf 23657996296) (lf 14651005509) (lf 14651005509)) (lf 12886153764588590)) (node (node (lf 105093) (lf 83576) (lf 105093) (lf 105093)) (node (lf 14968341) (lf 7472852006637598) (lf 14968341) (lf 14968341)) (node (lf 32941386437) (lf 6486041118662692) (lf 32941386437) (lf 32941386437)) (lf 31779413)) (node (node (lf 12664958429320) (lf 32271058528) (lf 12664958429320) (lf 12664958429320)) (node (lf 11056284949046298) (lf 8952247060316206) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 25475669) (lf 27963465776) (lf 25475669) (lf 25475669)) (lf 9024756340350174)) (node (node (lf 8104385361822854) (lf 25818595386) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 30791799493) (lf 17484844953696) (lf 30791799493) (lf 30791799493)) (node (lf 64342693) (lf 16798721298494) (lf 64342693) (lf 64342693)) (lf 210231))) (node (node (node (lf 6033927) (lf 199555) (lf 6033927) (lf 6033927)) (node (lf 14910510607) (lf 16520094717976) (lf 14910510607) (lf 14910510607)) (node (lf 14919441935) (lf 8600947992350728) (lf 14919441935) (lf 14919441935)) (lf 34288279215)) (node (node (lf 27829026447) (lf 12803741611038) (lf 27829026447) (lf 27829026447)) (node (lf 8470160935) (lf 6556272961281064) (lf 8470160935) (lf 8470160935)) (node (lf 126681) (lf 27960320036) (lf 126681) (lf 126681)) (lf 31247927)) (node (node (lf 49100427) (lf 28494047256) (lf 49100427) (lf 49100427)) (node (lf 17062723127) (lf 8951423500331062) (lf 17062723127) (lf 17062723127)) (node (lf 115423) (lf 31185227826) (lf 115423) (lf 115423)) (lf 34560926433)) (node (node (lf 14105727525) (lf 27432884296) (lf 14105727525) (lf 14105727525)) (node (lf 54365831) (lf 43040292) (lf 54365831) (lf 54365831)) (lf 16267907625) (lf 200005))) (node (node (node (lf 9808654857) (lf 42807320) (lf 9808654857) (lf 9808654857)) (node (lf 16378903745702) (lf 7048440515153950) (lf 16378903745702) (lf 16378903745702)) (node (lf 13040393801) (lf 34397028366) (lf 13040393801) (lf 13040393801)) (lf 32409232049)) (node (node (lf 55913107) (lf 13770115551286) (lf 55913107) (lf 55913107)) (node (lf 16929735396502) (lf 7472303592996904) (lf 16929735396502) (lf 16929735396502)) (node (lf 23374361) (lf 7331016079339558) (lf 23374361) (lf 23374361)) (lf 6777679273082794040)) (node (node (lf 38671498264) (lf 41480222) (lf 38671498264) (lf 38671498264)) (node (lf 98881) (lf 17487008169018) (lf 98881) (lf 98881)) (node (lf 120549) (lf 8600954434801720) (lf 120549) (lf 120549)) (lf 204041)) (node (node (lf 31321313959) (lf 54063182) (lf 31321313959) (lf 31321313959)) (node (lf 28104298181) (lf 16792278836792) (lf 28104298181) (lf 28104298181)) (lf 16524007018664) (lf 221519)))) (node (node (node (node (lf 71303) (lf 215393) (lf 71303) (lf 71303)) (node (lf 25144678027) (lf 6766964731039768) (lf 25144678027) (lf 25144678027)) (node (lf 104011) (lf 32804497470) (lf 104011) (lf 104011)) (lf 32408718029)) (node (node (lf 19668491) (lf 53577292) (lf 19668491) (lf 19668491)) (node (lf 15494707) (lf 8949358694788126) (lf 15494707) (lf 15494707)) (node (lf 42563) (lf 16787446987796) (lf 42563) (lf 42563)) (lf 65923827)) (node (node (lf 78361) (lf 15419385626688) (lf 78361) (lf 78361)) (node (lf 25952612009) (lf 7893829671742510) (lf 25952612009) (lf 25952612009)) (node (lf 128733) (lf 31183130666) (lf 128733) (lf 128733)) (lf 26130613069916)) (node (node (lf 13838864935) (lf 30110433326) (lf 13838864935) (lf 13838864935)) (node (lf 36419) (lf 32264745032) (lf 36419) (lf 36419)) (node (lf 28625477) (lf 32803711056) (lf 28625477) (lf 28625477)) (lf 208167))) (node (node (node (lf 18106885) (lf 207215) (lf 18106885) (lf 18106885)) (node (lf 14911036971) (lf 7471889128649752) (lf 14911036971) (lf 14911036971)) (node (lf 54893259) (lf 8175436989231112) (lf 54893259) (lf 54893259)) (lf 34288819947)) (node (node (lf 10611334663) (lf 66649155) (lf 10611334663) (lf 10611334663)) (node (lf 30696981) (lf 8950595645378590) (lf 30696981) (lf 30696981)) (node (lf 8600134121530516) (lf 8315628480913444) (lf 8600134121530516) (lf 8600134121530516)) (lf 64349396)) (node (node (lf 14868143221896) (lf 17484863044704) (lf 14868143221896) (lf 14868143221896)) (node (lf 25145463962) (lf 7471893155181622) (lf 25145463962) (lf 25145463962)) (node (lf 47701) (lf 32795322416) (lf 47701) (lf 47701)) (lf 17557085609182)) (node (node (lf 6587436581) (lf 30113579066) (lf 6587436581) (lf 6587436581)) (node (lf 8036632798268098) (lf 15348101308424) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 27577895) (lf 9023994757965904) (lf 27577895) (lf 27577895)) (lf 205113))) (node (node (node (lf 18632199) (lf 213919) (lf 18632199) (lf 18632199)) (node (lf 14914706959) (lf 7895888303269912) (lf 14914706959) (lf 14914706959)) (node (lf 6020685853485730830) (lf 22317386766) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 8953355324464302)) (node (node (lf 14179607584394) (lf 15415081746462) (lf 14179607584394) (lf 14179607584394)) (node (lf 5588619561984091158) (lf 6767928951204904) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 108183) (lf 32792176676) (lf 108183) (lf 108183)) (lf 66973367)) (node (node (lf 81439) (lf 34131213336) (lf 81439) (lf 81439)) (node (lf 8471211567) (lf 17487007120438) (lf 8471211567) (lf 8471211567)) (node (lf 115297) (lf 8601228507404338) (lf 115297) (lf 115297)) (lf 34560663776)) (node (node (lf 7663276553) (lf 63017032) (lf 7663276553) (lf 7663276553)) (node (lf 14112034373) (lf 15348109172774) (lf 14112034373) (lf 14112034373)) (lf 12674634408824872) (lf 209223))) (node (node (node (lf 4758337233296296964) (lf 41453086) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 16378768215182) (lf 8948396622106654) (lf 16378768215182) (lf 16378768215182)) (node (lf 28105874121) (lf 6274108103346196) (lf 28105874121) (lf 28105874121)) (lf 34557254353)) (node (node (lf 55913093) (lf 15419383005238) (lf 55913093) (lf 55913093)) (node (lf 14970409) (lf 8950047231737896) (lf 14970409) (lf 14970409)) (node (lf 31765017) (lf 27960844326) (lf 31765017) (lf 31765017)) (lf 65147)) (node (node (lf 84643) (lf 25813876776) (lf 84643) (lf 84643)) (node (lf 17071665) (lf 16520105203776) (lf 17071665) (lf 17071665)) (node (lf 120551) (lf 9023991536740408) (lf 120551) (lf 120551)) (lf 197903)) (node (node (lf 31319216805) (lf 34146942036) (lf 31319216805) (lf 31319216805)) (node (lf 28104298121) (lf 55412804) (lf 28104298121) (lf 28104298121)) (lf 29152811) (lf 211285)))) (node (node (node (node (lf 75403) (lf 200035) (lf 75403) (lf 75403)) (node (lf 16103756350602) (lf 11977621527576) (lf 16103756350602) (lf 16103756350602)) (node (lf 54368971) (lf 6203737748031496) (lf 54368971) (lf 54368971)) (lf 32274502860)) (node (node (lf 87691) (lf 58769443) (lf 87691) (lf 87691)) (node (lf 32664022707) (lf 7471889933956126) (lf 32664022707) (lf 32664022707)) (node (lf 108179) (lf 5992772710976548) (lf 108179) (lf 108179)) (lf 125557)) (node (node (lf 14955017) (lf 17481641819208) (lf 14955017) (lf 14955017)) (node (lf 13219017609368) (lf 7050091930091566) (lf 13219017609368) (lf 13219017609368)) (node (lf 108235) (lf 34404368426) (lf 108235) (lf 108235)) (lf 130687)) (node (node (lf 5299825683971458054) (lf 25817546806) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 104131) (lf 8952251086848076) (lf 104131) (lf 104131)) (node (lf 62247653) (lf 32810002536) (lf 62247653) (lf 62247653)) (lf 198961))) (node (node (node (lf 51712645) (lf 203659) (lf 51712645) (lf 51712645)) (node (lf 8468585999) (lf 8949632767390744) (lf 8468585999) (lf 8468585999)) (node (lf 54893253) (lf 26342361096) (lf 54893253) (lf 54893253)) (lf 32409243343)) (node (node (lf 9505146765057546) (lf 13425302336536) (lf 9505146765057546) (lf 9505146765057546)) (node (lf 30689813) (lf 7895476791712798) (lf 30689813) (lf 30689813)) (node (lf 61017) (lf 8597240898675748) (lf 61017) (lf 61017)) (lf 126583)) (node (node (lf 81563) (lf 22588444696) (lf 81563) (lf 81563)) (node (lf 17205014647962) (lf 13218598649910) (lf 17205014647962) (lf 17205014647962)) (node (lf 115421) (lf 8177091625394224) (lf 115421) (lf 115421)) (lf 33881665)) (node (node (lf 7663276583) (lf 26893914176) (lf 7663276583) (lf 7663276583)) (node (lf 8036632797480068) (lf 17622152314888) (lf 8036632797480068) (lf 8036632797480068)) (lf 64869095) (lf 219451))) (node (node (node (lf 52236935) (lf 210303) (lf 52236935) (lf 52236935)) (node (lf 23802498703) (lf 16522779082776) (lf 23802498703) (lf 23802498703)) (node (lf 8389164252632262) (lf 24733315086) (lf 8389164252632262) (lf 8389164252632262)) (lf 34557255405)) (node (node (lf 47000211) (lf 17476666063902) (lf 47000211) (lf 47000211)) (node (lf 24878343831) (lf 8949360036965416) (lf 24878343831) (lf 24878343831)) (node (lf 126663) (lf 9021514951204900) (lf 126663) (lf 126663)) (lf 16271594041)) (node (node (lf 29838095510) (lf 25005945886) (lf 29838095510) (lf 29838095510)) (node (lf 17062196783) (lf 7895343110854714) (lf 17062196783) (lf 17062196783)) (node (lf 15491736383696) (lf 31186800696) (lf 15491736383696) (lf 15491736383696)) (lf 34556985536)) (node (node (lf 23800925861) (lf 28507678796) (lf 23800925861) (lf 23800925861)) (node (lf 14114132549) (lf 17622160179238) (lf 14114132549) (lf 14114132549)) (lf 32407669449) (lf 206155))) (node (node (node (lf 27017941639) (lf 45647406) (lf 27017941639) (lf 27017941639)) (node (lf 17064489) (lf 7189590321421342) (lf 17064489) (lf 17064489)) (node (lf 32401366729) (lf 23661142036) (lf 32401366729) (lf 32401366729)) (lf 34557252273)) (node (node (lf 14430743) (lf 17480967322678) (lf 14430743) (lf 14430743)) (node (lf 16257413687) (lf 16520098912296) (lf 16257413687) (lf 16257413687)) (node (lf 59093705) (lf 32792700966) (lf 59093705) (lf 59093705)) (lf 33355379)) (node (node (lf 84517) (lf 28498241576) (lf 84517) (lf 84517)) (node (lf 17331155505) (lf 16522789568576) (lf 17331155505) (lf 17331155505)) (node (lf 124651) (lf 61921342) (lf 124651) (lf 124651)) (lf 211225)) (node (node (lf 24876765833) (lf 123000) (lf 24876765833) (lf 24876765833)) (node (lf 31329718981) (lf 60931688) (lf 31329718981) (lf 31329718981)) (lf 62248651) (lf 218453))))) (node (node (node (node (node (lf 5639) (lf 218455) (lf 5639) (lf 5639)) (node (lf 8175442375036068) (lf 6555171302161432) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 31329718921) (lf 62498414) (lf 31329718921) (lf 31329718921)) (lf 65918635)) (node (node (lf 11565309168772) (lf 48842298) (lf 11565309168772) (lf 11565309168772)) (node (lf 32397157033) (lf 6767927609027614) (lf 32397157033) (lf 32397157033)) (node (lf 32405562057) (lf 8316176089247764) (lf 32405562057) (lf 32405562057)) (lf 8495820645179568)) (node (node (lf 48050839) (lf 15418170064954) (lf 48050839) (lf 48050839)) (node (lf 31752761) (lf 16521172658216) (lf 31752761) (lf 31752761)) (node (lf 47643) (lf 8601226896791590) (lf 47643) (lf 47643)) (lf 65922747)) (node (node (lf 30645766818) (lf 24473267246) (lf 30645766818) (lf 30645766818)) (node (lf 50688176) (lf 17480549986368) (lf 50688176) (lf 50688176)) (node (lf 100003) (lf 31189946436) (lf 100003) (lf 100003)) (lf 220447))) (node (node (node (lf 6836920372497540) (lf 202089) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 28595749) (lf 7893826718952472) (lf 28595749) (lf 28595749)) (node (lf 105037) (lf 22315813896) (lf 105037) (lf 105037)) (lf 14926257711)) (node (node (lf 44906123) (lf 123043) (lf 44906123) (lf 44906123)) (node (lf 16655124874386) (lf 7190827272011806) (lf 16655124874386) (lf 16655124874386)) (node (lf 6128983214411523092) (lf 9018628733160484) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 31779413)) (node (node (lf 24870464137) (lf 32267929172) (lf 24870464137) (lf 24870464137)) (node (lf 25818386584) (lf 7895341500241966) (lf 25818386584) (lf 25818386584)) (node (lf 128667) (lf 7331017421516848) (lf 128667) (lf 128667)) (lf 6886012574026480702)) (node (node (lf 31052357287) (lf 63007798) (lf 31052357287) (lf 31052357287)) (node (lf 5840189336935760900) (lf 17483234340948) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 62245573) (lf 32811575406) (lf 62245573) (lf 62245573)) (lf 214325))) (node (node (node (lf 51726981) (lf 217465) (lf 51726981) (lf 51726981)) (node (lf 14910510631) (lf 16519557845016) (lf 14910510631) (lf 14910510631)) (node (lf 62241485) (lf 32784836616) (lf 62241485) (lf 62241485)) (lf 34288293551)) (node (node (lf 27829018251) (lf 20432586264) (lf 27829018251) (lf 27829018251)) (node (lf 8470687283) (lf 8952244912832542) (lf 8470687283) (lf 8470687283)) (node (lf 111315) (lf 9019865683750948) (lf 111315) (lf 111315)) (lf 33353331)) (node (node (lf 41760395) (lf 26883428376) (lf 41760395) (lf 41760395)) (node (lf 17062723131) (lf 7895480012938294) (lf 17062723131) (lf 17062723131)) (node (lf 48719) (lf 46693426) (lf 48719) (lf 48719)) (lf 33878593)) (node (node (lf 14103629321) (lf 63012928) (lf 14103629321) (lf 14103629321)) (node (lf 60658375) (lf 15348108648484) (lf 60658375) (lf 60658375)) (lf 60657319) (lf 220481))) (node (node (node (lf 52252295) (lf 219519) (lf 52252295) (lf 52252295)) (node (lf 32123999887) (lf 6133646834028574) (lf 32123999887) (lf 32123999887)) (node (lf 107089) (lf 31175790606) (lf 107089) (lf 107089)) (lf 32409244337)) (node (node (lf 22295061) (lf 12806293058614) (lf 22295061) (lf 22295061)) (node (lf 12668992310422) (lf 7050091124785192) (lf 12668992310422) (lf 12668992310422)) (node (lf 25473621) (lf 8174891259944998) (lf 25473621) (lf 25473621)) (lf 17345860153)) (node (node (lf 25443865) (lf 28495620126) (lf 25443865) (lf 25443865)) (node (lf 17062190623) (lf 16522787995706) (lf 17062190623) (lf 17062190623)) (node (lf 54887) (lf 16242520915000) (lf 54887) (lf 54887)) (lf 222127)) (node (node (lf 23800925833) (lf 28508203086) (lf 23800925833) (lf 23800925833)) (node (lf 5912387943877872708) (lf 46186032) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 8460291869348008) (lf 213327)))) (node (node (node (node (lf 75397) (lf 207763) (lf 75397) (lf 75397)) (node (lf 87595) (lf 7892177451498520) (lf 87595) (lf 87595)) (node (lf 8177644761352328) (lf 67217024) (lf 8177644761352328) (lf 8177644761352328)) (lf 55915)) (node (node (lf 13766483841668) (lf 50366016) (lf 13766483841668) (lf 13766483841668)) (node (lf 16518490709160) (lf 7471615056047134) (lf 16518490709160) (lf 16518490709160)) (node (lf 16522794081480) (lf 31714236436) (lf 16522794081480) (lf 16522794081480)) (lf 124531)) (node (node (lf 48053911) (lf 14044996081728) (lf 48053911) (lf 48053911)) (node (lf 16257413657) (lf 32256356392) (lf 16257413657) (lf 16257413657)) (node (lf 6237280849675981850) (lf 44596266) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 33876589)) (node (node (lf 85543) (lf 27426068526) (lf 85543) (lf 85543)) (node (lf 34410426544) (lf 7895894745720904) (lf 34410426544) (lf 34410426544)) (node (lf 30724709) (lf 34411184196) (lf 30724709) (lf 30724709)) (lf 202023))) (node (node (node (lf 18092549) (lf 201071) (lf 18092549) (lf 18092549)) (node (lf 6589011495) (lf 7049676660438040) (lf 6589011495) (lf 6589011495)) (node (lf 14654151237) (lf 8174887233413128) (lf 14654151237) (lf 14654151237)) (lf 12885122300288046)) (node (node (lf 53548164) (lf 61507) (lf 53548164) (lf 53548164)) (node (lf 30700083) (lf 7895064474849310) (lf 30700083) (lf 30700083)) (node (lf 32939281045) (lf 23665336356) (lf 32939281045) (lf 32939281045)) (lf 59989)) (node (node (lf 14863981684872) (lf 32271074912) (lf 14863981684872) (lf 14863981684872)) (node (lf 11056284949042202) (lf 32257929262) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 25475661) (lf 31184703536) (lf 25475661) (lf 25475661)) (lf 17626477227230)) (node (node (lf 8104935117636742) (lf 26892341306) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 28641168005) (lf 34154282104) (lf 28641168005) (lf 28641168005)) (node (lf 60132005) (lf 16799258171454) (lf 60132005) (lf 60132005)) (lf 213303))) (node (node (node (lf 10228231) (lf 201607) (lf 10228231) (lf 10228231)) (node (lf 8468057615) (lf 14039205845016) (lf 8468057615) (lf 8468057615)) (node (lf 6020685853485732934) (lf 9023160460562440) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 8953355324476622)) (node (node (lf 11978432910470) (lf 13216058474526) (lf 11978432910470) (lf 11978432910470)) (node (lf 8470154775) (lf 7189591663598632) (lf 8470154775) (lf 8470154775)) (node (lf 111255) (lf 31181557796) (lf 111255) (lf 111255)) (lf 66973427)) (node (node (lf 79509) (lf 30104666136) (lf 79509) (lf 79509)) (node (lf 8740691487) (lf 16522786947126) (lf 8740691487) (lf 8740691487)) (node (lf 114383) (lf 31722100786) (lf 114383) (lf 114383)) (lf 34560926401)) (node (node (lf 7661177353) (lf 27701320776) (lf 7661177353) (lf 7661177353)) (node (lf 8106588688450694) (lf 58542116) (lf 8106588688450694) (lf 8106588688450694)) (lf 12674634408839208) (lf 202053))) (node (node (node (lf 9291426234108932) (lf 39880216) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 8385998717799566) (lf 7259546749259806) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 13040392777) (lf 16786641681422) (lf 13040392777) (lf 13040392777)) (lf 34557254377)) (node (node (lf 40184453) (lf 14044993460278) (lf 40184453) (lf 40184453)) (node (lf 16929599868054) (lf 7894516061208616) (lf 16929599868054) (lf 16929599868054)) (node (lf 25473609) (lf 8175441015762982) (lf 25473609) (lf 25473609)) (lf 6777925770114281528)) (node (node (lf 18979) (lf 34132786206) (lf 18979) (lf 18979)) (node (lf 8740696625) (lf 13769696645184) (lf 8740696625) (lf 8740696625)) (node (lf 124645) (lf 9023166903013432) (lf 124645) (lf 124645)) (lf 206089)) (node (node (lf 31317118601) (lf 30120394836) (lf 31317118601) (lf 31317118601)) (node (lf 31325523653) (lf 16792278842936) (lf 31325523653) (lf 31325523653)) (lf 120427) (lf 203089)))) (node (node (node (node (lf 75399) (lf 218465) (lf 75399) (lf 75399)) (node (lf 31590276779) (lf 16515262861336) (lf 31590276779) (lf 31590276779)) (node (lf 20748875) (lf 19094576136) (lf 20748875) (lf 20748875)) (lf 16524545476812)) (node (node (lf 9364133860875275) (lf 54101582) (lf 9364133860875275) (lf 9364133860875275)) (node (lf 30174771) (lf 6768202486936606) (lf 30174771) (lf 30174771)) (node (lf 109267) (lf 9021512803721236) (lf 109267) (lf 109267)) (lf 64349875)) (node (node (lf 6564361) (lf 32263471168) (lf 6564361) (lf 6564361)) (node (lf 25952611993) (lf 8949360842271790) (lf 25952611993) (lf 25952611993)) (node (lf 113307) (lf 31720003626) (lf 113307) (lf 113307)) (lf 26130613065820)) (node (node (lf 5298136284355380230) (lf 63003694) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 38467) (lf 17487011839048) (lf 38467) (lf 38467)) (node (lf 28625445) (lf 34414329936) (lf 28625445) (lf 28625445)) (lf 199979))) (node (node (node (lf 70277) (lf 209263) (lf 70277) (lf 70277)) (node (lf 8468586023) (lf 7894101596861464) (lf 8468586023) (lf 8468586023)) (node (lf 53843653) (lf 8316174478635016) (lf 53843653) (lf 53843653)) (lf 32409245391)) (node (node (lf 10615537167) (lf 66684542) (lf 10615537167) (lf 10615537167)) (node (lf 14961173) (lf 16520096290846) (lf 14961173) (lf 14961173)) (node (lf 8599858840176788) (lf 8385997225615396) (lf 8599858840176788) (lf 8599858840176788)) (lf 32946899156)) (node (node (lf 14868143220872) (lf 63014520) (lf 14868143220872) (lf 14868143220872)) (node (lf 33603544234) (lf 7894105623393334) (lf 33603544234) (lf 33603544234)) (node (lf 47693) (lf 34405941296) (lf 47693) (lf 47693)) (lf 131713)) (node (node (lf 7661178405) (lf 63009850) (lf 7661178405) (lf 7661178405)) (node (lf 7473132551373956) (lf 55382024) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 29150759) (lf 9023998516062316) (lf 29150759) (lf 29150759)) (lf 210235))) (node (node (node (lf 37556871) (lf 215421) (lf 37556871) (lf 37556871)) (node (lf 23802500775) (lf 16521168463896) (lf 23802500775) (lf 23802500775)) (node (lf 32132931215) (lf 8314938333350926) (lf 32132931215) (lf 32132931215)) (lf 8953355323415726)) (node (node (lf 14179607584390) (lf 15419376713758) (lf 14179607584390) (lf 14179607584390)) (node (lf 5588619149531696150) (lf 7260510164118568) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 114375) (lf 34402795556) (lf 114375) (lf 114375)) (lf 64868023)) (node (node (lf 16530971) (lf 22590017566) (lf 16530971) (lf 16530971)) (node (lf 8471211551) (lf 7050093540704314) (lf 8471211551) (lf 8471211551)) (node (lf 33866321) (lf 48266296) (lf 33866321) (lf 33866321)) (lf 34560663744)) (node (node (lf 14107828777) (lf 52490312) (lf 14107828777) (lf 14107828777)) (node (lf 9816541705) (lf 55397414) (lf 9816541705) (lf 9816541705)) (lf 12674634408300584) (lf 213321))) (node (node (node (lf 9293627408781830) (lf 51199006) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 90673) (lf 6415534129699870) (lf 90673) (lf 90673)) (node (lf 30253883085) (lf 22050523156) (lf 30253883085) (lf 30253883085)) (lf 34557254321)) (node (node (lf 14588969297028) (lf 32260048438) (lf 14588969297028) (lf 14588969297028)) (node (lf 14970393) (lf 7191378370007080) (lf 14970393) (lf 14970393)) (node (lf 59093717) (lf 31182082086) (lf 59093717) (lf 59093717)) (lf 63091)) (node (node (lf 85667) (lf 26887622696) (lf 85667) (lf 85667)) (node (lf 17331158577) (lf 8950875086690368) (lf 17331158577) (lf 17331158577)) (node (lf 124647) (lf 51415102) (lf 124647) (lf 124647)) (lf 200975)) (node (node (lf 24874666633) (lf 63029344) (lf 24874666633) (lf 24874666633)) (node (lf 31325523593) (lf 58558532) (lf 31325523593) (lf 31325523593)) (lf 28087851) (lf 212309)))) (node (node (node (node (lf 83595) (lf 202083) (lf 83595) (lf 83595)) (node (lf 16105366963338) (lf 6556820569615384) (lf 16105366963338) (lf 16105366963338)) (node (lf 61709003) (lf 22047377416) (lf 61709003) (lf 61709003)) (lf 31871060172)) (node (node (lf 104075) (lf 58803808) (lf 104075) (lf 104075)) (node (lf 32662972051) (lf 7894102402167838) (lf 32662972051) (lf 32662972051)) (node (lf 109141) (lf 6203878945082404) (lf 109141) (lf 109141)) (lf 31779443)) (node (node (lf 5047131659050690568) (lf 14595960645708) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 25818393768) (lf 7894516866514990) (lf 25818393768) (lf 25818393768)) (node (lf 128723) (lf 8601227433662506) (lf 128723) (lf 128723)) (lf 17347440239)) (node (node (lf 5299825684776764422) (lf 26891292726) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 100933) (lf 16522794811476) (lf 100933) (lf 100933)) (node (lf 64344805) (lf 34420621416) (lf 64344805) (lf 64344805)) (lf 203057))) (node (node (node (lf 76421) (lf 211321) (lf 76421) (lf 76421)) (node (lf 14914708015) (lf 7894513913724952) (lf 14914708015) (lf 14914708015)) (node (lf 58041037) (lf 27952979976) (lf 58041037) (lf 58041037)) (lf 32409243311)) (node (node (lf 9505146765057542) (lf 15419375140888) (lf 9505146765057542) (lf 9505146765057542)) (node (lf 21181182796836) (lf 7895889108576286) (lf 21181182796836) (lf 21181182796836)) (node (lf 45591) (lf 24739082276) (lf 45591) (lf 45591)) (lf 31780467)) (node (node (lf 79507) (lf 23393754136) (lf 79507) (lf 79507)) (node (lf 17205014647962) (lf 8950049110786102) (lf 17205014647962) (lf 17205014647962)) (node (lf 58043085) (lf 8600953361059888) (lf 58043085) (lf 58043085)) (lf 17347441249)) (node (node (lf 6587436553) (lf 27430787136) (lf 6587436553) (lf 6587436553)) (node (lf 101959) (lf 55385102) (lf 101959) (lf 101959)) (lf 61198023) (lf 220475))) (node (node (node (lf 39657095) (lf 211867) (lf 39657095) (lf 39657095)) (node (lf 32124526247) (lf 15413595389976) (lf 32124526247) (lf 32124526247)) (node (lf 7825252091006094) (lf 8316175283941390) (lf 7825252091006094) (lf 7825252091006094)) (lf 32409246417)) (node (node (lf 47003283) (lf 17480961031198) (lf 47003283) (lf 47003283)) (node (lf 33200369331) (lf 6768203829113896) (lf 33200369331) (lf 33200369331)) (node (lf 102039) (lf 9023164218658852) (lf 102039) (lf 102039)) (lf 17345866345)) (node (node (lf 29838095502) (lf 25811255326) (lf 29838095502) (lf 29838095502)) (node (lf 17062196767) (lf 16520103630906) (lf 17062196767) (lf 17062196767)) (node (lf 17622443342040) (lf 31723673656) (lf 17622443342040) (lf 17622443342040)) (lf 201987)) (node (node (lf 24874667685) (lf 30118297676) (lf 24874667685) (lf 24874667685)) (node (lf 10890807817) (lf 55399466) (lf 10890807817) (lf 10890807817)) (lf 32407669417) (lf 211277))) (node (node (node (lf 27022135943) (lf 51207214) (lf 27022135943) (lf 27022135943)) (node (lf 20899323730984) (lf 7471065300229150) (lf 20899323730984) (lf 20899323730984)) (node (lf 32405562063) (lf 6486176410133524) (lf 32405562063) (lf 32405562063)) (lf 32407659185)) (node (node (lf 14433815) (lf 13219146793018) (lf 14433815) (lf 14433815)) (node (lf 16255315497) (lf 8950871865464872) (lf 16255315497) (lf 16255315497)) (node (lf 59093657) (lf 34403319846) (lf 59093657) (lf 59093657)) (lf 33355323)) (node (node (lf 21029) (lf 30108860456) (lf 21029) (lf 21029)) (node (lf 33849913) (lf 15418964099136) (lf 33849913) (lf 33849913)) (node (lf 120515) (lf 62446654) (lf 120515) (lf 120515)) (lf 218393)) (node (node (lf 31321318057) (lf 66707582) (lf 31321318057) (lf 31321318057)) (node (lf 31325522569) (lf 61921363) (lf 31325522569) (lf 31325522569)) (lf 62248619) (lf 221525))))) (node (node (node (node (node (lf 4650039322884967428) (lf 210267) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 8174891678910600) (lf 7047752515075096) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 8177645701663940) (lf 64071284) (lf 8177645701663940) (lf 8177645701663940)) (lf 61707947)) (node (node (lf 13764332424324) (lf 48793146) (lf 13764332424324) (lf 13764332424324)) (node (lf 25816292520) (lf 7049402587835422) (lf 25816292520) (lf 25816292520)) (node (lf 15421268400328) (lf 8597651068055572) (lf 15421268400328) (lf 15421268400328)) (lf 9023792654426288)) (node (node (lf 41758355) (lf 15419384053818) (lf 41758355) (lf 41758355)) (node (lf 31748649) (lf 16522783277096) (lf 31748649) (lf 31748649)) (node (lf 63059) (lf 23666909226) (lf 63059) (lf 63059)) (lf 65918651)) (node (node (lf 15690632610948) (lf 25010140206) (lf 15690632610948) (lf 15690632610948)) (node (lf 34410426544) (lf 7895344989902920) (lf 34410426544) (lf 34410426544)) (node (lf 8530729332999330) (lf 31726819396) (lf 8530729332999330) (lf 8530729332999330)) (lf 205089))) (node (node (node (lf 68101) (lf 207209) (lf 68101) (lf 68101)) (node (lf 28598821) (lf 16517141916696) (lf 28598821) (lf 28598821)) (node (lf 10891859525) (lf 8174200038640648) (lf 10891859525) (lf 10891859525)) (lf 17074789935)) (node (node (lf 53302923) (lf 122947) (lf 53302923) (lf 53302923)) (node (lf 8527424342803602) (lf 7472302250819614) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 6128982939130169364) (lf 22860026916) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 62069)) (node (node (lf 29173822101) (lf 17483244043348) (lf 29173822101) (lf 29173822101)) (node (lf 95803) (lf 16522784849966) (lf 95803) (lf 95803)) (node (lf 8811378329097370) (lf 46169136) (lf 8811378329097370) (lf 8811378329097370)) (lf 34560931567)) (node (node (lf 6415535501558918) (lf 47771702) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 28642218693) (lf 32271036512) (lf 28642218693) (lf 28642218693)) (node (lf 62245541) (lf 34422194286) (lf 62245541) (lf 62245541)) (lf 219445))) (node (node (node (lf 69127) (lf 219513) (lf 69127) (lf 69127)) (node (lf 8468059663) (lf 13764327936024) (lf 8468059663) (lf 8468059663)) (node (lf 8318658068976836) (lf 34395455496) (lf 8318658068976836) (lf 8318658068976836)) (lf 34288291535)) (node (node (lf 23529856647) (lf 26212364312) (lf 23529856647) (lf 23529856647)) (node (lf 8470687271) (lf 32253734942) (lf 8470687271) (lf 8470687271)) (node (lf 114393) (lf 43023396) (lf 114393) (lf 114393)) (lf 31254071)) (node (node (lf 49102491) (lf 27420301336) (lf 49102491) (lf 49102491)) (node (lf 8740695599) (lf 7895892329801782) (lf 8740695599) (lf 8740695599)) (node (lf 65119) (lf 26353371186) (lf 65119) (lf 65119)) (lf 33866305)) (node (node (lf 7663276581) (lf 50393152) (lf 7663276581) (lf 7663276581)) (node (lf 52792967) (lf 43034148) (lf 52792967) (lf 52792967)) (lf 8671741968485542) (lf 222127))) (node (node (node (lf 6977933276680327) (lf 221567) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 32123997839) (lf 6555859302240286) (lf 32123997839) (lf 32123997839)) (node (lf 10892384841) (lf 31712663566) (lf 10892384841) (lf 10892384841)) (lf 34557255377)) (node (node (lf 22292997) (lf 13425310200886) (lf 22292997) (lf 22292997)) (node (lf 16929735402662) (lf 7190828614189096) (lf 16929735402662) (lf 16929735402662)) (node (lf 23374409) (lf 23934297126) (lf 23374409) (lf 23374409)) (lf 6777925770117435448)) (node (node (lf 25461279) (lf 30106239006) (lf 25461279) (lf 25461279)) (node (lf 5733016363415923758) (lf 15418158792762) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 6381115388755739682) (lf 16792278826040) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 198921)) (node (node (lf 31319216807) (lf 30118821966) (lf 31319216807) (lf 31319216807)) (node (lf 5911824443228325896) (lf 58548272) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 16042568028328) (lf 215375)))) (node (node (node (node (lf 83589) (lf 211297) (lf 83589) (lf 83589)) (node (lf 15490603) (lf 10878109891608) (lf 15490603) (lf 15490603)) (node (lf 8177645701663880) (lf 67174495) (lf 8177645701663880) (lf 8177645701663880)) (lf 55885)) (node (node (lf 71179) (lf 51216448) (lf 71179) (lf 71179)) (node (lf 32262677160) (lf 7893827524258846) (lf 32262677160) (lf 32262677160)) (node (lf 16522794080456) (lf 32787982356) (lf 16522794080456) (lf 16522794080456)) (lf 6669628066400871474)) (node (node (lf 48049799) (lf 14594751899712) (lf 48049799) (lf 48049799)) (node (lf 16255308313) (lf 17487003450408) (lf 16255308313) (lf 16255308313)) (node (lf 113363) (lf 26351274026) (lf 113363) (lf 113363)) (lf 13378873891805276)) (node (node (lf 7394316839) (lf 27694505006) (lf 7394316839) (lf 7394316839)) (node (lf 34410426544) (lf 16521181046856) (lf 34410426544) (lf 34410426544)) (node (lf 27576901) (lf 31193092176) (lf 27576901) (lf 27576901)) (lf 204071))) (node (node (node (lf 9710085) (lf 203119) (lf 9710085) (lf 9710085)) (node (lf 8468586027) (lf 7190414149841944) (lf 8468586027) (lf 8468586027)) (node (lf 5984586550283113540) (lf 23926432776) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 12886153764576302)) (node (node (lf 73231) (lf 99960) (lf 73231) (lf 73231)) (node (lf 13388309) (lf 16519559417886) (lf 13388309) (lf 13388309)) (node (lf 8600134121530564) (lf 7330466055086116) (lf 8600134121530564) (lf 8600134121530564)) (lf 32946899156)) (node (node (lf 14868143221908) (lf 30107562080) (lf 14868143221908) (lf 14868143221908)) (node (lf 25145726619) (lf 17478134067246) (lf 25145726619) (lf 25145726619)) (node (lf 49757) (lf 31721576496) (lf 49757) (lf 49757)) (lf 17626477223134)) (node (node (lf 8104935922943110) (lf 27429214266) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 30791801541) (lf 15346490689544) (lf 30791801541) (lf 30791801541)) (node (lf 8601235784829092) (lf 17624968783934) (lf 8601235784829092) (lf 8601235784829092)) (lf 214327))) (node (node (node (lf 18616839) (lf 211325) (lf 18616839) (lf 18616839)) (node (lf 14914706983) (lf 8950869717981208) (lf 14914706983) (lf 14914706983)) (node (lf 6020121941324106766) (lf 9023985094289416) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 8953355324476590)) (node (node (lf 14177456166022) (lf 14044987168798) (lf 14177456166022) (lf 14177456166022)) (node (lf 15988452903) (lf 8948810281147432) (lf 15988452903) (lf 15988452903)) (node (lf 108231) (lf 31718430756) (lf 108231) (lf 108231)) (lf 64874167)) (node (node (lf 113301) (lf 62992408) (lf 113301) (lf 113301)) (node (lf 17062723119) (lf 15417621921846) (lf 17062723119) (lf 17062723119)) (node (lf 130783) (lf 32795846706) (lf 130783) (lf 130783)) (lf 34560918209)) (node (node (lf 14107824677) (lf 28506630216) (lf 14107824677) (lf 14107824677)) (node (lf 102985) (lf 15972892200996) (lf 102985) (lf 102985)) (lf 12673603213496360) (lf 206149))) (node (node (node (lf 9293625257364484) (lf 51195928) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 16378903745678) (lf 16515264434206) (lf 16378903745678) (lf 16378903745678)) (node (lf 23100636305480) (lf 8390117441460238) (lf 23100636305480) (lf 23100636305480)) (lf 32408720081)) (node (node (lf 55915157) (lf 14594749278262) (lf 55915157) (lf 55915157)) (node (lf 94777) (lf 16518488293416) (lf 94777) (lf 94777)) (node (lf 31769177) (lf 43547686) (lf 31769177) (lf 31769177)) (lf 6777925769845846072)) (node (node (lf 20003) (lf 23397948456) (lf 20003) (lf 20003)) (node (lf 17071673) (lf 8950600208781376) (lf 17071673) (lf 17071673)) (node (lf 117443) (lf 8601229312710712) (lf 117443) (lf 117443)) (lf 208137)) (node (node (lf 24876765861) (lf 63023188) (lf 24876765861) (lf 24876765861)) (node (lf 27030030985) (lf 42558) (lf 27030030985) (lf 27030030985)) (lf 29153899) (lf 206161)))) (node (node (node (node (lf 83591) (lf 220075) (lf 83591) (lf 83591)) (node (lf 12805221467274) (lf 7189589516114968) (lf 12805221467274) (lf 12805221467274)) (node (lf 28089931) (lf 19899885576) (lf 28089931) (lf 28089931)) (lf 32274502884)) (node (node (lf 73355) (lf 55658068) (lf 73355) (lf 73355)) (node (lf 15450533427) (lf 7049677465744414) (lf 15450533427) (lf 15450533427)) (node (lf 108227) (lf 8601224480872468) (lf 108227) (lf 108227)) (lf 64874163)) (node (node (lf 14955029) (lf 26222850112) (lf 14955029) (lf 14955029)) (node (lf 24878338713) (lf 7894104549651502) (lf 24878338713) (lf 24878338713)) (node (lf 128735) (lf 31988440106) (lf 128735) (lf 128735)) (lf 26129806186588)) (node (node (lf 5299825684777029154) (lf 45674542) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 101059) (lf 16522792714316) (lf 101059) (lf 101059)) (node (lf 30722629) (lf 31736256616) (lf 30722629) (lf 30722629)) (lf 207147))) (node (node (node (lf 39129733) (lf 218023) (lf 39129733) (lf 39129733)) (node (lf 6589009423) (lf 16517678789656) (lf 6589009423) (lf 6589009423)) (node (lf 62233291) (lf 9019861925654536) (lf 62233291) (lf 62233291)) (lf 32409245359)) (node (node (lf 9502945590383622) (lf 11222520970264) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 30700069) (lf 14040011151390) (lf 30700069) (lf 30700069)) (node (lf 8600133718083732) (lf 6486178557617188) (lf 8600133718083732) (lf 8600133718083732)) (lf 32946899156)) (node (node (lf 79387) (lf 34154317438) (lf 79387) (lf 79387)) (node (lf 33603544218) (lf 8949636793922614) (lf 33603544218) (lf 33603544218)) (node (lf 59095765) (lf 16791205084208) (lf 59095765) (lf 59095765)) (lf 33881721)) (node (node (lf 5513169417) (lf 48820282) (lf 5513169417) (lf 5513169417)) (node (lf 8036082504795268) (lf 58527752) (lf 8036082504795268) (lf 8036082504795268)) (lf 27037223) (lf 212283))) (node (node (node (lf 39654023) (lf 219517) (lf 39654023) (lf 39654023)) (node (lf 23802500751) (lf 14588961663000) (lf 23802500751) (lf 23802500751)) (node (lf 27836386959) (lf 22854259726) (lf 27836386959) (lf 27836386959)) (lf 8953285932850350)) (node (node (lf 75283) (lf 32263453726) (lf 75283) (lf 75283)) (node (lf 5588619561984085014) (lf 16517146111016) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 126687) (lf 16789594471460) (lf 126687) (lf 126687)) (lf 17487962426550)) (node (node (lf 16530959) (lf 23395327006) (lf 16530959) (lf 16530959)) (node (lf 17062196791) (lf 7472306008916026) (lf 17062196791) (lf 17062196791)) (node (lf 6345578553394901072) (lf 26354944056) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 34560655552)) (node (node (lf 14105727497) (lf 34143796296) (lf 14105727497) (lf 14105727497)) (node (lf 14114132551) (lf 58543142) (lf 14114132551) (lf 14114132551)) (lf 32407670473) (lf 214345))) (node (node (node (lf 9293627408781828) (lf 44123688) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 17064495) (lf 6556271619103774) (lf 17064495) (lf 17064495)) (node (lf 32401366733) (lf 22855832596) (lf 32401366733) (lf 32401366733)) (lf 32408707761)) (node (node (lf 77335) (lf 32263466038) (lf 77335) (lf 77335)) (node (lf 31748663) (lf 13766475419688) (lf 31748663) (lf 31748663)) (node (lf 56994505) (lf 31718955046) (lf 56994505) (lf 56994505)) (lf 63083)) (node (node (lf 87715) (lf 27424495656) (lf 87715) (lf 87715)) (node (lf 33849919) (lf 16520373640256) (lf 33849919) (lf 33849919)) (node (lf 118467) (lf 54566974) (lf 118467) (lf 118467)) (lf 203023)) (node (node (lf 31321313957) (lf 58781792) (lf 31321313957) (lf 31321313957)) (node (lf 31327621829) (lf 58564688) (lf 31327621829) (lf 31327621829)) (lf 62773995) (lf 214357)))) (node (node (node (node (lf 99979) (lf 207203) (lf 99979) (lf 99979)) (node (lf 8245948290253962) (lf 7190139271932952) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 61710027) (lf 8174062599686152) (lf 61710027) (lf 61710027)) (lf 32274499788)) (node (node (lf 40705675) (lf 58769475) (lf 40705675) (lf 40705675)) (node (lf 12806297306258) (lf 12803060560926) (lf 12806297306258) (lf 12806297306258)) (node (lf 15725791765) (lf 22323153956) (lf 15725791765) (lf 15725791765)) (lf 16271074901)) (node (node (lf 20574972553) (lf 32265832012) (lf 20574972553) (lf 20574972553)) (node (lf 25818393752) (lf 16518489866286) (lf 25818393752) (lf 25818393752)) (node (lf 108187) (lf 9023989657692202) (lf 108187) (lf 108187)) (lf 17347436095)) (node (node (lf 24607806119) (lf 27428165686) (lf 24607806119) (lf 24607806119)) (node (lf 11428729413) (lf 15421648453716) (lf 11428729413) (lf 11428729413)) (node (lf 61196997) (lf 32005741676) (lf 61196997) (lf 61196997)) (lf 207153))) (node (node (node (lf 84613) (lf 213369) (lf 84613) (lf 84613)) (node (lf 14911036943) (lf 13214572118040) (lf 14911036943) (lf 14911036943)) (node (lf 62235341) (lf 31174217736) (lf 62235341) (lf 62235341)) (lf 34288819919)) (node (node (lf 4866635143709463558) (lf 32263450648) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 21181182796820) (lf 14589766969374) (lf 21181182796820) (lf 21181182796820)) (node (lf 60999) (lf 7331015810904100) (lf 60999) (lf 60999)) (lf 33354359)) (node (node (lf 79499) (lf 24467500056) (lf 79499) (lf 79499)) (node (lf 8740697655) (lf 7895067696074806) (lf 8740697655) (lf 8740697655)) (node (lf 113365) (lf 9023990462998576) (lf 113365) (lf 113365)) (lf 17347441217)) (node (node (lf 14105727527) (lf 27699223616) (lf 14105727527) (lf 14105727527)) (node (lf 20746823) (lf 55388180) (lf 20746823) (lf 20746823)) (lf 61197991) (lf 205119))) (node (node (node (lf 43851399) (lf 213375) (lf 43851399) (lf 43851399)) (node (lf 32124526223) (lf 8952244107526168) (lf 32124526223) (lf 32124526223)) (node (lf 8389164252632206) (lf 8597650262749198) (lf 8389164252632206) (lf 8389164252632206)) (lf 32409246385)) (node (node (lf 7400970914441363) (lf 13426111840296) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 24878337687) (lf 7894103744345128) (lf 24878337687) (lf 24878337687)) (node (lf 126615) (lf 22860551206) (lf 126615) (lf 126615)) (lf 17345866297)) (node (node (lf 29838093454) (lf 26885001246) (lf 29838093454) (lf 29838093454)) (node (lf 8470158879) (lf 7895892866672698) (lf 8470158879) (lf 8470158879)) (node (lf 17622443342032) (lf 31992110136) (lf 17622443342032) (lf 17622443342032)) (lf 203659)) (node (node (lf 22726658697) (lf 63019084) (lf 22726658697) (lf 22726658697)) (node (lf 11964549641) (lf 58545194) (lf 11964549641) (lf 11964549641)) (lf 32407655081) (lf 212301))) (node (node (node (lf 22722974341) (lf 47793718) (lf 22722974341) (lf 22722974341)) (node (lf 25950510761) (lf 7893277768440862) (lf 25950510761) (lf 25950510761)) (node (lf 30253882057) (lf 23929578516) (lf 30253882057) (lf 30253882057)) (lf 34557239985)) (node (node (lf 40185491) (lf 13426116558906) (lf 40185491) (lf 40185491)) (node (lf 16255315481) (lf 16520367348776) (lf 16255315481) (lf 16255315481)) (node (lf 56988313) (lf 16789862906918) (lf 56988313) (lf 56988313)) (lf 66975475)) (node (node (lf 10766853) (lf 63000616) (lf 10766853) (lf 10766853)) (node (lf 33849905) (lf 8952249476235328) (lf 33849905) (lf 33849905)) (node (lf 120483) (lf 64022590) (lf 120483) (lf 120483)) (lf 220441)) (node (node (lf 31319216777) (lf 66649208) (lf 31319216777) (lf 31319216777)) (node (lf 31329723081) (lf 61974124) (lf 31329723081) (lf 31329723081)) (lf 65920747) (lf 210263))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39149472488945784ca962ae47d31df87d13b0c00e4068ec1739ca9e7395e0f0ec9841760c7867604ff740b8ff5782ca9627e8ab93f1d0ba3f15d4f0bb9d4d257c92a2575cfb2a79cf9781caa273e5e0323d9935428cdd2173c5ce4285dff7738dd177ec8362935df73208eb5738dce23745df32a58e9e73945cf429907d172c5ca26f85cd77bcdf277acd4e3895de73a68711778c1de08289f20975ddf2898a2a19b5ddb2488d4a2525dd71e58111744caa27445dd322a81a5773cba641f5dcb3558dd1771cd7e7405c0b24a9c09770c5a63d6c6563d68f6f4298f6d76fc9221cf894176ecde674e4f5742e8f5576dcaa20809b7d74fca7e74f5db33229da576bc12e0125c673749c663d55dab75190793ffd0ba3ff8985769cd9a3688b0d768ca9e75e89be3965c0724a9c05767ca9624289f62ac4f8b3e38f89766c1c20a85d974318fd341b8fd1764cd4e3745b8b36185ee6e25d376ef9d35763c2767545d8b24c8a4d74dc66e19c853674d4bcb2df8bc9761c1820125b8f2a89b8d26bc9ae26f9b8d72bc92a72b4f0b3e38f093d7d0863d75d8331f88b575fca9e3968a4a0ad5d7b2a79b7d75dce0237f8b0d75cc4966985d6f2a78e06399496724a8965257c74e2575d6b2cd8c2d759c92a257502b40b9029046ca9e3208e61045c1160048119324cc8a3248b0d758cdf23895d5f1499a89756cc6631c8b0d755c5ea1695d532a8821a0ad5d0b29d82a13d8cf8e3d84feb7428fe9753cbfa10d5d4b4079d4742e90b5750c28e2a89b8e19b820e086854574fc1de0a85d3b2a38d921b18e4574dc42a2c35d330d285d974bcd921a59d0174ac1da0748049749c7862075d2342990a13fbcfee389908642a5d1f149857d746cfea3ead0a63ea5d174218fed744c21a6e35d032a38de639d9d023919d0f4289d0b42990bd3c1d02e3c15d0740a902e42345d30828da61745d0339d9cff3798e2573ec2026e34c3f2a58c3d73dc28a0ad5cf327b8a7e2585bef04d84c66fb5cef0388f133c490963b35ceb2e28b862705ce73818da63965c7b0ba8b8a71e4bc30ba863a17089c22e28bc106ecaf62bf81ba1525ce34238efb40b8ef9737cb7e736cb362f15cd72ce8bc5734caea3585ccf38f8c553c6cf1a38f90764178c55732caf63585cc72fe813610e5cab1638b6a72a5cc30528a4d72fcaf630b5cbb3388b362df83ce2f15c530bc9c5172dc4b62df83ce7155cb306d853f0bc853d72bca6e2594bc303283551f6c7da2f05cab0b6836a127832d726c1427265ca704d8159728c2f234a8545727c2f234c85453e7d01a3e75c9b12b8435725cada2bd8c39724c86e2228a4d723cb463585c8b2ce8d61721c86a2935c831e3804971fc9ee2705c7b032835971dc12e0665c733ce904b41d904971bcbee30b42970a582920125c6b2d09c29719d0ba41e5c6313080be10d8ae60d75c473028a4d6dcdc4613e47771cb88861dd4b2f1c88b2e24f87493bfc2e66dc4ecb3b28efd0c4c2e60c45c5f1cb8775716c0ca2705c5702f83550c2c2e60c25beb0b99be9714c1b67005c4f4258f11712c2e62d5807e0c44ebf3af8f193c3d0623c34bf72fc8bf62935c473c490963cd43170b98b5634a83160068545710cd2a3584f2b4268f29706c3b60c1430f0ed82e612a9c3e0c38ad22b59c1970fc01200583562b984350c1c2e601f830570eccea30b5c370a0866d70ccb5670a5c2f0b9831570ac2e601f8315709c72e0228b5a1db5c231cb808a2d68771707c2e62d08309706c3560098435705c99a1755c1300a878e07a9c0f27f881d702c9ee701ca7e2594f9b41d8f99700cd2a1525bff0b983056fec2e60228b5a0c35bf7303814e10e5bf32fe8c3940ecebe40e8acd6fbcc0610d5beb14f85420068ada0c54c3f29b89ea2ad4c3730d8ad630f4f030b880a2121833106ad0ba3c041a7069802606a5be74e993be23393d16f8ce6e3a297056f7c2f209e82821525bdb35693e16f5c09a2d983316f4c8aa0695bcf0538a4d557cb3a35741470518a4d3e1d0824218f85537d4de5574fb341b8fb1537d4de2e5958d2f5ccf22f4cbd62b48bd16f2ca9624a89ea2705bc70df836660f5bab2a588ea20d88b964dca9a6ea47f70b782da0b899351f6c7f61f689c16f0cc0a10d4c9b2ff8c996efce0e3828b0d208c28a012481720889922054c030b98b5a0c54bff3008bfe293426327f82616eec27a09f80496edc9fe0994bab4088ba74298fe92b1cbaa2b18ba5218c82a2185bb321088c56ebca9a1e1883623988b96eac7862305ba73818e5d6e8ca9623f8a722ac5b9f20d888d32ace0634c8549329cc0610f466b32a8ae6329426b10b84360a08c0a3038a4d095c26a2668255199c66a29286656e6cb622f98c596e5c4ce0d75b932ce8bc16e3c28e0ad5b8b14985a56e1c9e617f8dd16e0d38e4fb8a030b392d525cc92225c8a022525b7f09d82b551fd47e18185ea59d547f51f85e25145b7b04c813a2935b772bf8ad66dcc0860c55b6f06d8545) (ReplayFast.packedGroup 6 0x7479e167518f415b1dfaa52c96965b18d4e6e19d1e3d490917eac9d23528a667b2894a3619d1659b90aa77b5fa7747894a7e8cff63d35f9f39b93e57e6c9062af5f971ab9b897e4c9d67aa8ffa3d4934e747936d792ca4a7925f8f26682b57e1df8651c5f8b4289ded7e1d4527e0c5266a75f7f041862e0829bb57d0c2827d0475b1d681e673c5f7b3208e5d42dd0b6407503705090357ddc1962315f7323e8c863445f6f04d84357dac8ee22f5f6702c9e397d8c5467d7c03600681597d6c7362935ecf3539ecd7d5c50a1c35f533209ba51e9c7a63755f4f31f88b57d2c99222d5f4713f833e1025f43381866d7cfc4ba3285f3b10a86717cdca822935f3375d8e597cbc9fa3f05f2b2d2876d7c9c79a2704fc329d9e11218ca622188fc22505f2337c8f817c7cee24235f1b26190c16e4cb3a7349b917c5c6563decf7a42c5f133498d617c3c5ee3745f0b1e188b57c1c20a0995f0303c82060965eff31f8e557bec82a3e05ef726589be0965ef32d79eef02087697bac0822d48771063c77e2264183060818e0124f8f02f8f8d7b9ca826ee82a16e7c8ee6e75e1b3649e197b8c8362315edf08082bd287ca1e0a85edb26f82657b5c2067975ed326d88c57b3c6123745ecb77f89497b1c0821db5ec334c9b6d7afcfbe3875ebb04b81597add0be2e989497acc9be0ad5e7b23d9e797abca7627d8ab52f8cbe26f15eab29981ca35689497a9c0760435ea33698e657a7c0aa0435e9b3818e597a5c9823745e9310986717a3db7a0564c6b20f8c6a22d5e8b3798d7e3905d3b74e9daa6e15e870a382c17a0c06e0435e7f01a815a009810d79ec78622e489f1df889d79dd0024115e732d18c2d765c9ba22e42130878211746cde63874bab2ea89413f0cfc23fc5c3f3d59b89392ca5670f48a72299d963925bd36f482bd3eaca621cf9d1a25147cb1f28faa2175e6f083804979acd7e786cde63915dcf2d4876d760ddce2504d7320d88b5359cd722b68d65733ca762ad5c631df882a2275c3f3528aae2ea8949704c20e06f5bd73ff8fe52ffcbfe3285bd3057889d6f1cec24015b9737e8e4542ecda639650a72cf876d426c33e17550973a18d4a6e1489b20a8899421c33e172508301b80762585077087907302d89c141bcc163874213084804941ac85e2268fc63ee50632979e19415c012704426b0bb8269414cb627334c0301f8c0140fc8f676050370bb9c6140cc37a6f1502f12f9bd1406c38a6f550170bb9c3d0cac2de0ca4f8f0ba9b950ccc2de0cc433b0b783390cbc2de0cb44230b884211d0c7221d047471c887451d2c7221d2494f248894d227ca8a227494b2488949250c9222504aaf2a18aad391ca8e39142b32a482b1392ca8e3924e432a38e41229ca8a229489b2a28899228ca8a2284f7b3e38f793d4cf8e3d44a1b40b8a193b8d02e3b8412b40b81293aed0763ae4ed341d8ed1400d09a4004f974268f953f0d06e3f0498742189853edd0864204f4b4218f49347d0a63474fa74298fa53d1d0a63d14f334298f313e0d0ba3ed4f6b42e8f691e0cf821e050133e09069403cf824144fe33e08fe13e8cf823e8483340688313f7d01a3f74ef34068ef13b6d01a3b64f7f4188f7d3d9d0623d94acf4258acd402d0964154ee74258ee5347d0723474acf40c8acd401d03e2b3500340d8acd286d0162864fb74038a193e9d012286498740189853b8d00a2614ec7400898520ccfb620c47833e9878104acee204a400f3b1800d3aeceba0035e672d983370b78335257c9ee29e895d798c2020ad5b873619b8573dcaa273d5cf324a9cf12cbc0622cb5c9b0bb9c99715c2ea7155bef0bb9bed700c2f27005bc30bb9bc16e9ca9e6e95bb32a69bb132ac2f232a4ca70bb8ca51d9c72e1d947731cb877106fc93606f435b0ba83590d7c2ea0d7442f0bb842d2afca962af4ab72a58ab52acca962ac43570ba83550d4c2ea0d4434f0ba834d25bc92a25b496324a896125ac92a25a48471cd88451dac72e1da476f1cb876d22eca9a22e4ac32a58ac11e6c7321e6443f0bb843d10cc2ee10c443b0bb843910dc2ee10d48bf2a688bd22dca9a22d48c32a688c1231ca9a2314e672a78e65395ca9e3954e5f2a78e5d152c2f2152454f0bc854d151c2f215145430bc85416dbc2f26db42bf2a882bd0adcaa20ad4e5b2a78e59398ca9e39848ff27d88fd731c2ee7315cb70ba9cb56fdc2ee6fd5ba327d9ba1797c04a74a81fe0965e5b29d8abb2a589f62ae5e5729d8a9627d890a2ad5e5309d9e4f08682c32a882c16dfcaa26df5e4b28982a1791c02a07a5e430a382bb2a882b978fddaa3745e332a79e3178ec06a0425e372978de635f9e1978cc21a6df5e2f26f825d78aca9a1e189c1789c57215d997923fca9623f4fbf3fd90ad3eacfaa3ef5d1b74687c923fca7223f8ab5786c9de3a19e1917ec5fa3618dd1788c5ce3895e1f29c88ea2235e1b4288e253e1cf861c04faf4218fad42dd0ba2a390b63915e1737e8a8e1ab8d92)) (q (ReplayFast.packedGroup 6 0x38bcd56274892239a8aba51b945a7e19f9a5188d961df9bd51e9cd562748d8607281f65e09fc21e98e6a2ae933a54b4d972999eaa250945a1cf945d2f8c94e3ef8be24b24d8f0a89a9e09e853d2f8cef62538a763d086260a8827a14f936214986aa6a24a1b2928e5915ed3e218c86262538ef63568a761778f423ef857a0729f91168c53e09e82a115ec92280b918a4609472507852609c86aa2a48a663568df21958f723dd8f6a3d28f5e3c18a1a4279d1e15e85a216982b238b81ce0718d8e36581260288b2a2f84ef7189934e3bd86264d04fbf29d8f4f09d82a13d0c2820a84ef72538d663bd8632189927d3bdcd5625cc1ca647494f25389723bd94ae18c86263758f423d3944254194065478a663a19eaa3ef9ded510c62618c94ae3bd89723d08f4e37581c24d18a56355894a74590aa2958e8677b82ca50e4f4f7fe968d3d0c6323bd8dd625c8d6618994ae72c81c21778d863d394423d08e862978eca0b294653d0cf423539a9d510c5de3618d4a299894a3fe8f527f08e86747936550fc6aa6e24f4f3618dd63d3936f55e95363eace862978ec93d3cd862998d4a7f0894a3a18ffa54e8f52747494f3bd894e3a7863229d9e12271897218994ae0708faa4ac8d4e4ad85de7478f4e3fd92ca7aa92713eaca762538e9e2ae8ef63539e122718d6618994ae72c81c2177936e3ea9f824d8933b36181f22a48d4e1e993593ead3424cc81f22a48d4e78489c62af88ca2ae8a667aa9d1642a933a77b87a625f8db24d28faa7e6933d4dbca923bd8d4e2538e9e18c8a7678489c652b81c2189936e511943a2488a6637c82722528fe63e0944e7e19f9a510882a50f536f3bd8d4e2538e9e18c8a7678489c652b81c217792964a08a667e950cf10b843a13290933808e653d0d6be149968d3bdc6264d394ae4db85263bd4e2b3078e293bdcd6618994ae72c93e23569a9d25cc94e18c9fae75e494f52b8632189894e72c81c217790ce4f88d5a7e4494f52b81c218985de25389723538e6e7e7935239b8a7639a9e122718a662528ffa3d49d1e4dc497352b81c218c862617796c635f9fc225c8ef627994463538f413bdc5de07096c635f9fc23798d4e3748f4241e9d4639186ba52995193b2cd4e7e2497317781c235f9fc237994ae18c862659994664248d4e09d9d3a54d494f18994ae18c81c21778dd625382763b28ef625c8d865b19fbe424cde652b90913bdc62618c81c252b8eca37585de5b18ef652fcd4e78d50933539fb53bdcd7e3bd9e164308fb67644ef73bd9fba5a34ecb1778ec9253c94e3b2ceca39b8e865b44ecb3b28e6e3a196a13b2cdd639b8e865d094be3539d1e7e89ea9253c94e3b28d865a54ecb3b28d4e42456972538dd680f96c67f986ae801494f37596c625396962978a66805603f07e86aa5a58a0680f90c239196c580fcf5e6e2494f35f894e25c603b110844e68a60371129a5d088c1b20885e470049e4580cc086809cb5670b602380794eb53a86ca1ad950553ad4ea1ae9621807dfb21ab86c653b5fb31af86a61b09541529c2767ec546b005803607a497359b8d7e25c50932778d867fc909251aa032519546b78586ae430a0363d7941607e9f95424e0225604ef7355968d253c6ba2534ecb7fa94a659a946a5af953a5b48d568099d39375c9de52947a724887a63f98ffa2e98ffe3b2907e08e87b2375494f547951a253952525cd66a599966e253cd5680747a72488972253a03a08e8ef63b28ffe42487a580ec7aa1f08ffe41e8dd580dc1f60b29b8a5608f5e4309e1580cc2ca54d5d4b7528aad80bc1fa07d941d529c9d227994a580aca6225247e31ff87e22704b772de8b7627060272819ec9514c2ca514601f39e9ff1806db526a8856266a50b742d8aad802cb4e70b5ff735fa01d7fcca567b25fe32749fd33558a627b254af18c807a07a81b26e381b67f89fd20a081c218985de19b8de252b5fe7299a019251c73e2515eb73ef9cfd52bdfe64ff92d652b8a664f854af3599eb652b945235686c66bf5eb74f89bda7ad934d7f9dff27f99ff680260230b294b1802d416560951a3539b861739cfd7fcca668025fe72749ff22749fe6807cd864d4601b8038d7e3619525803c9d27f9600b4b29ff74f9934280392957adc9d67ad9db95a5dff65a5a016277a009805d4a65d0968e55ea013379a00f3539d39802e0060b2a00252c6007560a0033539fff3799e3e3915ffb51182ca546569735f8d865a55ff72749ff67f98d7e36194560b295257fdc9d27fa9fe57fccd5635f9ec97fbcdd2741dd062ab545735f8d865155feb35f8d865a85fe73529ec97f8c6327d081b67ea5fdf4a892d60b293ed7f6ce067d08e5a34bcd2e6db5fd734a9b6d7f4ce6a18c82821c584fe01e81ea00d81b67f3c66e6f086657f2cc1e6d05fc71cf88617e1c8fa2af50cf35994ae3569f853d8cf624335fc32749fbf3529fbb2999ec97edc1c218c85de3d0946674e95367ecc2b67ebc20e7eac07a07a4f43) (ReplayFast.packedGroup 6 0x5d7d75e33d97b65e8836e5dd575f5d897865e7838a5d757635ec97620dc97715ecc36e0e897b15d9d7d25d960fb2b9843583dc4425e660f360197ce113979983bc3d634260eb04d842d839cb7e0d443f32d083f201c8311832c3da83260e34029041837c6a21a29531836c3fe835ccfa14760d32a78a9633a8eb1830c8964f457d35f497720e4979d5f4c396830578b3369cd95d9d78a5d983a25f460cf2df8359553d54e1cf9545825d2da1a19371554e09655456631ae9661832cb7e831c0b20d660c30eb975d5e9cb820d4563302f834d58ad62a5e997660db978958ad62a0d9837a5d7562b5d883925e155032a78aa2808950258c962982fc8966e660bb39b965182dd79a5f383665eb60b301b811182bc0b20d560ab02c834d829cb7e0d5581360498223869805828ce7239b9611827c6a21a5868a54155bb2a78aa256e8a9e2a8a09e53486ba579609f2a78aa21a1868a539552b1b186ae54a609b026a07d825c6aa5ac60932e08355823c58e0cb43370268335822cb622e7608702884a281f56331aa9631347cd1e3b154cb565959e1ae94c956ed5ba53386a2571608308d80d981fcb6a0cc60232a78aa2808607b04b819d81dced23ce60730cca06f2e7a06b4038f25819c0aa06760634aaa05f4be82ca49d605b2e09c5508fc56a669422308f8221815c1421308435814c0ca02f88b9813cbfa72644cb1328435812c0e2811cfa23b75e6b27e825d676c9be3964c7731d879222d598329e883623b8c261d7888d640ce6e79a49db27688d62ab586712c8435611c1de258583f6119982651838260f5847611836a0e6984d611d8660db99d960cd8460e5837e0eb9831611d9020e8837261159036409835810da266668442696603f3019f6d80bc1b615354df0ab94dd805c3720df9959801ccb27365ffb693998e1139af57f9d3666a1d2820b292b565dc57a1904ddb7418dd965bcc0610c593b03f80f201259030e29939548c3e26ff54bb52e952163ed6ce149969d639d8fa640997615c98e5640c56e15a990163eda8663e857665b5fbb2d383093e3cb823e35fb729b89ea7845fa33978e623689d75083c9ba08382167e888b96e5cd7e6e55faf2968aad7e9cae22c18d617e8c1860125e7779d8b9d7e3c2ea0b9840d25aca2a7e38969022c08602289617e7caee2be8ca17e6cad63285f930d78da22e08e657e2ca7e7595f8329f8f417b0cc966e95daf5b19b7e09d81e60859dae0ae5e6f34a9c8d761d6c65999b7e09d82ba07982167615db33588b522585dab2898a2a19c5d7f2ef881d390ce6e3798dd276a8e41210c8420125d3b27b881d704ce9a1c55bd701e80822585b8b19c9ec219948235b182be0ae821620857837698e61599ca7e6df96c609d899a08582ba258812e020804952cc07e80254a31af98d9524c12e06854873969db239754773818e9a396546709d94572a082a150ecdfa42d536f290888d25cc28e19b494f26689ba206457b25c936e59994764db897218c857a3758626177894e5198a5650e92822958e6a6e2543b39a943a5158ec9519d47625c936e3559465253d48625386260a087163d084fe2898a82777867204d84360568af60068545521d4764db8a5625c8d5618c857a375894e18985de3d08a2677782f25218e6a2ab90263ed8dd236194575158e9a513548739a8a56355892249f8d86374907e2e9894239a8dd241e908e751948649f927276e929e3a692a5521c73a232828219c81362a19b7e5b19d4226681ee26e82162c08ee201287a201a88124a24d6b2bd8d69519cd663a19b51511c1fa7858f627e5536f51d8a5e25c8e863538d6618c857a375894e18985de5199ffa3618dd241e908e751902a2ab88ca4db8f422888a825e094165249dba23488da52c94a252a944652157830b292c9511c7867d3536f7fe8d862978e86375936e0b29445519ca5e3a182766df96c60ae82a226f82165e093623b28d864d0544751194666e2cd863b2578304b8a2609d8d4e77786720bc85462bd8b02012806a10d84ca75b988a6479e3608a94b125cc9724f856c70a1820e0ad553f2b68af65b1497325386323568d6625c92a152ec52654f547715e894e18c947652e973e0728d66356991d5b1cc3a7f2547715e94764f65697307945d51dd476599c1ca3598d56253991d52bc28670454a768484426904f5b09c8df23d6547718c857a4a654630839b8d517cdd21738e31516cb9e03894433b6904d50fce0626b8e59228c82a228541f151866d501c8fa31f88b64d3ca42397533b0859e6d3d6c5261aa8f5a365518b27489e252151833a78ef678489962669d7d3dddf1e3764f0739b93f93bdca2a2899eb23964e2f3208d05363ca727e64be327d890a2b047a706582b915ec62618c894e3bd857a2f887a63598d8d365c1fa50f4d8f1498d5629d8f4236347a73ef8a763d085de35989d22488d8635587a65028a9207e8e2e374907a41f9d463ff8ba676e94763a78abe2ae945a365877e23a9461))) (q (q (ReplayFast.packedGroup 6 0x353832245189de2968f4e29f94aa5c79b862369d05451dd8e5a096910c8c9de2968322106cd562ea432376383223619146522432324e89de2968d4a0c8420f08394b6106973a1d69682495d25649687815a0ca7e3d3441b763841a5a6514717fa135083cd4e083478309d96826df420f2779d8e08387825138f4e4518d86374907e3d19d8e513827601e81c24529152747936a6e396830ae812e84c514776393491e0ca7e4f7441b17f8d8684d420f2779d8e08381c25139ff23619349083dd8e51389de29682764d28d86374908e40a9fae0a888d228888ca2779d8e4a7934a45291524f485fe36187867c29dfe310873a39093fa75e899a083806a204400f4e2a1de4b493ea003862a7788d4e3598a6a1068ea66b989de4519f7e18392fd106c9de0038d4e18a8da608285d61749de229a870a10681d232a8e6686d8b821e091474f78baa4e947830829f7e6ed80f60d5441b369820a18a825609789fe881400f212800e106969a5d49fea1b185ee80089d216a9739106c9de10645ab077a209106d3fa7fd934a0c9c6c617ba001003c00e4fa43235a48baa5a0400f277800e07081de4d293de36185ee7f4412b3619f0d003c9de2a48a6a212a20a353934a451914e4f78d9636181fa17b89227f48baa77f82823819f4277281c60738672148907a423841a87c8f563ff902a18c85aa1699fae4bf83220c982ae0aa88d2213878204a800d882d84629f89f2854a10274f80822d4a1b2358a1622c19bb987cc13678ba1f21c2620701a870a17583ca214c0b204440ef7488ba629a89d2352894221480ed2eac8da1cf8baa2ab61df87792d1880cb5635861ff19985b213561fb22f88c61e1891d87dd09e1ae9d466404e1f2a78e066f38671214c85238761f36199d6d14ddf12358853619b61ef709896d365d34a4da85ee36554474d2936a51193f987ac8da4e961e727ca151878c41e196544f18485ee513543b1ae9439877d3ea0b2929d827c1de86c975f420825959bc6921a1966d550e09e5d79541876c0120058199749c9f623c9d25875c1d60798049874c5ce38761cf2ec8bba75d61cb32084e17eadfaa0a861c73618d7e59e61c36bd9a2a1949a9986fc43a2b59c2d86ec73224b89c1760c9d276061b712e8e6586cd84627c9dce8545ed72669ed586bc4aa17561ab2b58ae62f361a707f81bd868c98a269825d78bc99678b619f08180cd866e19a1b99a52699893e63d619b6449aea24f9afd864e192865c6de1bc9a4d864daaa1b99a45863c78e033575f1a1975d862ca7e27ca15d861c0aa860c06a044617f7a69df675b617b27f825a097810618e61774d182ce4ac4fa73e99c7d85cd2ca0b393d9772c9d2772616f27f984607787f20964fa727f984607787de0964f6f42f8f6e1954ddf7848ab62428ea903bc9222988fa503ac0ea00080ed373cdce25d8ddd85acc867c2616735f8a6a3539d017c8cd8617da145760dd823775c6709c9f21365cd867198d955cad72a5a99746361a15538cc9d238c509b369820a18b9099858c20603d8259857d8468548b526f5876d856c4260566157278a139854c1de701614b1a2a14935acad635a614f3698d9a151614b35f8a623529d01851dd9a7f0614327d88f22ad613f35390a184eca6a1cf9dfd84dc9e60729fd180dc9922ad4e4780d93721a59331283ca8e7518ffe2838e45251ca62251613308581b2012603719f868a4d4575f19f868a549562b49c82ce4a6552b5d79629390cd7e39050cf05090cd392c9de39245731a5952908fc57208f54073a59405807c44280d54eb53a8e3680748331ca88311e0c7261e0612f39fa12d7d9c3ca7d960072dca005088c0ae08858673019865548c072548518b27991897aac9d67aa503f2a7903d388c9ea388612f37e868a3915e6b18a820a79a4e4735f8e45210c8c222f8796210612b1428e9a1c361273688d9a75d9d5a3975c7f24a9c7d77fcd4a77f8941428cd7e4289cfd848c0b61f7879941ac82a41a60ff1cb8b022b78a7e83f611f3a38e8648b611b6ae9b4215b999d3fbcd5a3fb61172728a663528e863fbcfee25261133569131843d0be7488e1d611ca7e6115e1f1cb8736787610b27a8a6e75961071cb8b022b789ea29ba0fd840c72e2c08ade27ca0ff3589d6583dce1229360232b78afa30b4e333528e317ecc6c66d559470f88311616d1420b290dd613c952270503360c985a40c99460e4984d7d5c94e6ed5f4f15e9f555f4cda65f45ebf69498c61189a1d611c9f261159cb09d8a4d658c7361cc9f4d616d83261699620db99c9753c3e670757d308289c15efd24248d873e49457b704d843938cca667af8949388ca6e2584a073888a0638c44cb0508c0613257b35f3a0f65ef57a32ce8bcd5e7c01231ec02605647770208b4a1dd4c6f31e8c6e2c357870b292a5540ca9e2a8a02254097867ec86b259b57872a78aa25409fb280895255ddd74e39c97595dcc13675346770bc82ee19d57635ef844a601501b0b79019) (ReplayFast.packedGroup 6 0x3078d3630d870a056812e62e943213f8612183942950cc61253094321b2832551bc0aa04243273799909087c326087992e29d82a2292857a1778f42190946e42ece9e42e546f5858a6a51b93fa35f9d1a84d96c164cc84a30d9fc964bd9320c98a763d0961664b9acb3a7871164bc84a30d8d4e29a946e307992e08b9add47bcd8647b58bb6b282ae62e5a8735fa139661ddaa3d059330878d651f5c06a729421f0c989ea72b8e222d48c3e7ed8e9e83f9f822a58a7e24a884a0a89bd67b187d608756d737c8de65b5421f2d496163588b063489bba270821e511546f51b969a53043271b582a60c9590f3698e61642e10e640586b2638a4d5c6ca9e6fd81362938e0210e568f2d18b4a25b567f642822a61a56171b582a603b8ea27ed95bf3598d4e6d4551b2a49c6552fc9d2278971952acd4e29a8a9259a99325a3827237c9dee24889d242790ae3e08ff652a89421cf967d502ce1e4289d1a18395bd387d6160be860e66140ef00380ee0c98e1e4b34f7b1e3881d387ce1e3de940a161951a50885ee52f540b3de940a17f94bd502c58654692d93dec9de2968f7a5028d8617b8ec93decd862968f79451cbfa10c4e1f49c8e1e451978718494bd451d2da5a09519387ca5a3878d7e3dec9de184990d387d2b207086123538f7a1899d064aa432700380ee4518e1e6a189de361858654683265e15a873d69a85747c1aa0ac551b3a69fd9387d14600380ee4a681c2212951a3538e1d541ce9a7d44e1f0a08d8617f9fc26e1907a75193da76e892a29f8e1e4fc5147541914603b81c27609d1d76ce1d23745d831899d81747c00e0709d1e760cd4e817860e741dd060be90aa3d28581541d5064a65d1f1428709746ca6a5a6550703b800e5419d1a5a09345746d3f229a89e6184a13d741cc1e2815c172d583113fad6d25af99023fa9dd9541c1c27058a6a18495067f98d4e18481f22799dee42b90aa3be8f4a3ed823a1608dce4d183a218992f9705ca6a705593359a969a5a8555b55686ba1b2962d556d6d21ac965514dcd7e80040ef03b92ce14d80ee003955a546574329f9c0a87b55772d18d5d556d29a17f8282161884a5568e9a7a689a23878a7e65d8d663539ae5556e01217f8d8684d9f825d0551b3d69fe514dc0ee003951a14d951d506ca7e2934537506861214d953a5a0958a35fa1367e0957935dd52266a453718489e629a8d4e77b8eca428909e42b8d7625f958a3f18ff63a69eaa398957a3108c7e14d957655688ce226551b03b929a03b800e546934538ac27259586b238a544f1ae944d546ca6a5469932705dfe6701d69a4fc593354693f27e08d7e4f696a7184a1355a2ca7e549ddb2701551b3a68da67928e59545c2ae638453727b9c0a73c875683f8535543cb96298873e7604e2b37c8a6a38a9655541ce9a6b154ab209882a40f968917ec14213842ab064804903bc00e03b82aa49c85fa27794aa4098fb63539b8517ec5fe36189de2968eca35385fa6a142ab03b800e0b28d862778d4e3d685ee4a08dd241e82aa7519dba4a954ab7eb88da4af45fb17f89de6e1908e40a9fae23288d24b18f4228894aa7c292da3108e41106ca2229182a10aac9de3a69ba631f82aa7eb88d24a442ab36190263ed8dd217e85de84aa05d03bc41a49c841a00380ee0aa89de296861235395064af92da2368d7e7fb55072968e9a3698e5a37892be2368aae4089d2238942ab2778a5a212950e1848d4e23682aa2ab951a408902624a8a7e7488fb677b8dd25418d7e0a08e1e549441b00380ee0b289de296928a2368aae4089d2277b9a867e0928a4a582ab2778a5a10640ef03b927203b95165a99c0a73c872e1d582aa64c453714d8d6164cc9de2968d6214d86124b68d7e643ceca6a156a75a98d663a68d4e64c81ca4b256a718492da4b28d7e84d5517184990e7029cf27e087565418d362778a5a3b29d627c48d7635f90ae549902a5a99fae2349515643c61265d951a0728d56359990d5cec21278a569b35396995b2cd4e0be99a55a9ce9a7bf40ef296914603b9c0a73c872e1d582aa34d8d6214d9a865e1969b87d9d6114dcd9e2c18aea3a69f310aac28214d40ef45182ca2778a5a2a180ee3539a864a59d6209c8df2248909e42b8f8240a8ff67eb884e25040ef2778a865a097863d092962889daa03b9fae23288d24a49f0a083a03d03bcde6407902275180ee0aa99011e2c78a2e356833a69ce53dedde64b64e2b38a841e3de4e2b37c8e2952dc9967054e1f2a78e9a3819ba63878a4e3198c7e21154ab2898e9a3979daa522cc8280f544f6408de67438e293decf7a196525b1ae9b95495c8d24f251eb3528c1e74651470b2927d0c8c5061c5420f23da169003c00e76d800e763820e0c894b65a6972227985fe361914684d973a0799255451dd8e5a68d8629aa13a5ce9f823b296c90c8c3227638d4e36189de5138dd2423902a87a9fad0c8d1460c89d8e5a481e647a51ef35f96a547add8e47b91ea1e05147)) (q (ReplayFast.packedGroup 6 0x450913a2188a9e3d69f124d9828285e9e97293813a7b55c834e880ee4e185c672092fa1859e964f68d4a5435c834e889e203b938621885c67aa93da7b29c824d15ecb4f68d4a426862e4c98d661a6860a6b35eab1719e97212a189797c69a13c8cd269b4263082810618b8261511ca6a75848635119cd24fc45c703b88621715df73699745746c672741cc0e2115cf36ef8a4d218c8625a69e564a75c8336185f684e5b5f3ed9e95218c8625a6929d218d69a73c9b5e46292964a292921cf8d4a23388616d7db5e7205cf329d973a720dc825a692a6734c6a28595c835a69285701ce967d448f327d878623c8811639c732720569b0b1969a6399bcf29d972a4e259af0208811639d9ae5a6d8e65a698e63598d4e21293764e293823a5873e7bb9b616d7ce967ed5ae329d9a85639c6126395a8727a9bd66b859af27d8a7637759273a59ce5639c9e64e48a6a3078de635f8d4e76c58e32d28b3620358bb36981195d1ce96046573b3a59f855acc33e140a1c95abcda639556ab5ab96b26a196a95cace96767571f0728fed5afc44266a569b7ed96933a59389582dbce09a560736185f63744e273528e2556bc342103553f3969df639954bf29f8d65511c0ee4e1541f369a17d47bcfd23fc502f266a0fd367d51a4274c7b2b49cd1171c0ee4e185ab0a982c658a453f27b9cf2702875683f94c23589f122c18d221d6853e09f9bba08498bd14fc75a27b8a7e24a8a4e6de973a21141ff65e9a82157990503fdf1675840ef03b8d9e7cb8ea23a78a7627e8a960a9884a17180fe177863216a853e0a08f426e281c207481da090824a0bb813638c9e5e07fa14285681a68639c6624c8a3a50741ff47b972a2f48d663539fe207f971e5a48b967ec453f1719f2e3a88e9e51141ff56b960a17b9fc103fc84a03f8a763d081da0a085c67299b89040dcea0d640ff7cb8e9e3a880fe04085c607781c247b953d040c0fe1718a7627e8ab67cb8ea23a782a6097825607f820614f902e85087f20409846742827e06791526ee82e635991ee31e953d40bc0fe27e825e081a1820954e332bb8b0236ba1b903fc0fe070884a7098e31326cb022be873683d40ff2128a762a5825686880fe7428a4a7a34c7b52f98e6355855640b45c77cb8ea23a78a7627e8ab62a5884a18a820a7789e6a0998d6607696060a0870a30d9ca6199867228e969a31ea1421f989c236a85c632696be5b0dca67ae84e55afdf2e3a8851131ecc7a82c569b18a870a72986660bc828219c9de20829f7e0f883fe7bba2060568b5e36a803e6ef560779a81c218a9de238cdf2e3a88e9e38c55c318a870954fd4be7f8860e5879d1a57054bf5d19d1a5b04af32b88af22f14d9f36786d600354ab2749ec9367cd9e7aa8d6635382a621287166d785060ab98e204b819a502c0120564feb2318cce22e4e1f04b8e29367c6d60039eaa03b8d9e353862a18c85de3a69fea38781c27f09d065814e1f36780ee38799863d09dde18a9eaa3538d662129ca6006953e1514e1f1b5800e29a8e9a7019365367c6d60039eaa35980ee3878d9d38ac0aa0664e1f212870a1428cea38781da6ff98b9387c2561f59985367deaa3598d4e29a80ee3a694aa3678e2a07081da6ff8e1e3799d1a5af89d23fb4e2b0828a6a78b825609785d627189fe02c811201c9409367c0ee0828d4e29a99267df81c207494be367833e5568fea5a68e29367c5d61728d9e15259270829e2e09585d60ef833e5569ace649856a66b54ab35394aa1fb85ee6b35eab03b884a16a5c27077984618c8256041807686c47671da876670980762cf841578accba3955de7021831176ec8062f45d83021a009738cad62b68e11732c1b61525c7f29f896e702968e7b1590b2799ce26425c670d383520319ce96b8c9ea72b9dce3885adf1fc90821db592f2d49ec5642c9e607c823962fc78e71f50a72fe84391fbc7ee1ae86aa5a847ef5b486c659a421f1fb90a503bc0ee08756d713f8709585c9d277655170a0946b3818671513cea61c454338709fe550ac29a293502f6b382ae62f40ef353943264286d60a980ee50a944e1778a76070946a5858abe78489965b587163989b5e40b9515585d43264286d60a980ee51385de0708e9e5b5544f1b582a603b8a763a8990a7e1942a35382a651a9e4606798e20ab9b5d50cc6d60a980ee6b28d4e642807a07a81c2642943201e81b65854e3329a8e3235296c2513974550cd42a1b582a603b8a763a88abe1c78cee33e943264b99333709b3964bcc1e6da590b1b582a603b942a7ed8ea2353993162ecc1e846542b50a8d655b5d3fa35f9fc24f756172128e32729866538cca6a30796d638c97465b086ba0c954333079ae150ac6d60a980ee50a94320a09fb61c18ea2079892a212a0325859f122ce815a72980261999b8a16c862604290324bf54331b582a603b9fb63a88e9e50c561729d8a967a354c32b59cc950cd3fa746936950ac6d60a980ee7ed8ea23a781e629a884a) (ReplayFast.packedGroup 6 0x1084d9721d9eed360c33e8724beb3529d61285c9fe8588049260cda654f48271d7896d196ca722418ab5171c4f64bf45af0709fc116ac0be066452b1cf8826063451b5ce8c7e23e8a2228988b626d8e55063c8ce06342a736985d5073c28274f41ab29c81a9059ca6658541632e58dcd049c1ce05985c60a982ce049816227489e285c93ba4e8874e61141270b3812605993f1073c16616a41c77919e81059c1261b5816629c81c627e81ab78281aa2ad41c71b581c623f918a05882c64a941c730f9fb606ac9063aa416704985c61b58a7605989fa37793c64e589e205841670b1928d058c60a1a88535049c60a0b385c62a482a63538126059865a146a17685c93ba44d913e361869207e89222748a662a09fc27729dfe51781ce071907a41f873a3058b2606a8f563ff9d226e785ae1698b6e0299dea4f3852a2858dee0ac81626f148332678a4d196c16635386d63ad99fe146c16604982c60b38a9e17182a624a93ba29e962a85d98468798f5a1d793667c49661059c126353860a1b581663a59fb63599ae67cb863d059c12635385c66b781661968832146465b27e898223f8a722ad88ea1828a924d293a64f4865a4f7498329d82824ed9f224cf465b36181fa278877e2489f1e77241676b781263538166196883323f8d95196c5c6146d33e3d6935d059ca6e0778f41049cd4e18282ce1718a920a9851a69b8fa63599a7a85c936644d913e24889d229982721a18df23b29dee3fb89823608d7a42790ae42a81ce07181aa3da8f823fd8fb60ac865a0498bea2508dce2c79bc6401816620c5a7b36986d60a9a17e75b8c7e4c981a64f3869a636c16a6365a6f1468d4e1b58eb63e999ff3599b513e9c5c614698263698a9e24a85aa08289f22709de207798463e99b5e18b825a1d89dd5609c2ce4ee451b6a187661469c823599a8629c88fe6b789fa2ad88ea609869a18293de4da93d22748a6609c816a3b29dee2609d1e4275827353932a4e9936a42686862f492fe2e59b552f0ca66758451b7208d666a18a7223f8d4e1828a9e1b582a66499cae27e820a2ad88ea69e84561a681a66b39826636862e2f0851a67f846e69b5a7b1b5932a4e9909a2f492fe1478b9613d9a7972bd9266b75c836a18da630f89ea24188ea6b7820a6f29b5f87981de6118c7a84882596b7c2c64a75ad307782596a1c2c617193be3a59f2e4a356ab5c48b9657d569729c88ea80d8d71598c282293886a611550f27e8ab547bc83a10a8c1147acd662908a267c4875e2d1888d3fcca5e374c9de7fb4d9f3209ea125fc3fa2f447673a58d8d1d5c97a6d745c70b38755098cc7e14f40ef171826203b81de2128a766a189fa077884a6118a762ad9cae2d49ade1cb892a1d689fa096820629d8a9637440ef1d580ee1d993811d5c26229d85c627e884a1d5a15e25f4d974e989e2365475736785c609889fa29d8ab62a5810625f892a1d698460779cae85ba1021d59f02374df123588b066ee9e95367cd9e17180ee212863a374897e611a1b207780760954dd303b8d9e18e85c609889fa29d8ab625f984607787f20954d9f212826229d85c627e820a367a09e25f4d9f171826227e8a762ad820a85b897f25f87664f7497f73485c60989f2e27e8a762ad890a3a58766212a15e4f948631b196611d9c97e17182627cb80ee3aa80ee1d9897e367a1c6171826227e8a762ad8a062184d9f171826208289fa36785de097876625f80ee353939229889d2070894a74590aa47a4d9f3678d7e171876625f826227e8a762ad9f2e03b8eaa218ca62274893a29d890a3538dd241f8eca21896a9367c76625f80ee4e4482747b88251d9c60a355876625f8d9e2748ff235f86a27ff4ff32749ff684e93ad367c97e0988a7617189fa03b8ddd1d9c97e17182627cb80ee3aa897e29889d224e85c609889fa29d8ab67cb890a33f8d66367a13a35f8d4e1cf893a212950e4c1862e1d99ad1367e13e4eb4a0717b933525fc0ee09885c67cb969235582621718a767cb8e9625f89d2365934a0a09f2125fcd561828a0617182620829f2e3a589d227e8a762ad88ca4e9950e1cfa13a209897e3fc8fb21f380d2099862e4bf4a0717182627cb8a763a58a62248a1424f4860a20a8a064da8d9e5114a0709885c67cb8e964f48da627e8a762ad88ca0a09d6e3108c1e8518a0625f909e3f18899218c2822748ba6766a029209c9d2298894114fcda675b426303b938629a82624f689d2352853e4be861620993463619695209c0ee14f92fa0989c822188da64f68d4a4e18d662099366739a17e3ad9d6e7979325209cd4a2488a6a758909e54693ea209882a40f93cd14fc2624f68d4a274892229a85c672089fe03b93862a481067df934636185f607e8dd277f907a1ce8ffe1de881a2ef93e9098c0ee4e182624be86161719c8227fa1526118b5207788622128d626fe8d2a14f863a07f453f0778a9e14f42631719c8207782624d180ee04189fe85498462d4875a29f892a)))) (q (q (q (ReplayFast.packedGroup 6 0x3f932242e93e65a093dd42ecf6e049938218a80fe1c293e23538d6678192ca38d86ca3a99ace142860e4bd4f6f0498f6e4e04be33a88be13d7c99678445a73a88d8d03fc5a64d893e23d792ca03f8e6a3598d4e39b93e64f7990e62e8c7e4c893ca06986b263640ff4f88f5e4b285a64d890ba03f93e649690be7489ec903fc1264e093e242e82ca4a5862a09c85d235985222978d4e03f86b24c8909a4bd860e6b98e9a4f750bb4f893da431929618489e642e93e61ae853542ed3e24a5861204993823a790ba3598a263539ae615e8aba87b989d431d3da04993827cb8f6f3a893dd3d7dd8e169c5a63d79db64b24f5f4d08f5e4d845a74d885a63db92c93f5c2ca4f64f6f4d08f5f3d693e1169d3424a581f617a93621498f6e4f986ae36485a63d790c27858fd339b93e13dbd3624d09296049938217a918288693d93c2c5263db9e152a4cdf287841273c2a1722a48f0a4f68e8e0b492960809d8e6e381264d84a932a492ca3c293da09d9d52887936273ea1f53c2cfd24b28a9386e93e10acca923f38fd62618f0a0ac4fd34f793e2763934217d9e564e789e23a28fd243193e61a58535431de564e78a763a587665ce8fc22af93b64f2899a232877e20a9bd13f4d3e23a29e564e789e276393423618fce3ed9d91049d3424f8a21e19f86d64f99e1a43181263f492ca7e592960809f2e88482be3aa88ca24188fa0579e564ed93ca718939d7e5d34219f93e278690c23d781f67e5621f4d093da178a21b4f8a2173618fa903fcdf203f621327e9ccd883c20603d9bb5882db4666aa2071129a3587dc2d24a55efb23b9b9e31a8c765a3cc262c349ef2349fae7be901d259d68e25b896622189ee7b161f31308b7e71561ef4a592f6035939d872cb3e1dc611f21587ba1d0575327e8ac1237c89623747e333e87e22f4565326685be0314e835d48e81031dc7a0d680c627056432b58ada10e8dae32084dd498cce2736522784792263a292611fec7fa858563b59096523a29639590ce8e3a19641871c8964c761bb3a2812586dc0260058111159e1b663a99a6159997186dda9e63f85626475a9f15d855e6a759173a18e6e4fc4063018805e0199915018d8ea0189991868c5c2832617b51b80aa76d819d85dc252202811585bc7fe2f4616b29282c1858cb3e2f3615f27f98e601280f620461533a89f85851c0aa52458274de98264b0562b58a9285850d9aa648855e6a8613f62387c26c6613b00f8022056613700e801e056483f20f88c584cc02a00d81a13a0d7025d38e825d657535d4970639e96f55d4ce7e3a4975184bce063a9561b3a1961984ace8684a607781d80e9376c9de376612b3538ff1811cb1e1f080ea8118741849ce8639b97515d7c14210b41e327c81e25d7454334a8541848cb162d987c62e7610f2c7901a840c7427f4cf963c545fb2cc8f967f4443310c85fa10e60f70a38e0675b84ca19c428704b810a0128e2a0a1a1a5823c37682360b33028439827da9e66985526b05a931499a917aacaa209d9ea9817ce9e7ed603718a9de180ac2767ae82c1804cbfa2fc8671800c8b622f87960665ff3028846e0cc5fef09d82b97c9dcea7c95feb30284317beca8a2969ef976bc2765188f4276b9fa97d6dce6369843e3028e55284ce9a7d642b328482b17f6ce063955fd307287457f2c7c21d04fef35689773fb89767405e5f30384353eac9de3ea59770a081527f3570b3a3970958dd97618f554358d95410a4c2927975dd72729dd5251c9ce2515fb327fa1617dec9d27fc5f6b3699f31750cfb27505f5b7c58c82141811a3808d0e3099da57b4ded2398589f045989d7c8ca5e2728fed209e0262099c2d7c7c93624c85455c2ce725c25f173a69f7920cca9a20d88ee20c8d71776c9de7765c837209d357c3c9ba1755f0301f9ca57bfce06367560b38182822a78672582a03e2689d6d7b6c6ca6405ecb2979ded7aac92e7d65e9731f9d1d7a4db4268c84466995e2b3399e297a0ca5e73f5e5f14ca1a578fcc7e3ad5dfb20d88bd04acd5604a5ddb2959dd9775ca562505dcf20d88322315db30d0a19d764c60a7645d8b2ef880d747c8367da598324a8a9a20d88ee31d998173cca9a77e5cd32a6883623b8c766e78c263089b555a2c1c25a242ab21f886e22d418b06282a972be04a1d05c830d284e16f1cf964115b5f20d88e67c250cf43384d5660d98273c5b572c39bbe7625adf07782553ebc9967b647cf3f38fae1f35a870a59e920125a7b8498e5919dc28219d5427184860e5095a6f582814a10d476327c9f022588762012571f4048f2559bc9627738965598c0866ff56371a8966d520c0ee520561735f9e3e84b553f0dea0993ecc2f20bb86651f3c77e23387cd1f4cfb21f4535f2d28b46759533f35381293ddc9e617f8d863dd51371b29635228c8d205a88a1401cae630b416318381613e9ca663fb4f832bf8c2d3d5ca665c74def35f8de677f8dd22159db1377c0aa01241ab27e81a9373c496) (ReplayFast.packedGroup 6 0x1408d8188fc2d288e9db6437623b0b390e988dda3669a84466d148130428811827ce2280ca109762c72e1cc89f62429d892eac9ca2ea455b156a09d74bc35a13949d73569d2d251c1a20af47cf1cf89d6251818e08a87cd88cc72e1cda22f2a0888d624c73e6244f572758f5538cc61a35f9dc9080c9fa0808e31258c9f22584def3528a5e3a189de37b4c6328e8a2e2704c5f2fea0552b2cc5e2b28c615bfd6fe5c297555bfce8a3a196fd2acca722ac622b12d9c55889c7c603a5c170fa9c157f3ca7685459072668fc1502c12e502949114dce6e14d565f3a18e72597582f60e837a64f422f08b990608d982d08bc22e08a9861420dfce10d8af61514f631ab8d923d89e1541dd07642081096a1c6766a15d5729388667a34f633d89d55146ce961465d5707d85267555f7b3558d8617b9f797c1c62a7c1622327e8ea23f0621f12f85157c9c90a30f5e7779597d5354c4be7fb4d3f3548d3e79d5c5b29c9e09022c08a8095a4b7169f25675c4ae5d7597f08182650e3c38e69299d60d9997d0e3c38e6578376650438f0da838e671621b24e8d655bcc05a5bc61f73198c11878d90e31c9f6986ccf6e6125eb3320811a7ac8e5d85cd9c262c848668360f701b81e9660ca7a66060737c5811a7acca4a7ac4a1b0af82ba26f8a1981bc8f67c24aeb2ba8bcd80ac27680aa04f01e82a180ec5a630e601f232a00d757c67e7575e2b78a8abd803ca762af5fff7ed85797f2cb3632c8c2d7f1c4860288f027e5c16e7b4cef23c85ecf80081a5087c8760875e272cf9ec577cc4ba824423308c80520395dcf27085c20405dc32d88b9e4109c4e1229019721c0827219e8d4d8c0920168b261ee93628475c6327c9d65710ccfe3ad5c0b0e29c0970fc06a04ba18612fa17a6d781590cddc4e4138ede0cd8ba217f80e5702cb661f08b2681b90196f6ccca1395bd302b824604247f30dc8b66028a0711dac7f21da810d2f2c3ce2f25ae71f083a20158b2a1d08f9e4138d4e2b15ad73e88ede039476f020876e7029c5d6b3d04641385fa3b680e565bcb665a4594701c994564cd4c230e590b6f18ac51dae1b21da58db12d85a93f9c06a04349473f989450a9c62a0a948a731388a53d3ca7e0778f4d627cdf236185f644b906138ccaa27638e3160ccd4a35f9ffd0a1c0aa01a82853f9cfe63f1818d4d3d34e7b457db2788d4a7f157d77cb87563aa57d38178e9e58d87195cec126599423b09d8239539c8aa19a54cf53386b21ad94e5533d4ce1b295c55c0cb5671086655bccb1e7f2546b0a394695b6da2667a848663256930cca06a2e6474f29e874e22356836d39a3612299f959fca9a2a09dcd588c1963998a4229288c626e82c156fc60a35f8e7e80354a32998d4a77154074ff8e724fb53e77c79b6e34c8a4d4f8c1066ed53df02f84c20d350cf3a19701360c33e3608c8243353db355861252a53b76fd8bfa730843900ec02e00e81a13dcc25a0fd825d3b2c9321524a0b4ed938d1d5c7567cb8e9e5a4497b86e92b11d5ddb64f6465737c8d4e182852636186562829dea3b2909e25e9c3d195cd861959dc21d58f714f6df2e3a593cb4fda1ba4b445c717193894edd2ba4e7c0ee4de53833538d5a55f53633e88ede03753432a797d14c8d6f21cf96d94bdc63a78b413f04f827606750072b490054b2cd6a79c52973539bd9495cd4e35696f11e6c7e602d879944bcd4e44b51333b680e9136c2ea0bb84d944bcd368799bd9431c652120859658850bb33f8515423dce67fa996e3954fd73f5a03a8079a0d3f5d95a66784466534fd36b199aa0da99f936fcfd23728dbe6cd4fd364c9b513dbc39a0e0993d3bed9e60da9995376d9067899ac1156cdda156856e65c4ddb65e85626a04cab36985d232a8e5922cc8b20694783092806e0fd946d1dec472316423b29d82a2049c07a1e040ff1de93e2049938203f87b24f98d4e359823a7a689b673993423818e864f793da7c5940646093224f281a64b2816a52847b33f4877b08e95be4f8423b08e8f6e4f6423b1de93e227790ba4d081264e080fe08e9e064b28e6a4f78e9a4f986c614d477b4f890ba17b934108ed3e242e934204993824a585fe08e96363598d4e6b5870a33d93dd08ecdda4f890ba4d0929617f81f62798d8639a80fe2e496363598d4e7b397da5f5907a4238ffe3be877a0a0823a03487b24e78f6e4f682ca3fc92ca23282b6266881d376c1c24f890ba4d0929617f80fe049938244c912e0a08fd64b29fee518946626b82b63d0812e4ed89ba0858a222948a7676a804a4f6807e01a903683d84ca3078ea6376870a813967d376d3e242e93423618e6a049938215e87064bd983240c8dda33c88b64954fd703f81c24a58f4229d8fd542ec0fe04993824319d124b2857a4f890ba4a5861239a82ca4f69df229d80ee4f98f424ed8d7e35381c223fa1ee64250c742e93e24a586124f88d4e3599ac142ed3e2049938218a8d6635390ba57084fe4bd860e6b050bb0499382)) (q (ReplayFast.packedGroup 6 0x7889dc91c0c60213c870158ad62a7b282d20b192cd7b2d3860b292b9591c142068469b1a6869e1a894f11a6d6461a69565396ce663348e593c4c0da3c4a0995cdce765cd466b2a78a9a19a47db2cf87d97a2c08242f4053026901a1f1805273b5e837d28ab5324cdfe3808c925e05e5f1a994fd787cd4e7f75dff08f9cca1565deb622988e38698816a0db026a09aa1762c2ea0bb84d5756cdfe3809d5a5e05a831949a354d7dd8a6124c630888c61174c5d264345eb17a9a812bbc6267d1471b4d78d062cf8b3a75945d318a82a62bb85d21c681b642d825576fcb162f78b9a8388c555a4c0a22d9846e5a45d8b76299e976cc9f25495d93121849667c5d8b0e8993d3b2c9363b25a831499a81715c4c25d7560323f8ea556ac47271554db56a96021b194d9752c5861915d435e483965fc5a070df9a0574ec46a8235d332fb9e71741cb622c683aa720cdc22e65c572da832d705dbc62e75be7269898a0995a773398c29681cb667fc570b2c883722d98b9d287ca3e287553f11c953d5bfc24a83d56ab5bf96aa5c296f950ec7c250e4ca332f8bee3285a03372938d671c80686059b302480e1377c0a2126832924bc06a24b893604b8ddd61ac98a61a59630db995d3f6c8563f6595f2daa086650d71e316591f8218f223bc8171637ccfe24758ab2b48ad6327541b24a94195bfce6e5bf58332739dbd22bca9a26788ae29356ab39d96fd376ce764ff423f376823e63a856e6475653278853558dc02a00d819942dc3ca42d4fdb48e87ba3e68fda23751e729789de75291e5588c7c21d155873388c3555ec9be59446573a28655513c47e8714a134688a1150ec05a8435427016a04517ec05e17e51772999175499ce0287d52473a6a071490c0f276c42a708282a5423cda6423523b2c9a11d483ce867b24bab17ba215296ca5a2ea50df2cc90dd47fcbee7f251f7100a175479ce6e7a251db3489c89473c072705414f0539d0546ec14e79751a36588201464de1e080517b1309c562b9a055136c4da720476329e8761283cd7e28351772749dfd209ca7a20951733a29d910c9ce6e0c9512b3a29de904ac9d204a512339c9e81444cdaa74c51071829425218c6a221850df0198749175c34a17550bf2a08a7e71750b702c9df1375c9fa3ad4d5302087762219d3a7ca44cf133a059294ca52354995e0df99b1354c3720d99a75294da02671839665042b72a88a4e26982b50aec8d24f440170bb801600f8142208428b5d7842e0a282b927bc9ee681847e62a49ef11c846e63749478289305204d57a35295851eccc9658842032048202251985a84e915e37581ce25189ee2a08f42070914245a87b2379a115251c9468889151251c9463754813447820286e915d080d15e080881242d91762798a5248390ea09d8a7635491fe1869d5284191ce3a292063619d9a7ef4d5343a881229490b64838a7609d8aa224b8d5142dc20229490ea45790b645e9d8e6e391e62668d8617fa0fe49190be0709fc239a8e6e50f926542fd0ea2c08f422899d41390cd4a39050b7080894784189453fcc1ea3d0420343a9e0643a8a52204920e1d58201294d0ea2949db62048ff2444506f36181f63ff4ff36e3899a83f9e42744803e00c81a23fc85064544ff358d8709375c8124444a5343a881237591fe2949db643a4def2669b8d375d11e0b49e0643749af26b9d6d275ca662754a530b4917527bce062a7873624b82827cd49470a08a760119fa9204d15e251912a27b91522948a76204a1063a885a62af88ca03f91225f69125294ca5227b985932acd4a4944c9b352924927bd152294894601189ee326916a3a68aed326cf5a4414aef18a8ca927bc946888872e6118a5244a8d7e37e82721cb873645087b22778a5639e892250e89ee49688ca44990be2a0888e7488d4a41b4a5343a8aee251912a00f803276d917229485060689fed294dc1276382762a8864e24b8c9a37c8a5229f8a82375870a1c585de39a8ff237b91e649186ae60c4def42d86ae4778dee47650b735f983242d88d248e4ff347d926646492424948d8617f88d23528ff145cc94609d8aa2193892e29d8d534608c992bbc946193892e2bb8a9629d90ea46091712bbd1ae251803e00c9db6467a0fe7fb8aee15e91a21c24aef25191ba75e89be7638aee3989f9e35486421c64aef2b78aee2f1894646ea02275e86d61cb802200c8e6a042894e246a2326f99b1e00396a946edd8e46e8642513894546ed19e83f89463a9857a00f80327fb871a468c4fe068519f2669b7d27dd19e2fa48131cb80221cc803227d9d8a2428811467c5ce772518f27f93413ddc1f63dd517309d8c99251d152447a23e45c89461d590de0b190e9251ce9600f80323f08996266811a251517384191724578a762c0864e2be8e127aaa1ba46791ba85291a145cca762c0864e2be8e127aaa106241a212890918e86e9171890d15e0b191ba89091a139fce7e03b62431a294a188fd11e88f9141360cda6) (ReplayFast.packedGroup 6 0x52c96bd285ca161428b6e4c8547b7ff871d44dd54644d96dd503c5d22db86054ccc3e20f9948d2dbca162db4def520940d2dbde5a53c4a1737b8fc1181ca161749d1218145cf1739129181d3ea28585d218187121c5850a2db4607285860676d96fa59c947a17f9581181ca1617482821819d3e73e8d666d48d4e5d5969e275973d181c6065604b6f7818641181c6064cc40a72db80a60cc552f2e99831285ca164b34f633209e85174c5d246785d2763952e55293664d193f23d89299552ddb6174546f01a946d54bc5d23bdc2762868ef60a8807a7ae548f84f9b39467d19e3f051ab5b496a21a99655174d63e17491a9520d48252354ff49e816a4a4539f4ae931205a937d46ad1aa7959fb67bb9b1a53c939e55254f37ed9eee6c69f2e55896b546adb5a4b348131929ac51adc50218e45d3174963e2048a767968fc27e189ea7bb9b1a1ad83221f3c1a663580fe46a873e55c46b77968fc227a9eee6c68a762af9f867cb956654b83226c69a0a06998d61f39a6a1428cfa0459b026cea13e1ad94f1204c5d258f832253f9b01174d63e17488121468fc2265974606998d646a80ee83851ab4c6816a4ec48131468a767cb9e5a3f0a05e7bb89962af9b1a5d19a0a06998d61f39a6a3358e611f3c0fe4af92c64b0881211f87cd204d4f21cf94f9174c5d26a992cd174c5d22044a174ee93ed204d1aa469881261189f229fa1e60779d3e09e827e64b9bd6285481320499fd05fded205f55630b196854e7d39e4e3553755b956255f552f54b95355add2c203f873e4af56874a880ee4a3558318f9ac555cc0ee4ea556755c95821cf956506ec1ba29353bb03b93b9174c5d203b93ed174c5d25ad97323d696856d6d3ba03b9b816a9d3ba03b9fdd682d412505873e50358e763992a14c8dfb64c89e5a7bb9a094c8d37a7ed9e5a7bb9b1a03b932168ec68a4ad5a0b5529b1958fd63e30d9b4557bc0ee57b563f30793bd431da3a6a99b5a4319a0921ce10a21c8c3d577cada72f554f3028e11552d54e5525087577934a421963d895d68e6fd572f307972d894d5c66ff8086095624f0be860e16045d736a85d5892c6c278654973079495891d99e1549a995b9cc1e5b962431209a0d88fd2e60359375885cea27ed61770f08d094c2e1764c261f70cc971e31561e34d186564d961c71df93d1868c9d235289493e1c5f63e196053c2d08a22349f729989f51decb6a1de4dfb37e8f0976bde0676b4a071828a05210d58a21051ef38391ed3f6c05a3f656232c79621479ce864794beb2998be9848c5de156557b26995797ddc38a8485efb1cc9f7519ece0619e5d3332d9d3148ec05a48e421f020821d774c4be77456432b496416f6e1a26f65acf20d9ef927dce8a27d405f0179acd770c38a7704f0b1ab8f0941bc9e641b4beb3a28be938cce6e38c5fc70489fc51fccb221fc59332d1993182fc49682f57db3a6a1e15f4c8ce5f653db1d597d119fc1ca4f6465719f8655639e1ba49c481f639881d860c896128995d85dc67e1a3930d85acc02827564b20a96497ddcade2c09f75521c7321cd8dad324cc92521614b6af9a1612598b5847dfb603f47df1f78111592c8ce2274caf1318cad41dc92a41d55f359296860c795f1845c6f66aa5f7731b87367dd8201843cac651080e983ddb1e66583726795533009835d54bd52e1cf9531252deb62525e0331f9e01838d32e4b593f63a5851a06993d605a98d5558c73e55846db6c086da6b160a33698e0639647b31ec96c60809f491ecc7b206589be0af5d5b7569d6d75cd8b275c9a0d7a1ce6239789be85a5d5b26f9e8519ec28e19e544b219887a293533317894494c2d3321a0930973ada46693858e6704f5f2898f5d69edc4e4065a4b0d999955b5e1fa245568f2908a4619b52537569a79493d2524938049422cc225a34daf2318201229c57a5b547d31ae827237e8f09170da4a73a8dad058c9e22e5816203587d242245bf17085be69246cb1b2816a2295daf3ec9dad7e3c2e60ba9f8e40c90ed823c54615960730bc82e6159605b0dc99d151fd88e66a83a26ce5107441947d7f2dfca66560473488dad2bacada2ba6023015945b0268b6651654a7808855e529602363d844263b600b26489962e35ff368b847e62b5c7371c84f97f2da221109a555afda365af9a69562c7321cd88b608047ef1fb951e54e86ae5625f9f22d84ca32191ba22e58332989831556d9be11099c131bcc860808c6d53fdf9e55694fe1ad958911bc46e66f5fbf01ca0097e7d55a54e5f4b06088217d1c0720ef9bfd022c08a7595c9f2dd8bcd586c3c270755c701c9bfd56dcdfe3488e65568de5a244559f7ed9f2e07a55971999c9e19c54cf6aa998e533856e15a9afe7149911533daaa66385526a254cb53394c9564d5a256495961ab959d568d5a21ad86a656d55a356886c2571560f586960d5e0cad22b997817cdceaa2af5f2b2898e5564ec63264e82557b2ca722af5e232998de639d861a35f8d4a))) (q (q (ReplayFast.packedGroup 6 0x1a88862cd84da13880aa0a59c926d58e0a2de9d6a6b38bb285e44db2cd82ee5dc80b283283da01a9cc60a584d914ccc3213143db0f6a1f1131cb2e6ca9b463cb9b3a2c59a6a25382e214c84c667e837e2d9a236132a03e63584566818f26713900e3cd8b9e13e87b61b69b1a0fa9bf9131c3be2e0a0ae131a23514ccf2e2cb8d166ca9a6a6d19b3a25382e26d3958a2f7a23604d9f4667e837e11c880263585320fa871617145336b180720b99a6a02a871e0129b021b6858e4d2908614ca1bd2cbcf2e25382e20179b466ce8b1669a8072212981a608887a21d9b1a3f8a23604d9bee132a03e30199fa635843a0df9a065a482823c59d563e58e0a1988c6e47383ea5989b522cb992131bdb0267e9aa216582e66b185ca36f934a2d58c6d3f8c0723419f4688d948e3f883ea6ff4fe36d39a6a67e84726ce837e01c82e61389ac604d9a6a606982202a871e6c086da48a858e6ee804a4d29086755853282c4f2f25383f20b84edf6d7a1792fdc0b20f699c50b8cbf652c82e1362c3321169a3530cc87e0174bf76d182e26239a6a88d8c326ca8bf680f9bee11599fa71a9b3a317d01a81a9f752fddb4e3008bf530cd88e017884a21d9b1a2fd9b4e80f9bee11599fa50e9c6a6ce4bf76c68b26623805e2129c6a6ce83ae237e13e1f3d6f21e2dbc682242e3623805e2539a6a66a8392015884a21f88866ca9b1a2cc87ba1d096be3e88ede66c80e2635809a31799f9017c2e2017878a23787ce3b099a91f3c8de1e2806a05695866ce812e7299a361f38bf632f8c352fdcb226ca98d66d388962f984966e6905e41282fa2d8995e2e799fa1e783ca86d47cf1f388df52c878a66a9a6a01a9ca61109a351e2d4b21e24803225995d1e2d9aa2379b3a2c8947e2009b2a623878a60698222fd88160208b4a42f9e8e2fc8c392fdc7c62f28cbe6d38b622e7904e3b680ea4ba850a0b49375237d5861e248031e287cf33b8c351e2d4b21e2478f0168b1e66c9442822478b6239a6a66a8392015981a608878a6ca87ce6ce87c62c8945a67e82ea20088161cb80821dd8b4a3548a7e1e39bba2fd8c39200db3a69a988e6ca87c62f2939634488d24e68c865dc931668d845e6c047cf2cd9bf25af478b66a8aa61f39b3a20096be84d9ca684e81365dc8bfa429801a01e8282648a14215a85766b19b527288b4634a85b216e8c3274d8c6e1e2480366a8b226239a6a0e480562478cba6d38a1684fa08a410904e7138eda66c96be6358c5e54f99f91f3cb3633787cd017c05e200952266a9b4601a9ca68814803237805d1f9dbd204487e62009dcd237c06a237494f6d19a6a11399a9017c05e362894d37dc3626ff4d8b6239b467539b3a01f9ca60569a3604b98d670699fa1219c0a2b3cc026c6494f017807e237dca688d42bb0ae93bd1dec09a73b953d08cd53e5c78779017db4666a82e2017844e69a409f08d80e9017d9aa6239b4660698221129a3604d805e0d8947e0db839a67e9ac62df84aa83a826a0d4809716c9ddd017db4666a844a68d81366199b4e2ca988e2a980961e7809e6ca9ca601e80826489b1a08c9b3a253a08a017809202698d667e9b7e636423304d98666d38cfa245889208c851214583fa1c442332f7845612b84aa635996267e409f1e7844a68d81366199b4e01588ca02798d602480e23b78fe230788dd027c1366199c9a12b8c0e7c29409025db4604d98666d38bde2ca80560b68aa6605981e08c9b2a729891e243807a0208cfa22499226c69b3a1c88f2e1f08b6241090460178ace4028f96025809e31485761d18d8a37d855e2728d1d08cc13661982326c688470209ca508cc8466d188ca215923a57a97123e88d023b79ca608c807a64842330f383fa67e9ac602682313cbccfa3359b3a6d387c28224ec32d39945377c7b61d04bcb87a93bd285cb4a7b148471f187ba6ce9e266c647cf30c8bfa5af460762399aa51f836e2cd8bca67e45d31638ddd109c58e79942e318185d2285963e1f382e21099fba5af828229d8813813a159109db4669a948288d42e30b88cee80342e31159f2e29d9d9e045988e0a0864e6d1842620499fa12d84ba12a98d66d39a3602481222f782e21088f2e2119bfa5c09b1a8279b521c8805a87b8ec224f81ae01f81ea648484711299a9204c36e0e299aa7539b39109d88e1099a3611299aa7079bfa6cea13e30795e9109c506115981a608842a10984aa12b84b267e98d66d38bde657889222588466ca8a4e33e86626ce9aa27029b1a6fe99aa15488111f3c6062858a7658f87ce52397727ee96bd523d81a6088b6e88d47cf7cb8a7676781161438fc28549fb62af9eee2668cfa6c6a02a6ce87ce84f92bd503cb422f353236cea13e4ba4a171818a761748282606982258f8a16140940e523a2365af8bf64c8548f1409a6a51e94826d18a7610a9d9e7cb9e7e30ea15a0208bba6cea13e4dd548311399aa01fa1594c8cb4e30e4a1729d981a6088a162dbc13609a4a17285a236) (ReplayFast.packedGroup 6 0x54f84723c990122b28e3e7fe421f11399a22f7823104fc90e04f9d09017c05e08786fa6978c1e57d46fb08784c601795f62b38c1e667421f00084c60878fd60f58336023995a1be98b1023c7a266499a2628997a016808d1e8c7a2181433704d80be0cd44c7131993d0cddc56130903674481990b5c3d665e86f61c39389025dbe24fd405f0008fd6025995a66799a264f8b7e017917a628847e0b59ffa38f83350b5cc1e566405f087999201699a26568fd601783d6628997a023c0920234097000a0f23f5813613188de2df917a1818ace0259ffa0b5957a1c582be0ab86ee534433772980120d698ba30795f90b5da6238f82ee691870e0cd86e25798ad66e98439025d7c604da0e683a82d6691809609a4acf0008fd645e86062dfa0f21e8957a7fe86ea1c582be0ab94d1237c0023f583d601786061e886fb69182d7024805608d86fa0368ed63c382d60ab9a4d1e8c092015844e6ae9b3e023c6f611f808e13e460762c844e63344c7670844e67b405f04d83d6130903601794090cdc70e6919a626938e3e1b891be32495e50b8ce1a699408f3ce8ed2820405f7d688fa1c396a9000c0020b8808e1318ec22d3988e7539b3a01783620e2831267e801277c405f000808e131805e3b0988e21288867539fba6c69b3a0ed83de4cc8b1e01696f267e9ac63e48f9e3e8809a2d98335131c2e2000808e01799aa1318362181988e42d99fa0dca0066ce46db01a9bd1181d9aa2fb8cbe034836e51f860667e8b7272d9bae7cf44c702382e2000805e131988e2379a3642d99fa66a87a263591fe6ce8b661b69fd23c047a332f84be88785120fd8711131d9aa023805e1e899fa1319b2a026805621288866c68b321ee9cad237c08e0b8800212c97711e8d9aa0b8808e2fb800232f805e12e8b823288c9e20d84c681483560d783c67399ac615b856a1549b526489c526a844c730c808f0b880020179b461e89b3a13199aa01f8df613199aa0239522623408f13199aa212808e67e8ace2379b292b3c2fe68d884a21d9b1a50e848622a98d5237df764118f965bc8acd22ac4be33588aa77494e6524821675e408f03484ba2e083b60d59bfa0239b1a84f96f2016a0491e8c2e20009b4675399aa131e2060bfc4b280f42e3000805e6d382e20bf8ec262384c66ce87a267e838a2d8988e21288866c6a13e2c787fb70596f11e8c0020b882fe0ed9fb9131c00275382ff0b8805e66a82fe6ce84c667e887e22186da6ca9b1a3e787b641397091b6cb22212887e2219b2a6c6806637744c76d382fe6ce8b6266a8b220b88002017884a1b69a3621f88866ca9b1a01987b61d08f923e7900a413a0be2e798d6131947d1b6c6da0b842ff66a82e26d38002017884a3389cba67e82fe5a0887e2219b2a6c687a262383fe14c47a32cc80660db809a1eea10281f478b02481711b6c00212a977114cc512136dc3e13942ff00082e23388bfa75a42e36d380020179b4614c82e268d844a35d42e35489b462f7884a606982266a82da2ca81362a0826a11584ae12a98d667e80a22da82e26ce837265b84da81f9b1a3c587223e590024378d3a24e99fd0b8d9aa01a8a8204d981a608826a12a99fa2da84ae63580a26c084562ca8bde212981660783fe1b682fe3f482e247d9bd26ca8b762258c5a417905a3af8f9a0ce859a16785961e287fa6c6478b0b68722437874240089ce35087a237a8d1d1b6c0a22ca8bde212a07e3c586da1369b191b6cf962da82da23745336d39b46000805e212988e14c878a68d807e7539b3a2c58bc637d86d92f1dd4e6ce9bfa21d83b66ca8b2f67e88031f19dc11e2d88e6d18bde000805e212830e67e878a6ce8b160e286da136d81a60884d91e2dd4e00045336239b4e6d18bde000805e212981a60899aa2ca844a68d853267e836e1e29b3a1b684db21d84da6caa182635478b6d38b6a0db9b461129a362f7805e1e298d6128a0863c58b2e6c688762009b292cbcf966d18b2a0b68bde21288df1c890de400893a3518d1a5579b511e2c2ee000805e606982212b9c9a46e8ae62bd8afa136878a0fe851233e8a823c2478b608981a13684ae46e878a88b44db12b8136136478b12b8cfa1c4851514cdb4666a844a68d81362ca988e6d38002017884a606982212a85326ce947e13686db62388de6c645336d1844a68d813600084aa10d8ae62b59b4e017981a6089cb60f398d62f18cfa6ca8fda6c684db2208269131c4b60f280aa5249b5e86142e30ff8cfa76e4003017884a69a82e213185326ca84da1e280722d386da6ce83120d883be67e80022219b19000cb662c787b62e790424119c4e3e59a061d098d600084ca362494f41090467138f960cc80021d0478b13685326ca84c601799aa1b69b3a5af9bee13288865dc99fa6359b1a11587b61fc46db13191fe136c5326ca84c60b8805e5629fbe6d39a6a212981a60899aa5af88866c680662cc84da6ce8396171c7b61e28741136c88a21b9cc62fe82ee5dc8136)) (q (ReplayFast.packedGroup 4 0x15d87468869a65087cd06237821e66786fe1c596e5087cfd6113821e6cb45ab1f0878d087cb221139ca601e80826469b0e1f0a08a411904e17e9131023c4c216a405f0008fd604d805e343808e83c821e6959a5e5f19a622f7890e09a8a762aa972d087c05e023809a237953e3c88eda2b3844e2f7821e665a18222486fa6284acf6c8999e01580e21e787ba27bde266c346fb0008bde2439409023c05e3f5808e6959a5e69899c20cd98b22118fda694408f000805e3f584c60cd8d0e3f5884602383d64bf413f3a293f5017c002017813e6979a622f797c65f38fd604d890e83a826a6e98a760c6c7165aa413f1be805e000813e0c648df6cf844e668413f4bf8fd6729807a004a13a0bb8232224940a04f83227958bb649496a91bec05e00086fa6979a622f78b6a23798b282184a23c990123158e3e69348df1be9a5e6988bde5f1a0f23f58136237890e83a826a1c59ba629d8e81243cb6a115a09a3c69ff9237dca601e80126988bbe04f88921ff849e69347ff2da994282647a30bb9bbe82c46fb1be831b0c687fe63389ee6cf87a282147ff11399a254f84721e8dc4e3cd86fe13e46fb3f59ca6004807a08c889204f8bbe1ff8fc224542330879b3e) (ReplayFast.packedGroup 2 0x54f923a13199920208416628847e2258c59105c2ee45e9c56815903602f84160a58c0a16c866d158c0d2015844e6c89b2e1f18b22822945a41384c63b699b2181917a815903610585b26a694c21589b41087cfd6087995a6989a5e2ca80566969ca601e808263d9a521f0a08a4118f96))))) (ReplayFast.packedGroup 1 0x23dc56815808e0a39c45017c002017821d105d58a03488de158999e66699962f78b162d887c682290424119c4e4028f96))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,131200),(3,8459659675736640),(5,44908171),(14,27694548623),(20,1894364944109677065),(23,2365478985834330869769),(24,26349742085),(34,15147331848357),(35,2051559162476314304138),(37,34154315905),(39,18151620497417),(41,20213067698215),(49,2273100658525699920039),(58,18151616032777),(59,8812358572575),(63,108628),(64,2051487103507484191878),(69,26887663753),(70,17626476176047),(73,26080788117),(74,25855734884919),(79,62980673),(81,4511425704485265035),(83,27702433451),(88,1182775449832401424921),(89,45665790484),(95,5316995106446513158),(96,3500961729889246852),(98,3735818307338051204),(99,22967089928777),(105,27694546063),(106,17484999917721),(110,2310084218940549592243),(111,12252775786643),(113,14595412535945),(115,55932569),(120,15146913442949),(127,12668317542456),(128,105667),(131,16589230019247),(132,6838365632402564),(136,12528190827145),(139,24734928921),(140,1126103115036923273694729),(142,30249927839),(143,32797444244),(149,24736245896),(152,17555867399863),(154,7826077120026250),(161,1792546871731911990921),(162,25010198175),(164,12875144177811),(165,6838640511356036),(169,17549418646681),(170,16387099433670),(172,3091958432413905595406),(173,17209450118810),(174,16520376795729),(175,41757838),(176,21381065870),(181,620105539820755234213618212),(184,16791208516144),(191,62743211),(193,86181),(194,59855013),(195,23801450149),(196,30645766788),(197,32931145381),(198,17626336157825),(200,34423014063),(201,4476745909581886),(202,10347922430381574),(203,10351222040580135),(204,10351220965264902),(205,44912271),(206,10351222040579590),(211,12530342776454),(212,15829952975015),(213,15828877659782),(214,15829951401606),(215,15829952974470),(227,3753480931387678761),(246,16034633162377),(252,61164169),(261,576565312202032386253541385),(262,104084),(264,10492234943714826),(265,5299931857844981254),(267,25010198154),(268,8389985925420710),(269,31452649098),(270,31455794826),(271,16105367754378),(283,5992757277250575),(305,16241462429734),(306,62740111),(307,32122162831),(310,4293666527886003337),(326,34288812751),(330,2183831177381321289),(332,4331841709041339529),(333,8743636991032),(335,34288006839),(336,32932195507),(337,32528492178),(338,32529540754),(339,16655125669522),(342,32797451428),(345,32795871380),(348,6768202503454263),(350,28504847017),(360,15143297181332),(361,32405560001),(362,3912690118434313),(363,5251283805579832),(367,2051487105161051336359),(368,615279180540191235942993558),(369,1025689331948080877572),(370,24744125606),(371,25923649058881),(372,10348542382067215),(373,15898943250070),(378,12668289969689),(385,16241456073230),(405,16257414711),(406,32405565645),(409,49112234),(410,32275021486),(413,65631907),(414,17548612031647),(415,4511930545908249),(422,4582706074240451135),(429,8492652691022511),(434,1182883747329690066463),(438,24874397321),(448,11267803901877801),(454,2365533101122509712048),(464,11406618723912196),(466,11406619798702596),(467,8318177032639689),(469,66962073),(470,55939717),(472,1007758352869412511491210),(473,34288812749),(474,7367579016694916),(475,16798207543956),(476,15696547383940),(477,62236869),(478,2002134881976193540),(480,12736898866825),(482,9505146761122825),(486,15833585258121),(488,8847113526531722),(489,27829026458),(492,17546997218948),(498,261619953289292855430646852),(499,1025689331603946622985),(500,8813154168351),(501,53565065),(502,2273281190502578358934),(503,7015250367155332),(504,2273154701308775977110),(505,1050306038854765380963460),(507,4583551327048089663),(508,3699313055910415),(509,22860613667),(510,970295056187289522185),(511,2003333144297623049),(512,2003299476452429321),(516,7754605777475226),(517,15970888681608),(519,1097585026463819270525060),(520,13353363512452),(521,14664806508676),(524,4512095445861636762),(527,16386830994574),(528,4294759441364491396),(529,53578411),(532,13766487773828),(536,6768205724679711),(540,16799421016781),(550,11759150178277958),(551,11757088458445326),(552,6020686059509407263),(553,28504841897),(554,32132915855),(555,8811239142405263),(556,16450709961871),(557,16383207118022),(558,14321487285390),(559,16383207117966),(560,16383207115918),(561,16383071587470),(567,16386953894961),(572,15489718126728),(575,59087561),(579,571445740408104259258699273),(587,28362481289),(592,11970670340647492),(593,17484855968296),(594,2310319408299420180),(595,1705716888382521411653671),(599,32805067465),(600,15146924716692),(601,16799419706004),(602,8600202433871508),(603,16797136160916),(604,33603544223),(605,605636479900334080424980),(606,12528182919734),(607,16523999670961),(608,8989224867032751),(609,7588219999861902358),(619,34288006815),(629,17067967031),(630,12393708111568457),(635,8319550883944516),(637,4265429346580024),(640,21237908033),(641,25817575993),(642,7190827285659712),(643,3811562970972377611286),(644,4602165374807793314),(645,31863181509),(646,34426666638),(647,108180),(660,4186670920545378345),(662,4511584128113225),(676,21586252684826),(683,12393708111573072),(684,17622441763021),(685,30256771280),(686,34418833609),(687,34418833616),(688,34418831568),(689,24755145314344),(690,25168269057070),(698,32676090024),(699,8176061791425188),(700,32273420451),(715,1210459209128450571130377),(731,15285306875051),(733,8213862748890262),(745,213845),(746,16265803319),(752,26130611481147),(754,16520107311697),(756,32273436840),(757,17692233142440),(760,32405557953),(762,26129663820347),(765,31327604361),(767,1135576492943257451977882),(768,101029),(781,63036108),(783,59091664),(791,3842322986454537),(792,2319505536739177998985),(794,16592989691590),(797,16592452820682),(798,125671),(804,9024753373896354),(806,16521179755125),(809,16448965138058),(810,8951425245180533),(811,4584082397619377831),(839,295536211217073629822477334),(843,33199580821),(847,293113544797778415660322850),(852,8354667072948872),(857,125652),(858,64345812),(860,16383207119558),(864,8988601289105065),(867,34423030477),(869,28509049029),(871,17557084270255),(875,16382399448718),(879,17624996049465),(883,5372203513187933706),(884,1182775522677467684920),(885,17693174759577),(886,34125180993),(891,1885176344813626232856),(894,8813154168346),(903,23395376777),(904,30254925972),(905,13378873893107797),(906,11978432910473),(907,4620674626440224943),(908,13238067541606937),(912,4476745099029048),(913,17479759331903),(914,4511927725498388),(917,17626477227246),(918,17557085610673),(919,34426713326),(920,34426711278),(921,34291182830),(927,4476743217087007),(942,7154040715702963204),(943,203559),(944,31856085641),(945,7498148007314492438),(946,55407795),(948,203529),(950,207625),(951,2198862580088771777156),(952,7732335187937758230),(953,199439),(956,207631),(957,34426689695),(958,7329778860323369),(959,59853461),(961,34154283641),(964,1024624368480483019780),(970,201515),(972,213805),(976,57767572),(977,213813),(978,215861),(979,55918233),(980,222005),(981,17211894297),(982,16255839775),(983,34425663201),(984,9024755113737870),(985,204601),(986,211771),(987,11429459808777),(988,7612010441550996),(989,1182775028582410907161),(990,8177645701632135),(991,204607),(992,32274499747),(993,1182775450380275314224),(994,222017),(995,32125832847),(997,201541),(998,203589),(1001,8812490697236),(1002,8330919835192),(1003,33200091784),(1004,95907),(1005,215929),(1007,59063956),(1008,67224280),(1009,211791),(1013,31721608356),(1015,207697),(1017,26883461766),(1018,9058972856847502),(1019,1182883748155127790612),(1020,7755155527246980),(1021,219989),(1023,7444104811786046486),(1024,7083676930625537058),(1025,63036135),(1026,199535),(1027,208745),(1028,208751),(1029,11980184309381),(1030,20217631100425),(1034,220001),(1035,55936663),(1036,8174891275718697),(1037,24472538767),(1038,7155734524663464994),(1039,17555867407561),(1042,203625),(1044,6597816280586419758),(1045,4186813861750706311),(1048,4300824319672888),(1050,1016519721563463126084),(1051,7444210364093853209),(1052,4439367835568378503),(1053,1163753714160272794529929),(1056,3375108057173927050),(1058,4367980190407951522),(1059,17626459626667),(1060,34290130155),(1061,13237652003515929),(1062,17548074373785),(1064,2310319755119079480),(1065,31858448010),(1069,32124522121),(1070,17689007448750),(1071,30659676804),(1073,591071997293990455522420844),(1075,16518478086720),(1079,22276404709925),(1089,13218611277881),(1092,15898807721622),(1096,51036088417),(1098,26129807489089),(1099,78453),(1101,2346346144440864768063),(1105,31858449579),(1116,25854794575937),(1117,4511930544064568),(1118,22995357327),(1120,34284602015),(1122,14595412521561),(1123,8986473002528409),(1124,31734471363),(1127,67224223),(1128,34288804035),(1130,2346778279450777272383),(1134,53304491),(1142,64875241),(1145,8743642776144),(1146,33752981709),(1147,8390129948653231),(1149,31329710729),(1151,62773993),(1155,51034505787),(1161,30115987585),(1168,6978554304994439),(1169,17555863723679),(1171,2346560696264755838036),(1172,9024755127649442),(1173,28504549952),(1174,13449243308357151),(1176,16317849100968),(1177,8988608013636778),(1189,108661),(1202,32946379476),(1213,8703758517219988),(1218,12806295945791),(1224,2365369632255041929256),(1230,6836922120737924),(1231,25855734886455),(1232,8986886527348377),(1235,17626474061454),(1239,8174203805127206),(1240,3840672102620681),(1243,8847524773337796),(1248,28495637022),(1255,7261198185168911),(1261,4511953608862430379),(1262,7895335332790303),(1266,62995521),(1270,17553716243632),(1271,12529940123279),(1272,13837355266710),(1273,4006950936773473429),(1281,34150089336),(1282,27702418575),(1283,16042560671909),(1286,17209721459866),(1287,8987433864359599),(1289,3699591021080585),(1290,8811378329097365),(1292,2180757582511984947308),(1294,3699591022661129),(1295,34426680991),(1297,26130611477051),(1298,8811376986659482),(1299,7259952758678031),(1300,6414017212214303),(1301,53818516),(1302,1895035233885753860),(1303,1182775522678944084024),(1304,49102483),(1305,53821076),(1306,34274628767),(1307,22588497545),(1309,17556547404475),(1310,17622435717289),(1311,9023164220768297),(1313,62490254),(1314,34288819883),(1316,27694538374),(1317,16520094734872),(1320,8743636206142),(1321,12255733819429),(1322,1182775522676794748948),(1323,23932512403),(1324,121509),(1325,29173575334),(1326,6556821391173150),(1327,125661),(1328,125675),(1330,4582213494395928104),(1331,25012815934),(1334,2346453878575885483560),(1335,4330504082799492623),(1338,6556823548657215),(1343,7259958248484879),(1344,15349455608895),(1345,17555863729839),(1347,30256767129),(1349,66942634),(1350,14537478889829919),(1353,16659698002580),(1354,4349327585241530409),(1355,28671613377097),(1356,15829952974475),(1357,3826243861049543198),(1359,20218437193225),(1360,8949636802314815),(1363,17488499274923),(1364,2346201817042747686455),(1366,12117488454693),(1367,32946901716),(1373,32946903764),(1374,8107686178672279),(1376,9020417861812280),(1378,62496963),(1380,4582214044959669800),(1381,12875014419602),(1383,17622424167556),(1384,9023722183040204),(1386,10351840516657191),(1387,4185544952321740935),(1389,34289870574),(1390,7859334123912744),(1391,4476742682313236),(1392,25952084121),(1393,44124809),(1399,63824109),(1403,1847705336527598931999),(1404,2069716689086887008295),(1408,17695059843785),(1409,6777925769841639991),(1410,34283288238),(1411,16522783293992),(1413,1182883714620425795128),(1414,61165221),(1416,11406963394220548),(1418,30115183768),(1420,12530342776463),(1421,23395378831),(1422,15418978271790),(1424,1168651485783766861683850),(1425,14179610992262),(1426,22962928652814),(1428,8743633058872),(1431,17478134841902),(1432,44124821),(1433,14663329332884),(1435,3970782161138690180),(1439,8812476094559374),(1441,7188074471636504),(1442,32537422357),(1443,53311154),(1445,32002907853),(1446,4060003876428070425),(1449,4511930544069145),(1450,34150121601),(1451,17626477223095),(1452,8988600884351630),(1455,17615853013120),(1456,16382661840004),(1457,81555),(1458,32792179241),(1461,4331844944100693134),(1462,8174478953074735),(1468,22279223282185),(1471,14593398482057),(1474,24753123380773),(1478,8987161402103450),(1482,17555872135369),(1483,16522792720992),(1485,4583552556868868161),(1486,28639315103),(1488,16796194261652),(1492,34418827417),(1495,25010198159),(1496,31733928997),(1497,8178122433302569),(1500,62217387),(1501,17487018132088),(1504,9024754725782690),(1505,17077420569),(1506,17692776320168),(1511,104583),(1512,16867604926632),(1513,16448428265639),(1516,29976777892),(1517,61437099),(1519,4583130353959238725),(1524,8326485940809),(1525,32271335577),(1526,4602166747720937122),(1540,34423822559),(1545,15420593617996),(1547,5851894027407908),(1548,23380213668425),(1551,4185825808144715817),(1553,55937177),(1555,2273370874297187904661),(1558,30115967007),(1561,32124524170),(1562,17209454072986),(1572,2364718857424806908424),(1575,5391537022465591),(1578,17487022115502),(1582,17626474835631),(1583,8670639898832007),(1590,12185803234954),(1591,9057804894703793),(1592,8354461990884038),(1593,21246280216),(1598,7894105629704243),(1600,51304526398),(1601,67224215),(1602,22349963628584),(1603,34426707127),(1605,34150089337),(1607,1025201040409753293830),(1609,17555872118455),(1611,32936923333),(1612,64346828),(1613,16383207117454),(1614,1792816911374168958090),(1624,1025706569880248262153),(1627,2165429058339360262),(1629,27563746478),(1631,14868143214727),(1632,2226677025043123094682),(1633,49108116),(1643,7614145052086405),(1649,16039733695110),(1650,8811378329097375),(1653,25010984591),(1654,34426713239),(1664,13211481178169),(1665,20217631886863),(1678,6555167948570142),(1682,7329630138946087),(1691,4511848055746157739),(1693,9058701609640652),(1694,26745981390345),(1696,17616121430075),(1697,4510438269624323204),(1700,14317562918455),(1703,32795806229),(1714,34284602040),(1716,14872035536008),(1717,5857215542374697988),(1719,28636689032),(1720,15490524221588),(1721,2111526947930786313),(1749,566865534806481813436712090),(1751,31998188233),(1755,32528492181),(1756,20280848440360),(1757,61688469),(1758,17209723298955),(1759,81558),(1760,30115183736),(1761,13238136269205017),(1762,12875014419605),(1763,49102486),(1764,32946377416),(1765,13449243308358715),(1767,8495681052187332),(1768,34418825929),(1769,34426707131),(1770,15489719176334),(1772,16383070510219),(1773,13837351070856),(1774,13353362459780),(1775,8847113526539938),(1776,33734350474),(1777,185157),(1778,16935246204054),(1779,17553718345792),(1780,12735691428484),(1782,1168651557805832794610825),(1783,63530651),(1784,17487009743481),(1785,28368253576),(1786,25012299429),(1788,31869474987),(1789,53310635),(1790,51728549),(1791,44124804),(1792,32932193938),(1793,17555872118447),(1794,3842321375841801),(1795,8177095005516424),(1796,34288796336),(1800,28506688165),(1801,14664679641753),(1802,116901),(1803,59853444),(1804,125605),(1805,65631922),(1806,17692776581297),(1807,12186879598217),(1808,17691025178801),(1810,64311461),(1811,199463),(1812,32932193941),(1814,34418825881),(1815,15696548432516),(1816,16797136160921),(1817,4006810749039628455),(1818,119461),(1819,32275028708),(1820,24816333904936),(1821,23395376774),(1822,26757124263),(1823,16799417866388),(1824,6489307264209416744),(1825,8811378329094810),(1826,64349417),(1827,64349421),(1828,8812409389685402),(1829,63822540),(1830,31453435535),(1831,2153160793249573589142),(1832,32931145362),(1833,53565060),(1834,10351841726713381),(1835,923708835994003573764),(1836,25012299413),(1837,31319215759),(1838,31870771879),(1840,4511425704497862283),(1841,62223531),(1842,32529540757),(1843,59093200),(1844,1140123200426475392943258),(1845,16868545252520),(1846,16524545215656),(1847,16524545183911),(1848,34157218490),(1849,34426681015),(1850,12668049583664),(1852,8811239547181722),(1853,41757835),(1854,34274623129),(1855,26130614380636),(1856,4476539746943550),(1857,12674429056479793),(1858,59061396),(1859,196477),(1860,49114783),(1861,215893),(1862,4510861654089348234),(1863,16593392081550),(1864,213885),(1865,15973171958408),(1866,6836921314907270),(1867,2199312272033107221638),(1868,34558303981),(1869,2125489689980095513754),(1870,10351223251427879),(1871,55915673),(1872,15971281560105),(1873,211839),(1874,13219013931063),(1876,48053914),(1877,4511425704499688580),(1878,17555459489422),(1879,23907825207),(1880,26130611484731),(1881,16797136956100),(1882,32274502889),(1883,34290130107),(1884,8385998039310383),(1885,8989294401258658),(1886,66928278),(1887,4349084185837261448),(1888,62212757),(1889,14663332742303),(1890,31990046371),(1891,93855),(1892,16377527948815),(1893,14321487261326),(1894,57750549),(1895,17624591612105),(1896,34426713247),(1897,8989020060222626),(1898,58029738),(1899,29578851999),(1900,16659697185428),(1901,81561),(1902,16524002021513),(1903,1164310517434684038184),(1905,4476745905373758),(1906,13238136269744696),(1908,16452052925583),(1909,23380216818244),(1910,23380887906836),(1911,58029746),(1912,28636704409),(1913,30645766805),(1914,17624997105672),(1915,26130612795451),(1917,17555872116399),(1918,16383207119502),(1919,16800081866916),(1920,17555867406990),(1921,49102489),(1922,34418833561),(1923,2364142396675182580260),(1924,34418833624),(1925,26268053304887),(1926,26268053306423),(1927,30106267765),(1928,8743636206105),(1929,31326310597),(1930,2365785726085162713820),(1931,33200091796),(1932,66940575),(1933,8743644348984),(1934,22588494470),(1935,9059939230260928),(1936,49102478),(1937,28494080647),(1938,128660),(1939,24603604110),(1940,48053902),(1941,63292105),(1942,67224265),(1943,2069175407332450659870),(1944,41759897),(1946,15487834337940),(1947,64346803),(1948,32946379498),(1949,30251778201),(1950,16589230019214),(1951,27432923273),(1952,8389372021939914),(1954,59882181),(1955,8811378329098372),(1956,16799273931892),(1957,17555867409038),(1958,34426711227),(1959,13764333998724),(1960,34291178679),(1961,13770376155782),(1962,33612203679),(1963,59089097),(1964,17626474831519),(1965,23450554787932),(1966,53550724),(1967,6908254411589679),(1968,17626465924783),(1970,34418827469),(1971,4294759099380866698),(1973,3500503713500958852),(1974,26267917508127),(1975,41759374),(1976,16383072373902),(1977,7226149638835332),(1978,32939020485),(1979,28507738309),(1980,2254762353580395565220),(1981,33191962760),(1982,16587612308639),(1983,17555862154927),(1984,53565093),(1985,14869359047304),(1986,16383207118025),(1987,16931748933286),(1988,65923812),(1989,17557084275375),(1990,6903672856501586966),(1991,55405747),(1992,8812493056532),(1993,32405564105),(1994,17626476174557),(1995,67224217),(1996,4620674969231262882),(1997,8953353441747136),(1998,17211459460762),(2000,66942642),(2002,6837815878689924),(2003,17624588190377),(2004,17626474837679),(2005,8176613294420616),(2007,104595),(2008,32534260915),(2009,23800393865),(2010,4620673869442281122),(2011,61430955),(2012,4620181425272742063),(2013,12673878489058825),(2014,4511927725485588),(2015,27025822361),(2016,55932564),(2017,17624591612111),(2018,32805857988),(2019,31184733832),(2020,8989219225161350),(2021,10382554892604422),(2022,8460704186473646),(2023,8493755160693931),(2024,9024754724996258),(2025,125603),(2026,15146779488402),(2027,12393708110520397),(2028,27017947271),(2029,67224277),(2030,62214309),(2032,4511930544058388),(2033,3591766269508623),(2034,14317318129744),(2035,32405561025),(2037,32931145365),(2038,17626476174523),(2039,30106267768),(2040,2310108438563418132),(2041,15418168782906),(2042,33737497771),(2043,81550),(2044,8385581939973674),(2045,34139075191),(2046,31721605182),(2048,4294759446740548746),(2049,32140284584),(2050,16386434642598),(2051,67224272),(2052,31871301274),(2053,12116667159079),(2054,17624981915776),(2055,67224145),(2056,1895035233885768201),(2057,64309892),(2058,29581459094),(2059,16655125669525),(2060,64309909),(2061,28639063705),(2062,8495751656227521),(2063,62741675),(2064,15966585571432),(2065,17487963212982),(2068,14321487269511),(2070,6485346005045797),(2072,15415752863784),(2073,14177456166025),(2075,16593392080073),(2076,64046740),(2077,20969114578953),(2078,27690344070),(2079,10351839440555526),(2081,20218434833935),(2082,12674015933009960),(2083,8601641373739154),(2084,16447352950406),(2085,8949633572700735),(2086,10351839440555529),(2087,30254925989),(2088,17555862154929),(2089,16035036089990),(2090,12530342776457),(2091,15828877659785),(2092,33737496202),(2093,15348109232169),(2094,7893273884278830),(2096,16520352408079),(2097,15829951401609),(2099,16036109831814),(2100,17692773679281),(2101,16039740007080),(2102,16039740007049),(2103,3681492463885779519),(2105,16036111405223),(2106,48848043),(2107,2227128405557598311079),(2108,31733932196),(2109,8177090298945577),(2110,31049995914),(2111,56732355),(2113,59091651),(2114,32808217284),(2115,4229349869891593),(2116,55674485),(2117,12661714877489),(2118,16799276025964),(2119,67224148),(2120,32795871289),(2121,17487018132089),(2122,8330919845944),(2123,17694657200315),(2124,27694540431),(2125,104611),(2126,104643),(2128,17616119867520),(2129,27694538377),(2130,8386547795128367),(2131,34290362002),(2133,2310108438563426872),(2134,14043917932164),(2135,984109663875323186975876),(2136,16042560686760),(2137,8743634108990),(2138,59091621),(2139,16524004139688),(2140,6204154116071471),(2141,2227128405556388515493),(2143,8988949989127855),(2144,3912760448536079),(2145,26887659145),(2146,28641955993),(2147,7083486392946823),(2148,48324673),(2149,46170681),(2150,8598479468276289),(2151,6977933679333511),(2152,4512343265421844),(2153,12252776573075),(2154,31602348200),(2155,4438028557263656598),(2156,5851894029505062),(2158,31752735),(2160,16241731885115),(2161,32266293831),(2162,16040144767620),(2163,4602519490029769378),(2164,13273320775538780),(2165,7507624615810182),(2166,23395376773),(2167,32271056024),(2168,7894105629966401),(2169,64072345),(2172,16034633436815),(2173,1164148211437266816518),(2174,4331844943832257678),(2175,4294019060548591274),(2176,64349349),(2178,17623906076800),(2179,27026076295),(2180,59089049),(2181,32405564097),(2183,16524802876047),(2184,32405553817),(2185,9295900658642953),(2186,15829280312975),(2188,31730014915),(2190,26213925441),(2191,7050091122668041),(2192,6204140267003431),(2193,16241730312249),(2194,26268053302831),(2195,21181869609492),(2196,24740186777),(2197,53306539)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27816,get4 s27816 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27816 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f34b2b3869a662c9cfc227a8d651f3da5e3869c4a699456369787ce51e856202547cf6978596158ce1a6998b56158a2011b8c6e23a28e8e5d347bf1f387bd2b3ce762acce6e4e3493f13d95da13d8e86578490f2daa1f5087c00201788660c1821e51e8599237c9a228e8e55227d32e3a19325219c05e71a8d0520bde46042413f04f93891f9dbd21c747cf3a397351efd6ea39c96e11ead2f24a480d64e6470f64594051bac6ea84546fb7cb9e5a04546ef2f7a1811b8d0ce5bd46d35938e8659645fb597a0ba595459f01f9eb9165e1265dd45637c48d9a39544f73a28e8e58444c760397e624f977d119ce8a3a393ed0ead38e3a193850e9c3aa61f83a66ad43ab0eb83aa61843776ae844668543437fc846611898d108cda261119b2d087c6fe4e2405f3f5805e0d8821e65683420dd84c6670a01669684f66958d0e698836208c806a04d8ede86144f75f197ce16544c70d0837613d805d0ddc6fa0d0c21e61580020878fd6656805e0db99c20e89a5a0e69a460d8a1f25f38b7e55e98b20af9a4e1c582ae1bb92b9087c05e0d8800283c821e0d08562131a0160d98376666997a5e48fd647d85963438ab2166d3ea3a193f5165c13610599c602a84e1158c05e087834213dc3623f580b201a81360bb810a0449b5e080840b74a9ee50d0c0d20d042e31139b2d087cfd6017808e02982e20e483a665e9ffa0d8a0f22df957a45e84f662882be158419f02c806a1f940a7029983a0eb9999029c3960e4987d023d82e0e48366612405f000805e0879a5e69898562f786fa0238d0e69580a662c9dfa225a18257f84c60f49a461c39ffa1b896ed029c08e343958a1be806a6979a626568b2a2f797c65f38fd604d82ee02a8a821059bba11584c21029ffa6708e3e2da8c56587905e4128ebe0cb9cea1b484026f88b9a696408f1be884a01a9a625f197ce3f581360bb8876219887a1059a52067808e17e84e202c9bba7fe840a38f93f9023d95a01987221159a5e2ca8bde0b697c65f397c25f28fd604d808e6709ffa2da8e3e315905e3af8f9a40e80a60cb87424378596166859e2738d461ea419f01a81363418bf606784e11bec06a181dca63f5421f01780023f5821e5628d0e18182e223787be5e499961be9dfa83098a11efc8de0008fd6017821e34386060b8958a11397fe6c882321bec06a0bb80aa2a09bba7fe8e3e1ba840a5c1961e1b4d47a8499759102dba65c642df74a8109087c8de00086060178fd604da0f21029792667983a10584560b786d22fd8d066669ffa0878b6238f997a3729dbd1b4d8a21158bde64f8b6a1b4a0850b7cfd604da0f25e48416115999e21d99922c9872201a8bde5e5978e21e88660239ffa067993e38f86ea1be82de2da8c56666905e76f8ebe40e8dc636c8dba56a80a6165859a1eace16347440b83c887a2198fd604d82ee11397fe620806a105840a17e84e22fd80b23419bba7fe9d5638f86ea82c8e065c1961e1d1c3d21c3440b3f5813683c844e5ff841601a88766c3887a219884a0bb80aa0239ffa1318e3e1ba819e1be9b2e1e3879e7a7a1861d184091e3cb3201987426f197091d1c24a18c922a7b946fb02a806a0bb88066719e9e1009f2e1c7891a48a97066ee9ec25c6419f02a88ee240819e76d9e9d1b3c47281f460701783433f59ca601a82e360e844e62042d72d88b6a67a421f0f492fd017c002017821e34382d66569a625f197ce3f581360b88342105ca8209a43436978bde3f584c224399c10b8da6208c9a550b5c8de08782e26678bde5e480023f5805e343841683c81364bf8a8209a82d6243993d0b5cd0e0b542e308780020178d0e1139b225ff8fd683c81362a0826a11582320cd99ee7fe953e1ba9b7108cc60677ea0c1087c05e2128876087995a6979a626948b2a08c9a5a1f087cd08cc21e000805e219887a698884a6569a5e2f7823262c887669487222ca80560b682e26708b6a8218f163e590021d28d1a351893a5579a650b8c002017886621e821e698823217e8b7e6979a625f197ce3f581360559ffa38f82e20d045fb1cc8dad0b8cb3a0b8434309a82ee1e88c9229393060d09bb908cda5e2f797c65f38fd604d808e08c99c1087c05e000887a219887621285fa08788de1b3999a66485aa62846cf11386066cb85aa6c345fb000805e21e886621d884a237821e17e86cd1b4cf2671390123cd8c5639d84f91b3d8a211f887a000999e5e4a0f23f581360bb826a7fe8e3e1ba84fa3cd900a2b2889238682026698b3a32487164e445fb18188761139b0e21280022cc847e024844e0158fd60bb9ffa38f86ea13e8f3a3cd8f9a3b4900a1d280da2b281ca224991a0808126158c7160ab92b9087c8de83c88ca3f581360879792667808e2f7993e08cc90e09a421f237a0f23f58136015844e5ff98025fe9b0e2cc808e67b953e08c8f163e587421ea87be09a953e3c78f7e11c815e04d890e7fe8bda20b8c461ba843a227864e3f386d21b381fa1678985) (ReplayFast.packedGroup 6 0x40292ea0e8999e66884a66638c1a414446f00086f6158850a0c78506332a0e6643870d0c7c6f6158850a06681566ff86f61588506142800206681520c78cca33582fe36b8c322f1846e8618aaa3778372311932511bc3523b587c64ba431f11b86f61588506142800206681520559ba6643a0ea0c788ee33e8876080878e044811600b8d410c7cc322f18aaa4be93260c793451e3c84a3b587ea1fe84165eb979a5fa878e5fd47fb5ea97925f997f21e3c7c21e347eb21283523b58dae2f18c6e3768b661f087f91efc7ea1ef9ab60da99993b7c7b258a4ed75db976a1058d393a0d9a21129a2d385c0be5244c6f31b9b0d066c05e066856237dc50a0c14deb37a9b0a1f1987537ac7b61ee987d066c002017819a1588506142979e8248cd60bf8c32141850a3328dde0bf8bc636b8372653998e1208cc5377caaa4be4ddb2c58b226674daf36b9b2d121cbc634796da31184862c898521f1a021362db1e66583a261e4d3b60e98821129851155cd3a65c855663a4d3b154856a63f4c47653993e12198a11efc7be1fa4c333119b210eccc32666983a0ec997930ccc320e6839e61f4c336ad83a26184b2b6cc9a2612598c9286da1a663844a6bd47bf0e1837265e419b066805e01f87be1429bfd1efc19a01f815a04b9ca601780021ef850e0ed8c0a58e47bf017852f01f85026ff44a766898a2129998d0b7c0aa01b82dd0d4cd3a4d7434f5068d6d009c34e0d4802683e44233959fda7fa43a76e99fea397419b000805e0668d020e987be1158502141a13a84d979e2ca8e366439f5230c8d1e37187f62f18a1a028806a1da815a0448036047879e3628c6e36b8b161c88b661fc99a26538bde315905e4168ebe40e8f2a0ce8d1a108852e1539971371d90e5e0835930cc4b670f8a1b24f8c322868bc72f199ed36bd99a1129a25362db2e66787f267b4d7774f9c5d34ecc32286c3720e298391efc3a6000805e158850a0668d025e7a13684e8d3a347870e643834e3028a1a1ef806a1da8d420424d470a89e2e7ca4d43611890e7e847bf5e7990e0d39ba64b787be35082ae53b4d4339787be2898a4a37f82ae0a8a02e53d8c1e8704d1f34798cd34ec50a5e79c7676396323bd849217e4d1f628844a62b4d176149886125982930cd99a61f836e67a449330c849267c848268b4c336869afa12299dd237c8de2a7990e3988996719490f3598b5d1fad9ea64f839e6744493127849266f47bf6bc99de0e298710e9c05e00083a6141a0ea1ef80010e9c1360e996aa1b6df5214ae0b239743a70669ca601a807a5e79f6e143a0ea2b996aa4239fda0d79ef618f8411066ccfa0e99b3e6c8999e0669a2a2f9852a14285065e7a0a667b86da63382fa86046db5e785066c89b3e30c9c7676382763bd86726bd8aaa38f91a914ada2a2f98cfa6c898065ff852a11585025e78d1667b890e633889686099620da98826ae806a04487ea20286da6f689c1243c45670f98826bd836e0268e3e2434d17140a0ce62e96a914ac50e0f399ee1229639066c3a66678cfa6c89b3e04d9ca65e7806a620837614285064059f6e83a91ba67b8bda066836e86098cd0e9ccfa0e9852a0dd850a141979e311870e5ab9da28399c763028cc72aa932532bca220a8452b14a8506328e0ea1efdba61c3419b591819a22d89ba6e3452b0e98e5e30787bd0e9ccfa14a8bbe2ed8bae84d83a5302cca267c99be12598a50e9c3a65629d765aa85065e78c3217e835632b8bc50e9ca4a2908a2e2898c0a0e9452b84d9e262908cfa562870e8738e0638097b60dd85066438c328398c4631b88be2f1885614a95f223593b1328cca2764848a6344caf328848a11299a1328da2e12898ad31bd9921129a1d311da22112999530cd79e2908a26524812e06688b626ea0292f1d93e11299bd2e6df6e2cac5065aa405f1bd805e0008b2a6974ab313d8e8a37648672d98b991bfc36e61546f71c585630dd800114ad70e3a1971513cc4f20d9837e66644f364f839667a413f1c58375017c05e000871604f43ab32595a280343a704d82ee10ea13a6d542c309d9629087d33a0b0405f000821e01742337699f31087c7163638375017c716000805e13c852a08c8c820879f2e29d972a04585620009f020e9421f08796390ddc4660ea42337c086fe31f8c8221982321bd83760ee845a58e8a767679fb603f931e4c693165f4932d1bdc6f6680486731f8c8250246ff331a00e1bf83a914ac71614a446f1c38001116c46e62b845a629446f118846d1bad82a11898510e9c64a0e9837608c86f637295e1158cb72503452b00086fe13dcab24e444f301780021c584f27cb856219284f229d9d9e7ed9f2e158811631084f634580a623e87ce34d86ea57395d657295e214a95d11f3df2e29d823e156829a06d87cd158cfd652284f229d9d9e7cb8fd613d8d1623e856279f840d1f3dfb67ea45633018b8232b44f7331a00d13ccfd652296a9087c3aa13c84f5017c86608780020178562)) (q (ReplayFast.packedGroup 6 0x2029285214caa6282482f50880ee527480b184938d1faca6619f47e74ce9b7d1e3c4c27fb457315c955259e47474e4859716592b915cc86215c44cb1329e411c7d6c67d2457315c95091bdc6a268e46eb0b192d9160cf4616046e349f82c64ac46d30b1956d17ec2c64b445cf1b185ee14d459b241919232d9589165c6ba4d545333798d7e173917114ac45a03f44f32748d4a2998949137dd0e116449329d9b7e2668ab5116ca6638944234a883cf0b192d50d7c8c222f89922888ab50d0d3aa03592a104fd68649c40cb2998d4a27490a1023cc3e03f40030008027009813e0d08cbe0f380ca02384b602f96aa643835e2b48b8a33b8cbe12d8e160aa8c6a30e43cf032802604f808e12d80be0d08cbe33b850a88a96322b48ae62e28c3a35c81a6068821a73d434302380ca04f84b602f802616590060d7990e04b852908cc01a01ea08d088cdea14c40cb023822203282320f290b60d088de5aa4343032808e08882320f2a0aa0098ec202c86f617e89460d0901620b81090d0c0b20f2a0a642d878e2ca8c460e7a14908cc08e03282220d0a0ae2e0a0aa009990e08c43430dd80ca1d1808d032c222032808e0d088de1c3423308c85f90d5cad21f94343032822202382ea0098b825e9835600c834232f85110d0e0061c383421fa83760298b4e5f64343202960d032c0ca13c834202380ca0f183ce0d8822200986d2165990e6e98c361088d162caa14a37284910d0c0ca0098cbe16640cb08880265dc80ca0d0889d032c22200997720238b821668cb232e837622786ea116871e189835e0328d522059ebe1f093a23a193a9116c45a6964223137808e08884ba52182ea00986e214096aa3719fa2309979d1b8c6e2137c08e08884ba52182ea14184fe13780b2371859520bc62a1c444df08884fe14184de0098c367ee888621f88165838d8a37a8cc5088c4de115808e009892e1c59fba24f80a620b8aaa02c806a78e885227f86e25aa8bb63d898ba344810206799da0888a4a3514aab75097c524bc37602382ea166870e3209f165218e627e88a267d3871b265871920bd7f65f383965e6480b7ee80a5137c02620b8cb2338880a2cd808e1c38c6e137482f2028026737808d0aec2ba4fa480b0dd808e0f38ca11f9cae630e478f66898a2125994d124c84a2218bae6c498c61259a1d118c05a588445b632846268942335dc8341023c02602384921668c8231f845a08c8c265024233124808e1668c7e320845a0098cba00e91a231c8bee08c445b124808e1668c820098cbe5dc845914cdb1e61e87c26c1449316580265aa808e32f87150c6d23239c9221023c026023831a6e99cc50c6c5960c6808e0098bfa2e6408f00994b204f808e14c84921b446ff007804207a408f02384fe1b8853302384f31428375023c7ea14c808e01a878e0dd80261f984d613c808e82d8af27369dba2028b7a1bf892e5de97c660288c2513480b7368bd22028b7501bc06e20b45331e3802614c9d6a2b9926114cc5320d4440b05484091e3c3761e3808e135806a1f9870e2aa9d7a3874aab1e384d6116c45a227478f00983763388cee141835283d84922aa91c617e806a56292523988c2626589b65e798e204446ff6959a4a67944f313c99c28059a59023c6fe02399c1091c0b2091862a0948101108c78e1084cc75c98e865c844df13788dd0d0c34275c4c4702c8c4678e40a7029995a61583a26964ca30f5871d1bac6ea6154c6f87c94860ba9251311c62a82a4c1b633844662b4c0b11c9b7254f4bb75aa8c8258e4baf1f0990a5bc4b8702b90711fed1f66f48b75116c45a85c47eb4be8e864c046ff02386fe656478f2e1953210b46f742d990e82a45630bf84a514ad8da7638f8d133cd2a6f782a1129dba614a448758c9d8e636446f01a8851106cefa6ac431f01e84190b7da166ae844a65e4027009859a000419b066a1b2674419b066836e3db9979066d83a0da9861009c2de0ba819a009890288c86f61588506142800211b8d022e090b65e988161d4831d11bc19a009890200082de0baa2321bd8562141850a2ed8bae839831f7da870d0b7c19a1bd856214281566ff819a1bd8562141800205482de6198ca10b7c19a009890288c86f6158850614280020548c320c78dae11b82de12984862f144a7009819a1bd800215885062408cc630c42df38a94660b787822aa87be47044873118372377446f0668bc60c78dae2d98dda00989023408c3288c879e1bd856214181522058ed60d4886a1d48b9e4109c4e406848611b903e31c81a600e9d76768446f00086f6158850a251431f06680261bd8cca6d78bb6240800288c8562141831e494870d0c7c03a30290f1009c6f6158850a06681566ff819a1bd8562142831e141846e129a0ea009997616c8711129c152000815614288521418ed636b84a63358b825e984ce30c83567638d1e1f1878e4c5939a05a92bd1e3c83681444a736b8506142884a34088ee21d8e1631b96f21f08f92) (ReplayFast.packedGroup 6 0x61b46777839989195e01664f42e366682e26964297179860e59d414700889b226980ba0a5814601246530548156166c0221f941bb3b281b9154c69a44d445f2bc908d0d3cc1e5ae43272b58af60d3400f003958d007c20200791150aaca5e2778531007c45e442801e0aa8d160c981de0708df27c880fd117c20200782aa09b82822a98b060b98ae20bc832674f8d6e3aba0190c9c01e0b490d50aace8e007c2ee0bc801e01082aa11791a619e832648291e2195925d117e1ba497432736982ea0bc821a17642ab007875601082020b982f27e9855a18f87560aa82c611742ab78c90e109bce0619d401f080801e44540430809115007c26e44e82aa458801e0808042154916e88483267cb455314d91b1010d13a09b80420b185527cb90d5154ccfe15440430b18041154e212117e1ba461404344e82025f590d5007c0420078fbe567845e30f8cfe0808ea9117c0420078fbe567827629d82027eaa2120c9ccfe3aa42ab08082ee0bc86660aa92324849d5e1a191f276391b50aac2ee0bc866608082aa47e86ae1ae91d276391990aac2ee0bc86661a886961a2919676391c909bd13a0bb82e63f58a762c18ae209b89fa27a8d6e1bfa07109bcafe2b88ab6784887e69d42032c182e6010801e2b882f2080826e7ed959e35b856509bc2020c98b060b98ae20bc87063588559080c2ee0bc8afe0b98ae22e2845e0aa820209b9a8265c844a70ea1c1117c2ee2e282e65af82ee0b98fd62b88afe30e886e30b97b20bc86662c18cda3a69c8e384a07277f829a7e3941a092857a01b43272bf82ee0b98ae23f5a03a30b42ab0bb82f2199910909bc2020bb82f219982e6010801e19494ce6638706157803e5679911080c2ee0b9804200782f2684994e154855e68598ee1c19a825678b89060cad27e64047289936d00fcb8a6c0403337e826e798402300c8022841914100cc032008872e6118aa61cc4033008a0fe2668a7e2be8b023249d7a3849ea9008e13a0088afa2b7919230b859a363402308087360aa922645088ee008922e487921a3528a5a4858032083903e81b90fa3ab8c420c940330aa922a008c02243e803200890fa23b914229782aa4898b022b78d5e080872e2be8c2a3ad926a4928c9a48f89de86e9b626da88562ab91ae4098b2a0608fb649b8e3245f40334508bee88e402323b9126454914245789de29782aa48982021cd845e562a06e2328aae4079d4623d802235382aa489914229789de56288ca2ab90263ed902274894465818032296920614f91dd00cd20214f91d5008d1420aa9226008804600f80324938caa296923523dc69e640445f454915e0aa82023108e4231f8d4e0c9c8ee45082aa4898b022b78d5e080872e6d883266d991e623d97bd0c9c72e0aa92262c08ade3579b62115914229788566da97723c39a3e117832645a48ef4548b0a43e82aa23b84ee44748ef080915223ba2328448f0f0aa92262c08ade3578f2e3c39a7d3cbceae33991a10aac2aa4544c9b32692690aac02200f815a08088ee2a0958a88c82aa32d87153c6da5e1bc9ab93c3ccee32f95891ccd85a43a42ab080872e1cc9b9e32f82a92c2c20223b8c86562418300880462c281827b74efb7ec8ef9209c07e70c88265d04f0b09d87a60809d85272c9ca29585313c1c5d674d4f0327485313bec1561024ef75458ea50a9c2a63a94ed70da99e9390de3e3ab4e2b30f887638848670e18865389e0ea3f54e1705091ba6f08a4d322cfd604da0ea10ea0b23229ea1022cc020224a7b29e9c612f2cbca4fa4ddf295867d14dc9e614d4ddb0a0867114dc61214d47d31f493651d6c75a74f4dcb6d79e9d371c55a72c823d362c0fa3de4d8303c997d1aac6aa54e86aa58b86be59a439b66e9ada0e69899354cf064fd400f0039569351d3ba4b3475b077875a7ec9bb9168dcb21684d433a98001345dfa681c4d130b29471331cb8a6ce46ab1aa951e1ac96251aac6aa7974cbb2748e4132cc0ee50b482f20b94c5328cd7e3798e6e352a1d27724c9721d8b5d324ca7e6e3902e76b4c731518559273d772223476b42095951bdcdbe6b144cb26b84ca51a45971bd8595091c632091419f0f4819d01dc0761da411b141811916ac8ce27340cb39b80c913cce6e13c43af0eb85a931bcb168224c477bf8d8111bc3ca11b4bff12d8e15285c8862854bef2c29ef92edc38a5164baf556993d014c38a014418306582020604b9b3839f39009c02669a4b8b39a8025236c8da4dd4b835538a4d20cca8220c4b770b392d12bccc922bc82011c6ca8273c8bfd046cc827628e9a3209f160468c922898719284ca123209d89158c1361584b2b32581964d34af3325990d0acc6be0ac49cf1cf8a62273485f20a877e2338ffe3ee885d250ca6a25049cf1df9069250c73e2738d5a7ad89412aac8fa803494b2788531251ce8a108493f39d8e8a5314573550857124bce6e8684863218810d237cc1e55a46d31b49499227c9d603f486302b80b66f2480b))) (q (q (ReplayFast.packedGroup 6 0x3fb465b0f38fbd169ca760238ea2641a0290f3c01e04941ab3ef9116049408f241808e16983ce1d993924e38d7e2ac87ea06a43cf1d986d62ac890624f8de60f38fbe30f865a07080fe2718fa50f3cafe0f381a92bfc93e06a8906788808d24fc7661b58ab206a89064ff861a2bf8fbe30f81c203f8d4a0599fc27459ff642a9d1224f4aff1d986ea06ac5a61d981aa1d985a62bf89064a992a26398fbe30f81c213c80fd2bfc76606a928503dc0f601a80492aad27206994fe3a298d5294c0ce0124a1733aa00d02fe13202f49ef88f9285261c662553493f03f85aa2f0937123ccd6608f48e35e497fe11397c51ffd7ba5ff844a5e4464b08f85ba159449346e8986800433b2a588fa0ce84920508a7646e826a2679f9d124c49226488fa733449323e88ba2888ab623e88c21ff8e6a27e89ea3109baa124851a19248af5a693fd192caa6108813e0b1861a19247ff23e8f3a22e473b500943624f8cb1192c0fe32e92d9124c8fa124435f4e38ca24e4433b23e8c860ce835d101c67a60f438f620985611398390cec8fa13084ae3cda2120ce9fce1018362192838d101cc8612b8f3629d873a37287fe23ea21206584c205082ee2388bb22ee84061e888f222b88b66fd873218f48f329d8a467a048e329d88fa0bba1aa10e82822388d723d18afd238c51a2a992ee4b992aa4c08e7e4c147ff2a5a06e23c8a362908a46721473b0ce88fa8848c8612b8f3606584c206481423429f7229490a63a88f6210383810cec8fa8848c8612b8f3606584c206481420ce8d0a7dc90a63a88f6210390320e0d2e649d82c64aa433b1ce8c862248aa6372833a0e0844e0d98f6e6209b3e026953e0158f223b68fde03888e21e787ba21289ed0e0c33a1ce88fa2858c8612b8dca2249a62615836e11587fe2f79a5d0cecc8612b8f36372873a23ea212115889238f983665a809a2da8aaa3a88cda6598bde31687fe41783620e08ebe6559d4a0ce4e3f3218f36372873a115889260e998e668837a54f87fe3c98bde404999e2b28cda38f99a9372c8fa884806a37287d53dbc8fa285473b3cd84ae130873a67a993e67088fa11399ee285ccda803473b29d88fa32184ae3cd819613081920508aa60bb8b923429f724298e6a0a08f621039032749873a28587b657b94d53d8cbfa23ea2123d89ea62d29b5e30e4f630a08a760bb8afe1f5473b2e4840e40c9d26285873a1ed8afe57a4a1728599e13d1c7928584f3b2889f853cdcc865a59f0124bcb4e24b4dcf2f9812237340bf04b80be0124f2f202860a4a84f0f2ce9c9d3c1c9523594efb65498f215d9a3d3b5caa26724ecb6118d6538acda61764d3766d9b6615d9929236c8da4e14c071cb9d6d2d0c4ae7fb4b1f0779db116aca6673f418f06385aa3f28e1a54b46df2978d7e74086de78d4aef34da1e64e04adf30184392a3daf668684466934987301843524bcb4234246cb2e386891aecb8a60645c72c785c5184cb1e1f08bb516bcade341416321fa00d025c0ca02580ca4fa8eaa4e293fa4fd97d635f929e18693f64f29fb63ef85ae03f40cb4fa914a4fe8d524fd81624a78e2a03280fd058d3ea4fd816230f80fe35f87e9058d3ea24b88fe4e993f635f914a29d88ca23a93d208e92d21ae936a3d081c21848876058461303f86127f0416323f93a61df8de6452823a4b486ca4ca93f6279a09e8428d366e485ce058934a2bb92fd1aec9e61ae97de261492f4fa93f645293be03b823a4b440cb0328a6679a81c224b498735f8a8e4fa80ee07c925a4ef90c223aa1c626144d72e29ac508ac06a01e988208a991910cc43213549772998d5a1a88de625d4e8f0a79b79390ddb64b440cb0329349102c15610240cb17b80c938ae1e661181de1d68e2a64b44435ee97c611097910b8c87e0b84d1320589023ad45270f783ee0fa83ba17782e618c857a1898c026fa893a3908e8e30a882680c9d823b58a7e02289c62099b76760a0320708e6a85a82f63b285263538d113b5db366229a6667d9afe6c59b4211a9c09344d45252e4527149858234494b9160d33e353858241f4ecb63e8d4e5ed9e913a3da426a29a8e61799ce6a5846211a9a7a3e44e4385a800138cc07a0a69c927a343430d09301384c136105979d37ec3828264d8f2e29b45345c29e50a4cab6c899961139a55326dba65418c6610d40230088ef9324c0223c14c2b00897391d6c0221d6418b00881891c7c0221c7411b0088119102c02210247a300887a1087c0220874bef00890892cac02264e423b00882392c3c0224ce4b0b0089a852c1c02276b428700882852c0c0228574aff0089cd11d8c0221d84afb0089981049c0220494af30089ed52b7c02287348f7008a1d5084c02208448ef0089665208c02220847e70089ee51cdc02274a47330089d351cbc02276946ff0089d751abc0226ee469b0089bbd1a2c0222c3404b00880491a1cae23e0467b19e839e816467b64f838665e46776ad8ed6666439b0e686760e783a2) (ReplayFast.packedGroup 6 0x7f782ae1879271031c50687780c614182a61c1934a0be85e665e417f1e5819222e411f047817e2b884fe7ee87b219d80c6141870630d865208587be818417f237811e1418c2e2fc8dda0319c6e1398c3657784fe7ee86761c1887e70f817e30f92ca77f48df04785062fe8c2d05fc68630d865205f47b304784fe14190065e2467714184fe04787060808c36031887e88482a62219846102802a577867655d8c7119ed00673646773b089b2095411f25084fe141811e4bf446f82c8a4d112c9a62678936294441b264899a033418b0a0a12e293411f062821604784ae03184fe1418706112867a19d9dba106444b0bb84062f48266252418b04780c61c1818a1f581990ecc7fa729418b085811e1c184ae13f9ca61fe83b1047c5062418c3203184fe1c1811e062844a0ec819a045880619e8dad112c7060318c32047818a3478a1a0ab85067b792d1062c4fe141812e70f819a11287fa09581d20808af20629bb6246444b81890ee194411f1c180c613f850624588920479eba70f81961fe817f066a061047d79e1c180c613f9fee047a06278e8199047c7060b780c614184561fe815a047817e11b9a1a112998d11bdfee11b98a20ab88dd11bc44a62b836b0ab92d105fdaf6633999e67b82ae0da858e028817e0ca40c7141870612a84ba12d80c6085846e27e87b21fe815a04ea1fa5b58a6f0ae8c3127ec21612d8506252446f08584b6141846e252dfee877446f1ec84ba11b87062528fae75b82ea1029ade0d18d6637147b311b821613f85061c1a2520baa1de01f87b1252c2ea27e446f08585063a943b37fba061085c50624140c71418c36141900672e84b613f9fba1418706085846e0ec80c6241a061031c87e11b870613f9fba22284aa0ba80c60959be62638e320a6840a07491ea0d19596371446f7d9894a11b49fb7d980b210249b32d39de5252c7060ba850630d82678838409031dbe60998fae7c189b2031421779482be0858359250c4fe0c149072a989051eac5a61ea89fa252870630d82de7298a76020807a3888f42250494b1c49fb627e85a615e894a28483ab0ea8511284ce623d78e5d27ec5a630d8fd6729813629d808201e87323888f4210e8af635a89876f78565250c9425ed494b1698aa603249432bd8d6a77f47ab1698aa61ea89073a780c91f2c23662047ab1778711169cea21c4833b023a2162f8857a2419fce8888ea21bea00e23285a646280fe250894a3058cee337833a177871a70493ad0cec0fe4628b960ce8d4a625433b03f80d61ea928e0ce882a1df8a621f2494b0238ea22f889061699fce888a21615e86fa462a00e23280fe250894a3529b41252c94a25dcc1e4e5494b307928e0359de9250c9222a992764ba92f24bb92aa1cf8a6207c80ee307877e20a893f1f28db215f49078858d651bdc6f636f9ab636e9ac1217d1ba7fa9cc210b485b8909a4d204c08261147fb01a807a09547eb3bf8ada6db476b4518e251d9d46276382762c19daa005876919cce9a0a08e067d0947619ca14e00d8c991cec0aa3f947330a8807a72946135e79e3902fc2ea02f423301f8231109c05a18443870e18425117c2ee117471b2998ca11b6c506284469f34c898516ec5ba34b466b3ec873116fc2f234a868915fca8a217453319a8719148c4021fe44f332086d9121c4b6121433b03f928e1cf928904fc33a847833a04f82c60ce808e04f919e4b092d635f96a504fd19e7cb808e2a9813d0dfc33a4679f2e1088e760ce8a76767919e7cb808e2a98d7e04f861a0b192c24afa156847433b148833a0df865a0a08a7613c8e6a0238aa614c86a203b82a201ea15a069816a630453379584f2148833a023814e0df865a0a08a762a5853227a941a38295260799ca514cca6a053828229d8e362a59382359980e2939afe38289861a79f027bb99a61599b166a7807a54d95be85694f9148c37e196828213c8e6a0238aa616f80ee35f85227959d0a86281c21829fe25558a6a252452316f84f21488a623c0452316f8aa639a84f203b837e196860a3798a6a353912a14c90aa27189e637686663d2941638285225a2857d16fc65a10885be1a8837e0a084f239a808e7959d0a86281c203f8a6a1d945bf13c865a1fa879e39a808e250957e862842105ad3d64b5816a4cb437f196837e1b5859613ca166108437f13c8e361b5808e8849e5633c88fa3398cfe862865a0df85be15c8d661b4d2966bf45bf18ba1910dfe1968629eee1b5837e18ea1910dfc9fa4a58d666b08d662a59b366d09a666c5980e21686e616f99f60df9dc64c044f3023873a39a86d28849e5633f865a3599eee03f84f2070a19913cc4f225d956d1b4c65a023873a03f8e6a1b494123798f551b4c08e1ce80fe1a894a21b4473b7c9808e39a865a862873a29b8c3e241893e3338cfe1a5a0de86495120a0881287f473b38d873a1a7893f1b4890614d9411241c6d21828aa61a882c65948ded1cecaa61ce82c653d47eb79593a91d9cde6)) (q (ReplayFast.packedGroup 6 0x9184e216c8359091c57a7778a7613090327d89d8e570a061065c7d6062419326182a1062d4b27d79c9664c85661519d8e018871504ec712031c00e1c240bb36a9f0e2e3406306280ba31e806102ecd66062406300380ba06284425ec80622d19c8e7c49c92725406300380ba0318ce67f28cda0628b4674c84425ec8a2a2928e3264c884a2218c2225885be529a04204e99a2664806217140c700380ba0628c362219e722fc80c611097b238c81924b28e22877419330d888603189624b2418b003870a064890602e819230d818a18ca1dd062c00e02e887e7f28156054886e221819219e801e03184425ec818a877862a879840a168802a2c085665bf819608bcdea4ba4193003870a00380ba336819204e819781084425ec80a680582462eb413b0d8a042029a01604e9e39064cea2003819276a86663768f4234c9b6e5708626818419317780ba3a68ea206486321899fde7f99ff63538faa1fb9afd064cc16818a1e6061c5de15e80fe4c0871a4c1413b02c8bad031c88a30d40bb0038fd500dc4ca0a2400f00d80c61c182a6065822e003813a3a680ba7fb9b7e26689ba0618c320649eba2f2806a66b41936df89ba09d8a8220d8d7239382b5061cc361a1865102eca9a02e818630d86862a088360559dfa22e8e4e267879638c87e5061ca1a0da8d1d02ec5122a6812e71d8e1e63680ba5e787961048a8220d8d722dc91fe39487fe1f6888d04ec31e061800e099822e06582a600d80c61c1851233a8cd20b78a1a532832a22f9d1e064813a1fe81590cac12e38798da0664187099822e065803603187067fb9db676381860c7851251b848633a8a1a06695910c7c50a0cb400f0a98cfe3a9832a0318cfe08b81960a980361c18e6a1b583860ec831e32383ce0548c362868d1e0ab800d0f3c38614483ce21f87fe14c829a09e801e2caa1dd0f3c15a1fea1dd0c7ce6626d9bb27b888c60c781590ecce1e22a8e663eba1dd0e1dfee6df88aa26f8e650caca2629282a20f38a4233f826608b81960a980361c1832a393838604b815287e438737f8a4a28982a201e815a21f9cca0b7a12287782bb2929d3e359426708b81960a980c63ec9daa37695163d08a42383812609982ba0caccfe3a942bb22e88be1e48cd2327426704b8ea63348cfe800422f031a0ea1d981360319bc20658a9a46ea0ea0a0941a0bf82a61c1849233f822e58d9c76387a1da5e78e122a09be63fc422f59fa1f9065c0c60998e9a14482a608b82fe83a8196582899626f829e3dc832908bc0c608b82663a682a600d87060ae8a1a34782ae39083290d3c91629b42bb57795167239dfd099c2a600d80c61c182ba0cb8cfe142822e7fb834e0bb91ba83a9f6e2b583861fe83b20738a82099877227343877dba0627f794c25b2434f0b7834e064422f08b9409064ca1a7fb8d1e064a0610d3ca1a76d81a6347816a0ab860e4aa432f0a98ea50cac32a50289490cac22e25242bb0a98cea3a942a73a8890508bc1a600e8651080c20210241973999d6e7fa403737d8035047dfee1949eb900dc7060c183e208b986206583060f8870600d94b208b9852212811e0f883b66128b660d8988261c8b1616384820cb8f264039c32720988908bc2a61c181960c1803621294b204783b608b9aba6aa99d21209c0a4069aae3c988764039f766ac422f06587060c18036212811e0ed836208d822e3009426678422f08d884a026822e30086d66ba858e0e18f1e70c8f666c58dc218842a71c181960c18036212811e0ed9a1666f9a1a02683863c58c023e596f2687422f1f096f20169ad5047c3b60f883e60d89af261f9a261b59ab667a8236163809a120832a01f8f163c78f963d98c0270b9c321889b0a2c49b360168d561d2403752c83060ed83e20f98362065870600d822e04782a66aa823661c42a780c82a66749ab66189a161209c0a3009aad0a9c23661f988a61298522c68dc21638b66120832e3c9900e219411f1f29ab900dc3060f881960b9870600d825604799866fa807e5e79eba1ab88220a88a760ae411f7d783060ed8706172803606599861528ada70a40370c183b60f8870680c808600d85ca52d81b67c18c027e281e900dc19600d87ea199403780c82a60c183b606580c672c80363a7972e87090c635396cd00dc0860b980367ae882100dc0c60c182a60f8870639a803653a86aa54080860a7829a20b9c2a8849be67389d5500dc30602183e21c19eba056803604e811e2a59c2a85a9ce207a9be63a3411f031811e62a9c29047c11e5b59aed0a9c07e0a99eba7fb42a72a981963bd807e0c1815a00d8aa60ed83e20f98196031870670c9c2a3008ada15282ba70982562a982ba07482a50aed49650c42a71728aa607a912e7d590c62f298de4d29a920d3421725a896d065c0c606540176e380162c341977db8ad670a411f23282ba64d8bc9031c11e23280c6065850608582ba4528651065c1961e982be2919d95031c21613f85064bf89420314193) (ReplayFast.packedGroup 6 0x5e7a07a74b42072d582de7cb9105066cb8a88240f714186b5037c4a6334819a33fa21214480f684d82061cb80de2928e59081d79e84d9db61408ae6380835a39689b631aa07a13981361f581131cd9ef5037c4a6334819a33fa21214480f684d82065e79db638d8cf6140830a0ec822611597b61cb8c3236b8e5a29086fe31da07a34784e671e84862258aca41790663b48ef20448d3a1f180921e28006037411301a811227f8d7620342070a08b9a30140f706684a633fa2121448cd20ec80f609b853103dc01e2a084a60668cfe884851214083b214180f620e8e024998e5a268971a0a692f503dc19a1298cfe88485120ec80f600a840903dc5020c297b61ff872e05481562a78cfe33d804a081854603d855627f881d155c1561dc89f26b440f701280f62e189f21dc45470118e5914cd1ee301451312985063ab44a7129819a7cb85060dd44ff6d19b2a6c698d64d8988d129c502141863a0a59ac5110c876211441b6d18cc66c699fa702988d0ecc506140863a066844233a84d633b8cea5d4419b141850244186460668cea33ba00e135419b14084a612b84b206685060c283b233f84d633f808e729807a7ed88f10ecc4a60bb830a04d84fe34083b2205841a0239ca601e9ae223c441b58a8eae0af9d5a26fa0b239643b30ec8882023841913fc116184808e2408a82106419b1408cf63388cca33e84a612b84aa0c29ab21359aba6749abe62d808e2f78612066a181129c30a0b744930b481f9121ce826cf44836fd8b81117cb4258a445b38186623ab96aa882444314185020a5441b0b7813658a82be2c380822239e426fd43b36fe808272982dd0a5c296180860a17895b10a5c29657885ee56943ab35f8a5639e8dd10e2d9ba652838a610438f6cb943a6c3438704d84a5060daca0e181820589aca1ea83aa0ec806a020807a0e38e2215e83cf7cb9e5a0d043ab6b29fb615e8a1206083aa335a00d0ecc1820588605060c3b26b2818270a9ba229c808e05891821588a127ed9e122af8a1a774857a85b8d1e5378dad0ecc18270a81623f5845e4f641837b288ea2b89ba229c808e71681626b291822a787161588a127ed9e12774818215e898a265899a12e87e2045841a0ec8dae28694de34743b37ed857a01f96621f9438785a807e0dac57a6ff43570d09de9058c16206241ff15581fd0cec6e6699432f22b93c5099c2c6046c11a4a192a23a283564a9826643598e678c927e3c29b7e17d8d8603f89be2998d4a52a89f607092823efa17d046c3564a982660469272491929d046c3564a9811a4a69aca4a8833a4a7411b0d592a6099811a541929d046c3564a982664a0832e03f811a4a7432f4a8832e2778df229783564a98266248845a352909e42b951a40a8ff62ab9dd6232884e4a386da4a743570e192860d5929a4a88d4e78d85de04e43570e192860da929d099c2664a983564a1838707e929a0df929d0d5c3564a692a2169929d0dac12a0238ea24a3818a3079b450d5d2a209992a604a927a0d5909e751a24a7b6927e76392710d5cd4e448426709992a20d59286460929a763927e2ea87664a04357099927a1b58f2e78c927e18f868e6aa426749e826613a84ee4a19c124a7426749c83560da928600382660e19e9a2658fc10e1c00e49e92821ac92a20cb9b01099c36a09992850dac6d658a86d61458e961468aaa4a8435749c927a0d592821ac9a4d0d5d27249e8e0663992860d586be49f9ea280f95150d5d2a20cb9a723a6929d0cbce864a785a64a642ab78c962907ec1fa0aa92a10cac9ca03f41fb76d81f90c7c0aa01241fb0b382aa4b5418f4df89da4dd412b2b3803700d8e6a38d870e3549e5a3f0808e29d865a7e185a627189ea4f092d64f592a24ea80fe29a8c1e1cf81f2063892238e857d00dce6a38d9f2e1c34033456832e446803600c862a04e40330c7835603f832a4598e7a27780321c9910207e86c6283907a04a43570ca916635f831e39e89de0cb911a00d80322a189261c9a03644081fa3b890ca0739e16443432f00c82ce0c7432b00c831e0ca82ce446432b0ca910e0c7915a00d8032249872a2978e86546909e44b9d610cac672453403700c831e0b290d900cd0e6456831e2a989de0ca803644384ca459991600c432b0c79d8e44082762a190d2249872643d9e623c290da03f906e41e909500dc31e27780364598e7a00c40371079d8e44086a6115803668640330c789261c99d8e44080320ca90d900cdd8e4409e0600c910d0cac1f62a18d921b08e727c69e190c7d15a44f90d20c7832a86e91190cad13e45685a6453431f08e90e507acab658a41073008a1e01f892a24d899e269898a07a830604193e20fb88190a2c23e06d8559099c00e000418b04e818a1c18c3633ba00e00042471528565065c07a7d7959d062c01e062807a52c9ca61c58126018418b0628bfa52c9c9630e8b46064819604e818a7318bfa30e8b4671f857a2cd8c3672583565dc94b2777871632d979e)))) (q (q (q (ReplayFast.packedGroup 6 0x17f8d4a1c6917621583a9011d11603780fe29f81e607581de202962a03393560448eae01141133819b8e0519fed033cd4e0339385037c1c20dd8d4a0598ba641f80de046962a6e19d8e4cd40df07093864e283767de93360599d1642a920e4d58ba64088ffa3d48d4a297a24e16a92e64e49f7e098818d033cbaa78d93360aa9391011c11a4e1962a50f97864e4402f14b804633a80ba141850200b863a0a582dd00bc5060cb80ba0118cea03d8cf636b8cfe30c850233480ce139845e1f19c3e04b8a1a00b9db608280de04481be81e82062608e2a34c823208b40f703d866506fd4565e741131418a4a0a08d9e08140df00781de1cd90560d492e9033c02e007804633a80ba33f8c323348e6a0cb850612d8d1e2869db60379f5e033807a2109b820ab982635188d24b140cf0379f5e00b85060cb80ba0118cea00784b676d8a1a0d28cd206f8112033866608189821bf8d662d49845081c596825874506fc23e07f9c0203dc45a37640df00b801e0d18409011c0de62e80f60118cee32f8ce20cb850606f884a22196aa6ce947e62399aa6d39b1a6ca805617141bf06f80de62e80f60cb85067d796aa30e9c96530a01a1529bde80441bf03798ba03d802e0118cee32f8ce202e832e14185022b88b123098b462d296aa5e79b3a80681be03385b204b87363be8d366238b2e6d341bf205839a4c840df03d850614080dd011c0f6141850201180df0378ada2d18205011c1be00b850270f9e5203d8046338832e1419b821bd81de35941bf03d802e082804601a801e08f8b4607f8d2a06f979e7d786ae3249c0106fcb4622288862588d5d011c50270f80f632f80ba00b832e141824a01198ba03396aa850411302e8566033c5b2139404703d8cbe03780462b68c262d19ba603340f70cb80ba06640cf7d7838102ec02e089832e14185020bb84b212b84aa04d80ba03d811233d8cfa0e1804608296aa1ae803e13f8b3e02090be03386ae1cd804a0a4821e06f853a120421f54a95b9033e18e0338b7a858411303d80ba04d84aa12c832e1418456044821e0948d0211096aa106425304d832e0b0811108bc20a7bd82a26f785d9087c4b20b0990d044c0ba04d84aa12b84b20bb802e03780462b597b675b89b6867811103dc02e12c8cea0e180460828ce202e84aa12b80f672988120bb813600b84b212b84aa02e8ce233a8386011820a03d979e1cd8cee0cb850614087762059bf22d196aa34d822e0be838903ddcc60a081360bb8c26055866a1128daa4448b8e19889aa72440bb12a84b200b850203d821e3389cc630988860a083b219a984609480b9087c4d600b850212a84b203d835a61182520879db60cb85061ef84da57894e20b39611094c20a2a082ee092825210282a202d8a3e28c828227097b635a8649136c4d600b820a86b8da60d69846087832e1418eae35986f5135c02e0d69846087890e037435b14084aa12c80f62a0835a03780462b58a9e5ed8e0675b82822689c850d6c4b2087844234081360cb82c31418eae260a0a282c421f12a84b212b832e1418cf633e83865aa99aa6d39b2a6359b4667e82fa1bb402f0cb850658a802e7639eb2011402f00b85060cb962a763835900bc02e02085060cb82c20bb84ae04d821e58a402f00b850614080d233f8cf620589ee0cb8cea13684ae13544db30c8dae1f1928a0b493a1135c5060cb9fee58a42c30cb85060b0402f0cb85060b0850233a845e141832e00b80467939629117c4ae135402f14085060cb8cea1179e3a01a802e3b7445f1178d39135dc3e34e432f14184a613584da39a813f196808e2a9811a101813e0cb92d9136c4d6140808e129979e78e8a761419d9e8038cee1368d3a27b837e035d3ae4c180d604644db8038cfa0238a7676784d614084a65e79e3a14184aa136988e27b837e0d49305136c4d614184f68038cfa02384d614084a65e79e3a0df930612a8351135c4a614185023209df63a5864644183860b78cee28544a78848cfe7cb440713d8a090e0c54e15942332898a2232088b626d8e59011c23219680450d6ccea141850218d91060b7423308c850614086364418eae135423376d804714b8045081c63a08140470378ada2b485020118cbe2d18c265e7835a08c96c103dc7d6136404703d80de2b68046081c28a31c4047081804633f819a33f80de2d48b3a141850211584aa5aa841a1f589023b28115011c0de2d48ae22b58506101804612997b6144838200a801a1f945137f5829a19b44a72868dda15c44077d7838201e829a7299b8a15c8a190e0dca207f42070378ad21418502023820610184a6884979e184835a4418a160b79ca601e823e2ce8381129c2061448cd2037808e2b88ad21409f5e7c0807e7ae88421294513081a00d101c20614185028848645081c20633f85061409f2e18d420733f8cfa33b808e037850614085122d5820612a87d67cb83831018381144c8fa33e8cd633b808e03785022b484a61109f022d744a7) (ReplayFast.packedGroup 6 0x18800e0058136238a0f206a8112022807a72984160a7829a89581e6293a0b238288a623d95ae72280a6223a10a33c8ea5029c8761d78c3e1a68bb23a9408b021801606a808a07f9f8215e408b00581aa022817d021c17e018800e005813606a811202180a61c7807a159800e021817e00581aa018813602981121c7807a792800e021817e00581aa0188136029811225c97b63c28d69029c76a6f08971021c156074817e003801606aa2560219f122ce81d63a880a681841d7241a1dd055c1d203186420058062003827e05f813606aa256021832e82c9bc22928a2604487320558212444869a075875e4a541d72238b5e33c96022f541d305f8062003801606aa25602182ba44b827d061dc36345808b02297b5021c086018801600388e283c81aa345808b5308565021c17e005813606a9c3610e4017031818605f800e0188112074857a189852630080166e380862668216022831677741870318186074d66205f82f20c2418703185de0bd8e6a15e8632189852685a8c0270a9c322b688267e281c26db89c670d9f427f78de27fd8d4e16090624d1417f003870a00380623f5807e05f82821499bfd05fc00e0188fd605f807e0a88a7e0da417f0a6966215e862614981d6565406306280620078651018c17e52c806105fc2de5dc800e1c294b273181360bb818a21f886e22288860ac8c1601e829a7d09c3628e8a2e38283025439d3e570840a0748b020928242093817e3a985c23369032061430373182b2062887e70d91ea7d082ee01e801652c888621283463a99fde3368cb63539b366699b266d29b160c082fa171434773182b27d08aa63a880c90bcc2f22b58a823d097b50bcc07e70a8b565d083690b7c18a2228f4273142b352c81ab0b781360ac8d2a0039e6e83c88e20bc9bde0d181b67149fd60a7807a19895c21c285b609a8b0a06a82c216e879661343470ac8d2a6f794be0a842f300382b20b79e6e238a0f207d82f20558136105871e2a081b67149fd60a6804a19895c21c285b616c9e4651285ba189895230f98be41da0623c390310b7c2f20038fd6018865206242b30bc82b206282de19480610b7c2b20d1834a0628a820b79faa0ac83460628a8206d82a10d2c2b20628a8224a835201883460d29d66263835b731866272443530628a822a88276763886e4f989650d2c88606242df0ac818a2a082b20d282de06282f2003888621f8a7a0d49cc65dc813679886620d69c9273c8a9e5f897ee570840a0a881561c288a600a9b6e0928b022ba97664ba94da23592f90d6c00e5709f1d0d4c34a79880610d2c34609d80610d1ca4a28c8a3e28a83450b7c2b20628a720b7887e543434719793b50b7c2b23a895de0628a7221c82c36f782a206d9fa909fc27e6d042b300382c20ac8e9a060827e0bc92968798c2a87742b300382c209f88e283c8fd60bc869e0b792960a5a1e630a82b10b7c00e0b7827d0b0c00e6d08fd604da0f20b081820b7832e0a584ca4a5a1e6787432f381a0b10b7ca7e4a542c30039b42238a0f23f582f21a792968798a7e30a82960acc65e721a10a78742976fd81bb06e97b50a4c576667427f669844e699425f10f8ca6424425326789321b242334ac8baa4ad41e3082892a0778a7e6119de227c9342078862e09680b61f7422f0fd818d060ce9e060421f33d83fa147420f33d897d081c2d24fa41f72a084cd079df425c641db02a80b21348ade13841bf1e39629063c50e00b851d03bd7d612980ee1d5a19202e41130b982ee3f540ef5f5808e79da18a8849f2e33384a635980ee063828274281da07496fe06f811262241bf856a1fe565411304480ee5f5808e79da18a3599eee8849f2e33c865a1d585526c587c26cd41ab7468a4d063c112196875608141135f5808e79da18a3599afe03bd7d60239e76862865a7cb8e6a1d58aa649593820df93c635680ee5d240df21f8c35011d33602e9116011875629d863e04681123ef807a037935616885e9044c0ba1d5811a07d938e2798d864ae8f5a4d59bce4e29376146808e701937e4e7937a4c4877e0ac9649011c11258a8376044811a4e19336445938e361804637788ee03f41134e393864cd80ba2818d862eaa12a4d5828273e8111033dd9a77640bb13d80ba2a980ce0638a0902ec0ce445962a06a80fe0519d3e06c81de611874609f827a1d8875e221830a7fe8a1a14780ba14341ab58a938e13d93920118de606a8a823d093561d184de6e541134e2804604440cf76d80cd044d3860a88a222a0937a23488da4df9fb20839c7679e40cf445811209d80ce03f8a7e04982a1033c0ce044c1124e240cf046938e13d80ce04f9389033c4f64e493860119d8e5199336033937906ac1aa2a9937a4e4938e35f84f644581b203f8a620118d4a296937627f9db64ae81be4cd820a09785de0ea835e215917506fc9d217341ab4e181aa10141b387998461d6992d063c08e4e241470739629044c4f604f9629037c11206c9b8d033cd92)) (q (ReplayFast.packedGroup 6 0x90c00e1be8d8d08fc18e086c00e085c0c636342030238d8d07fc09212682ae7e5901907ace6a2b08b89079c0a2128991d076e0860ab8f223bc8009075d34a1f181d617d85fe81d84f9075e10e2b185f271c41d32ce85bd06fc37a02684723c441bb3018439027db3e0d89b226cb87c62d88b222ed8b9e67b904e0f18eda0279ab9065c3d267b41871b99af5058db2e057c4263009b0d055c1823a68d8d053ccbe33a8e5504ec6d656040f730698b103ce03e88240c32d9894e2e7403b0058eb5009c13a0538026006802e03c8a8200ea0ea5828ead00ec0260068cfe30c8cf636b80f20548cd200b814e04e815e347819603d803a20da06e2869db6055873a1f18d3900ec13a0538026006818e3348cf633f80f22a087fe054802e0578d1e0658aa209d803a85194922ff8c3236b8d3a1f181ba0308162121818606f41bb02e937636281ba34441bf4c3935a3138d8a344937206ee00a72187521bf418704e814e009801a33d8cfe03c815e347802e85194920308c3236b8d3a1f1818e2ff81621fd803233484862d8836206193a24c993ee2578c4a10780fe34f9a31061c15e347801a00b802633f8cd203c8152065817f0b49db604641634f3937e4e69c0e058415f009801a33f8c3233d8dae334848603c813a063802e057889674793d64c784961289a3266f8dc20f19a1503cc0260068cfe334814e04ea1367d780f27299eba1218c32347884222593ce4df82ce4b19ede058c2d24a440f304e801a0098cfe33d802e020806a20580f283a8dae30c8d3a1f18a1a055d3164d686824dd40f304e801a01e8566009814e1168eae7d78161006c026053813a09f8eae00680f229f84ca06e40f304e814e09f801a3d0811206f401b3f5813604e80260538eae0cb88e283c81126fd8c8a34585660068185009c14e04e837600980f23f5813613c80f23f58136238a0f2806869e0559bf62b78d1605f8d0d055c0f209f8112053813a05581bf04981464a541570a08cae03c8fd61988282238a0f209f814e04e8d16506823e05581bb6e08d4a03f402703c8fd6053813a80f83a600f802602e40f3053813a00b818e06e82ee04da0ea46e9bc20a081be08b806a1f5828a2a0804a0ad80f258a41bf06e82fe00b814e04e83a677a96aa604802e06e9f6e2b581366f091ba04e818e05386ba1058d1608f876e0fe9b526d19b1a66a8cc63079ae506ec13a0538376882414f06fa01e0238a7606f9d9e7ed9eee5e7865a2a5813a053802e71d80fe0748c3223e81b9074c136729826a01e84c5053ccaa23e814d06ecd1e882939e05ace8a05a414f29d81be0238a963f588e204d9ca6053826a01e856613c869e293828206e41bf04e80ee04fce6a3a5813d058e14e396413b0058716058801604e802e33e850a7dba1aa7ab8001065dece20d81a504ec13a058cfd6003a20a2e28fd6142800e023816104ec016065802e04d9f6e2bd813a06ac0160004197341832280f401b00a801a1f99f5d064ca2a28f8282217418b06f8fd5061c54e2bd843905fc13610e8af61598296091887a7d740271b9802505ecc0e345417700b8e2d055db7e76d821a18f40df01a812e0c740d74c28045031c0167ed80c670a80de055817605e857a035816105ec0c670a80161f341770058b25058c7aa0f386fa34e40d788281826e89c5a0459dea0d58e6e035415700581822a981567db832203241572bd80167ed813635980c670a81822a980ca04ec08e056807a29d8191047c0161c5410b2428bcd037c01605840c7031a16a0428305031c11e062801e2b48ada031801629c80de2af411f005813a7ed8a762b69e0a0b08d662d7811e0238196159413b7ed8a762ae8d962af411f0059fb62ae8bd2042c57a04e40c72fb818901bc0163ab4063005806201a81361f58a820a8828228c8a3e10582ee1f98a4a076818e0f883f60a581fd018c7d601a81362a082ee005829a018859a01b8cea834887e031898a07a40c7731887e2a080160d69f427cd8eb101bc13601a82ee005859a01b962902bdbf611b406f04d829a1f58a9623f806e6fda0b250681c501bc06a1f588fe04380ae0188016023851604d829a06383fe0fd83e20f298662a0806e031832e3aa40c723f8a965128c3e071406f10a82ee26289a228e8ab686b82521448c95018c06a04d87d60bb801616680c601b806204340c704d977210d9b76021e0f2238841501bc06a04d87d60bb859a005962a0238eaa1f5801604d806a0bb859a58a80aa02c84e201b80fa3948862791406f0058116018c8fe58a40170038062044817e02180c604d806a1f58a8200581aa83c88e289584161c7811e04280b20768f4204588fe818806e1d382fa20186560b8411f1c28a8209282023d081d9002c1760028179031c086018800e03183ea01a817e04d81aa895a0f215e892a189863204482a604787d68778a827f78e9a353818609f8a4a82c8c7a81191ea0a88afa1e68f0631840a703c8201022c0728094087021817e) (ReplayFast.packedGroup 6 0x18c00a0d88305015c242063400b667800a0188056019988202a83625ff98066719b2e0dc839e02199ed019c3a20e4836e02c405700280563f59a5e044806201984c267b9af61b98076302988101dc0aa03787d601a96c6102a07a2399e9d019d99e00280620249b0e019812e3f59a5e5ff98065d79bc23849c760a39d1251290367ae87d667b822a06f9881015c056018800a086851642e8d8e02388fa50240576678076620806200282da11584b612b99ee68a8b6a8268be604b8f160249b0e1c88b324008d1a007821a015a11a0639aba104a24615a8b3a646807a6db9c526f782121758669015d99e1158076620800a12d99ee8268f1601884ae024821a3c990124038f223b69a2a2f98b6a6bd80566d190526cb83fa83540576c387223e5809a01582da39a800e0879b2e2c8838e1f0846229890020398ba235e867d024c8760209eb901dc00a0278075018c062620809202b809f027822d02bcc420028062620809202d9a5e0348d0a4bf81960028062620809231080b66978fd60348d0a4bf999e6cb8b2204480de01a812e02a97fe60184720389e9e1e7815a1ab884a6d78a8202b80c28199b0e04994ae1989c85038c06a667824a18b991a0a4855e4ca9b426a6840a8568541034c40247d81ea6d18016032c1864b940b766780b66978fd60e583666cb83da67b40b70d8999e1e080b66cb837267b82ea12d963216c828502dc78264697fe60191f601a852207a9b4633d9cd60a49b4102cda5e6cb9cb667b4093002806262080776ae999e891856a007991a06d80dd018db220189a5e01d8092601800a12b97fe6758c4205091ba7b3828e3859c9a2b59cb667b809a667836e0158e127a281a26c39f0a1ee80b26ae82360398ece7139caa6bd40b30fe820e085818d024d99e0029cb667b836e0159a2a02482366ae83fa08f4093122a09a3c88eda02680d901dc062697999e6c8800a3109b2e2c88b620e887c62e790464138f963b6821a063807668a880267b83c66ae823688940770869b2e5ff980605084ae72699d614591ba2b58af60099ece0a38e1635b893a25584626c3406300284ea3f580620cd99ed018d99e0e480330618c09006c47a6bd400b66780326978fd6006988201583920189a5e6c898ce04d8c4200282366ae807667ba1822f684e210d40776c898ce2258c4201d88be77e8a22291873101dd3d283b92f1002db22225809211f80da3b38eda3b9900a3cf800a2b284fa1a89af5018d8ce00c9a5e006988266780563f581365ff980601d822606f99ee11080626c39aba0eb856e6cb9b42891856a2df8b3a64681d21e8817901dd8ce00c9a5e0069882667839201580923f58136310811a1109b0e0eb9b2e08d9aba01899ee1b3877a3c5879e3e5807601e80c901ddb0e64681ca03f90de388884a3638cf2247406300c9a5e633801a6208fd61109b0e0eb9b2e2df999e0e483d64bf802633c8b3a0428d8d006c03200680b201a80d1006c06201d806a00c8fd602d801a04340b724087d5006c11201a86ae3f581360128736869801a07d8159021c19e6ae406301d80323f581123108d0a1f580621028085018d8ce00c9a5e6c88c426678fd601d87d677e88965138d0e02c80b667b83664bc9242018408701a810e2ef9e3901dc06a6338c4201d9b2222593d264d88c277e8bca1e5a212043407701a803201d80e202c83d26ae8fd604d81125ff980605680861ab8a820cf944a02b9af64d286621629a99038c06a038407701a8076038c032034cfd604d8c42032c15a138808501dc032697999e2fd9b2e0e592fd00cc032620809e13a98ce66797fa600818e08b80760d883ca0ff9aba6c899ee6cba18202884a22c88bda2f9996e1fc9a2a11489e236d8dc21ed87ae0bb9f6e5ed8f323b19b426c3802e0a081ee1648b523249349027c00e0908d8e1428aa606080c901dc03262098ce66782da836818e08b9b2e0d883ca6ae8b222d899ee8218f163ca809e1f59f5e5e79a2a01d8be63739b0e19387224008d1a152a245027c36263399ee8218f163e59aba01a999e212815221d9b0e0198742437879e24ea11a15aa246007991a06d9ca2071804a52d8d8100cc0d2086988266780566338c4209180e2063836200c817206b851642e8cf602741af11584aa6bd81da67b4173015809222488966c88cfe110891a2459b0e1e7884a05c40330d8999e01598ce0249a2a093884a00c88922259b2233f88762469b0e1e781732cc9cad00cc496048836200c999e01580920b681e605c99ee3bb8eea0f18eba3ca9aba06b8251093d8ce68a849604883620249f5e09381e605c99ee3ba83c63ca9aba094cdce891a11a1939c01093c892225834e33f9b21038c18e03b811a038805631082366ae83fa42e809d038c3620158092310845600b82366ae83fa0f19b2e02799ee4068f223b680e21e787c26c3844221d9a2a244812222481e5091c18e36380ee0468d8e8039e5a7ed82363659aba6c383fa0f19b2e10999ed))) (q (q (ReplayFast.packedGroup 6 0x10d842e0518d69001ccb600140030068eb600040073348005014c01a50f89ae3ad8cd218fa191013d7b63f54037006863900cd62a006c0c606a400b023800a0a981821699e5a888a2167d39eee4f093aa4ff80fe0d0811600d9891002c0ee04f80ee046865a00c800a03b801a7ed865a10880fe3528e8a6d495763498d2229d9e29006c51a0028c1629d9d9e03b811a196808e2a9937a4e3937e4ae8a0a4dd89e607c8019002c00a015401b006a11d00cc0ba0df86e9006c8ce20a877e2488a621cf893d001cc8280f805e3338cc23a68c7e3208012001807e00c9a5a695804e02fa14600699c23179855013da0e69398b2123932e4c4951601340330178e4e3a68c8200c80f62a38dda11d932e4c4804f4c2a1ba79492ad00ccc7e32080068518032111985100ccc7e320805e330801201f80be0698cce0b980061118a8e68999be688846a049805263b401b21699c1004c02a004800a2e2801a00c818e3a683a68824033006802a0028b8a33480f1006c01a00ac02e3f5801200988e200a8c8204d832e7a89f1600b800a2a784e256d8e6626589be3688102831979e0af962a00c9c8a3424033512829a7bd402b320802e3f581360cb88e200980120028e664768d0a32081360cb8e6626f899656d9ea24f79f1600b8a9e3588ad610c82827d0944a7f587d626b825a58a40130048c8200b8fd604d802a13080260cb8e664768fd60448d0a01d840d00ac01200b8112320802a16b8e5d00ace9a0048c8200b84e2002802a009818a0738d6500ac012320802e3f581365ac832e3998d9a00996423584013004801b3f581362a7802a0094013009803214280120d8800a2e28e36001a20a3349c4233d848630c8dae2f78b162d8801a34e87c631b90424028c5631488963478bfe2f188021279a19006c0062f783620f2a146347a1822f140130028b8a31f801a7809e96004850a009a1367d7992e00ca20a7108cf6210806a001822225d40332a7813600adf6e46e9bc20648325004c01a7a59e0231f81123f5813601380320988e0675b9ba626589b63688d9a2308fea20f868a33c8a225a3840e6db9f92004802a59b9ca27bc403331f8031013cfd67a587d500cc43e20f89b6097401b04b8c7e22483620028b8a38d8006006975e1218fd68828bde33f8cf630c8dae2d88c52417904a31b879e1f18d3a01a80aa043801e1028159006c12e31f8e06132a1da056828220c400b196875600684220068e96002981e6058a765ca8756196851a046861a00c92c64af877e013805a05d98ba2e48f764ac405b4ad92ae1a09b01013c7563a5992604e40331d58265006c00a19681820238851002c1821468a765ca800a0018e96023937a386937e4dd88ce1df801a3f3889a310990e011401b7459832847400b1d5865a25140070019b3e006800a19680320138e961468c826d181a6016404f002801a00c837e1b5804d00cc00a006806202e82a600c4063006800a19680066cf81561468c8201840170058ea9002d3f601e801a01c81826bd8e8a002407b0068072060938901cc01a019caa6025400b0029b45018c1a64e798cd016c16a633405702e837e013c0ee19686ea04640336d185a604a93fd006cd8e0058d8e0069af6002c0066cf86e66978cd214586e669780066cf84be63382ae002401b36380066cf97fe6019af60069db64ae82ae63380ba76d8e4e011820a2608e5206988b231f8dd6270401b02e82aa011400f4ae84ee4ab400b0019b3e334a21e633851612c9a2a04884ba67b80a2115818e0d89fc605b8b663bb9b2e3af821e1749ab9001c03200280060ed800d001da5e006805a0019a5e00c80620028c420138055016c032001800a310961a342404f0019b2200c806200292fe0ef83ba0f0833e6209aba0759b2d00cc06267b8066697804e00c9881013d9ee019804e697800a01c83f20fa9b2e6ae807a01698cd01ecc42001800a0fc8d0a697807a1bc9389013c00a6fe9b0e0019b220199a5e0188c424bf8d0a24b83f20c4988201387ba1de4067019800f003818d019c00a01998820f98161015d2de85d9329001c0860019a5e01880ca23280060158086024808a2e298826ae8f1a08d938604682566b781c203f8e4a4e34093015988202180926ae823603b8119024c08601880924b980ee04682c619692a9024c056022d88200283ee0ee9b2e05799ed021c006047407b01c82e604b859e01e9b5e166a06501ee1860299e9d015c00a0019a5e0fc9b2e2d880560fa83be6ae99ee01e9b4274190427139d3a6bd407b0228009016c00a6818f264039d068099b41015d5c6002400700280060159881001c21a002805a0c399ee026806206383de0f99aba6cb823601e845612b8dfa6339af63c881fe3b68006036407b7c0851642e8201016da2a016823d003c0620038d8e6d180360609305016c00a019988201883de0f983b66ae82d667b8236026848a0cc8f223b6811a03680ea6b7805a1e79c226c3406700280570f88055) (ReplayFast.packedGroup 5 0x8e8099003e1ba4b340070a09d3e03f89d20238b8a73e9296359a1ba4b39b5200b803a4ab800625e868e0038f8500bcaa600f802e7638022426803100fce922a982d20b3807a00f811a1829d8e2bb80a100fcaa600b806e01e8e4600f407b0b4811a0b382827819d3e0ca92d900bc60a0078e922778aa605f897a0b380323618aee84a8a5e0088232232945e0a08b9a01d8c161cb92d22ee802e3208d0900dc2ca0464023353802276d8035019c2d208e934500dc09e046802200d914a08e8205008c09e01980a600d807a00886e24b486926aa407b02380364fa80362dd809d019c07a7638036019407b00d8d420218b8a00e807a0ae9b51029c61617d92e1028c0a64ad403702780a200d802e86440a300280a27638031028c09e76380a202a800686e92b502add8e027800a02a92ce1b792d902ae1ba02740a3763809e182800a2e280a286e80a74b392da2779615028c02e3678a2637f8b1e359833a6bf409f022804a0028b8a0178a5e011800636780622898a4a758808642b81e23fd80ce03f409b0028067006807286e8049010c01a03f80723ef81c20599d1642a806608e826e0108bea4424067002806501cc00a4b4401b006915601c823a4b54073006808e04682c601c4007739800614f40970b48119006d3ee01c817e280400f006800d024c01a035408f00680ed022c01a02e408700682a9011c01a011408300688d901fc01a507407b006898101dc01a85f4073006938d01ac01a4cd40630069355017c01a4e140570069379013c01a4ae404b006938900ac01a4df40270069311008c01a1914013221801a0048c023f5804a04c8876020802a2928a4628f8a2a0238ed6009827a0a0829a0138ade2b9962a342802287287625e84013300801a004808e3ab888600b804a0238a3228f8a2a2db819900ac88600682e60bb801202380563aba209004c02a22182e6004402b00a804a292805e2d28c221cb814d017cc02004402b00a8886044402b0128a4a2918a3228f8a2a0178c223198c12018885e3008029017c05e3098b5a2d48025018c282012405f012805e2218c023f5405f2928a3228f8a2a69b814a32081b9016c01a051404b30088860098882012895a0a8404b22180260128b523498d6d015c01a1198319012c01a221886a21d8082220986a015899e24d892a01688e21ff82ee04d8026063804a7ba80fa75f405b24a81067084057221886a220808e293801a300a0f2009802e2a8979a5d88136)) (q (ReplayFast.packedGroup 4 0x4d187d24fc401f04680060058012006c1fa0b392d9001c01a0078016004a1ba00880064ad40230008012005a1ba62792b1007c01a004808e4b3a1ba005400f0238b89000c016006800e000801686e801212492d9002c00a005801217e401700680162a08012013808a011801e0178b8a012802a0188df209c802200986b22a482ca3da811a42781e214a4023311802100ac07e5824017004804e0058056022802e2a988d2012808200a80461e1903e28d918e00d4017015801600bc05e007c00a01240170068a6a004804e0228aa63a189de0129fae011901e4088da63f19d2277b806201d853e098802631088a200a40130058586011801205f801600786962278f4e0468536006401f458823a4fc401709d9d5201a90fe0058066046401701a808e4d184924d4806a004c002006400f003a1ba76392cd003c00a023811a0b1800e0059fb6010400f78c8071000c01e00c800278c803a00340030078032001a1e20008096007802e29f81de258801206c402f00b8d6602486d100ec0060b4811a0b3860a00b801e00c8b8a78c81e24ad8aee4ab8d6648386826b090b218b8f8a1c092a9000c01e00c8001001c00604682d209b8032001a1ba4b39d120144033) (ReplayFast.packedGroup 1 0x580120b4800a4b3400300580120468006006800e0468006023800200580124d193f2275805a03f400f0468006003808e000801200792ce))))) (ReplayFast.packedGroup 0 0x580020b18002))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z727:=zu 14 0 [15,12,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z900:=zu 17 0 [21,25,1] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2073:=zl 39 0 [38,37,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  intro h8 h16 h22 h26 h56 h62 h70 h72 h78 h90 h94 h95 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u30 := (R u62 (R u26 (R u22 (zu 29 0 [25,21,61] (by decide)) 22) 26) 62)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27816 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 42 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1035,(zp true [11,14,22] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z1881,(R (R (zp false [29,53] [46] 0 0 (by decide)) u30 30) u94 94),Z1881,Z1881⟩,bk113.2.2.1.2.2.2⟩,⟨⟨Z182,(R (R (zp true [7,26] [32] 0 0 (by decide)) u8 8) u72 72),Z182,Z182⟩,⟨Z1234,(zp true [14,22,62] [] 0 0 (by decide)),Z1234,Z1234⟩,⟨Z2087,(zp false [9,24,57] [] 0 0 (by decide)),Z2087,Z2087⟩,(zl 55 1 [54,53,51,63,39] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(zp true [28,35] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u26 Z1424 26),(zp true [19,38,62] [] 0 0 (by decide)),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk45.1.2.2.2.2.2,(zp false [18,39,51] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R u26 (R u22 Z900 22) 26),(R (R (R (zp true [7,19,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),(R u26 (R u22 Z900 22) 26),(R u26 (R u22 Z900 22) 26)⟩,⟨(R Z1647 u30 30),(R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u124 124),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨bk113.1.2.1.1.2.2,(R (R (R (zp false [29,30,63] [] 0 0 (by decide)) u30 30) u94 94) u95 95),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 51 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u22 Z1096 22),(zp true [11,26,38] [] 0 0 (by decide)),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,17,63] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(m.sepC 54 (by decide))⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [7,47] [32] 0 1 (by decide)) u8 8) u72 72),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1302 u90 90),(zp true [14,28,62] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2176,(zp false [17,18,39] [] 0 0 (by decide)),Z2176,Z2176⟩,(R u62 (zu 57 0 [56,61,41] (by decide)) 62)⟩,⟨⟨Z594,(zp true [37,62] [32] 0 1 (by decide)),Z594,Z594⟩,⟨(R (R Z1463 u90 90) u124 124),(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk109.1.2.1.2.1,(R (R (zp false [23,24,29] [] 0 0 (by decide)) u30 30) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨Z968,(R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u72 72),Z968,Z968⟩,⟨Z1754,(zp true [41,47,62] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [29,53,57] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 25 0 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 59 2 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1159,(zp true [11,35,37] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨(R u70 Z1987 70),(R (R (zp false [3,29,53] [] 0 0 (by decide)) u30 30) u94 94),(R u70 Z1987 70),(R u70 Z1987 70)⟩,(zu 54 1 [55,62,22] (by decide))⟩,⟨⟨Z340,(R (zp true [11,59] [16] 0 0 (by decide)) u124 124),Z340,Z340⟩,⟨(R (R u26 Z1333 26) u30 30),(zp true [14,41,62] [] 0 0 (by decide)),(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨bk43.2.1.1.2.1.2,(zp false [17,27,51] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,bk43.2.2.2.1.2.2⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u72 72),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1574,(R (zp true [26,35,55] [] 0 0 (by decide)) u56 56),Z1574,Z1574⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R (zp false [24,27,29] [] 0 0 (by decide)) u30 30) u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zu 63 0 [62,47,31] (by decide))⟩,⟨⟨Z997,(R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u72 72),Z997,Z997⟩,⟨Z1807,(zp false [9,57] [46] 0 0 (by decide)),Z1807,Z1807⟩,bk113.2.1.1.1.2.2,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 62 2 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1186,(R (zp true [11,55,62] [] 0 0 (by decide)) u56 56),Z1186,Z1186⟩,⟨Z2047,(R (R (R (zp false [6,29,30] [] 0 0 (by decide)) u30 30) u94 94) u95 95),Z2047,Z2047⟩,(zu 55 1 [54,51,63] (by decide))⟩,⟨⟨Z459,(zp true [19,47] [16] 1 0 (by decide)),Z459,Z459⟩,⟨Z1395,(R (zp true [19,28,55] [] 0 0 (by decide)) u56 56),Z1395,Z1395⟩,⟨(R u107 Z2241 107),(R (R (zp false [18,23,29] [] 0 0 (by decide)) u30 30) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R Z776 u95 95),(R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u72 72),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1590,(R (zp true [28,41,55] [] 0 0 (by decide)) u56 56),Z1590,Z1590⟩,⟨(R Z2486 u80 80),(R (R (zp false [27,29,57] [] 0 0 (by decide)) u30 30) u94 94),(R Z2486 u80 80),(R Z2486 u80 80)⟩,(zb 0 4 (by decide))⟩,⟨⟨Z1019,(R (R (R (zp true [7,37,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1019,Z1019⟩,⟨Z1853,(R (R (zp false [23,29] [40] 0 0 (by decide)) u30 30) u94 94),Z1853,Z1853⟩,(R (zl 51 1 [50,49,55,59,35] (by decide)) u124 124),(zb 37 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 44 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1039,(zp true [11,14,37] [] 0 0 (by decide)),Z1039,Z1039⟩,⟨Z1885,(R (R (zp false [29,57] [46] 0 1 (by decide)) u30 30) u94 94),Z1885,Z1885⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨(R Z190 u72 72),(R (R (zp true [7,28] [32] 0 1 (by decide)) u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1250 u72 72) u86 86),(zp true [14,26,37] [] 0 0 (by decide)),(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨(R Z2098 u72 72),(R (R (R (zp false [9,29,30] [] 0 0 (by decide)) u30 30) u94 94) u95 95),(R Z2098 u72 72),(R Z2098 u72 72)⟩,(zl 55 1 [54,51,63,39,23] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [28,62] [16] 1 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u26 Z1429 26),(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk45.1.2.1.2.2.2,(R (R (zp false [20,24,29] [] 0 0 (by decide)) u30 30) u94 94),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨(R Z933 u90 90),(R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u72 72),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R (R Z1674 u80 80) u94 94) u95 95),(R (zp true [35,37,55] [] 0 0 (by decide)) u56 56),(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R (R Z1674 u80 80) u94 94) u95 95)⟩,⟨Z2522,(R (R (zp false [29,33,54] [] 0 0 (by decide)) u30 30) u94 94),Z2522,Z2522⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 51 5 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R (R u22 (R Z1119 u6 6) 22) u30 30),(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),(R (R u22 (R Z1119 u6 6) 22) u30 30),(R (R u22 (R Z1119 u6 6) 22) u30 30)⟩,⟨Z1949,(R (R (zp false [3,20,29] [] 0 0 (by decide)) u30 30) u94 94),Z1949,Z1949⟩,(R (zl 54 0 [55,52,50,62,38] (by decide)) u56 56)⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R (R (zp true [7,55] [32] 0 1 (by decide)) u8 8) u56 56) u72 72),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u26 Z1309 26),(zp true [14,31,62] [] 0 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2197,(zp false [17,20,63] [] 0 0 (by decide)),Z2197,Z2197⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨Z611,(zp true [41,62] [32] 0 1 (by decide)),Z611,Z611⟩,⟨Z1477,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1477,Z1477⟩,⟨Z2329,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u30 30) u94 94),Z2329,Z2329⟩,(zu 62 1 [63,58,54] (by decide))⟩,⟨⟨Z984,(R (R (zp true [7,26,62] [] 0 0 (by decide)) u8 8) u72 72),Z984,Z984⟩,⟨Z1769,(R (zp true [47,55,62] [] 0 0 (by decide)) u56 56),Z1769,Z1769⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [29,57,63] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 25 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 59 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1163,(zp true [11,37,41] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1996,(zp false [3,33,63] [] 0 0 (by decide)),Z1996,Z1996⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨Z345,(zp true [11,62] [32] 0 1 (by decide)),Z345,Z345⟩,⟨Z1368,(zp true [19,22,26] [] 0 0 (by decide)),Z1368,Z1368⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp false [17,29,33] [] 0 0 (by decide)) u30 30) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk43.2.2.2.2.2.1⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u72 72),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1578,(R (zp true [26,41,55] [] 0 0 (by decide)) u56 56),Z1578,Z1578⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [24,29,39] [] 0 0 (by decide)) u30 30) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zu 63 0 [59,47,31] (by decide))⟩,⟨⟨Z1001,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u72 72),Z1001,Z1001⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp false [17,29] [40] 1 0 (by decide)) u30 30) u94 94),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(m.sepC 51 (by decide)),(zb 33 0 (by decide))⟩⟩,⟨⟨⟨Z141,(R (R (zp true [7] [16,32] 1 0 (by decide)) u8 8) u72 72),Z141,Z141⟩,⟨(R Z1195 u95 95),(zp true [14,19,31] [] 0 0 (by decide)),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2051,(R (R (zp false [6,29,54] [] 0 0 (by decide)) u30 30) u94 94),Z2051,Z2051⟩,(zu 55 1 [54,63,23] (by decide))⟩,⟨⟨(R u78 Z486 78),(zp true [26,31] [16] 1 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1409 u95 95),(zp true [19,31,38] [] 0 0 (by decide)),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u30 30) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zl 59 0 [58,57,63,43,27] (by decide))⟩,⟨⟨(R u16 Z796 16),(R (R (R (zp true [7,14,55] [] 0 0 (by decide)) u8 8) u56 56) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1596,(zp true [28,47,62] [] 0 0 (by decide)),Z1596,Z1596⟩,⟨bk113.1.1.1.2.1,(zp false [27,33,57] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 3 2 (by decide))⟩,⟨⟨Z1023,(R (R (R (zp true [7,38,55] [] 0 0 (by decide)) u8 8) u56 56) u72 72),Z1023,Z1023⟩,⟨Z1862,(zp false [23,51] [46] 0 1 (by decide)),Z1862,Z1862⟩,(R (zl 51 1 [50,55,59,35,19] (by decide)) u124 124),(zb 38 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 47 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1068,(zp true [11,14,62] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1889,(R (R (zp false [29,63] [46] 0 1 (by decide)) u30 30) u94 94),Z1889,Z1889⟩,(zu 53 1 [52,55,37] (by decide))⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [7,35] [32] 0 1 (by decide)) u8 8) u72 72),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1254,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1254,Z1254⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp false [9,29,63] [] 0 0 (by decide)) u30 30) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z559,(zp true [31,47] [16] 1 0 (by decide)),Z559,Z559⟩,⟨Z1438,(zp true [22,26,28] [] 0 0 (by decide)),Z1438,Z1438⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [20,29,39] [] 0 0 (by decide)) u30 30) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R u62 (R (zl 61 0 [60,63,57,53,29] (by decide)) u30 30) 62)⟩,⟨⟨Z944,(R (R (zp true [7,22,41] [] 0 0 (by decide)) u8 8) u72 72),Z944,Z944⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [35,47,55] [] 0 0 (by decide)) u56 56),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [29,39,53] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 3 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1151,(zp true [11,28,38] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨(R Z1965 u6 6),(R (R (zp false [3,27,29] [] 0 0 (by decide)) u30 30) u94 94),(R Z1965 u6 6),(R Z1965 u6 6)⟩,(R (zl 54 0 [55,50,62,38,22] (by decide)) u56 56)⟩,⟨⟨Z315,(R (R (zp true [7,62] [16] 1 0 (by decide)) u8 8) u72 72),Z315,Z315⟩,⟨(R u26 Z1316 26),(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2203,(zp false [17,23,51] [] 0 0 (by decide)),Z2203,Z2203⟩,(R (R (R (zl 57 1 [56,59,61,49,25] (by decide)) u90 90) u124 124) u126 126)⟩,⟨⟨Z615,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z615,Z615⟩,⟨Z1510,(zp true [26,28,31] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [23,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u95 95)⟩,⟨⟨Z989,(R (R (zp true [7,28,41] [] 0 0 (by decide)) u8 8) u72 72),Z989,Z989⟩,⟨Z1775,(zp false [3,18] [46] 0 1 (by decide)),Z1775,Z1775⟩,⟨bk49.2.1.2.1.2.1,(zp false [33,57,63] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 26 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 61 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1167,(zp true [11,38,41] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z2020,(R (R (zp false [6,17,29] [] 0 0 (by decide)) u30 30) u94 94),Z2020,Z2020⟩,(zl 54 1 [55,52,50,38,22] (by decide))⟩,⟨⟨(R Z349 u72 72),(zp true [14,41] [32] 0 1 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1381,(zp true [19,26,28] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [17,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R (zp true [7,11,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1582,(zp true [26,47,62] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp false [24,29,63] [] 0 0 (by decide)) u30 30) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zu 63 1 [55,47,31] (by decide))⟩,⟨⟨Z1005,(R (R (zp true [7,35,47] [] 0 0 (by decide)) u8 8) u72 72),Z1005,Z1005⟩,⟨Z1838,(zp false [17,63] [46] 0 1 (by decide)),Z1838,Z1838⟩,(zl 51 0 [50,49,59,35,19] (by decide)),(zb 33 5 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (zp true [7,14] [16] 1 0 (by decide)) u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1199 u95 95),(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R (R Z2073 u8 8) u56 56),(zp false [6,57,63] [] 0 0 (by decide)),(R (R Z2073 u8 8) u56 56),(R (R Z2073 u8 8) u56 56)⟩,(zu 55 1 [53,51,23] (by decide))⟩,⟨⟨Z500,(zp true [26,47] [16] 1 0 (by decide)),Z500,Z500⟩,⟨(R u26 Z1414 26),(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp false [18,29,33] [] 0 0 (by decide)) u30 30) u94 94),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [7,19,26] [] 0 0 (by decide)) u8 8) u72 72),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1632,(zp true [31,37,47] [] 0 0 (by decide)),Z1632,Z1632⟩,⟨bk113.1.1.1.1.2.1,(zp false [27,53,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 4 4 (by decide))⟩,⟨⟨Z1027,(R (R (R (zp true [7,41,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1027,Z1027⟩,⟨Z1869,(R (R (R (zp false [29,30] [46] 0 1 (by decide)) u30 30) u94 94) u95 95),Z1869,Z1869⟩,bk49.2.2.1.1.1,(zb 39 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 48 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z1090 u86 86),(R (zp true [11,22,55] [] 0 0 (by decide)) u56 56),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1913,(zp false [3,17,18] [] 0 0 (by decide)),Z1913,Z1913⟩,(R (zl 53 1 [52,55,49,37,21] (by decide)) u86 86)⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(R (R (zp true [7,41] [32] 0 1 (by decide)) u8 8) u72 72),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1292,(zp true [14,28,37] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [9,57,63] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z579,(zp true [31,62] [16] 1 0 (by decide)),Z579,Z579⟩,⟨Z1456,(zp true [22,28,62] [] 0 0 (by decide)),Z1456,Z1456⟩,⟨bk109.2.1.1.1.2,(R (R (zp false [20,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(R u62 (R (zl 61 0 [63,57,53,45,29] (by decide)) u30 30) 62)⟩,⟨⟨Z959,(R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u72 72),Z959,Z959⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [29,51,54] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 21 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 56 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1155,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z1155,Z1155⟩,⟨Z1981,(R (R (R (zp false [3,29,30] [] 0 0 (by decide)) u30 30) u94 94) u95 95),Z1981,Z1981⟩,(zu 54 1 [55,50,62] (by decide))⟩,⟨⟨(R Z323 u8 8),(zp true [11,14] [32] 0 1 (by decide)),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u26 Z1323 26),(zp true [14,37,62] [] 0 0 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨bk43.1.2.2.2.2.2,(R (R (zp false [17,24,29] [] 0 0 (by decide)) u30 30) u94 94),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(R (R (R (zl 57 1 [59,61,49,41,25] (by decide)) u90 90) u124 124) u126 126)⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,11,14] [] 0 0 (by decide)) u8 8) u72 72),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R Z1516 u94 94) u95 95),(zp true [26,31,47] [] 0 0 (by decide)),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [23,30,63] [] 0 0 (by decide)) u95 95),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(R u62 (zu 63 0 [62,61,47] (by decide)) 62)⟩,⟨⟨Z993,(R (R (zp true [7,28,62] [] 0 0 (by decide)) u8 8) u72 72),Z993,Z993⟩,⟨Z1781,(zp false [3,51] [46] 0 1 (by decide)),Z1781,Z1781⟩,bk113.2.1.2.1.2.2,(zb 28 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 61 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1178,(zp true [11,41,62] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z2041,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u30 30) u94 94),Z2041,Z2041⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [14,59] [16] 1 0 (by decide)) u124 124),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1388,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),Z1388,Z1388⟩,⟨bk107.2.1.1.1.2.1,(zp false [17,39,51] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zu 59 0 [58,63,51] (by decide))⟩,⟨⟨Z750,(R (R (zp true [7,14,26] [] 0 0 (by decide)) u8 8) u72 72),Z750,Z750⟩,⟨Z1586,(zp true [28,31,62] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨Z2482,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u30 30) u94 94),Z2482,Z2482⟩,(R (zl 63 1 [62,61,55,47,31] (by decide)) u126 126)⟩,⟨⟨Z1009,(R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u72 72),Z1009,Z1009⟩,⟨Z1847,(zp false [18,51] [46] 0 1 (by decide)),Z1847,Z1847⟩,(zu 51 1 [50,55,19] (by decide)),(zb 35 3 (by decide))⟩⟩,⟨⟨⟨Z175,(R (R (zp true [7,22] [16] 1 0 (by decide)) u8 8) u72 72),Z175,Z175⟩,⟨Z1206,(zp true [14,22,35] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z2080,(zp false [9,20,63] [] 0 0 (by decide)),Z2080,Z2080⟩,(zu 55 1 [51,63,39] (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(zp true [26,62] [16] 1 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1419,(zp true [19,37,47] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.2.1.2.1.1,(R (R (zp false [18,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R u62 bk45.2.2.2.1.1 62)⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u72 72),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u16 Z1642 16),(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.1.2.1.1,(R (R (R (zp false [29,30,51] [] 0 0 (by decide)) u30 30) u94 94) u95 95),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 6 4 (by decide))⟩,⟨⟨Z1031,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u8 8) u72 72),Z1031,Z1031⟩,⟨Z1876,(R (R (zp false [29,51] [40] 1 0 (by decide)) u30 30) u94 94),Z1876,Z1876⟩,bk113.2.2.1.1.2.2,(zb 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 42 2 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1036,(zp true [11,14,26] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨Z1882,(R (R (zp false [29,53] [46] 0 1 (by decide)) u30 30) u94 94),Z1882,Z1882⟩,bk113.2.2.1.2.2.1⟩,⟨⟨Z187,(R (R (zp true [7,26] [32] 0 1 (by decide)) u8 8) u72 72),Z187,Z187⟩,⟨Z1236,(zp true [14,26,28] [] 0 0 (by decide)),Z1236,Z1236⟩,⟨Z2089,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u30 30) u94 94),Z2089,Z2089⟩,(zl 55 1 [54,53,51,63,23] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [28,41] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u26 Z1425 26),(zp true [19,41,47] [] 0 0 (by decide)),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk45.2.1.1.1.1,(zp false [18,53,54] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,bk109.2.2.2.2.1⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R (R (zp true [7,19,62] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1669,(R (zp true [31,55,62] [] 0 0 (by decide)) u56 56),Z1669,Z1669⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [29,33,39] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 51 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u22 Z1099 22),(zp true [11,26,41] [] 0 0 (by decide)),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1939,(zp false [3,18,23] [] 0 0 (by decide)),Z1939,Z1939⟩,(zu 54 0 [52,62,38] (by decide))⟩,⟨⟨bk65.2.2.2.1.1,(R (R (R (zp true [7,55] [16] 0 0 (by decide)) u8 8) u56 56) u72 72),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R Z1304 u90 90),(zp true [14,31,35] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2177,(zp false [17,18,51] [] 0 0 (by decide)),Z2177,Z2177⟩,(R u26 (zu 57 0 [56,41,25] (by decide)) 26)⟩,⟨⟨Z599,(zp true [41,47] [32] 0 1 (by decide)),Z599,Z599⟩,⟨(R Z1464 u124 124),(zp true [22,35,62] [] 0 0 (by decide)),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u30 30) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨Z979,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u8 8) u72 72),Z979,Z979⟩,⟨Z1755,(R (zp true [41,55,62] [] 0 0 (by decide)) u56 56),Z1755,Z1755⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [29,53,63] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 25 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 8 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1160,(zp true [11,35,41] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨(R u70 Z1988 70),(R (R (zp false [3,29,54] [] 0 0 (by decide)) u30 30) u94 94),(R u70 Z1988 70),(R u70 Z1988 70)⟩,(zu 54 1 [55,38,22] (by decide))⟩,⟨⟨Z341,(R (zp true [11,59] [16] 1 0 (by decide)) u124 124),Z341,Z341⟩,⟨Z1360,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1360,Z1360⟩,⟨(R u43 Z2225 43),(zp false [17,27,57] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,bk43.2.2.2.1.2.1⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u72 72),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1575,(zp true [26,37,47] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [24,27,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(R u62 (zu 63 0 [61,59,47] (by decide)) 62)⟩,⟨⟨Z998,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u72 72),Z998,Z998⟩,⟨bk107.1.1.2.1.2.2,(zp false [17,18] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,bk113.2.1.1.2.2.2,(zb 31 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 62 3 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1187,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z1187,Z1187⟩,⟨Z2048,(R (R (zp false [6,29,33] [] 0 0 (by decide)) u30 30) u94 94),Z2048,Z2048⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨(R u26 Z469 26),(zp true [22,47] [16] 1 0 (by decide)),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1401,(zp true [19,28,62] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨Z2242,(zp false [18,23,39] [] 0 0 (by decide)),Z2242,Z2242⟩,(zu 59 0 [63,51,43] (by decide))⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [7,14,38] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1591,(zp true [28,41,62] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk49.1.1.1.1.2.2,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 0 5 (by decide))⟩,⟨⟨Z1020,(R (R (zp true [7,37,62] [] 0 0 (by decide)) u8 8) u72 72),Z1020,Z1020⟩,⟨Z1856,(R (R (zp false [23,29] [40] 1 0 (by decide)) u30 30) u94 94),Z1856,Z1856⟩,(R (zl 51 1 [50,49,55,59,19] (by decide)) u124 124),(zb 38 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 44 4 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1041,(zp true [11,14,41] [] 0 0 (by decide)),Z1041,Z1041⟩,⟨Z1886,(R (R (zp false [29,63] [40] 0 0 (by decide)) u30 30) u94 94),Z1886,Z1886⟩,(m.sepC 53 (by decide))⟩,⟨⟨(R Z192 u72 72),(R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1251 u72 72) u86 86),(zp true [14,26,38] [] 0 0 (by decide)),(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨(R Z2099 u72 72),(R (R (zp false [9,29,33] [] 0 0 (by decide)) u30 30) u94 94),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(zl 55 1 [53,51,63,39,23] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [31,35] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1431,(zp true [19,47,62] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u30 30) u94 94),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(R u62 (zu 61 0 [60,63,53] (by decide)) 62)⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R (R (zp true [7,22,35] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨(R (R (R Z1675 u80 80) u94 94) u95 95),(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95)⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [29,33,57] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 54 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1148,(zp true [11,26,62] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1955,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u30 30) u94 94),Z1955,Z1955⟩,(R (zl 54 0 [55,52,50,62,22] (by decide)) u56 56)⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R (R (zp true [7,59] [16] 1 0 (by decide)) u8 8) u72 72) u124 124),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u26 Z1310 26),(zp true [14,35,41] [] 0 0 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2198,(zp false [17,23,27] [] 0 0 (by decide)),Z2198,Z2198⟩,(R u26 (zu 57 0 [59,41,25] (by decide)) 26)⟩,⟨⟨(R Z612 u80 80),(R (zp true [47,55] [16] 1 0 (by decide)) u56 56),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1489 u30 30),(zp true [22,47,62] [] 0 0 (by decide)),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u30 30) u94 94),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨Z985,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u72 72),Z985,Z985⟩,⟨Z1771,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),Z1771,Z1771⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [30,51,57] [] 0 0 (by decide)) u95 95),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.2,(m.conC 0 (by decide)),bk1.2.1.1.2.2.2,bk1.2.1.1.2.2.2⟩,⟨Z1164,(R (zp true [11,37,55] [] 0 0 (by decide)) u56 56),Z1164,Z1164⟩,⟨Z2006,(zp false [3,51,57] [] 0 0 (by decide)),Z2006,Z2006⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z346,(zp true [14,28] [16] 1 0 (by decide)),Z346,Z346⟩,⟨Z1371,(zp true [19,22,28] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [17,29,39] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk43.2.2.1.2.2.1⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u72 72),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1579,(zp true [26,41,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (R (zp false [24,29,51] [] 0 0 (by decide)) u30 30) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zu 63 1 [62,55,47] (by decide))⟩,⟨⟨Z1002,(R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u72 72),Z1002,Z1002⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp false [17,29] [46] 0 0 (by decide)) u30 30) u94 94),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,(zu 51 0 [59,35,19] (by decide)),(zb 33 1 (by decide))⟩⟩,⟨⟨⟨Z161,(R (R (zp true [7,11] [16] 1 0 (by decide)) u8 8) u72 72),Z161,Z161⟩,⟨(R Z1196 u95 95),(zp true [14,19,35] [] 0 0 (by decide)),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2054,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u30 30) u94 94),Z2054,Z2054⟩,(zu 55 1 [54,39,23] (by decide))⟩,⟨⟨(R u78 Z492 78),(zp true [26,35] [32] 0 1 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1411 u95 95),(zp true [19,31,41] [] 0 0 (by decide)),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨bk43.2.1.2.1.1,(zp false [18,27,39] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R (R (R (zp true [7,14,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1625,(R (zp true [28,55,62] [] 0 0 (by decide)) u56 56),Z1625,Z1625⟩,⟨bk113.1.1.1.2.2.1,(zp false [27,51,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 3 3 (by decide))⟩,⟨⟨Z1024,(R (R (R (zp true [7,38,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1024,Z1024⟩,⟨Z1864,(zp false [27,57] [40] 0 0 (by decide)),Z1864,Z1864⟩,(R (zl 51 1 [49,55,59,35,19] (by decide)) u124 124),(zb 38 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 47 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1082,(zp true [11,19,31] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨Z1890,(R (zp false [30,57] [40] 1 0 (by decide)) u95 95),Z1890,Z1890⟩,(zu 53 1 [55,49,37] (by decide))⟩,⟨⟨bk1.2.2.2.1.1,(R (R (zp true [7,37] [32] 0 1 (by decide)) u8 8) u72 72),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨(R u26 Z1255 26),(zp true [14,26,62] [] 0 0 (by decide)),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(R (zp false [9,30,57] [] 0 0 (by decide)) u95 95),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,bk113.2.2.2.2.1.1⟩,⟨⟨Z565,(zp true [31,47] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1444,(zp true [22,26,47] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨bk109.2.1.1.1.1,(R (R (zp false [20,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R u62 (R (zl 61 0 [60,63,57,45,29] (by decide)) u30 30) 62)⟩,⟨⟨Z945,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u8 8) u72 72),Z945,Z945⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u124 124),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [29,39,57] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 54 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1152,(zp true [11,28,41] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨(R u70 Z1973 70),(zp false [3,27,51] [] 0 0 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,(zu 54 1 [55,52,62] (by decide))⟩,⟨⟨Z318,(R (R (zp true [7,62] [32] 0 0 (by decide)) u8 8) u72 72),Z318,Z318⟩,⟨(R u26 Z1317 26),(zp true [14,35,62] [] 0 0 (by decide)),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2204,(zp false [17,23,53] [] 0 0 (by decide)),Z2204,Z2204⟩,(R (R (R (zl 57 1 [56,59,61,41,25] (by decide)) u90 90) u124 124) u126 126)⟩,⟨⟨(R Z616 u80 80),(zp true [47,62] [32] 0 1 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1513 u94 94) u95 95),(zp true [26,28,41] [] 0 0 (by decide)),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(R (R (zp false [23,29,57] [] 0 0 (by decide)) u30 30) u94 94),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,(R (zl 62 1 [60,58,54,46,30] (by decide)) u95 95)⟩,⟨⟨Z990,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u72 72),Z990,Z990⟩,⟨Z1778,(zp false [3,23] [46] 0 1 (by decide)),Z1778,Z1778⟩,⟨bk49.2.1.1.2.2.2,(zp false [39,57,63] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 27 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(m.conC 7 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1168,(zp true [11,41,47] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z2021,(R (R (zp false [6,18,29] [] 0 0 (by decide)) u30 30) u94 94),Z2021,Z2021⟩,(zl 54 1 [55,52,62,38,22] (by decide))⟩,⟨⟨(R Z350 u72 72),(zp true [14,47] [16] 1 0 (by decide)),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1383,(zp true [19,26,31] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [17,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z724,(R (R (zp true [7,11,62] [] 0 0 (by decide)) u8 8) u72 72),Z724,Z724⟩,⟨Z1583,(R (zp true [26,55,62] [] 0 0 (by decide)) u56 56),Z1583,Z1583⟩,⟨Z2435,(zp false [24,53,57] [] 0 0 (by decide)),Z2435,Z2435⟩,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u124 124) u126 126)⟩,⟨⟨Z1006,(R (R (R (zp true [7,35,55] [] 0 0 (by decide)) u8 8) u56 56) u72 72),Z1006,Z1006⟩,⟨Z1840,(zp false [18,23] [46] 0 1 (by decide)),Z1840,Z1840⟩,(R (zl 51 0 [50,55,59,35,19] (by decide)) u56 56),(zb 34 5 (by decide))⟩⟩,⟨⟨⟨Z165,(R (R (zp true [7,14] [32] 0 0 (by decide)) u8 8) u72 72),Z165,Z165⟩,⟨(R Z1200 u95 95),(zp true [14,19,62] [] 0 0 (by decide)),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2076,(zp false [9,17,24] [] 0 0 (by decide)),Z2076,Z2076⟩,(zu 55 1 [53,63,39] (by decide))⟩,⟨⟨(R u78 Z503 78),(zp true [26,47] [32] 0 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1415 26),(zp true [19,31,62] [] 0 0 (by decide)),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk43.2.2.1.1.1,(R (R (zp false [18,29,39] [] 0 0 (by decide)) u30 30) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R u62 bk45.2.2.2.2.1.1 62)⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u72 72),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u16 Z1633 16),(R (zp true [31,37,55] [] 0 0 (by decide)) u56 56),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.2.1.2.2,(zp false [27,57,63] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 6 0 (by decide))⟩,⟨⟨Z1028,(R (R (zp true [7,41,62] [] 0 0 (by decide)) u8 8) u72 72),Z1028,Z1028⟩,⟨Z1870,(R (R (zp false [29,33] [40] 1 0 (by decide)) u30 30) u94 94),Z1870,Z1870⟩,bk49.2.2.1.2.1,(zb 41 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 48 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z1091 u86 86),(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨bk109.1.1.2.1.1,(zp false [3,17,23] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(R (R (zl 53 1 [52,55,61,37,21] (by decide)) u86 86) u126 126)⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(R (R (zp true [7,47] [16] 0 0 (by decide)) u8 8) u72 72),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1293,(zp true [14,28,41] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [17,18,20] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R u16 Z582 16),(zp true [35,62] [32] 0 1 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1460 u90 90),(zp true [22,31,35] [] 0 0 (by decide)),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp false [20,29,63] [] 0 0 (by decide)) u30 30) u94 94),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z960,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u72 72),Z960,Z960⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [37,47,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [29,51,57] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1156,(zp true [11,28,62] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨(R u70 Z1982 70),(R (R (zp false [3,29,33] [] 0 0 (by decide)) u30 30) u94 94),(R u70 Z1982 70),(R u70 Z1982 70)⟩,(zu 54 1 [55,50,38] (by decide))⟩,⟨⟨(R Z324 u8 8),(zp true [11,28] [32] 0 1 (by decide)),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u26 Z1327 26),(zp true [14,38,47] [] 0 0 (by decide)),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨bk43.2.1.1.1.1,(zp false [17,24,57] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1517 u94 94),(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [23,39,51] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u62 (zu 63 0 [62,61,31] (by decide)) 62)⟩,⟨⟨Z994,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u72 72),Z994,Z994⟩,⟨Z1782,(zp false [3,63] [46] 0 1 (by decide)),Z1782,Z1782⟩,bk113.2.1.2.2.1,(zb 28 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 62 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1180,(R (zp true [11,47,55] [] 0 0 (by decide)) u56 56),Z1180,Z1180⟩,⟨Z2043,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u30 30) u94 94),Z2043,Z2043⟩,(zu 55 1 [54,53,63] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [14,62] [16] 1 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1389,(zp true [19,26,62] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨bk107.1.2.1.2.2.2,(zp false [17,39,63] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 59 0 [58,51,27] (by decide))⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨Z1587,(zp true [28,37,47] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨(R Z2483 u80 80),(R (R (zp false [27,29,51] [] 0 0 (by decide)) u30 30) u94 94),(R Z2483 u80 80),(R Z2483 u80 80)⟩,(R (R (zl 63 1 [61,59,55,47,31] (by decide)) u124 124) u126 126)⟩,⟨⟨Z1016,(R (R (zp true [7,37,41] [] 0 0 (by decide)) u8 8) u72 72),Z1016,Z1016⟩,⟨Z1849,(zp false [18,63] [46] 0 1 (by decide)),Z1849,Z1849⟩,(zu 51 1 [49,55,35] (by decide)),(zb 36 4 (by decide))⟩⟩,⟨⟨⟨Z176,(R (R (zp true [7,22] [32] 0 0 (by decide)) u8 8) u72 72),Z176,Z176⟩,⟨(R u22 Z1212 22),(zp true [14,22,37] [] 0 0 (by decide)),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2081,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u30 30) u94 94),Z2081,Z2081⟩,(zu 55 1 [51,63,23] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [26,62] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1420,(R (zp true [19,37,55] [] 0 0 (by decide)) u56 56),Z1420,Z1420⟩,⟨bk107.2.1.2.2.2.1,(R (R (zp false [18,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,bk45.2.2.2.2.2.2⟩,⟨⟨Z883,(R (R (zp true [7,19,41] [] 0 0 (by decide)) u8 8) u72 72),Z883,Z883⟩,⟨Z1643,(R (zp true [31,47,55] [] 0 0 (by decide)) u56 56),Z1643,Z1643⟩,⟨bk113.1.2.1.1.1,(R (R (R (zp false [29,30,53] [] 0 0 (by decide)) u30 30) u94 94) u95 95),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 11 0 (by decide))⟩,⟨⟨Z1032,(R (R (R (R (zp true [7,55,59] [] 0 0 (by decide)) u8 8) u56 56) u72 72) u124 124),Z1032,Z1032⟩,⟨Z1877,(R (R (zp false [29,51] [46] 0 1 (by decide)) u30 30) u94 94),Z1877,Z1877⟩,bk113.2.2.1.1.2.1,(zb 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 42 4 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1037,(zp true [11,14,28] [] 0 0 (by decide)),Z1037,Z1037⟩,⟨Z1883,(R (R (zp false [29,54] [40] 1 0 (by decide)) u30 30) u94 94),Z1883,Z1883⟩,bk113.2.1.2.2.2.2⟩,⟨⟨(R Z188 u72 72),(R (R (zp true [7,28] [16] 1 0 (by decide)) u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1245,(zp true [14,26,31] [] 0 0 (by decide)),Z1245,Z1245⟩,⟨Z2092,(zp false [9,27,53] [] 0 0 (by decide)),Z2092,Z2092⟩,(zl 55 1 [54,53,51,39,23] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [28,47] [16] 1 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u26 Z1426 26),(R (zp true [19,41,55] [] 0 0 (by decide)) u56 56),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk45.1.2.2.1.2.2,(zp false [18,53,57] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R (R (zp true [7,22,26] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R (R (R Z1672 u80 80) u94 94) u95 95),(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R (R Z1672 u80 80) u94 94) u95 95)⟩,⟨bk113.1.1.1.1.1,(R (R (zp false [29,33,51] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 14 5 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 51 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1102 22),(zp true [11,26,47] [] 0 0 (by decide)),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1943,(R (R (zp false [3,18,29] [] 0 0 (by decide)) u30 30) u94 94),Z1943,Z1943⟩,(zu 54 0 [52,38,22] (by decide))⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (R (zp true [7,55] [16] 1 0 (by decide)) u8 8) u56 56) u72 72),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R Z1305 u90 90),(zp true [14,31,37] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2178,(zp false [17,18,63] [] 0 0 (by decide)),Z2178,Z2178⟩,(R u62 (zu 57 0 [59,61,41] (by decide)) 62)⟩,⟨⟨Z605,(R (zp true [41,55] [32] 0 1 (by decide)) u56 56),Z605,Z605⟩,⟨(R (R Z1465 u90 90) u124 124),(zp true [22,37,47] [] 0 0 (by decide)),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk109.2.1.2.1.1,(zp false [23,27,39] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨Z980,(R (R (R (zp true [7,26,55] [] 0 0 (by decide)) u8 8) u56 56) u72 72),Z980,Z980⟩,⟨Z1756,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),Z1756,Z1756⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [29,54,57] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 25 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 59 3 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1161,(R (zp true [11,35,55] [] 0 0 (by decide)) u56 56),Z1161,Z1161⟩,⟨(R u70 Z1989 70),(R (R (zp false [3,29,57] [] 0 0 (by decide)) u30 30) u94 94),(R u70 Z1989 70),(R u70 Z1989 70)⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨Z342,(R (zp true [11,59] [32] 0 0 (by decide)) u124 124),Z342,Z342⟩,⟨Z1361,(zp true [14,47,62] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk107.1.2.2.2.2.1,(zp false [17,27,63] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk43.2.2.2.1.1⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u72 72),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1576,(zp true [26,38,47] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (R (R (zp false [24,29,30] [] 0 0 (by decide)) u30 30) u94 94) u95 95),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(R u62 (zu 63 0 [61,59,31] (by decide)) 62)⟩,⟨⟨Z999,(R (R (R (zp true [7,31,55] [] 0 0 (by decide)) u8 8) u56 56) u72 72),Z999,Z999⟩,⟨bk107.1.1.2.2.1.2,(zp false [17,23] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,bk113.2.1.1.1.2.1,(zb 31 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 62 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1190,(zp true [14,19,22] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z2049,(R (R (zp false [6,29,51] [] 0 0 (by decide)) u30 30) u94 94),Z2049,Z2049⟩,(zu 55 1 [54,51,23] (by decide))⟩,⟨⟨(R u26 Z475 26),(zp true [26,28] [16] 1 0 (by decide)),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1407 u95 95),(zp true [19,31,35] [] 0 0 (by decide)),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨bk43.2.1.2.1.2.2,(zp false [18,23,51] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zu 59 0 [63,51,27] (by decide))⟩,⟨⟨(R u16 Z784 16),(R (R (zp true [7,14,41] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1592,(R (zp true [28,47,55] [] 0 0 (by decide)) u56 56),Z1592,Z1592⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [27,30,53] [] 0 0 (by decide)) u95 95),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨Z1021,(R (R (zp true [7,38,41] [] 0 0 (by decide)) u8 8) u72 72),Z1021,Z1021⟩,⟨Z1858,(R (R (zp false [23,29] [46] 0 0 (by decide)) u30 30) u94 94),Z1858,Z1858⟩,(zl 51 1 [50,49,55,35,19] (by decide)),(zb 38 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1042,(zp true [11,14,47] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1887,(R (R (zp false [29,63] [40] 1 0 (by decide)) u30 30) u94 94),Z1887,Z1887⟩,(R u62 (R u22 (zu 53 0 [52,61,21] (by decide)) 22) 62)⟩,⟨⟨(R Z193 u72 72),(R (R (zp true [7,31] [32] 0 0 (by decide)) u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1252 u72 72),(zp true [14,26,41] [] 0 0 (by decide)),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2100 u72 72),(R (R (zp false [9,29,53] [] 0 0 (by decide)) u30 30) u94 94),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(m.sepC 56 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [31,37] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1432,(R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u124 124),Z1432,Z1432⟩,⟨(R u45 Z2312 45),(R (R (R (zp false [20,29,30] [] 0 0 (by decide)) u30 30) u94 94) u95 95),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u62 (zu 61 0 [63,57,53] (by decide)) 62)⟩,⟨⟨Z936,(R (R (zp true [7,22,37] [] 0 0 (by decide)) u8 8) u72 72),Z936,Z936⟩,⟨(R (R Z1676 u80 80) u95 95),(zp true [35,41,47] [] 0 0 (by decide)),(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨bk49.1.2.2.1.1,(R (R (zp false [29,33,63] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 54 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1149,(zp true [11,28,35] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1960,(zp false [3,23,51] [] 0 0 (by decide)),Z1960,Z1960⟩,(R (zl 54 0 [55,52,50,38,22] (by decide)) u56 56)⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R (zp true [7,59] [32] 0 0 (by decide)) u8 8) u72 72) u124 124),(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨(R u26 Z1311 26),(zp true [14,35,47] [] 0 0 (by decide)),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2201,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u30 30) u94 94),Z2201,Z2201⟩,(R u62 (R u26 (zu 57 0 [61,41,25] (by decide)) 26) 62)⟩,⟨⟨(R Z613 u80 80),(R (zp true [47,55] [32] 0 1 (by decide)) u56 56),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1490 u30 30),(R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u124 124),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨bk45.2.2.1.1.1,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u95 95)⟩,⟨⟨Z986,(R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u72 72),Z986,Z986⟩,⟨Z1772,(R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u124 124),Z1772,Z1772⟩,⟨bk113.1.2.1.2.1,(R (zp false [30,53,57] [] 0 0 (by decide)) u95 95),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1165,(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),Z1165,Z1165⟩,⟨Z2017,(zp false [3,51,63] [] 0 0 (by decide)),Z2017,Z2017⟩,(zl 54 1 [55,52,50,62,38] (by decide))⟩,⟨⟨(R Z347 u72 72),(zp true [14,31] [16] 1 0 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1377,(zp true [19,22,37] [] 0 0 (by decide)),Z1377,Z1377⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [17,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,bk107.2.2.2.1.1⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (zp true [7,11,47] [] 0 0 (by decide)) u8 8) u72 72),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1580,(R (zp true [26,47,55] [] 0 0 (by decide)) u56 56),Z1580,Z1580⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (R (zp false [24,29,53] [] 0 0 (by decide)) u30 30) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zu 63 1 [62,55,31] (by decide))⟩,⟨⟨Z1003,(R (R (zp true [7,35,38] [] 0 0 (by decide)) u8 8) u72 72),Z1003,Z1003⟩,⟨Z1833,(R (R (zp false [17,29] [46] 0 1 (by decide)) u30 30) u94 94),Z1833,Z1833⟩,(R (zl 51 0 [50,49,55,59,19] (by decide)) u56 56),(zb 33 2 (by decide))⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (zp true [7,11] [32] 0 0 (by decide)) u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1197,(zp true [14,19,38] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z2060,(R (zp false [6,30,57] [] 0 0 (by decide)) u95 95),Z2060,Z2060⟩,(zu 55 1 [53,51,63] (by decide))⟩,⟨⟨(R u78 Z496 78),(zp true [26,37] [32] 0 1 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1412 u95 95),(zp true [19,31,47] [] 0 0 (by decide)),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨bk43.2.1.2.2.2.1,(zp false [18,27,51] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zl 59 0 [58,63,51,43,27] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [7,14,62] [] 0 0 (by decide)) u8 8) u72 72),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1630,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1630,Z1630⟩,⟨bk113.1.1.1.2.2.2,(zp false [27,51,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 3 4 (by decide))⟩,⟨⟨Z1025,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u8 8) u72 72),Z1025,Z1025⟩,⟨Z1866,(zp false [27,57] [46] 0 0 (by decide)),Z1866,Z1866⟩,(m.sepC 52 (by decide)),(zb 39 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 47 4 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1083,(R (zp true [11,19,55] [] 0 0 (by decide)) u56 56),Z1083,Z1083⟩,⟨bk45.1.1.2.2.1,(R (R (zp false [3,6,29] [] 0 0 (by decide)) u30 30) u94 94),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(R (zl 53 1 [52,55,49,61,37] (by decide)) u126 126)⟩,⟨⟨(R Z218 u6 6),(R (R (zp true [7,38] [32] 0 1 (by decide)) u8 8) u72 72),(R Z218 u6 6),(R Z218 u6 6)⟩,⟨(R u26 Z1258 26),(zp true [14,28,31] [] 0 0 (by decide)),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [9,39,63] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R u16 Z576 16),(R (zp true [31,55] [32] 0 1 (by decide)) u56 56),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1445,(zp true [22,26,62] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk109.1.2.2.1.2,(R (R (zp false [20,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(R u62 (R (zl 61 0 [60,63,53,45,29] (by decide)) u30 30) 62)⟩,⟨⟨Z957,(R (R (R (zp true [7,22,55] [] 0 0 (by decide)) u8 8) u56 56) u72 72),Z957,Z957⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [35,55,62] [] 0 0 (by decide)) u56 56),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [29,39,63] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 54 5 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1153,(zp true [11,28,47] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨(R u70 Z1976 70),(zp false [3,27,53] [] 0 0 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,(zu 54 1 [55,52,38] (by decide))⟩,⟨⟨Z320,(R (R (zp true [7,62] [32] 0 1 (by decide)) u8 8) u72 72),Z320,Z320⟩,⟨(R u26 Z1321 26),(R (zp true [14,37,55] [] 0 0 (by decide)) u56 56),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2205,(zp false [17,23,54] [] 0 0 (by decide)),Z2205,Z2205⟩,(R (R (zl 57 1 [56,59,49,41,25] (by decide)) u90 90) u124 124)⟩,⟨⟨(R Z617 u80 80),(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1514 u94 94) u95 95),(zp true [26,28,47] [] 0 0 (by decide)),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(R (R (zp false [23,29,63] [] 0 0 (by decide)) u30 30) u94 94),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,(m.sepC 63 (by decide))⟩,⟨⟨Z991,(R (R (R (zp true [7,28,55] [] 0 0 (by decide)) u8 8) u56 56) u72 72),Z991,Z991⟩,⟨Z1779,(R (R (zp false [3,29] [40] 1 0 (by decide)) u30 30) u94 94),Z1779,Z1779⟩,⟨bk49.2.1.1.1.2.1,(zp false [53,57,63] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 28 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 61 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1175,(R (zp true [11,41,55] [] 0 0 (by decide)) u56 56),Z1175,Z1175⟩,⟨Z2032,(zp false [6,18,53] [] 0 0 (by decide)),Z2032,Z2032⟩,(zl 54 1 [55,50,62,38,22] (by decide))⟩,⟨⟨(R Z351 u72 72),(zp true [14,47] [32] 0 1 (by decide)),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1384,(zp true [19,26,38] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R u16 Z727 16),(R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1584,(zp true [28,31,35] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨(R u16 Z2455 16),(R (R (R (zp false [27,29,30] [] 0 0 (by decide)) u30 30) u94 94) u95 95),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(R (R (zl 63 1 [62,61,59,55,31] (by decide)) u124 124) u126 126)⟩,⟨⟨Z1007,(R (R (R (zp true [7,35,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1007,Z1007⟩,⟨Z1841,(R (R (zp false [18,29] [40] 1 0 (by decide)) u30 30) u94 94),Z1841,Z1841⟩,(R (zl 51 0 [49,55,59,35,19] (by decide)) u56 56),(zb 35 1 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R (zp true [7,14] [32] 0 1 (by decide)) u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1201,(zp true [14,22,26] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2077,(R (R (zp false [9,17,29] [] 0 0 (by decide)) u30 30) u94 94),Z2077,Z2077⟩,(zu 55 1 [53,63,23] (by decide))⟩,⟨⟨(R Z509 u90 90),(R (zp true [26,55] [16] 1 0 (by decide)) u56 56),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1416 26),(zp true [19,35,37] [] 0 0 (by decide)),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp false [18,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R u62 bk45.2.2.2.1.2.2 62)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [7,19,35] [] 0 0 (by decide)) u8 8) u72 72),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1634,(zp true [31,37,62] [] 0 0 (by decide)),Z1634,Z1634⟩,⟨bk113.1.1.2.2.1,(R (R (R (zp false [29,30,33] [] 0 0 (by decide)) u30 30) u94 94) u95 95),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 6 1 (by decide))⟩,⟨⟨Z1029,(R (R (R (zp true [7,47,55] [] 0 0 (by decide)) u8 8) u56 56) u72 72),Z1029,Z1029⟩,⟨Z1873,(R (R (zp false [29,33] [46] 0 1 (by decide)) u30 30) u94 94),Z1873,Z1873⟩,bk49.2.1.2.2.1,(zb 41 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 48 2 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R Z1093 u86 86),(zp true [11,26,28] [] 0 0 (by decide)),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨bk109.1.1.2.2.1,(R (R (zp false [3,17,29] [] 0 0 (by decide)) u30 30) u94 94),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(R (R (zl 53 1 [52,49,61,37,21] (by decide)) u86 86) u126 126)⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(R (R (zp true [7,47] [16] 1 0 (by decide)) u8 8) u72 72),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1296,(zp true [14,28,47] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨Z2155,(zp false [17,18,23] [] 0 0 (by decide)),Z2155,Z2155⟩,(R u62 (zu 57 0 [56,59,61] (by decide)) 62)⟩,⟨⟨Z589,(zp true [37,41] [32] 0 1 (by decide)),Z589,Z589⟩,⟨(R (R Z1461 u90 90) u124 124),(zp true [22,31,47] [] 0 0 (by decide)),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk109.1.2.2.1.1,(zp false [20,53,57] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zu 62 0 [63,58,54] (by decide))⟩,⟨⟨Z962,(R (R (zp true [7,26,35] [] 0 0 (by decide)) u8 8) u72 72),Z962,Z962⟩,⟨Z1731,(R (zp true [41,47,55] [] 0 0 (by decide)) u56 56),Z1731,Z1731⟩,⟨bk113.1.2.2.1.2.1,(R (R (zp false [29,51,63] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 59 0 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1157,(zp true [11,31,47] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨(R u70 Z1984 70),(R (R (zp false [3,29,39] [] 0 0 (by decide)) u30 30) u94 94),(R u70 Z1984 70),(R u70 Z1984 70)⟩,(zu 54 1 [55,50,22] (by decide))⟩,⟨⟨(R Z325 u8 8),(zp true [11,47] [32] 0 1 (by decide)),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R (R u26 Z1329 26) u30 30),(zp true [14,41,47] [] 0 0 (by decide)),(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u30 30) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,bk43.2.2.2.2.1.1⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1518 u95 95),(zp true [26,31,62] [] 0 0 (by decide)),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨bk109.2.1.2.2.1,(zp false [23,51,57] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zu 63 0 [62,59,47] (by decide))⟩,⟨⟨Z995,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u72 72),Z995,Z995⟩,⟨Z1784,(R (R (zp false [6,29] [40] 1 0 (by decide)) u30 30) u94 94),Z1784,Z1784⟩,bk113.2.1.2.1.2.1,(zb 28 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(m.conC 6 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1181,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z1181,Z1181⟩,⟨Z2044,(zp false [6,27,53] [] 0 0 (by decide)),Z2044,Z2044⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [14,62] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1390,(zp true [19,28,31] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨bk107.1.2.1.2.2.1,(zp false [17,51,63] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zu 59 0 [57,63,51] (by decide))⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1588,(R (zp true [28,37,55] [] 0 0 (by decide)) u56 56),Z1588,Z1588⟩,⟨(R Z2484 u80 80),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u30 30) u94 94),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(zb 0 2 (by decide))⟩,⟨⟨Z1017,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u72 72),Z1017,Z1017⟩,⟨Z1850,(R (R (zp false [20,29] [40] 1 0 (by decide)) u30 30) u94 94),Z1850,Z1850⟩,(zu 51 1 [49,55,19] (by decide)),(zb 37 0 (by decide))⟩⟩,⟨⟨⟨Z177,(R (R (zp true [7,22] [32] 0 1 (by decide)) u8 8) u72 72),Z177,Z177⟩,⟨(R (R Z1226 u8 8) u56 56),(zp true [14,22,41] [] 0 0 (by decide)),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2083,(zp false [9,24,27] [] 0 0 (by decide)),Z2083,Z2083⟩,(zu 55 1 [51,39,23] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [28,31] [16] 1 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1422,(zp true [19,37,62] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.2.1.2.2.1.2,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R u26 (R u22 Z894 22) 26),(R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u72 72),(R u26 (R u22 Z894 22) 26),(R u26 (R u22 Z894 22) 26)⟩,⟨(R u16 Z1644 16),(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk113.1.1.2.2.2.2,(R (R (R (zp false [29,30,54] [] 0 0 (by decide)) u30 30) u94 94) u95 95),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 11 4 (by decide))⟩,⟨⟨Z1033,(R (R (R (zp true [7,55,62] [] 0 0 (by decide)) u8 8) u56 56) u72 72),Z1033,Z1033⟩,⟨Z1879,(R (R (zp false [29,53] [40] 0 0 (by decide)) u30 30) u94 94),Z1879,Z1879⟩,bk113.2.2.1.1.1,(zb 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 44 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1038,(zp true [11,14,35] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1884,(R (R (zp false [29,57] [40] 1 0 (by decide)) u30 30) u94 94),Z1884,Z1884⟩,bk113.2.1.2.2.2.1⟩,⟨⟨(R Z189 u72 72),(R (R (zp true [7,28] [32] 0 0 (by decide)) u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1248 u72 72) u86 86),(zp true [14,26,35] [] 0 0 (by decide)),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R Z2097 u72 72),(zp false [9,27,57] [] 0 0 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(zl 55 1 [54,53,63,39,23] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(zp true [28,47] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u26 Z1428 26),(R (zp true [19,47,55] [] 0 0 (by decide)) u56 56),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk45.1.2.2.1.2.1,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u30 30) u94 94),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,bk109.2.2.1.2.1⟩,⟨⟨(R Z932 u86 86),(R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u72 72),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R (R Z1673 u94 94) u95 95),(zp true [35,37,47] [] 0 0 (by decide)),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u113 Z2521 113),(R (R (zp false [29,33,53] [] 0 0 (by decide)) u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 15 3 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 51 4 (by decide)),Z35,Z35⟩,⟨(R u22 Z1108 22),(R (zp true [11,26,55] [] 0 0 (by decide)) u56 56),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1944,(zp false [3,18,51] [] 0 0 (by decide)),Z1944,Z1944⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨bk65.2.2.1.1.1,(R (R (R (zp true [7,55] [32] 0 0 (by decide)) u8 8) u56 56) u72 72),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1306,(zp true [14,31,41] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2179,(R (R (zp false [17,20,29] [] 0 0 (by decide)) u30 30) u94 94),Z2179,Z2179⟩,(R u62 (R u26 (zu 57 0 [59,61,25] (by decide)) 26) 62)⟩,⟨⟨Z607,(zp true [41,62] [16] 1 0 (by decide)),Z607,Z607⟩,⟨Z1466,(R (zp true [22,47,55] [] 0 0 (by decide)) u56 56),Z1466,Z1466⟩,⟨(R u109 Z2328 109),(R (R (R (zp false [23,29,30] [] 0 0 (by decide)) u30 30) u94 94) u95 95),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨Z983,(R (R (R (zp true [7,26,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z983,Z983⟩,⟨Z1768,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u124 124),Z1768,Z1768⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [29,54,63] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 25 4 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 59 4 (by decide)),Z88,Z88⟩,⟨Z1162,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z1162,Z1162⟩,⟨Z1990,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u30 30) u94 94),Z1990,Z1990⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨Z343,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),Z343,Z343⟩,⟨Z1365,(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u124 124),Z1365,Z1365⟩,⟨bk107.1.2.2.2.2.2,(R (R (R (zp false [17,29,30] [] 0 0 (by decide)) u30 30) u94 94) u95 95),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,bk43.2.2.1.2.2.2⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u72 72),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1577,(zp true [26,41,47] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (R (zp false [24,29,33] [] 0 0 (by decide)) u30 30) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(R u62 (zu 63 0 [61,47,31] (by decide)) 62)⟩,⟨⟨Z1000,(R (R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1000,Z1000⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp false [17,29] [40] 0 0 (by decide)) u30 30) u94 94),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,(zl 50 1 [51,54,58,34,18] (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 62 5 (by decide)),Z139,Z139⟩,⟨Z1193,(zp true [14,19,28] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2050,(R (R (zp false [6,29,53] [] 0 0 (by decide)) u30 30) u94 94),Z2050,Z2050⟩,(zu 55 1 [54,63,39] (by decide))⟩,⟨⟨(R u26 Z479 26),(zp true [26,28] [32] 0 1 (by decide)),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R Z1408 u95 95),(zp true [19,31,37] [] 0 0 (by decide)),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [18,24,29] [] 0 0 (by decide)) u30 30) u94 94),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zl 59 0 [58,57,63,51,27] (by decide))⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [7,14,47] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1594,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z1594,Z1594⟩,⟨(R u49 Z2505 49),(R (zp false [27,30,57] [] 0 0 (by decide)) u95 95),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 3 0 (by decide))⟩,⟨⟨Z1022,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u8 8) u72 72),Z1022,Z1022⟩,⟨Z1859,(R (R (zp false [23,29] [46] 0 1 (by decide)) u30 30) u94 94),Z1859,Z1859⟩,(R (zl 51 1 [50,49,59,35,19] (by decide)) u124 124),(zb 38 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 47 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u22 Z1044 22),(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1888,(R (R (zp false [29,63] [46] 0 0 (by decide)) u30 30) u94 94),Z1888,Z1888⟩,(R u62 (R u22 (zu 53 0 [61,37,21] (by decide)) 22) 62)⟩,⟨⟨Z194,(R (R (zp true [7,31] [32] 0 1 (by decide)) u8 8) u72 72),Z194,Z194⟩,⟨(R (R Z1253 u72 72) u86 86),(zp true [14,26,47] [] 0 0 (by decide)),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R Z2101 u72 72),(R (R (zp false [9,29,57] [] 0 0 (by decide)) u30 30) u94 94),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(zl 56 0 [57,58,60,40,24] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [31,41] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1433,(R (zp true [19,55,62] [] 0 0 (by decide)) u56 56),Z1433,Z1433⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp false [20,29,33] [] 0 0 (by decide)) u30 30) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R u62 (zl 61 0 [60,63,57,53,45] (by decide)) 62)⟩,⟨⟨Z941,(R (R (zp true [7,22,38] [] 0 0 (by decide)) u8 8) u72 72),Z941,Z941⟩,⟨(R (R Z1677 u80 80) u94 94),(R (zp true [35,41,55] [] 0 0 (by decide)) u56 56),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [29,39,51] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 18 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 54 2 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1150,(zp true [11,28,37] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1964,(R (R (zp false [3,24,29] [] 0 0 (by decide)) u30 30) u94 94),Z1964,Z1964⟩,(R (zl 54 0 [55,52,62,38,22] (by decide)) u56 56)⟩,⟨⟨Z300,(R (R (R (zp true [7,59] [32] 0 1 (by decide)) u8 8) u72 72) u124 124),Z300,Z300⟩,⟨(R u26 Z1315 26),(R (zp true [14,35,55] [] 0 0 (by decide)) u56 56),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2202,(zp false [17,23,39] [] 0 0 (by decide)),Z2202,Z2202⟩,(R (R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124) u126 126)⟩,⟨⟨(R Z614 u80 80),(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1509,(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),Z1509,Z1509⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(R (R (zp false [23,29,53] [] 0 0 (by decide)) u30 30) u94 94),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u95 95)⟩,⟨⟨Z988,(R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u72 72),Z988,Z988⟩,⟨Z1774,(zp false [3,17] [46] 0 1 (by decide)),Z1774,Z1774⟩,⟨Z2574,(R (zp false [30,57,63] [] 0 0 (by decide)) u95 95),Z2574,Z2574⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 61 0 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1166,(zp true [11,37,62] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z2018,(zp false [3,57,63] [] 0 0 (by decide)),Z2018,Z2018⟩,(zl 54 1 [55,52,50,62,22] (by decide))⟩,⟨⟨(R Z348 u72 72),(zp true [14,37] [32] 0 1 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1378,(zp true [19,22,62] [] 0 0 (by decide)),Z1378,Z1378⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [17,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R (R (zp true [7,11,55] [] 0 0 (by decide)) u8 8) u56 56) u72 72),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1581,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1581,Z1581⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (zp false [24,29,57] [] 0 0 (by decide)) u30 30) u94 94),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zu 63 1 [62,47,31] (by decide))⟩,⟨⟨Z1004,(R (R (zp true [7,35,41] [] 0 0 (by decide)) u8 8) u72 72),Z1004,Z1004⟩,⟨Z1837,(zp false [17,51] [46] 0 1 (by decide)),Z1837,Z1837⟩,(R (zl 51 0 [50,49,55,35,19] (by decide)) u56 56),(zb 33 4 (by decide))⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R (zp true [7,11] [32] 0 1 (by decide)) u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1198 u95 95),(R (zp true [14,19,55] [] 0 0 (by decide)) u56 56),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R (R Z2072 u8 8) u56 56),(zp false [6,53,54] [] 0 0 (by decide)),(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨(R u78 Z498 78),(zp true [26,41] [32] 0 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1413,(R (zp true [19,31,55] [] 0 0 (by decide)) u56 56),Z1413,Z1413⟩,⟨bk43.2.1.2.2.2.2,(R (R (R (zp false [18,29,30] [] 0 0 (by decide)) u30 30) u94 94) u95 95),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zl 59 0 [57,63,51,43,27] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [7,19,22] [] 0 0 (by decide)) u8 8) u72 72),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u16 Z1631 16),(zp true [31,35,62] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.1.1.1.2.2,(zp false [27,53,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 3 5 (by decide))⟩,⟨⟨Z1026,(R (R (R (zp true [7,41,55] [] 0 0 (by decide)) u8 8) u56 56) u72 72),Z1026,Z1026⟩,⟨Z1867,(R (R (R (zp false [29,30] [40] 0 0 (by decide)) u30 30) u94 94) u95 95),Z1867,Z1867⟩,bk49.2.2.1.1.2.2,(zb 39 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(m.conC 10 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R Z1089 u86 86),(zp true [11,22,37] [] 0 0 (by decide)),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨bk45.1.2.1.1.2.1,(R (R (zp false [3,9,29] [] 0 0 (by decide)) u30 30) u94 94),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,(R (R (zl 53 1 [52,55,49,61,21] (by decide)) u86 86) u126 126)⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(R (R (zp true [7,41] [16] 1 0 (by decide)) u8 8) u72 72),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1267,(zp true [14,28,35] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [9,53,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R u16 Z577 16),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1447,(zp true [22,28,47] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨bk109.2.1.1.2.2.2,(R (R (zp false [20,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(R u62 (R (zl 61 0 [60,57,53,45,29] (by decide)) u30 30) 62)⟩,⟨⟨Z958,(R (R (R (zp true [7,22,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z958,Z958⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [37,47,55] [] 0 0 (by decide)) u56 56),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [29,51,53] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 9 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1154,(R (zp true [11,28,55] [] 0 0 (by decide)) u56 56),Z1154,Z1154⟩,⟨(R u70 Z1979 70),(zp false [3,27,63] [] 0 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,(zu 54 1 [55,52,22] (by decide))⟩,⟨⟨(R Z321 u8 8),(zp true [11,14] [16] 1 0 (by decide)),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u26 Z1322 26),(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2206,(zp false [17,24,27] [] 0 0 (by decide)),Z2206,Z2206⟩,(R (R (zl 57 1 [56,61,49,41,25] (by decide)) u90 90) u126 126)⟩,⟨⟨Z618,(R (zp true [55,62] [32] 0 1 (by decide)) u56 56),Z618,Z618⟩,⟨(R (R Z1515 u94 94) u95 95),(zp true [26,28,62] [] 0 0 (by decide)),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨bk109.2.2.1.1.1,(R (zp false [23,30,57] [] 0 0 (by decide)) u95 95),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(R u62 (zu 63 0 [62,61,59] (by decide)) 62)⟩,⟨⟨Z992,(R (R (R (zp true [7,28,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z992,Z992⟩,⟨Z1780,(R (R (zp false [3,29] [46] 0 1 (by decide)) u30 30) u94 94),Z1780,Z1780⟩,bk49.2.1.1.1.1,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 61 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1177,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1177,Z1177⟩,⟨Z2035,(R (R (zp false [6,20,29] [] 0 0 (by decide)) u30 30) u94 94),Z2035,Z2035⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨Z406,(R (zp true [14,55] [32] 0 1 (by decide)) u56 56),Z406,Z406⟩,⟨Z1385,(R (zp true [19,26,55] [] 0 0 (by decide)) u56 56),Z1385,Z1385⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [17,30,57] [] 0 0 (by decide)) u95 95),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [7,14,22] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1585,(zp true [28,31,41] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨Z2456,(R (R (zp false [27,29,33] [] 0 0 (by decide)) u30 30) u94 94),Z2456,Z2456⟩,(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u124 124) u126 126)⟩,⟨⟨Z1008,(R (R (zp true [7,35,62] [] 0 0 (by decide)) u8 8) u72 72),Z1008,Z1008⟩,⟨Z1843,(R (R (zp false [18,29] [46] 0 1 (by decide)) u30 30) u94 94),Z1843,Z1843⟩,(zu 51 1 [50,55,35] (by decide)),(zb 35 2 (by decide))⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R (zp true [7,19] [16] 1 0 (by decide)) u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u22 Z1203 22),(zp true [14,22,28] [] 0 0 (by decide)),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2078,(R (R (zp false [9,20,29] [] 0 0 (by decide)) u30 30) u94 94),Z2078,Z2078⟩,(zu 55 1 [53,39,23] (by decide))⟩,⟨⟨Z512,(R (zp true [26,55] [32] 0 1 (by decide)) u56 56),Z512,Z512⟩,⟨(R u26 Z1417 26),(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [18,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R u62 bk45.2.2.2.1.2.1 62)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u72 72),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u16 Z1635 16),(R (zp true [31,38,55] [] 0 0 (by decide)) u56 56),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨bk113.1.1.2.1.2.1,(R (R (R (zp false [29,30,39] [] 0 0 (by decide)) u30 30) u94 94) u95 95),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 6 2 (by decide))⟩,⟨⟨Z1030,(R (R (R (zp true [7,47,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1030,Z1030⟩,⟨Z1875,(R (R (zp false [29,39] [46] 0 1 (by decide)) u30 30) u94 94),Z1875,Z1875⟩,bk113.2.2.1.2.1,(zb 41 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 48 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1094,(zp true [11,26,37] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(R (R (zl 53 1 [55,49,61,37,21] (by decide)) u86 86) u126 126)⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [7,47] [32] 0 0 (by decide)) u8 8) u72 72),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R Z1301 u90 90),(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2175,(R (R (zp false [17,18,29] [] 0 0 (by decide)) u30 30) u94 94),Z2175,Z2175⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨Z593,(R (zp true [37,55] [32] 0 1 (by decide)) u56 56),Z593,Z593⟩,⟨(R (R Z1462 u90 90) u124 124),(R (zp true [22,31,55] [] 0 0 (by decide)) u56 56),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨bk109.1.2.1.2.2.1,(zp false [20,57,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zu 62 0 [63,54,30] (by decide))⟩,⟨⟨Z967,(R (R (zp true [7,26,37] [] 0 0 (by decide)) u8 8) u72 72),Z967,Z967⟩,⟨Z1742,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z1742,Z1742⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [29,53,54] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 23 4 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 59 1 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1158,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z1158,Z1158⟩,⟨(R u70 Z1985 70),(R (R (zp false [3,29,51] [] 0 0 (by decide)) u30 30) u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,(zu 54 1 [55,62,38] (by decide))⟩,⟨⟨Z326,(R (zp true [11,55] [32] 0 1 (by decide)) u56 56),Z326,Z326⟩,⟨(R (R u26 Z1330 26) u30 30),(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨bk43.1.2.1.2.2.2,(zp false [17,27,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,bk43.2.2.2.2.1.2⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [7,11,26] [] 0 0 (by decide)) u8 8) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1573,(zp true [26,35,47] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [23,57,63] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zu 63 0 [62,59,31] (by decide))⟩,⟨⟨Z996,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72),Z996,Z996⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp false [9,29] [40] 1 0 (by decide)) u30 30) u94 94),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,bk113.2.1.2.1.1,(zb 30 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 62 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1184,(zp true [11,47,62] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z2046,(zp false [6,27,57] [] 0 0 (by decide)),Z2046,Z2046⟩,(zu 55 1 [54,53,23] (by decide))⟩,⟨⟨Z455,(zp true [19,31] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1394,(zp true [19,28,47] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [18,20,29] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zu 59 0 [57,63,27] (by decide))⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨Z1589,(zp true [28,41,47] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R Z2485 u80 80),(R (R (zp false [27,29,54] [] 0 0 (by decide)) u30 30) u94 94),(R Z2485 u80 80),(R Z2485 u80 80)⟩,(m.conC 2 (by decide))⟩,⟨⟨Z1018,(R (R (R (zp true [7,37,55] [] 0 0 (by decide)) u8 8) u56 56) u72 72),Z1018,Z1018⟩,⟨Z1852,(R (R (zp false [20,29] [46] 0 1 (by decide)) u30 30) u94 94),Z1852,Z1852⟩,(zu 51 1 [55,35,19] (by decide)),(zb 37 1 (by decide))⟩⟩,⟨⟨⟨Z181,(R (R (zp true [7,26] [16] 1 0 (by decide)) u8 8) u72 72),Z181,Z181⟩,⟨Z1232,(zp true [14,22,47] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨Z2086,(R (R (zp false [9,24,29] [] 0 0 (by decide)) u30 30) u94 94),Z2086,Z2086⟩,(zu 55 1 [63,39,23] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [28,31] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1423,(R (zp true [19,38,55] [] 0 0 (by decide)) u56 56),Z1423,Z1423⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [18,30,57] [] 0 0 (by decide)) u95 95),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R u22 Z895 22),(R (R (R (zp true [7,19,55] [] 0 0 (by decide)) u8 8) u56 56) u72 72),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨(R u16 Z1645 16),(zp true [31,47,62] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk113.1.1.2.2.2.1,(R (R (R (zp false [29,30,57] [] 0 0 (by decide)) u30 30) u94 94) u95 95),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 11 5 (by decide))⟩,⟨⟨Z1034,(R (R (R (zp true [7,59,62] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1034,Z1034⟩,⟨Z1880,(R (R (zp false [29,53] [40] 1 0 (by decide)) u30 30) u94 94),Z1880,Z1880⟩,bk113.2.2.2.1.1,(zb 42 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
