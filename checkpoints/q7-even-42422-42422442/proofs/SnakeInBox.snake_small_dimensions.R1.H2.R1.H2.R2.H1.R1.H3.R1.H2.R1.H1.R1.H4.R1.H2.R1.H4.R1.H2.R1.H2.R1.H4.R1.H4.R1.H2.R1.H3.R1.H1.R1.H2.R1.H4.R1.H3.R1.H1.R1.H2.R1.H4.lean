import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s39443 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 1071971071664439334) (lf 57349)) (node (lf 57727112224777) (lf 900825489529700416) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377247941) (lf 900825483422728238) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 950363986925699122) (lf 7852564549) (lf 7852564549))) (node (node (lf 109960357789828) (lf 3195197) (lf 1071971073275052094) (lf 109960357789828)) (node (lf 91277957880799342247591950) (lf 819749700785061918) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12249124504285601153036) (lf 8265006138411358617658) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16846282987) (lf 8560036922513145774088) (lf 16846282987) (lf 16846282987))) (node (node (lf 7748434236364146507923) (lf 3260781) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220062870) (lf 123156845821992) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 64327135043605) (lf 8855392030659290234956) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 114359947870222) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10551960982613777399830) (lf 112163272884264) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2072765) (lf 1135043453861691432) (lf 2072765) (lf 2072765)) (node (lf 2056347) (lf 950356288330924052) (lf 2056347) (lf 2056347)) (node (lf 1121531563521933528) (lf 114361021759536) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1597575) (lf 3424531) (lf 7010564485504485965872) (lf 1597575)) (node (lf 837764100167843978) (lf 1135012667535654947) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1646665) (lf 1135020364117164078) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 1071972722542493758) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476885643) (lf 3293509) (lf 11476885643) (lf 11476885643)) (node (lf 16107577516) (lf 1008893184392413214) (lf 16107577516) (lf 16107577516)) (node (lf 8707800064226900869260) (lf 8855364999165921312826) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639725) (lf 936852085713371144) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2080563219) (lf 3178869) (lf 2080563219) (lf 2080563219)) (node (lf 67624193466427) (lf 864791188308672552) (lf 67624193466427) (lf 67624193466427)) (node (lf 974919) (lf 130856044576863) (lf 974919) (lf 974919)) (node (lf 7852679219) (lf 8707655914397899292686) (lf 7852679219) (lf 7852679219))) (node (node (lf 15100813471) (lf 123158389948512) (lf 15100813471) (lf 15100813471)) (node (lf 106115691405495) (lf 954863188104085558) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810637) (lf 116011228725310) (lf 1810637) (lf 1810637)) (node (lf 68727329366077) (lf 114361961283646) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10000343173) (lf 3260709) (lf 9002893910262034235440) (lf 10000343173)) (node (lf 103915728511117) (lf 1135019269370642508) (lf 103915728511117) (lf 103915728511117)) (node (lf 119310502109321) (lf 7527136373262611120182) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642343) (lf 1099008065611399276) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2080497675) (lf 3539279) (lf 2080497675) (lf 2080497675)) (node (lf 133603213631667) (lf 7379562407478526738462) (lf 133603213631667) (lf 133603213631667)) (node (lf 1071971074416656582) (lf 7822338327135587500096) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856929871) (lf 6936615359831718608908) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1269787) (lf 3539325) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 1116994970222805032) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973385289) (lf 1062965519663857672) (lf 5973385289) (lf 5973385289)) (node (lf 13724936101522781798484) (lf 6494001592850987663380) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1315106069256880132) (lf 136352529055790) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1441187619047702576) (lf 927853684967718988) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 876645) (lf 950352991003951142) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 1099009161700474990) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13355786375) (lf 3457327) (lf 8781505966376422457404) (lf 13355786375)) (node (lf 34637904994343) (lf 1135043456478969976) (lf 34637904994343) (lf 34637904994343)) (node (lf 99740291179273090748661770) (lf 8855355989767643299894) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117024664621465828) (lf 846764700003172360) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1006739465) (lf 3490145) (lf 1006739465) (lf 1006739465)) (node (lf 134153036398740) (lf 9150512888952648220702) (lf 134153036398740) (lf 134153036398740)) (node (lf 1080978823360118984) (lf 9298239982621621616704) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1080995317913796814) (lf 7010564465713276665868) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10403094669) (lf 1080971123556745246) (lf 10403094669) (lf 10403094669)) (node (lf 173731159187514) (lf 1008918473160097832) (lf 173731159187514) (lf 173731159187514)) (node (lf 761931) (lf 950349690858405902) (lf 761931) (lf 761931)) (node (lf 16712130791) (lf 855775199403425830) (lf 16712130791) (lf 16712130791))) (node (node (lf 1035927981061849222) (lf 900822184887795747) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1614019) (lf 1135043457082949752) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 950367284923760682) (lf 1892547) (lf 1892547)) (node (lf 1974497) (lf 6936741474914936373286) (lf 1974497) (lf 1974497))))) (node (node (node (node (lf 155655) (lf 3383707) (lf 9002803834970951778346) (lf 155655)) (node (lf 7046766601) (lf 918839882200670272) (lf 7046766601) (lf 7046766601)) (node (lf 8412670170696942895236) (lf 1008911876090232878) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 1062965522482430002) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 3211583) (lf 1062977069367787624) (lf 1138699)) (node (lf 3288719401) (lf 918828892587393054) (lf 3288719401) (lf 3288719401)) (node (lf 130305886871749) (lf 7600959380553625829434) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 936842190108573704) (lf 15772246187) (lf 15772246187))) (node (node (lf 1243039678052057092) (lf 3211631) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 8120705079) (lf 100059182383144) (lf 8120705079) (lf 8120705079)) (node (lf 134704738771141) (lf 9298167931624653324364) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175177961) (lf 1098966279539032078) (lf 16175177961) (lf 16175177961))) (node (node (lf 88521357615255) (lf 136350381572136) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738356244527) (lf 109962706092078) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321741) (lf 950367283447365652) (lf 6510321741) (lf 6510321741)) (node (lf 8255332411) (lf 1098975076840013872) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1597587) (lf 3375385) (lf 936852088397725744) (lf 1597587)) (node (lf 1053944578863022218) (lf 954873085252239432) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12101532526851584983048) (lf 1135030259721961518) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 6912794663) (lf 1062957271447396420) (lf 6912794663) (lf 6912794663))) (node (node (lf 5167489035) (lf 3424585) (lf 5167489035) (lf 5167489035)) (node (lf 1466419) (lf 6863008537417445982238) (lf 1466419) (lf 1466419)) (node (lf 1695823) (lf 9298113878533520130106) (lf 1695823) (lf 1695823)) (node (lf 132507057627309) (lf 9002857859474782650376) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671546515) (lf 3342709) (lf 10671546515) (lf 10671546515)) (node (lf 33539064422427) (lf 954863182198259752) (lf 33539064422427) (lf 33539064422427)) (node (lf 1777863) (lf 116009215262728) (lf 1777863) (lf 1777863)) (node (lf 16577880243) (lf 8781496933888400261134) (lf 16577880243) (lf 16577880243))) (node (node (lf 319523) (lf 136350985551939) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 1135007173199233078) (lf 12953575607) (lf 12953575607)) (node (lf 778271) (lf 130856044986478) (lf 778271) (lf 778271)) (node (lf 14020088513050675216444) (lf 1098982773421408318) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 11074117765) (lf 3211559) (lf 1098992670099800112) (lf 11074117765)) (node (lf 130304812884133) (lf 1117005970372755534) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035209) (lf 8855301946572114755638) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129453998121) (lf 936825697433911304) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5301854223) (lf 3359063) (lf 5301854223) (lf 5301854223)) (node (lf 16443220147) (lf 8265006123018195828766) (lf 16443220147) (lf 16443220147)) (node (lf 1071970524325265550) (lf 9298077853035035983936) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129856700463) (lf 801728703997820940) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3959644179) (lf 107212987236382) (lf 3959644179) (lf 3959644179)) (node (lf 138001260109995) (lf 927847081589604392) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120967257) (lf 950350790235832332) (lf 8120967257) (lf 8120967257)) (node (lf 16443662549) (lf 8707655917696434176020) (lf 16443662549) (lf 16443662549))) (node (node (lf 1368103) (lf 878304194132918326) (lf 1368103) (lf 1368103)) (node (lf 106115691323553) (lf 1117004869317623884) (lf 106115691323553) (lf 106115691323553)) (node (lf 942183) (lf 950362886608748582) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 936839992964333604) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208417415) (lf 3162419) (lf 9002893916859104002108) (lf 11208417415)) (node (lf 61027123601455) (lf 819741997224230942) (lf 61027123601455) (lf 61027123601455)) (node (lf 15772278987) (lf 8855392018564662329398) (lf 15772278987) (lf 15772278987)) (node (lf 1117024664621449416) (lf 1044923083607834632) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 149534520999944) (lf 3195235) (lf 149534520999944) (lf 149534520999944)) (node (lf 4228309031) (lf 9150593953745941037086) (lf 4228309031) (lf 4228309031)) (node (lf 1728595) (lf 7822347338732888768584) (lf 1728595) (lf 1728595)) (node (lf 62129856913457) (lf 936853185493450764) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12684894349) (lf 1134996726899245086) (lf 12684894349) (lf 12684894349)) (node (lf 12953559227) (lf 1008919572671741992) (lf 12953559227) (lf 12953559227)) (node (lf 614427) (lf 950357387439915022) (lf 614427) (lf 614427)) (node (lf 2023655) (lf 1071947981517602854) (lf 2023655) (lf 2023655))) (node (node (lf 57727112241189) (lf 927843783054745658) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 918834384642424878) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 1071972721200316458) (lf 1925283) (lf 1925283)) (node (lf 16980582593) (lf 936845490656772134) (lf 16980582593) (lf 16980582593))))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 8707709972986590625834) (lf 1106053)) (node (lf 10994520702000933650442) (lf 954870336271843392) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6912860231) (lf 927851479636181038) (lf 6912860231) (lf 6912860231)) (node (lf 15906676933) (lf 950367286131720252) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033517067) (lf 3408193) (lf 9003083094431732973676) (lf 5033517067)) (node (lf 7583703087) (lf 1116987276192055326) (lf 7583703087) (lf 7583703087)) (node (lf 114912724033677) (lf 9150485882748046737466) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930661) (lf 7010555456314998652936) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14295408773) (lf 3342703) (lf 14295408773) (lf 14295408773)) (node (lf 532521) (lf 112155286683688) (lf 532521) (lf 532521)) (node (lf 8117540287063797563540) (lf 9298239993616737894484) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175177905) (lf 936839991487938574) (lf 16175177905) (lf 16175177905))) (node (node (lf 105014032031887) (lf 11543101475) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356146207) (lf 123156845821998) (lf 35738356146207) (lf 35738356146207)) (node (lf 8389369933) (lf 1071972719723921428) (lf 8389369933) (lf 8389369933)) (node (lf 16980598971) (lf 855787294031331388) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2483101701) (lf 3408159) (lf 9002857881465015205936) (lf 2483101701)) (node (lf 130304007577771) (lf 1135017070347386952) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147973) (lf 7084387493895012302902) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 129756533751916) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758472331) (lf 3342667) (lf 13758472331) (lf 13758472331)) (node (lf 11289920813158002606098) (lf 7600878300367170224158) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12322920488879339913230) (lf 9298276008120105762874) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104127393965) (lf 8707745983091911983112) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12282159239) (lf 3449251) (lf 12282159239) (lf 12282159239)) (node (lf 67623924949035) (lf 1135007169977434152) (lf 67623924949035) (lf 67623924949035)) (node (lf 2023635) (lf 950356287525617672) (lf 2023635) (lf 2023635)) (node (lf 68727597867123) (lf 1044949472289554446) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1368227) (lf 107215269134382) (lf 1368227) (lf 1368227)) (node (lf 12819325087) (lf 1080966176693944378) (lf 12819325087) (lf 12819325087)) (node (lf 1585320401457348696) (lf 950356289404665892) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16980599021) (lf 129756332032108) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 13221798021) (lf 3424553) (lf 8707709977384637136946) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 1117009268907638868) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560226109437932765320) (lf 7600959378354602573878) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751456828358694338600) (lf 9002650693891923230728) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 43433863667727) (lf 3359067) (lf 43433863667727) (lf 43433863667727)) (node (lf 12684927125) (lf 7600959365160463040542) (lf 12684927125) (lf 12684927125)) (node (lf 123709085573321) (lf 8265096213702441074752) (lf 123709085573321) (lf 123709085573321)) (node (lf 13503516619794991923246) (lf 1062937482385784844) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1532059) (lf 878301993499017246) (lf 1532059) (lf 1532059)) (node (lf 9224227824150619963546) (lf 1116998268757737512) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 991321) (lf 950362884863918092) (lf 991321) (lf 991321)) (node (lf 16712114389) (lf 846766900637040676) (lf 16712114389) (lf 16712114389))) (node (node (lf 88859811084653856798556166) (lf 918841538581725238) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559217) (lf 1080980470345105492) (lf 12953559217) (lf 12953559217)) (node (lf 106994141370981130044981282) (lf 1044951123167608870) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 137455464202430) (lf 936845490522554404) (lf 137455464202430) (lf 137455464202430)))) (node (node (node (lf 73735) (lf 3309875) (lf 1098992670905106492) (lf 73735)) (node (lf 61026049810471) (lf 918821190502776862) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551710789) (lf 9298167919530025418806) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742763) (lf 6125057697579801018376) (lf 7315742763) (lf 7315742763))) (node (node (lf 1204243) (lf 3178857) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 9298275992726942973982) (lf 100617327796375) (lf 100617327796375)) (node (lf 1745107) (lf 8265096218100487585864) (lf 1745107) (lf 1745107)) (node (lf 1657386792662171696) (lf 9003074034455920082956) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 846764701211852940) (lf 13086605352) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12685107373) (lf 1080980466318344232) (lf 12685107373) (lf 12685107373)) (node (lf 1810635) (lf 116012436537358) (lf 1810635) (lf 1810635)) (node (lf 8121131113) (lf 855777398426681386) (lf 8121131113) (lf 8121131113))) (node (node (lf 2751782921) (lf 1008913531397734458) (lf 2751782921) (lf 2751782921)) (node (lf 97926681115941660810297348) (lf 864793387331960878) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 950363986791481392) (lf 1876069) (lf 1876069)) (node (lf 1135043461647171776) (lf 7010609516003201613862) (lf 1135043461647171776) (lf 1135043461647171776))))) (node (node (node (node (lf 1597573) (lf 3440913) (lf 936856486041649194) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 1116998268757737507) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15503794375) (lf 954875276826345518) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 1071972722408276028) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 3547567) (lf 13624254603) (lf 13624254603)) (node (lf 7583834161) (lf 864777994169073694) (lf 7583834161) (lf 7583834161)) (node (lf 130305886822541) (lf 8855355991966666555450) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788191944845590604) (lf 8707655911099364409352) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 188435) (lf 3482023) (lf 188435) (lf 188435)) (node (lf 1531963) (lf 131948911902760) (lf 1531963) (lf 1531963)) (node (lf 729159) (lf 9298276029010826690656) (lf 729159) (lf 729159)) (node (lf 132506789224625) (lf 6936768483318561112078) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 855771900802187406) (lf 107214598930486) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 34638307647519) (lf 837769597792239670) (lf 34638307647519) (lf 34638307647519)) (node (lf 14832804045) (lf 116009886548010) (lf 14832804045) (lf 14832804045)) (node (lf 16846315707) (lf 1062952876890751036) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483200005) (lf 3522847) (lf 8707718983484380266544) (lf 2483200005)) (node (lf 130303739125901) (lf 1008918479804039244) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311039013061) (lf 8264979114614571089974) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577781927) (lf 1071984268823871592) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835717) (lf 3359055) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308953267) (lf 7379535385880762466334) (lf 16308953267) (lf 16308953267)) (node (lf 114912858267791) (lf 8265042170506912530496) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298240007368015970476) (lf 1071971069651173384) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 172041) (lf 3391869) (lf 172041) (lf 172041)) (node (lf 105016045559987) (lf 927843783054671912) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023575) (lf 114358336774152) (lf 2023575) (lf 2023575)) (node (lf 66528306045013) (lf 9003056021156922195982) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1315073083908046852) (lf 116561319460910) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 4362592317) (lf 1080969475228827712) (lf 4362592317) (lf 4362592317)) (node (lf 15101272225) (lf 116012436717604) (lf 15101272225) (lf 15101272225)) (node (lf 16980484285) (lf 1071984265401319528) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 2617368583) (lf 3260715) (lf 1062963873214988338) (lf 2617368583)) (node (lf 26941189349415) (lf 1117015865977405536) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663051) (lf 9150485880549023481910) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 747685508200841224) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 927828394254614662) (lf 3375457) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134153036513444) (lf 9298059819944828796958) (lf 134153036513444) (lf 134153036513444)) (node (lf 132505178579145) (lf 8855446067257749012544) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192058063) (lf 936842190377009164) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12550627475) (lf 918841536971112478) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311931) (lf 1080973869248479272) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101272265) (lf 1062965519932293132) (lf 15101272265) (lf 15101272265)) (node (lf 9298276040563618513108) (lf 1098968479770247204) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 100066766635142) (lf 1080963977066709046) (lf 100066766635142) (lf 100066766635142)) (node (lf 1597507) (lf 1117015864433901664) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 950356289807319082) (lf 1876163) (lf 1876163)) (node (lf 2072769) (lf 8707709969688055742500) (lf 2072769) (lf 2072769)))) (node (node (node (lf 598025) (lf 3277113) (lf 8781713131959281877052) (lf 598025)) (node (lf 34637770711055) (lf 1080950779504033822) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551661581) (lf 7379562422871689527354) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 8560027915313891016712) (lf 16040960235) (lf 16040960235))) (node (node (lf 82814444134824463330082835) (lf 3342697) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 855784546461073558) (lf 105564659515432) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1744981) (lf 9150666034429723279432) (lf 1744981) (lf 1744981)) (node (lf 16175194349) (lf 792721504877281294) (lf 16175194349) (lf 16175194349))) (node (node (lf 990895282450497676) (lf 107214866432040) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 16980123837) (lf 1117015860944044072) (lf 16980123837) (lf 16980123837)) (node (lf 2056403) (lf 1098994317085540366) (lf 2056403) (lf 2056403)) (node (lf 16712130793) (lf 801737501433020464) (lf 16712130793) (lf 16712130793))) (node (node (lf 26940786647049) (lf 1116994970222878778) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713432342661) (lf 954865381221548078) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 1062965522348212272) (lf 7047258149) (lf 7047258149)) (node (lf 3227907) (lf 8707709970787567370278) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 90117) (lf 3326211) (lf 6936768498711723900970) (lf 90117)) (node (lf 3288670217) (lf 900825483422752832) (lf 3288670217) (lf 3288670217)) (node (lf 8412670172896167502018) (lf 918839882200645678) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 950367285460631602) (lf 7852564517) (lf 7852564517))) (node (node (lf 109960357789828) (lf 3244349) (lf 9003074061943710777406) (lf 109960357789828)) (node (lf 91277957943850287122137102) (lf 837764099294576670) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12249124504285601103884) (lf 8855301948771138011194) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040943819) (lf 9002758780282980319240) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 3309933) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 131952938975272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400632900) (lf 9150539935839179931724) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074417) (lf 1044923084010487822) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10551960982613777399822) (lf 113262784528424) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091053) (lf 100067101294638) (lf 16980091053) (lf 16980091053)) (node (lf 1126020867216195738) (lf 950357387842568212) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 2056315) (lf 1044931881311469616) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1204363) (lf 3178773) (lf 936846590839504944) (lf 1204363)) (node (lf 1053944578930204834) (lf 1135012667535679552) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729259970569) (lf 1117009263874179118) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 1098994320306765886) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624500363) (lf 3342661) (lf 13624500363) (lf 13624500363)) (node (lf 131954281685164) (lf 1080950779504082974) (lf 131954281685164) (lf 131954281685164)) (node (lf 8707854109071898132620) (lf 9150512904345811009594) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307900154029) (lf 8560136001704948105224) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3691175955) (lf 3195253) (lf 3691175955) (lf 3691175955)) (node (lf 33539064487979) (lf 900819985864507432) (lf 33539064487979) (lf 33539064487979)) (node (lf 581655) (lf 950336496316022792) (lf 581655) (lf 581655)) (node (lf 111830139851395719213236274) (lf 936852086116024334) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 15101075617) (lf 131952938975267) (lf 15101075617) (lf 15101075617)) (node (lf 106115691405471) (lf 1008906383632629814) (lf 106115691405471) (lf 106115691405471)) (node (lf 2072797) (lf 13959954515) (lf 2072797) (lf 2072797)) (node (lf 68727329235005) (lf 1044939577892864062) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 11074084997) (lf 3309861) (lf 1044949474571255856) (lf 11074084997)) (node (lf 130304812916909) (lf 954876383787122766) (lf 130304812916909) (lf 130304812916909)) (node (lf 128106595131529) (lf 7600923349557583544374) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454227497) (lf 1099009165123027054) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3154239499) (lf 3391829) (lf 3154239499) (lf 3154239499)) (node (lf 8929061901273685835922) (lf 7527136360068471586846) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 936862535504150670) (lf 8265060184905422045248) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129856929839) (lf 936826797213990924) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 2080595987) (lf 3383707) (lf 2080595987) (lf 2080595987)) (node (lf 138001528610995) (lf 1135009369000722472) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901717) (lf 1071972718918615048) (lf 8120901717) (lf 8120901717)) (node (lf 13724936103172250566740) (lf 6936723450620822208532) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 11611185285) (lf 138549404860462) (lf 11611185285) (lf 11611185285)) (node (lf 106115691421873) (lf 954875282731991116) (lf 106115691421873) (lf 106115691421873)) (node (lf 942181) (lf 950356289538883622) (lf 942181) (lf 942181)) (node (lf 2056383) (lf 6494001601647080685604) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10134610055) (lf 3178801) (lf 936856487249608764) (lf 10134610055)) (node (lf 26941189316623) (lf 1135043458626453624) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893214411) (lf 9150503894947532996662) (lf 13893214411) (lf 13893214411)) (node (lf 1080992019110461640) (lf 855771899257929736) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3288457229) (lf 3514795) (lf 3288457229) (lf 3288457229)) (node (lf 1499191) (lf 9298086841542593069086) (lf 1499191) (lf 1499191)) (node (lf 1080987069898670284) (lf 9298276011418640646208) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1974385) (lf 936852085981806604) (lf 1974385) (lf 1974385))) (node (node (lf 10805747853) (lf 1116979577059827742) (lf 10805747853) (lf 10805747853)) (node (lf 173731159212093) (lf 1080976068271767592) (lf 173731159212093) (lf 173731159212093)) (node (lf 1007709) (lf 950350790370050062) (lf 1007709) (lf 1007709)) (node (lf 16712130743) (lf 114360350670886) (lf 16712130743) (lf 16712130743))) (node (node (lf 26940786663461) (lf 900827140340645946) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630403) (lf 837769590141796398) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 116012436766762) (lf 1892515) (lf 1892515)) (node (lf 1974465) (lf 6936768496512700645414) (lf 1974465) (lf 1974465))))) (node (node (node (node (lf 155659) (lf 3178765) (lf 8560090984400371990570) (lf 155659)) (node (lf 89464347790445215167578120) (lf 918841539252813888) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 8412670172895966150788) (lf 1080969471201902638) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 1071972721737187378) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 3244351) (lf 1071984268622545000) (lf 1006739467)) (node (lf 62125695688745) (lf 954857689606422558) (lf 62125695688745) (lf 62125695688745)) (node (lf 130305886871693) (lf 7822320309438543102010) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 9002776794681489833992) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220755) (lf 3244399) (lf 1220755) (lf 1220755)) (node (lf 450601) (lf 102258474074152) (lf 450601) (lf 450601)) (node (lf 134705007206597) (lf 9298276018015710412876) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057856721) (lf 6936714440123032567822) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88521357582479) (lf 136352529055784) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356244511) (lf 112161729380398) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389402717) (lf 116012436586516) (lf 8389402717) (lf 8389402717)) (node (lf 8255266875) (lf 846774597218435122) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 7158066364012550996100) (lf 3408153) (lf 8560136023695180660784) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 1008916280780783688) (lf 97318390292645) (lf 97318390292645)) (node (lf 12101532535098123534344) (lf 1117024657037197358) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040927463) (lf 1062965523690389572) (lf 16040927463) (lf 16040927463))) (node (node (lf 5167489029) (lf 3457353) (lf 5167489029) (lf 5167489029)) (node (lf 32439284424723) (lf 7084369466302363254814) (lf 32439284424723) (lf 32439284424723)) (node (lf 12322920488879339946054) (lf 9150593969139103825978) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104127590605) (lf 936853185225015304) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12282159251) (lf 3252619) (lf 12282159251) (lf 12282159251)) (node (lf 67624059232299) (lf 1008906378532012072) (lf 67624059232299) (lf 67624059232299)) (node (lf 2023641) (lf 950349690455752712) (lf 2023641) (lf 2023641)) (node (lf 16846315699) (lf 936853185627668494) (lf 16846315699) (lf 16846315699))) (node (node (lf 352291) (lf 136352529481848) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 864793394579767354) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 134154579869812) (lf 1843297) (lf 1843297)) (node (lf 14020088513050138345532) (lf 114362363936836) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13221601413) (lf 3227943) (lf 8707908134668730171440) (lf 13221601413)) (node (lf 130303739076749) (lf 1135020368882270286) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906121) (lf 9150449851752004452406) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500509225) (lf 720654014831771656) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5301985295) (lf 3408215) (lf 5301985295) (lf 5301985295)) (node (lf 12013838485) (lf 8855301933377975222302) (lf 12013838485) (lf 12013838485)) (node (lf 114912858317001) (lf 8855365002464456196160) (lf 114912858317001) (lf 114912858317001)) (node (lf 13503521126143666995278) (lf 846764700271607820) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1302683) (lf 107213927727134) (lf 1302683) (lf 1302683)) (node (lf 7010609527555859234970) (lf 954868679756480552) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794713) (lf 950352989259120652) (lf 794713) (lf 794713)) (node (lf 139104933028053) (lf 936852086518677524) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 30239724216359) (lf 864791194952532022) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575601) (lf 954876382243618894) (lf 12953575601) (lf 12953575601)) (node (lf 942187) (lf 950363986120392742) (lf 942187) (lf 942187)) (node (lf 16846348479) (lf 8560036937906308562980) (lf 16846348479) (lf 16846348479)))) (node (node (node (lf 13356032135) (lf 3195187) (lf 1044949475376562236) (lf 13356032135)) (node (lf 61026184060943) (lf 837756396002148382) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893197963) (lf 9298113876334496874550) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 1062937482117349384) (lf 1925227) (lf 1925227))) (node (node (lf 149536802717708) (lf 3228003) (lf 149536802717708) (lf 149536802717708)) (node (lf 105015642841255) (lf 9298167906335885885470) (lf 105015642841255) (lf 105015642841255)) (node (lf 696403) (lf 8265069196502723313736) (lf 696403) (lf 696403)) (node (lf 62129722695729) (lf 9002866868873060663308) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14832377997) (lf 1135014319085289502) (lf 14832377997) (lf 14832377997)) (node (lf 12685107373) (lf 1117005965339246632) (lf 12685107373) (lf 12685107373)) (node (lf 1007643) (lf 950362884998135822) (lf 1007643) (lf 1007643)) (node (lf 2023607) (lf 792727003643379754) (lf 2023607) (lf 2023607))) (node (node (lf 3288670247) (lf 927848738104918074) (lf 3288670247) (lf 3288670247)) (node (lf 46734143692805) (lf 1008906378532012078) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990851) (lf 1098994318964588586) (lf 1990851) (lf 1990851)) (node (lf 16980517057) (lf 8560081975002093977638) (lf 16980517057) (lf 16980517057))))) (node (node (node (node (lf 1138821) (lf 3326221) (lf 8781496949281563050026) (lf 1138821)) (node (lf 10994736881380318601250) (lf 1008913531800387648) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 5302181895) (lf 1008916274136809518) (lf 5302181895) (lf 5302181895)) (node (lf 15906676901) (lf 116012436914236) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 3473729) (lf 9597722763) (lf 9597722763)) (node (lf 4362477609) (lf 1135001674701570078) (lf 4362477609) (lf 4362477609)) (node (lf 130306960662733) (lf 9298059835337991585850) (lf 130306960662733) (lf 130306960662733)) (node (lf 68727060930637) (lf 7231916385199915925512) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1745045) (lf 3375473) (lf 1745045) (lf 1745045)) (node (lf 991297) (lf 113254932529192) (lf 991297) (lf 991297)) (node (lf 9003002018649834406036) (lf 9298276022413756923988) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057660081) (lf 6494019603950962294798) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 105014031999119) (lf 13087637550) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576148527) (lf 131952938975278) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305045) (lf 1098994317488193556) (lf 15101305045) (lf 15101305045)) (node (lf 2056435) (lf 882808891795603516) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1409392645) (lf 3440927) (lf 7231979457584931782704) (lf 1409392645)) (node (lf 103915460059301) (lf 927853686511222860) (lf 103915460059301) (lf 103915460059301)) (node (lf 110514274869385) (lf 7379535399074901999670) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 130856045379694) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835723) (lf 3391821) (lf 112711552835723) (lf 112711552835723)) (node (lf 11289920815357025861650) (lf 9150404802561591132190) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 114912858300615) (lf 7527172407557188288576) (lf 114912858300615) (lf 114912858300615)) (node (lf 9298240007368016167116) (lf 8781532959386884407304) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 819742003734659206) (lf 3187075) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 94905178124558541550665754) (lf 864793387331960872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728663) (lf 950357387037261832) (lf 1728663) (lf 1728663)) (node (lf 68727329415253) (lf 1062963870799069198) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1400995) (lf 109964249595950) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 1116994973712973882) (lf 12819292319) (lf 12819292319)) (node (lf 193520556818524) (lf 950357388916310052) (lf 193520556818524) (lf 193520556818524)) (node (lf 16980549869) (lf 130855843659886) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1105927) (lf 3162411) (lf 936853188043587634) (lf 1105927)) (node (lf 8707709976289488486540) (lf 1135023667417153620) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8560262138234951729288) (lf 7822320307239519846454) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803303) (lf 720657313366704136) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 113810124955787) (lf 3391835) (lf 113810124955787) (lf 113810124955787)) (node (lf 16443220133) (lf 8265042151815214858270) (lf 16443220133) (lf 16443220133)) (node (lf 132505178595529) (lf 8855392024062220468288) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194347) (lf 1071944681640542220) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671579283) (lf 878304192522305566) (lf 10671579283) (lf 10671579283)) (node (lf 9224218816401005428890) (lf 1135012667535654952) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101272277) (lf 950367282910494732) (lf 15101272277) (lf 15101272277)) (node (lf 16980549861) (lf 855774099891798052) (lf 16980549861) (lf 16980549861))) (node (node (lf 88859811120682653817520134) (lf 927848737836482614) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953559201) (lf 1117009267364134996) (lf 12953559201) (lf 12953559201)) (node (lf 1892581) (lf 1062965521677123622) (lf 1892581) (lf 1892581)) (node (lf 2072825) (lf 8560081973902582349860) (lf 2072825) (lf 2072825)))) (node (node (node (lf 4899020807) (lf 3326259) (lf 8707908141265799938108) (lf 4899020807)) (node (lf 34637770743823) (lf 927828389891735582) (lf 34637770743823) (lf 34637770743823)) (node (lf 42336231399437) (lf 9150666024534118629430) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960491) (lf 6493992579054663139336) (lf 7449960491) (lf 7449960491))) (node (node (lf 3422724115) (lf 3211625) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 11543101480) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728707) (lf 9150539933640156676168) (lf 1728707) (lf 1728707)) (node (lf 1657386792662138928) (lf 738678309348737038) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 990879889287708812) (lf 100066497314856) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 16980091067) (lf 1117009263874179112) (lf 16980091067) (lf 16980091067)) (node (lf 2056413) (lf 1044951121556996110) (lf 2056413) (lf 2056413)) (node (lf 13872496543863466164312) (lf 114360619106346) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7046766631) (lf 1080971125435793466) (lf 7046766631) (lf 7046766631)) (node (lf 97926681115943859833552900) (lf 900822184887795758) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 950367285326413872) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 7231970444888118886438) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 1044949474168602666) (lf 1138823)) (node (lf 102815948431499) (lf 1116998271643877440) (lf 102815948431499) (lf 102815948431499)) (node (lf 13490512007) (lf 1080976068271767598) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 1098994320172548156) (lf 1892455) (lf 1892455))) (node (node (lf 10403045515) (lf 3178821) (lf 10403045515) (lf 10403045515)) (node (lf 11216124835161333678120) (lf 900806791724908574) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 130306960629901) (lf 9150503897146556252218) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429788193594314358860) (lf 9002803816279254106120) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 253975) (lf 3506545) (lf 253975) (lf 253975)) (node (lf 34638710399027) (lf 136347495284776) (lf 34638710399027) (lf 34638710399027)) (node (lf 729111) (lf 9298276037806919712880) (lf 729111) (lf 729111)) (node (lf 16174948529) (lf 7010555459613533536270) (lf 16174948529) (lf 16174948529))) (node (node (lf 855771900802154638) (lf 107214867365946) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 11732417495893935570990) (lf 864791195556511798) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 16980353237) (lf 116010289201200) (lf 16980353237) (lf 16980353237)) (node (lf 16846250171) (lf 1071960076145508412) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630683653) (lf 3178789) (lf 9002866888664269963312) (lf 4630683653)) (node (lf 103915728511141) (lf 1080976073842098252) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035269) (lf 9150422830154240180278) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 1099005866588143720) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758734477) (lf 3440975) (lf 13758734477) (lf 13758734477)) (node (lf 12550824083) (lf 7527109338470707314718) (lf 12550824083) (lf 12550824083)) (node (lf 131405666967695) (lf 8855337980866691924032) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298226494919463764140) (lf 1098992667415445512) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 729109) (lf 3416479) (lf 729109) (lf 729109)) (node (lf 105016045559979) (lf 954865381221548072) (lf 105016045559979) (lf 105016045559979)) (node (lf 1108004269683425430) (lf 116012436488200) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 68727329300565) (lf 846764700808478740) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1315106069458231330) (lf 123158389325870) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 35738356260913) (lf 1116998272247857216) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101206689) (lf 1044951123033391140) (lf 15101206689) (lf 15101206689)) (node (lf 139104664527037) (lf 1099005863165591656) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9597689991) (lf 3309867) (lf 1071971072469745714) (lf 9597689991)) (node (lf 34637904994347) (lf 1135030264486920288) (lf 34637904994347) (lf 34637904994347)) (node (lf 5302231115) (lf 9298059833138968330294) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899593) (lf 765699906710355976) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 113259295359110) (lf 3408225) (lf 113259295359110) (lf 113259295359110)) (node (lf 134153036513428) (lf 7822338308443889827870) (lf 134153036513428) (lf 134153036513428)) (node (lf 132506252353737) (lf 9150593972437638709312) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194319) (lf 6936768482219049484300) (lf 16175194319) (lf 16175194319))) (node (node (lf 12550627467) (lf 927848736225869854) (lf 12550627467) (lf 12550627467)) (node (lf 173727132655674) (lf 1117002666804314152) (lf 173727132655674) (lf 173727132655674)) (node (lf 16711950553) (lf 1071972719187050508) (lf 16711950553) (lf 16711950553)) (node (lf 2023543) (lf 765703206855852070) (lf 2023543) (lf 2023543))) (node (node (lf 126456052375714) (lf 1080971125167358006) (lf 126456052375714) (lf 126456052375714)) (node (lf 565315) (lf 1135030262943416416) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 950357389318963242) (lf 1876131) (lf 1876131)) (node (lf 2040049) (lf 8781496945983028166692) (lf 2040049) (lf 2040049)))) (node (node (node (lf 4899282953) (lf 3359035) (lf 9003074060844199149628) (lf 4899282953)) (node (lf 61027123585063) (lf 1116979577059868702) (lf 61027123585063) (lf 61027123585063)) (node (lf 12249124504285601153092) (lf 7527136375461634375738) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16846266603) (lf 6494001586253917896712) (lf 16846266603) (lf 16846266603))) (node (node (lf 10134659219) (lf 3178861) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220161190) (lf 109962706092072) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 64327403610181) (lf 9298239987019668127816) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192107217) (lf 801728704132038670) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 990895282853150860) (lf 105564055535656) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12953559213) (lf 1135030259721961512) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 950349691261059092) (lf 1728667) (lf 1728667)) (node (lf 16712114409) (lf 846773497706807344) (lf 16712114409) (lf 16712114409))) (node (node (lf 57727649128485) (lf 1116999922454822970) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377215173) (lf 1080966172666970158) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 1071972721602969648) (lf 7852630117) (lf 7852630117)) (node (lf 3252619) (lf 8781496947082539794470) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 936845490925207594) (lf 155653)) (node (lf 7046832169) (lf 900827140743299136) (lf 7046832169) (lf 7046832169)) (node (lf 7822338331541218279556) (lf 927847081589604398) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 116012436832306) (lf 6778560549) (lf 6778560549))) (node (node (lf 13422895238) (lf 3277117) (lf 1044949475913433156) (lf 13422895238)) (node (lf 1450033) (lf 864785697058848798) (lf 1450033) (lf 1450033)) (node (lf 114912724082885) (lf 9150449853951027707962) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943787) (lf 6494019600652427411464) (lf 16040943787) (lf 16040943787))) (node (node (lf 5704425491) (lf 3342701) (lf 5704425491) (lf 5704425491)) (node (lf 4362526761) (lf 136350985551912) (lf 4362526761) (lf 4362526761)) (node (lf 102762089264516544363790356) (lf 9298113888429124780108) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194321) (lf 1062937482520002574) (lf 16175194321) (lf 16175194321))) (node (node (lf 10551960982613777367054) (lf 123158389325864) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1564735) (lf 102266124582958) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 950362885400789012) (lf 1810525) (lf 1810525)) (node (lf 8389615723) (lf 1062946279820984368) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1335435) (lf 3227925) (lf 7010609521500759752752) (lf 1335435)) (node (lf 1053936882281627786) (lf 1135014321366990912) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12101532535098123534404) (lf 1080987063388209198) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7449927719) (lf 116012436979780) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16107700401) (lf 1116979577059917854) (lf 16107700401) (lf 16107700401)) (node (lf 8707854107422429315212) (lf 9298086856935755857978) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823917) (lf 8707709954294892953608) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2080563207) (lf 3228021) (lf 2080563207) (lf 2080563207)) (node (lf 33539064487963) (lf 918834384642424872) (lf 33539064487963) (lf 33539064487963)) (node (lf 103367511432038938879508502) (lf 950337595827666952) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577896691) (lf 8560136005003482988558) (lf 16577896691) (lf 16577896691))) (node (node (lf 123158188531870) (lf 131952938975299) (lf 123158188531870) (lf 123158188531870)) (node (lf 12953575611) (lf 1080963977670688822) (lf 12953575611) (lf 12953575611)) (node (lf 794719) (lf 14161674400) (lf 794719) (lf 794719)) (node (lf 14020088513050675347548) (lf 1062953976402378814) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221568645) (lf 3326245) (lf 1062963873080770608) (lf 13221568645)) (node (lf 130304007577741) (lf 1008919579315667022) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107668971721) (lf 7822284278442500816950) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642313) (lf 720652915320127496) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2080497671) (lf 3473749) (lf 2080497671) (lf 2080497671)) (node (lf 12685041829) (lf 7600923336363444011038) (lf 12685041829) (lf 12685041829)) (node (lf 1071971074416656526) (lf 8855355995265201438784) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 62129856897103) (lf 747685508469276684) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 2080595979) (lf 107215269134371) (lf 2080595979) (lf 2080595979)) (node (lf 138001528610987) (lf 900825483422728232) (lf 138001528610987) (lf 138001528610987)) (node (lf 729173) (lf 1098994316682887176) (lf 729173) (lf 729173)) (node (lf 16712114419) (lf 6936768486617095995412) (lf 16712114419) (lf 16712114419))) (node (node (lf 15369347237) (lf 138551552344110) (lf 15369347237) (lf 15369347237)) (node (lf 106115691421857) (lf 1008918478260535372) (lf 106115691421857) (lf 106115691421857)) (node (lf 827427) (lf 792724800258048038) (lf 827427) (lf 827427)) (node (lf 2023663) (lf 6936723459416915230756) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208351879) (lf 3211569) (lf 8707746011679214305340) (lf 11208351879)) (node (lf 61026184060967) (lf 94568603516958) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772262603) (lf 9298077847537477845046) (lf 15772262603) (lf 15772262603)) (node (lf 1117020816129425608) (lf 882793497022201864) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3288457225) (lf 3539297) (lf 3288457225) (lf 3288457225)) (node (lf 4228309043) (lf 9150539910550412492830) (lf 4228309043) (lf 4228309043)) (node (lf 1080987069898670280) (lf 8855355999663247949896) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946281) (lf 8707709956493916209164) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12684894357) (lf 1116979577060089886) (lf 12684894357) (lf 12684894357)) (node (lf 12953559227) (lf 1117004865827602472) (lf 12953559227) (lf 12953559227)) (node (lf 761883) (lf 950352989393338382) (lf 761883) (lf 761883)) (node (lf 2023667) (lf 1044926383753330726) (lf 2023667) (lf 2023667))) (node (node (lf 2751782949) (lf 918841538850160698) (lf 2751782949) (lf 2751782949)) (node (lf 1663171) (lf 864791188308672558) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1044951123436044330) (lf 1990891) (lf 1990891)) (node (lf 1843393) (lf 7010555472807673069606) (lf 1843393) (lf 1843393))))) (node (node (node (node (lf 548883) (lf 3244301) (lf 8707664936990316838954) (lf 548883)) (node (lf 1400875) (lf 927847081589604387) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 1116998268757737518) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 1098994319501459506) (lf 15638241445) (lf 15638241445))) (node (node (lf 2885787659) (lf 3350935) (lf 1071986467645800556) (lf 2885787659)) (node (lf 4362477615) (lf 1008900885134966814) (lf 4362477615) (lf 4362477615)) (node (lf 121510062301381) (lf 8265042167208377647162) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 6567833598545164107784) (lf 1941613) (lf 1941613))) (node (node (lf 14295408787) (lf 3285391) (lf 14295408787) (lf 14295408787)) (node (lf 8120623145) (lf 105557411610664) (lf 8120623145) (lf 8120623145)) (node (lf 134704470204565) (lf 9298276019115222040654) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856689) (lf 936838891976294414) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 105014166282391) (lf 138549404860456) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356211759) (lf 113261241024558) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241820749) (lf 1044951121959649300) (lf 6241820749) (lf 6241820749)) (node (lf 2072827) (lf 855781796473192498) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1089541) (lf 3424537) (lf 8707709976285125509168) (lf 1089541)) (node (lf 103915728511147) (lf 1080973874818842696) (lf 103915728511147) (lf 103915728511147)) (node (lf 12101532535098123517960) (lf 1135039055815114798) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16577798375) (lf 1098994320709419076) (lf 16577798375) (lf 16577798375))) (node (node (lf 1207006482449645572) (lf 3244363) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11289668611578869858322) (lf 7379517371482252951582) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12322848423038629232654) (lf 9150666026733141884986) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104127590573) (lf 9002866866674037407752) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671546503) (lf 3408249) (lf 10671546503) (lf 10671546503)) (node (lf 34638576115755) (lf 1080963973643681832) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777815) (lf 950350789967396872) (lf 1777815) (lf 1777815)) (node (lf 9224480056519836713138) (lf 9002866869972572291086) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 417827) (lf 107214597963822) (lf 417827) (lf 417827)) (node (lf 105015911309471) (lf 954865387127341114) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401457348696) (lf 950350791846445092) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088509751603462204) (lf 1044942876427747396) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 11074183301) (lf 3260711) (lf 9003074054247129382960) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 1008922877850550356) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560262142083443769540) (lf 9298023804341949300790) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487820840) (lf 6936615357632695353352) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 43432789794827) (lf 3424599) (lf 43432789794827) (lf 43432789794827)) (node (lf 16443138213) (lf 9150449838557864919070) (lf 16443138213) (lf 16443138213)) (node (lf 123709085573325) (lf 9150512907644345892928) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503521126143666995246) (lf 855771899526365196) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1269907) (lf 107212987285534) (lf 1269907) (lf 1269907)) (node (lf 9224227824150620029098) (lf 1008911876090232872) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120901705) (lf 950356287794053132) (lf 8120901705) (lf 8120901705)) (node (lf 16980582645) (lf 747687708834709540) (lf 16980582645) (lf 16980582645))) (node (node (lf 88858040197222780681601030) (lf 878307492667850806) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575585) (lf 1117005968829251662) (lf 12953575585) (lf 12953575585)) (node (lf 876611) (lf 950367284655325222) (lf 876611) (lf 876611)) (node (lf 16846282943) (lf 6936768495413189017636) (lf 16846282943) (lf 16846282943)))) (node (node (node (lf 7305658333200028598407) (lf 3227955) (lf 1062963873886076988) (lf 7305658333200028598407)) (node (lf 34637770743847) (lf 864777994169024542) (lf 34637770743847) (lf 34637770743847)) (node (lf 8634004080183119200394) (lf 8855446061760190873654) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 1071944681372106760) (lf 7449976939) (lf 7449976939))) (node (node (lf 149536802717704) (lf 3309923) (lf 149536802717704) (lf 149536802717704)) (node (lf 105015642841239) (lf 9150666011339979096094) (lf 105015642841239) (lf 105015642841239)) (node (lf 942163) (lf 9150512912042392404040) (lf 942163) (lf 942163)) (node (lf 1657386792662171752) (lf 936856484028383244) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12684796045) (lf 11544059944) (lf 12684796045) (lf 12684796045)) (node (lf 1548475) (lf 1135020364117164072) (lf 1548475) (lf 1548475)) (node (lf 104576584825608356753915930) (lf 950363984509779982) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577781943) (lf 801734202898137130) (lf 16577781943) (lf 16577781943))) (node (node (lf 26940786663433) (lf 954865381221548067) (lf 26940786663433) (lf 26940786663433)) (node (lf 55531042086981) (lf 1116992771199516718) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990819) (lf 950357389721616432) (lf 1990819) (lf 1990819)) (node (lf 16712081633) (lf 8707655927592038826022) (lf 16712081633) (lf 16712081633))))) (node (node (node (node (lf 1204357) (lf 3375377) (lf 936853187506716714) (lf 1204357)) (node (lf 10994736874783047434250) (lf 1080969474624847936) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 98531217785703672605851654) (lf 1080973869248479278) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 1044951124644003900) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403029131) (lf 3506497) (lf 10403029131) (lf 10403029131)) (node (lf 62126769446953) (lf 819741997224280094) (lf 62126769446953) (lf 62126769446953)) (node (lf 130306155323533) (lf 7600977394952135344186) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429788193594314408036) (lf 936845488643506184) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14295408773) (lf 3441009) (lf 14295408773) (lf 14295408773)) (node (lf 991273) (lf 116553870065704) (lf 991273) (lf 991273)) (node (lf 9002984002601856041108) (lf 9150666047623862812768) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175145169) (lf 6936741461720796839950) (lf 16175145169) (lf 16175145169))) (node (node (lf 720663361889681550) (lf 100067101294627) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 34638576148511) (lf 136350985551918) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101305037) (lf 116009483894820) (lf 15101305037) (lf 15101305037)) (node (lf 2056427) (lf 114361827065916) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483134469) (lf 3473695) (lf 936853187909369904) (lf 2483134469)) (node (lf 95119232770189) (lf 954875282128011340) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035271) (lf 7527109351664846848054) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 134154580263028) (lf 16040911047) (lf 16040911047))) (node (node (lf 11610988677) (lf 3457357) (lf 11610988677) (lf 11610988677)) (node (lf 12550856883) (lf 9297978755151535980574) (lf 12550856883) (lf 12550856883)) (node (lf 131405666967755) (lf 7600959383852160712768) (lf 131405666967755) (lf 131405666967755)) (node (lf 9298240007368016167084) (lf 1044949471886901256) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 188437) (lf 3219847) (lf 188437) (lf 188437)) (node (lf 94905178124558541550600218) (lf 900822184887795752) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023623) (lf 950362884595482632) (lf 2023623) (lf 2023623)) (node (lf 68727597867109) (lf 1071971070053826574) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1466531) (lf 112163272884270) (lf 1466531) (lf 1466531)) (node (lf 864796144299327646) (lf 1135009372222488634) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 193520556818520) (lf 950362886474530852) (lf 193520556818520) (lf 193520556818520)) (node (lf 16980549821) (lf 134154378543220) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1006706695) (lf 3195179) (lf 8707718984583891894322) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 1080987068958376032) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262142083443769480) (lf 8265042165009354391606) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789404873) (lf 936830095480487944) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113810124955783) (lf 3440987) (lf 113810124955783) (lf 113810124955783)) (node (lf 16443023509) (lf 8855337962174994251806) (lf 16443023509) (lf 16443023509)) (node (lf 132506252353743) (lf 9150539929242110165056) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192090831) (lf 1098966279404814348) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10671579275) (lf 878307491057238046) (lf 10671579275) (lf 10671579275)) (node (lf 9224227823600260169882) (lf 927851479636181032) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564368585) (lf 116012436520972) (lf 14564368585) (lf 14564368585)) (node (lf 16980549845) (lf 114360216453156) (lf 16980549845) (lf 16980549845))) (node (node (lf 88859811120685952352403462) (lf 954870335600754742) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953460897) (lf 1135023665873649748) (lf 12953460897) (lf 12953460897)) (node (lf 1925349) (lf 1071972720931880998) (lf 1925349) (lf 1925349)) (node (lf 2072817) (lf 936852087592419364) (lf 2072817) (lf 2072817)))) (node (node (node (lf 73733) (lf 3178809) (lf 8781695117560772362300) (lf 73733)) (node (lf 61027123585067) (lf 954849988058611742) (lf 61027123585067) (lf 61027123585067)) (node (lf 59929625468997) (lf 9298239977124063477814) (lf 59929625468997) (lf 59929625468997)) (node (lf 8255266859) (lf 6936714436824497684488) (lf 8255266859) (lf 8255266859))) (node (node (lf 3422740499) (lf 3228009) (lf 3422740499) (lf 3422740499)) (node (lf 105015642742935) (lf 100067101294632) (lf 105015642742935) (lf 105015642742935)) (node (lf 1990867) (lf 9150593976835685220424) (lf 1990867) (lf 1990867)) (node (lf 1657386792527921200) (lf 747685508603494414) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 990895282853200020) (lf 107214597963816) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12953559213) (lf 1135023662652096552) (lf 12953559213) (lf 12953559213)) (node (lf 1810587) (lf 1062965520066510862) (lf 1810587) (lf 1810587)) (node (lf 16712130805) (lf 1071950180540858410) (lf 16712130805) (lf 16712130805))) (node (node (lf 57727112241161) (lf 1116994970222805027) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747322053) (lf 918836583665713198) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 114361021128752) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 936852087726637094) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 3490065) (lf 1071971071932874794) (lf 1204359)) (node (lf 129205167038635) (lf 1116998268757762112) (lf 129205167038635) (lf 129205167038635)) (node (lf 15503843527) (lf 1117004865827602478) (lf 15503843527) (lf 15503843527)) (node (lf 7449944167) (lf 116012436930622) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476787339) (lf 3227973) (lf 11476787339) (lf 11476787339)) (node (lf 132504104607917) (lf 918821190502826014) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707854109071898132676) (lf 9298077849736501100602) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873069) (lf 936846588155150344) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 188423) (lf 3539313) (lf 188423) (lf 188423)) (node (lf 34638710399019) (lf 138546786975784) (lf 34638710399019) (lf 34638710399019)) (node (lf 680007) (lf 116009886015530) (lf 680007) (lf 680007)) (node (lf 8892402629997261095088) (lf 7231916388498450808846) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 855771350710796430) (lf 112161730093132) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11732417495893667069982) (lf 918834391085056054) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1810645) (lf 116010423418930) (lf 1810645) (lf 1810645)) (node (lf 2072701) (lf 1098981673909780540) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630814725) (lf 3195173) (lf 936856486444302384) (lf 4630814725)) (node (lf 97318390243469) (lf 1117004868713644108) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455598217) (lf 9297996782744185028662) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 1071986467847127148) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828891447050372) (lf 3457359) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308986035) (lf 8855274911780210950174) (lf 16308986035) (lf 16308986035)) (node (lf 113813078204559) (lf 9150485886046581620800) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298240007367613317292) (lf 9003056017858387312648) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 729097) (lf 3473789) (lf 729097) (lf 729097)) (node (lf 103916399648939) (lf 1008908577555300392) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777753) (lf 114358336872456) (lf 1777753) (lf 1777753)) (node (lf 13724936103172250681444) (lf 114359947919380) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10773348921001831055364) (lf 131954482479150) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4362592305) (lf 1008916279237279816) (lf 4362592305) (lf 4362592305)) (node (lf 1013430876934635680) (lf 1071972720797663268) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 9335178535360133824700) (lf 1071986464424575084) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10134560903) (lf 3326251) (lf 936853188714676284) (lf 10134560903)) (node (lf 26941189349391) (lf 1117024662070427760) (lf 26941189349391) (lf 26941189349391)) (node (lf 7181279307) (lf 7822338321638029361206) (lf 7181279307) (lf 7181279307)) (node (lf 136905372803273) (lf 792721504474628104) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113260302033034) (lf 3440993) (lf 113260302033034) (lf 113260302033034)) (node (lf 134152365310100) (lf 8265060166213724373022) (lf 134152365310100) (lf 134152365310100)) (node (lf 8855446076609906966728) (lf 9298167925027583557696) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16040943823) (lf 7010555458514021908492) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805797013) (lf 954870333990141982) (lf 10805797013) (lf 10805797013)) (node (lf 1423205656265465914) (lf 1135017065582231592) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16711885001) (lf 1098994316951322636) (lf 16711885001) (lf 16711885001)) (node (lf 16712130803) (lf 792724804620124198) (lf 16712130803) (lf 16712130803))) (node (node (lf 126455045701766) (lf 1116999922186387510) (lf 126455045701766) (lf 126455045701766)) (node (lf 581699) (lf 1117024660526923888) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 950362886877184042) (lf 1925351) (lf 1925351)) (node (lf 2040033) (lf 8560145024297365651492) (lf 2040033) (lf 2040033)))) (node (node (node (lf 4899282953) (lf 3391803) (lf 936856487383826494) (lf 4899282953)) (node (lf 61026049777679) (lf 1134993975837786142) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249052438445024641036) (lf 7600923351756606799930) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906726091) (lf 6936723444023752441864) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 3195245) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161174) (lf 112161729380392) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 64327672045637) (lf 9298276015816687157320) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192107185) (lf 846764700405825550) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1302559) (lf 107215269134376) (lf 1302559) (lf 1302559)) (node (lf 16980123837) (lf 1117024657037197352) (lf 16980123837) (lf 16980123837)) (node (lf 2056395) (lf 950350790772703252) (lf 2056395) (lf 2056395)) (node (lf 16712114393) (lf 855780696961564720) (lf 16712114393) (lf 16712114393))) (node (node (lf 2751766537) (lf 1135014320964337722) (lf 2751766537) (lf 2751766537)) (node (lf 117111478853765) (lf 1116994970222805038) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 1098994319367241776) (lf 7315693637) (lf 7315693637)) (node (lf 3260675) (lf 9002857875967457067046) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 8707655929791062081578) (lf 90119)) (node (lf 57727649128457) (lf 918839888039215168) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412634141899923931268) (lf 954868679756480558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 1044951123972915250) (lf 15906709733) (lf 15906709733))) (node (node (lf 13422895236) (lf 3162431) (lf 9003074065242245660740) (lf 13422895236)) (node (lf 35737416622121) (lf 900814494077878302) (lf 35737416622121) (lf 35737416622121)) (node (lf 130306155323595) (lf 9298023806540972556346) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846250155) (lf 6936741458422261956616) (lf 16846250155) (lf 16846250155))) (node (node (lf 5704425477) (lf 3162479) (lf 5704425477) (lf 5704425477)) (node (lf 532535) (lf 138550008840232) (lf 532535) (lf 532535)) (node (lf 102762974726248130400632852) (lf 9150593979034708475980) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194289) (lf 1071944681774759950) (lf 16175194289) (lf 16175194289))) (node (node (lf 86441664369572064459407374) (lf 131954482479144) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356244535) (lf 105564659515438) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321749) (lf 950363984912433172) (lf 6510321749) (lf 6510321749)) (node (lf 8389615675) (lf 1071953479075741744) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597579) (lf 3277077) (lf 7231970450385677025328) (lf 1597579)) (node (lf 8633913990596238000266) (lf 918844288233209928) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12101460469257547055112) (lf 1117015860944044078) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7986798631) (lf 1044951125180874820) (lf 7986798631) (lf 7986798631))) (node (node (lf 1155085) (lf 3408201) (lf 1155085) (lf 1155085)) (node (lf 131954281685164) (lf 1134993975837835294) (lf 131954281685164) (lf 131954281685164)) (node (lf 8707854109071898083468) (lf 9150539925943575281722) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091565) (lf 8781496930589865377800) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3691241495) (lf 3277173) (lf 3691241495) (lf 3691241495)) (node (lf 67624059232307) (lf 927841584031383592) (lf 67624059232307) (lf 67624059232307)) (node (lf 1777875) (lf 950340894362599432) (lf 1777875) (lf 1777875)) (node (lf 16443662515) (lf 8707709957593427836942) (lf 16443662515) (lf 16443662515))) (node (node (lf 303139) (lf 136350985551907) (lf 303139) (lf 303139)) (node (lf 106115691372703) (lf 1116992774689718326) (lf 106115691372703) (lf 106115691372703)) (node (lf 778319) (lf 129756533358700) (lf 778319) (lf 778319)) (node (lf 14020088513050675347516) (lf 1071961175657136190) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 10000375941) (lf 3162407) (lf 1071971072335527984) (lf 10000375941)) (node (lf 103915460010125) (lf 1080977173353726030) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311039013001) (lf 8265006136212335362102) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642281) (lf 6936606350433440595976) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3154370575) (lf 3490133) (lf 3154370575) (lf 3154370575)) (node (lf 12685041813) (lf 7822284265248361283614) (lf 12685041813) (lf 12685041813)) (node (lf 1071971074416623758) (lf 9150503900445091135552) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129856897071) (lf 792721504743063564) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3959676955) (lf 136352529055779) (lf 3959676955) (lf 3959676955)) (node (lf 102816351084699) (lf 918839882200645672) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288969) (lf 950340894631034892) (lf 6510288969) (lf 6510288969)) (node (lf 16980549875) (lf 936845489448812564) (lf 16980549875) (lf 16980549875))) (node (node (lf 1026915284114751620) (lf 837769597188259894) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575613) (lf 1080976072298594380) (lf 12953575613) (lf 12953575613)) (node (lf 876647) (lf 950357389050527782) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 7010510435711887654948) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355835527) (lf 3244337) (lf 8781532987974186729532) (lf 13355835527)) (node (lf 34637904994319) (lf 86864505929758) (lf 34637904994319) (lf 34637904994319)) (node (lf 13758980235) (lf 8265096208204882935862) (lf 13758980235) (lf 13758980235)) (node (lf 1117024664621465800) (lf 114359947821064) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 3288440841) (lf 3162467) (lf 3288440841) (lf 3288440841)) (node (lf 3691405351) (lf 9298113863140357341214) (lf 3691405351) (lf 3691405351)) (node (lf 1080987069898653896) (lf 9150503904843137646664) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946225) (lf 8781496932788888633356) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14832378005) (lf 1116999920575774750) (lf 14832378005) (lf 14832378005)) (node (lf 106115557187757) (lf 1135019264605519912) (lf 106115557187757) (lf 106115557187757)) (node (lf 1007691) (lf 950356287928270862) (lf 1007691) (lf 1007691)) (node (lf 16577880247) (lf 1062940782262845478) (lf 16577880247) (lf 16577880247))) (node (node (lf 22542605918217) (lf 927843783054671907) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 900819985864507438) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 1062965521945559082) (lf 1925315) (lf 1925315)) (node (lf 16980582625) (lf 7231916401692590342182) (lf 16980582625) (lf 16980582625))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260685) (lf 936852087995072554) (lf 77978150488493595035746308)) (node (lf 32438747488267) (lf 927848738507571264) (lf 32438747488267) (lf 32438747488267)) (node (lf 5302198343) (lf 1135012667535654958) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 950363987596787772) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885804043) (lf 3375425) (lf 1099008065410072684) (lf 2885804043)) (node (lf 62126769446959) (lf 1080958479173025822) (lf 62126769446959) (lf 62126769446959)) (node (lf 130306155323589) (lf 8855337977568157040698) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930667) (lf 6936768480020026228744) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1220741) (lf 3309935) (lf 1220741) (lf 1220741)) (node (lf 991287) (lf 109955994992680) (lf 991287) (lf 991287)) (node (lf 9003002018649834406084) (lf 9150593983432754987092) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175177937) (lf 6936723447322287325198) (lf 16175177937) (lf 16175177937))) (node (node (lf 105014166282383) (lf 138551552344104) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356211743) (lf 116559775957038) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389369941) (lf 1062965520469164052) (lf 8389369941) (lf 8389369941)) (node (lf 16980599027) (lf 114361155977266) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 872488965) (lf 3359007) (lf 8781496952580097933360) (lf 872488965)) (node (lf 97318390292621) (lf 1117002671837872200) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614661) (lf 1135043453861691438) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 127557510496360) (lf 15638257863) (lf 15638257863))) (node (node (lf 11610988683) (lf 3293515) (lf 11610988683) (lf 11610988683)) (node (lf 11289920815357227327522) (lf 7527091324072197799966) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 12322920488879339945998) (lf 9298239979323086733370) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 130307497500845) (lf 936856483759947784) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12282224791) (lf 3424633) (lf 12282224791) (lf 12282224791)) (node (lf 32439015923739) (lf 1116992771199516712) (lf 32439015923739) (lf 32439015923739)) (node (lf 1728711) (lf 950352988990685192) (lf 1728711) (lf 1728711)) (node (lf 2007157) (lf 936856484162600974) (lf 2007157) (lf 2007157))) (node (node (lf 1351843) (lf 107214866432046) (lf 1351843) (lf 1351843)) (node (lf 12819325111) (lf 1008908582655885370) (lf 12819325111) (lf 12819325111)) (node (lf 1585320401457348696) (lf 950352990869733412) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16980599029) (lf 127557308776552) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 9003083061446384140336) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 1080980471888609364) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7969930299079227113608) (lf 7527172402059630149686) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807456308923179341512744) (lf 936826796945555464) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 43432789794823) (lf 3473751) (lf 43432789794823) (lf 43432789794823)) (node (lf 16443138197) (lf 9298023791147809767454) (lf 16443138197) (lf 16443138197)) (node (lf 132505178595533) (lf 9298086860234290741312) (lf 132505178595533) (lf 132505178595533)) (node (lf 110620845065368920025317422) (lf 114359947853836) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1269899) (lf 819744752982736926) (lf 1269899) (lf 1269899)) (node (lf 9224227824150620029082) (lf 1080969471201902632) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 729161) (lf 950357387305697292) (lf 729161) (lf 729161)) (node (lf 16712114405) (lf 792723705108496420) (lf 16712114405) (lf 16712114405))) (node (node (lf 88859811120685952419553314) (lf 900827140072210486) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 106115557105825) (lf 1008922876307046484) (lf 106115557105825) (lf 106115557105825)) (node (lf 942147) (lf 116012436733990) (lf 942147) (lf 942147)) (node (lf 16577847487) (lf 7010555471708161441828) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1122313) (lf 3277107) (lf 1071971073140834364) (lf 1122313)) (node (lf 25841409253391) (lf 900806791724859422) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 9150593966940080570422) (lf 1679437) (lf 1679437)) (node (lf 7315742795) (lf 1098966279136378888) (lf 7315742795) (lf 7315742795))) (node (node (lf 149536802701320) (lf 3342691) (lf 149536802701320) (lf 149536802701320)) (node (lf 135802505322675) (lf 9298239963929923944478) (lf 135802505322675) (lf 135802505322675)) (node (lf 679955) (lf 9298086864632337252424) (lf 679955) (lf 679955)) (node (lf 13577312605488510992432) (lf 1044949472155336716) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14832279693) (lf 10939121704) (lf 14832279693) (lf 14832279693)) (node (lf 16980091067) (lf 1008922871206674472) (lf 16980091067) (lf 16980091067)) (node (lf 1810643) (lf 950367283044712462) (lf 1810643) (lf 1810643)) (node (lf 2039929) (lf 846770199171924010) (lf 2039929) (lf 2039929))) (node (node (lf 57727649128487) (lf 954870335869190202) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681079912863791333380) (lf 1135007169977434158) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 950362887279837232) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 16175079617) (lf 9002803832771928522790) (lf 16175079617) (lf 16175079617))))) (node (node (node (node (lf 1335429) (lf 3408145) (lf 8707718980185845383210) (lf 1335429)) (node (lf 10994736881380117200906) (lf 1080971125838446656) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13893181639) (lf 1117002666804314158) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 1062965523153518652) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 3522881) (lf 11476770955) (lf 11476770955)) (node (lf 7583703081) (lf 837756396002197534) (lf 7583703081) (lf 7583703081)) (node (lf 130306960629957) (lf 7822338323837052616762) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429734148749317144652) (lf 8560081958509419560968) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1237015) (lf 3457393) (lf 1237015) (lf 1237015)) (node (lf 1405189058732671016) (lf 123151745138728) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 9003002017000365523092) (lf 9298240000213807661152) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175145137) (lf 936842190511226894) (lf 16175145137) (lf 16175145137))) (node (node (lf 855771900802187414) (lf 100067101401142) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 34638576082975) (lf 138550008840238) (lf 34638576082975) (lf 34638576082975)) (node (lf 1843421) (lf 116009618112550) (lf 1843421) (lf 1843421)) (node (lf 2056379) (lf 1044938478381236284) (lf 2056379) (lf 2056379)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 8560145030894435418160) (lf 4630618117)) (node (lf 130303739125925) (lf 954875284275494988) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 7822257256844736544822) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 1062977069569114216) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758472325) (lf 3490125) (lf 13758472325) (lf 13758472325)) (node (lf 12282388627) (lf 7084387480700872769566) (lf 12282388627) (lf 12282388627)) (node (lf 114912858300559) (lf 7822320312737077985344) (lf 114912858300559) (lf 114912858300559)) (node (lf 8855504637150434525356) (lf 1062963870396416008) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 188425) (lf 3375485) (lf 188425) (lf 188425)) (node (lf 94905178124557991190806554) (lf 918836583665713192) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1630359) (lf 950367282642059272) (lf 1630359) (lf 1630359)) (node (lf 68727597867093) (lf 1098992667818098702) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1351717) (lf 113262784528430) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 1008911881190768704) (lf 1581121) (lf 1581121)) (node (lf 15101272273) (lf 950363985986175012) (lf 15101272273) (lf 15101272273)) (node (lf 16980484317) (lf 1062977066146562152) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 2617319431) (lf 3244331) (lf 1044949474705473586) (lf 2617319431)) (node (lf 8707709976289488437388) (lf 1117015863829921888) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8560262142083443753096) (lf 8855337975369133785142) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835915977) (lf 738678308946083848) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 86871016292486) (lf 3318163) (lf 86871016292486) (lf 86871016292486)) (node (lf 103366039732372) (lf 9150485867354883948574) (lf 103366039732372) (lf 103366039732372)) (node (lf 123709085556937) (lf 9298113881832055013440) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194343) (lf 6936723446222775697420) (lf 16175194343) (lf 16175194343))) (node (node (lf 12550660251) (lf 900827138461597726) (lf 12550660251) (lf 12550660251)) (node (lf 1548349) (lf 1008916274136809512) (lf 1548349) (lf 1548349)) (node (lf 16711885013) (lf 1044951121422778380) (lf 16711885013) (lf 16711885013)) (node (lf 16443547861) (lf 1044925284241702948) (lf 16443547861) (lf 16443547861))) (node (node (lf 127005875298439) (lf 1008913531129298998) (lf 127005875298439) (lf 127005875298439)) (node (lf 869299194305052832) (lf 1080987067414872160) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1990885) (lf 1098994318696153126) (lf 1990885) (lf 1990885)) (node (lf 2072801) (lf 8560136017098110894116) (lf 2072801) (lf 2072801)))) (node (node (node (lf 335881) (lf 3227961) (lf 9003056046445689634876) (lf 335881)) (node (lf 61026049810447) (lf 1008893184392364062) (lf 61026049810447) (lf 61026049810447)) (node (lf 51132458639373) (lf 9298276005921082507318) (lf 51132458639373) (lf 51132458639373)) (node (lf 7181262891) (lf 936838891573641224) (lf 7181262891) (lf 7181262891))) (node (node (lf 3422773267) (lf 3260777) (lf 3422773267) (lf 3422773267)) (node (lf 135802505322663) (lf 102266124582952) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728659) (lf 9298167929425630068808) (lf 1728659) (lf 1728659)) (node (lf 132507192107241) (lf 765699907113009166) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 990895282853200012) (lf 102265520603176) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1581245) (lf 1080987063388209192) (lf 1581245) (lf 1581245)) (node (lf 1728715) (lf 1071972719321268238) (lf 1728715) (lf 1728715)) (node (lf 136905775554793) (lf 1098971778305130538) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3288670245) (lf 1116994973108994106) (lf 3288670245) (lf 3288670245)) (node (lf 125907840344261) (lf 927843783054671918) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 116012436815920) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 8560136018197622521894) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335431) (lf 3522833) (lf 9003074050948594499626) (lf 1335431)) (node (lf 129204227498123) (lf 1116999922857476160) (lf 129204227498123) (lf 129204227498123)) (node (lf 13893165191) (lf 1117005965339246638) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 1062965523287736382) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624270987) (lf 3260741) (lf 13624270987) (lf 13624270987)) (node (lf 12886352044) (lf 954849988058660894) (lf 12886352044) (lf 12886352044)) (node (lf 8117504253868195217548) (lf 7822347331036307374138) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639757) (lf 7231970428395444469768) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 450583) (lf 3424627) (lf 450583) (lf 450583)) (node (lf 34638710399003) (lf 837769590141796392) (lf 34638710399003) (lf 34638710399003)) (node (lf 679959) (lf 116010288668720) (lf 679959) (lf 679959)) (node (lf 1990771) (lf 936845489046159374) (lf 1990771) (lf 1990771))) (node (node (lf 12953329823) (lf 123156845822019) (lf 12953329823) (lf 12953329823)) (node (lf 11732412989545260630046) (lf 927841590339813430) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16980353229) (lf 116011094507580) (lf 16980353229) (lf 16980353229)) (node (lf 68727732084797) (lf 882809991307231294) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 9463472261) (lf 3227941) (lf 8707746005082144538672) (lf 9463472261)) (node (lf 130304007577765) (lf 1117004870861127756) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668906181) (lf 7379562420672666271798) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 1099008059235991635) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3490127) (lf 1171471) (lf 1171471)) (node (lf 102816619585683) (lf 9150422816960100646942) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405532717199) (lf 9298059838636526469184) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 720654015100207116) (lf 1957999) (lf 1957999))) (node (node (lf 1261056275651919880) (lf 3506557) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 105015911276715) (lf 1080966172666970152) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288981) (lf 1044951121154342920) (lf 6510288981) (lf 6510288981)) (node (lf 13724918087124272316500) (lf 1062937482922655764) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10773348921001831055364) (lf 136350381572142) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4362575921) (lf 1117002670294368328) (lf 4362575921) (lf 4362575921)) (node (lf 843877) (lf 1098994318561935396) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 1099008062188847212) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11208302727) (lf 3359023) (lf 8707718990081450033212) (lf 11208302727)) (node (lf 61026184060971) (lf 1135039060579942512) (lf 61026184060971) (lf 61026184060971)) (node (lf 5167996939) (lf 8265060179407863906358) (lf 5167996939) (lf 5167996939)) (node (lf 9150666052579048063176) (lf 801728703729385480) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113260302033030) (lf 3473761) (lf 113260302033030) (lf 113260302033030)) (node (lf 1098981675118133396) (lf 9150503881753393463326) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1008921229322191048) (lf 9150666030031676768320) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16040911055) (lf 936845488911941644) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805797005) (lf 1008913529518686238) (lf 10805797005) (lf 10805797005)) (node (lf 1423205656265465914) (lf 954875276826345512) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1117015867454554312) (lf 950340894765252622) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2040055) (lf 846768000148668454) (lf 2040055) (lf 2040055))) (node (node (lf 1035927981061849222) (lf 878307492936286266) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 614467) (lf 1135039059036438640) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 950363986388828202) (lf 1990887) (lf 1990887)) (node (lf 2040001) (lf 6494019617145101828134) (lf 2040001) (lf 2040001)))) (node (node (node (lf 9195012228) (lf 3178813) (lf 1044949475510779966) (lf 9195012228)) (node (lf 61027123585039) (lf 94568603566110) (lf 61027123585039) (lf 61027123585039)) (node (lf 12249124496039062568972) (lf 7822284280641524072506) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906726059) (lf 936839991085285384) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 3244397) (lf 12013723795) (lf 12013723795)) (node (lf 1107986125593821334) (lf 116559775957032) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 64327672045589) (lf 8265096220299510841420) (lf 64327672045589) (lf 64327672045589)) (node (lf 16175194345) (lf 855771899660582926) (lf 16175194345) (lf 16175194345))) (node (node (lf 10551960965571011592206) (lf 109964249595944) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548461) (lf 1135039055815114792) (lf 1548461) (lf 1548461)) (node (lf 1663131) (lf 950352989795991572) (lf 1663131) (lf 1663131)) (node (lf 16712016089) (lf 882802294725836848) (lf 16712016089) (lf 16712016089))) (node (node (lf 7046766629) (lf 900825483422728227) (lf 7046766629) (lf 7046766629)) (node (lf 125907571875973) (lf 1135009369000722478) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693605) (lf 950362887414054962) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 8560145025396877279270) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p39443 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xee48978613068e0d7c44187fb124a1d0c3b787711d6a18c43868660a297395475d850100763a7407990d110d245263fa88230211451e2538e55059a0b4c74e8ea101e60c6c17283b9055a451643491438fea44fe43f835a8d7b19fc112427f8d7a3aec13f9132a1a303cc156427984da09e4744427fa22609fc89f8e890d7a3aec86891130d7a3aec30b81af2283004c0e3486f8ffe21ba868c1af06ae088486882cd21fb05441a7427984f609e487e513fa22609fc75583b91cfe1af475d8617035206bc136831d2256392402481c6a25702341ad821122331edc43f427f8d7a3aec73f81a9094e39548958eb705a63a8413f8e89227e00b402480511c923abc04685fd08f244640568e9d101603cc17383230fea21a4156513f8d7a3aec30b9113227b06bc0e3427f8d7a3aec89586171cfe444c0d781c71d6e06bc009804900a208947248eaf09421a1423c827f1d7144ce1698ea0a257444c8994923859a3a7235ece7f094e395488981af0e5e1af41748eab12463ad4306910d038e3abc0248501225e1c348854923a22644ac74e82e91d560b1475089230f423adc899c3cb2261248e8958e9d058a1dc42fa84a71caa07cc30f89230ca2108489b8743124a1fec44191330c9944ee1f080510c32101a899d11305d23aac89d91331d6d44ee37291398f923ae289bc4f90a023abc89ac3e100a218642044923a2261dc42fa912b1d3a129c72a88f30fee220447e89230e861cf427c85010b963abc1f080510c32102c23782c522661a6475b51339d420d8c1db91318e220a8a35ec6bd1cfd44b61628ea08a2b155c28a46bda22644347578601225a3ad43b881f30c3e0a84371864d11ee1ffc43c8317076e0a7a1a3c4a71c92184c1ab8eaf0c02444c0d7879d0e220d1c35e8e8908de023488c512d894e3954889910d1d5e1404300912b1d3a1cbc0d7860d038e004c02482c51c921c5c8978347225a3a243ce808d0d7a11bc88c512f9c923abc69d8eb7094211e45e1859d0a2d44b6889910d1d5e129c72a85010c1a44ac74e81af058a071c0248e490e2e004c30081a9068e3a24046911908de1adc2ee866b0cf2198475c876f04e21d0c10a89210f6f24cc42943478cfe1ad411387b7068e05e2895c1a9094e395488980f30e420b9c15888690fea226c490910d1d5e0f6c300803b0a021cfc1f8876f0ee2108475a87170ccd129e88981af009a129c75b8613038d21ae49a886aa2530b8c0ed4afd835a002402982b105c6077a253c4a715fa3922893c09704492bf60b18e66894f129c744804d22264434053868d222606bc75784a108f2071c88981af0ba617543068eb515fa07cc73f912383ba446e00d8224894f023488d82d11d4112862538571094144768638178a227444c7578619047e3adc11d8ea1047a39241158e8903860234338911b1caa447474e82cd1d7617ec75d87a11caa00cc04686711a76448c892c699015a240c408c8d71021448e1f0846f080e102c890c555223f1674289511d80660f8404681ab064603cc10b88530fea202c41180ad021211bc27c840aa23719c40d582cb05aa3a7475d83230bf61e84390821710a6215c3fa87fb10fe2484436835d0e7a0c241575113847a39241158e89011a08fc75b8671035608ec75085fd08f200dc88c8e9d0646085c8898852a23300dc1ed82cb059a395475d8501015a0fcc88bc80d222b24ac44e51138fea43fa888c18f02e1443e04680aca21b06bc0288619038d442e151899d8792399a13fcb8b133a09c413e8e891c9e09fc04e822084ff1a1475c8b8b04fe39fc13d8eab22160ebc5ce510b83962bf2884c8ff220f24ac41f427f8d0a1a245c5827f0bba2674882c06503b92f0625486ca84ff3ae472784c504fe2f0475580d107622a22881c5ff00720702880c6890146089a87fc80b015923ae3fd88eb0ba143f67278eb9013a43ee3428224a1f31a5c429893311f543de2c985530b791ae635c85d50d7943d60d5805904de0742879c81501bf250c41740dd81ba006c06f50f180ae187c0e850ef96fe2df439b8b70a1db0dfc0e1810f05c143ae29390e9829e439e0518582a1cb1c9c3048758a1c7027c2c150df813a19fc1144a6fa1be29bc56b864715a922ae48c88aaa1c339fc74a82591d11437e86f8a7b0c8a29e286fc6490c962bb2334c7150ccf19a42e98666a1bb1c6c15250db83de078c73c50d9899a118c26150d78296065221fc43f086214ea86ac6850dc1434e19f82c30bca08a2868c6870449433e3cd87990bdd4336853819d08af0554015445188ae14a422850cb87c2143430a840a8d031a0c3408582a19311a42c186810991431e0a6814f0055431646d90c39276230a860c155014942fe49d88daa17b116c23e48bf88d613223dfc53b0f7e160a3e5c53b0f96160a403c807117d42ee20b84630996130a85cc4d1216f105c26350b5882e134426150b38f221ef2858ce7b03e63a5a857c685045142b6417894310510d36110822502a21a1c344858286970d342c0834aa15719c434a50a98c3a19cc36750a78252054c0ce46ab8dba036a34fc69f0d5617ba852c6a10d5a17ba851c157032d42862d2853f0b0e16c284fc14b032d427675c8eb70dce3a5284dc5a50a9616d284cc589212f16942d6c54b0b59025604a80990b0542560d58275063a084a849c1a70379) (ReplayFast.packedGroup 6 0x1a6c37186eb213a3ad43158662a2bb3abc1ed88091c9200dc75b84790fee3aec2fd827f1d2a1aec75083bf0f4234f40e290f91caa0b2c74e8721229e0fbc21084a1110a249c1ae873d06361dbc3b88eab1cce3ad433283cd0c622d1c0f58e7ea29f1fdc75d86bb1d423adc3d085fb04fe3a5444e889f0ff61ffc47f89270d36452639e86e30dd642743b78eb5226718ac330512f913e44b64868926a1f311e401b83db0f4217ec280836307e644544414d3d90121fdc75d910d038e3abc0268e550a0244ba404c27f1d2a1aec75083bf0fee3aec02481c7046a092c74491551d6e06ac3d088091caa0b2c74e8d398646129c490d11906b9202635d8ea10092071c12587f71d763adc3d081c50bf608d47448671035645540538d3d1a72248427c850109fe3abc1f0840b08de1a6447d87f510a6129c10a832906560244047856d11a2202440a80e8924309fc74a86bb1d420efc02481c704961fdc75d8eb70f4207142fd82351d1219c48aa90f9040a07ac75a8e7f12421a5447f87fb124a0c543a149218c621fdc75d86bb1d423adc3d085fb0ce206ac0d786e30cc21dbc3a189210fea214c10a808f220a393a87cc7f71d761aec7508eb70f4217ec338827f1d2a1fac37186eb213a3ad431586610ede1d0c433c9250ff6220c1b147eb8d2a0a6c8b188fc838f09fc74a86bb1d420efc3fb8ebb035e071c30686131d6a3adc37582050f422c0c57c87eb160d1aee3fb8ebb04fe3a540d78d3b05a2395435d8049048e071c886860d1d5e3ad428082050ee2145657f851516091aee1628e9d05a239543fb8ebb035e39240198867221a3abc1ed86010a02248c1f9846f21f211e475b86130cfe071c35d801306de089a87cce4910ce443475787f71d760b4472a80330a020b1474e80f3035e3a248aa90f90c26071c0089149011a0b4472a82c51d3a03cc3fb8ebb0e4206b40d7885310d20854158867305ce3ae473f863703b9248e0798721035a226c44f87f50ffe21a44938923056143e67578e491d6e128423c8b8a90cf0b4472a82c51d3a03cc3fb8ebb0e4206b413f82330492070c0e283751d12455475b8671011a17ec10a885310ae1fd43fd88fb124221b4158886708de11e475783e1081613e4491c30f0e7d219e75b8e950d2e0a6414b8b0c90cb19c40d5808d08f243e23fbd1331246185c13f912d046e453c8ae886704fe3a5416a82cd1caa3a741df81ad06b621fc44087f50fee21a443290d106160a6a433c31922ba09fc30b8923225a08dc8a782351d2a06bc8b3809d215e08a475c85dd220a39fc0d48625059a3a741df81eb22c2219a8b3ce4904fe3a540718e4ea2c724d4432515d924609fc74a81af22ba0c648b38e7f22c6077400d8065215e393c1358eb8a2cf09fc74a81af04ca098c8b2ceb91c9e0274857516384fe3a540d785dd0c6e08a475c809d04d6393a8b0c2e305ce39fc8afc1d903b6006c2ee8228a2bb248c896827f0c2e08dc8a78e95035e0b541668e551d3a0efc0d680f306b621fc44087f50fee21a447990d105660b8c17385c30b920c2c1878e7f0c9a456e0ed91598c623ad2896c9230c2e09fc74a81af038e0b5416680131caa3a741df81ad22b20d6c43f87f5225a21a473f82e721a145660d783190441248e30b827f1d2a06bc74481ab22aa248c0e382cd05a6012474e8ea11c920efc191912a9247455474481ab04fe3a541698ea11246129c42987f510fe455e1df835aa1f343e410a49239d120c8c49151559d1209fc74a90e104ba45540328e4ea2ab3a2413f8e95035e438412f915383ba18dc75c4905900a2412433c867053545464998846a29f3adc74a86e30dd6427475a914d8c561dec330486790ce073c425c7fb1095452e42e88ef8ba2201447751478ce2084a8a0c6b3226f19ec33e8582a2530a6c423893310c5444e2f7802b03ae17bc015876d02620c02253c4a704263924338824b1d6d129e046821086bf21241a3c93510a909fe2538e55222606bc13f910d1d5e45048918e89068e3aac1af81c7002207740ec863105c60bac75a8e9d0bee03cc89483231d420b4c75d85010ee21c848a682b0a253444c13f91231d120d1c75581af06be071c00881dd0c6e3ae433981d905d63a740248e49011a0b8c8a084a71caa434443687fb10ae085a1a3c27f228244a41a3435f894e395430b8ebb222609fc886860d08a244dc75a87710be2174c8918e8922823abc01d83db035e076c0ee805300ca393c047914706be3aac1758e9d01e61c84007873f22961fca8a3c2e3094e395430b8ebb222609fc886860d08a244dc75a87710be245041a38eab05d6453a891c1af225a071c2e985d52245450688981af035606b47448e9d225a071c2e985d503b60ad4111512d8022004c0ee85dd044944a688981af06320d7c7448223044217548a0435f863a0cb41af4347a22609fc0d783470026006c0e385d303b90d7e8968e9c868f129c72a9113221a3abc8a38ebb0a0218040d783470092071c30686131d6a3adc3b8912906be3a84162914f9d3a1c84868914d8e7e21a48a5c93312410d7e72a85010c020ee43d08743124a1fec441835ea253174c13f81af22510d1e2538e55222609fc8868eaf228e3aec28081af068e0b8c8978613038e00440ec4347894e3954889827f221a3abc8a38ebb0a0218048a582c51d42)) (q (ReplayFast.packedGroup 6 0x3aac8c48e7f05e61f428c4c1b5038e39dc0f286252321227617181c71cee069c1758e7f03ca18940e781d304fa014c44e8e4ea1a7071c73b81a704623adc2ff822f1c9200d41168ea1038220ec4998847234e21044868927107e24ac47f81b501fa0b3c75d87a1235246b475591af1cfe079486982e30572462411490af0bce3ae4015862500a6074a8c4c1c71cee07940d382311d6e17fc1178e49006a070441f892b11fe20ec4998847036a009c10f91890c36171c30f85ef0d323ad423c860b1d5d434e07e81b51a760b0c869871f0e56028c050873d0b061dbc2d18597230a0f2c3f851af836a0bac16190d30bbe006c0f051ad8f42071c73b81a70bfe00d40e0883f1256220c1dc8362a357069c0f2827b039d46a60e38e770bfe004c0278eaf08f21a643358228a34f071c73b81a70bfe00d40e0883f1256220c18c833f1d560ee41ad51a5813a08928d1c84710a646328d0c3db08f20fca8cfc011113b227406b519d8f6e20ea450c8d71141466e044808d1d1208c435e5199a2a220ea8cbc1a70381465641f892b11060d8224dc48b0936160a8c9c671011a1ddc3db8214a323071c73b81a7108e214c0e7918d04f63a248578eb8a31f025c110518d84da0c7410982110b8e001c0ea518b8ce21a628c4c1b5038e39dc0d38229004602741618e4f05c601640e951798dca45e28c2c1c71cee180c37187070e2246128c3c41b0055461675c8eb70f4245e28c1c3db0a020fc28c0c857125620fc0e0517f836a17742f281e1003a0b0a8beceb91d5642563399094a2c720f48b1829a8fef06d400d802303c2177c161416d806a39540b68e48805b183c0e38e77005a00f401c80351d5e395472483e10a1a1fda8bdc1a70c0606ea8bcc66d0d2945de4298847042608442e3800703a145d641f892b11060d6a3fdc6e30d651dde04681c71cee00d40d3883b0eee08542e081c08eef20ec0e38e77006a069c42b87fb10da1ddc73f81e5037145ce3718660a2e3155429d47779076071c73b80351d5645c475a91731d3a077e31881b1038e39dc0d38d3b038217c42ff86030c0a3adc75d8eaf0e4e0f842f7869d0cc2198c3bb843f05e201a40ef51739076071c73b8035034e0cb40e085c305ca0aba8b8c83b038e39dc01a916f834e17e40e050cb80d6077a494c04f21952016402892891eb24ac47a415982b60564015512b80ca07821ddc1ab063a0eec895516d8356211c42981d1000e08528b5d1391d5545a642b884b21e9450e8a188528fe71fcc00751679c9e45860718e48a2bb05641a7515583520b9c15751498e4e3aea69ec6130d69227e4958882913b063c73348698326035a433c61d10471ba4326480f8d0e160a404c1691ccd1ffe1f087f78932102a3fac3db0c0214041f946bb892e12242c1469b926621a22e2c3bb063a0d6a28ac57d0945129e436892b10ad09fe2379148838f1aec75087f71d7609fc74a81af1a760efc4048e490d36184c0e385c10b8617142fa86011d6a3abc028910d046e3a248aa808d042a214c42b87f50ff6202c411887f10da129c72a82cb1d3a0c8c15782e305ce1c248b08e7e894f392404686131d423aec13f8e95020600cc89582db06c602b418c831d0f3a038c2378eab1cce393c69e87090d65071e34d87f71d7609fc74a8d3b038e01440268eaf1caa14042538eb50e1234ec13f8e950fee3aec0e3804d1caa01447578501094e3ad435d8ea107b600b400c880f0f3a1a6c30983bf035e14540f58e7f22c218c4331866108421dbc1f8889d113e248c3fd87ff1d3a220c49382eb06b61cfc755871f063a17bc33f8e888a2b013402881c315fe1ae42cc8516894f013402882050ee2070c28a41c78d763a843fb8ebb0d36184c13f8e95077e06bc69d81c7046e3a248aa81ab10ce0b2c74e87210646129c42988570fea1fec431886d055e0b8c17282e71cce3aac73f83cd22ba458475a82051619458631881df0cc201a4035877f0ef214ea433c8091c921a6c0e382371d1202340d591550c261aec75087f71d76203c3ce827f1d2a0efc72a82db006644ac18c831d1d56219c10a88530fea202c4118863015a11bc0718e671c9e34f4359915d8dc61c2414d82051d6934f67248e55006606bc69d85e71a7a452627c850121f3102c7574d3d8bce17940c783cd021203c416181a505da0bbc2cb85b9223a2406033853a90cf3aac3399138901f1a6c30988091c9209fc74a86bb1d420efc3fb8ebb10ce24040e3823705963a248aa8e5503560234019836310fe220c44287f50ff61ffc4298925101e085405685cb08de1d0427c85011d5e34e61f0840a92031a6c13f8e950d763a841df87f71d7600b4028804d1d5e39541ed850106c6220c3fd889d124a0fc43a184210ede1dc475a87090ccd219e35d87f71d3a219c0e3804d05b5219e0d6869b04fe3a5435d8ea1077e08dc74491551a711a6e87c805107c209fc74a86bb1d420efc3fb8ebb1d6e1e8469e81c50bf61a6c237840b227613e42aa890105963a7439088670e81240669d911e8d3709fc74a86bb1d420efc3fb8ebb1d6e1e8469e81c50bf60d8c44188850ff61ffc49289010d321a6c2e59148a29f1e4c39650f984fe3a5435d8ea1077e1fdc75d8eb70f4234f40e285fb1012392475783db006e11e487c8e5505963a74390914f07de10848ae87ff1202) (q (ReplayFast.packedGroup 6 0xd413a80f1036a466c38887b9037e1ae441f846f125620340564341836a03c41a0918f1d120d0c245c8091d410d0e1a18eb704ea00b441d893309161bf475c8673113a267473f46fd82da03c434cc6fd2215122e1a18eb704ea0d04016883b1266214c0b680f1036a071c73b81a71c9e023c42a8e7f05d61a640ef8eb90c6e1bf40f086e1003a01ac16184c30bae122c35b434384ea00b441d893310a605b40da81c71cee069c338834300360224049914904290d0e078834302da45641a1867104ea00b441d893310a605b407881b5038e39dc0d3808f10aa085473f827705d63ae431b81e1002202f21a1c671038e39dc2ff8275005a20fc49588ff02da03c41a1434184ea05b407881c71cee069c18c833f1d1200b441d883f126624ac42988ff06823adc2ff8671042e02240478e4f22860d0e23786970dc6442a1a0c16d067e3a240e38e77063209d4016883b1266214c1a0834301e2069c69d849b124e0844044808f22b3450c727427582da071c73b81e503fe39fc13a8eb4924f34ec0b683430682126c19f8e8901e206d4493801b01264526727827704de3ae473f863705d60782493d143124e393a8a1d19f0179249e13b9138913f227c41f416d924e05b287cc55d0a7505b6078816d21f22be488dc30715e943e60da81c71cee07940ff915b1cfd05b615a816c975718dc342911b03c109e60e38e770bf21b8c383864d0c3a3ae2139c0f1054505b6755827902da3a84493827282db071c73b81ff1d6a03c40b68eb70e1a0f4415342799d5603c413c8e8917563a840788e67079e2be41898b050fb60a9a5d5c31d15ed09e613c8eaa837f071c73b81a705920b1c75d8e550c0600e40df427981e206d45798221044609e400d85dd03ba39fa493c3d51ccd09ce1dc80f1036a2eac18e8e89038e39dc57c81e5044639fc2ee892683831d7c3c0416d838e39dc2ff80f1036a069c0f28e7f0c621ddc72789271d1219c40478273042a215c495883f0382440c0b649278442006c0ee471f8ee20b2475d4275836a0bac31881da84db19cc44e4219836a071c73b81a70e3e076c00e80650bbe18dc1618e4f1d720c64047867304ee08620efc67304ee023c10a40f181e23a241368e7f03be019487c827501e23a241208927011a392287cc71f1d412676032871f8e3e00b441d893310a606d40ee81d90c6e0bac8be47778c62441238fc1b5038e39dc0ff915903b909d60788e8904da39fc0ef81b50e3e3aac13a8eb90c6e441238fc26d1cfe077c116c065036a0bac0ec41df81e23a2472781df04e609dc8b541df81e23a24047826d1cfe071c73b81a7124e3a840ef822d005a20ec4998853042a19cc75c86370e3d00b60e38e77034e00b2116c1c71cee069c755831d0422215c429892b126620fc3bb81bb1c9217fc1228eb683bf071c73b89271d4209b473f822d01e23a240da81a703fe3ad4318871f1d560ee418e821110ae214c4958933107e21fc3bb81df06ba392401e82451d5e3adc1f0860b0f4245242f7492781e23a240e38e77034e090c1208eb71c9217fc338803523020852136c0f11d12071c73b81e504da249c727885580b209bc0d3885503a216fc2e381bb233a425242ac1a7108e21244998935107621540dd85c1212909b60e38e7703ca069c755826d05d2267475091a3126620ec016c1bb22f606e42ff8ebb005a3ada869cb09056a2c2a4cec1c71cee069c12182411d6e464c7244927924e03c47449139038e39dc0f281a70ce609c4312889d039e24cc424883b126a215410a800303bd249e4ce8d3b05c6399c0c8818f076a03740d283430f8e165c2dc8583013e12f406b888580c614ea355c90d110906461a08191076908b60788e89038e39dc0d3866b045a392412282411d6e3a842ff86ab1cfe07940dd883b1266211c42987411d56227475c90951c9e399c0c78926a12b023c1378214924f1b7406e489d84e218948b6474185d24632355c1c71cee08b472482411d42091475b85ff0cd617740788e89034e1aac0e080030e3e3aac1dc831d2286085a38fc1b505d6076a355c2411d4219ac0e38e77034e20ec49988530d56085c18c86988d5720ec499885304823a842ee81b50112023c727806503c20bac75590950d563ae234cc66b038e39dc0d38217063a102c755422d8cd603c474481c71cee069c01a808d045a3adc12186791d423ae40ef883b1266214c10b8215212a0c641388eab1cfe102e175917e83bf071c73b81a7038206e42fc81e51d6a077c73f427f831e0ed2116c1c7014e03c4346837f04a903c60da81c71cee069c1168231045e3a8475b8e490bfe00d40e0883f108224ac48688ff104e469c8698e5504fe102c1618023002a00a407882e1045242bc08485d50cd63ae427c871f0d321a5c3ce86e50eb21dec75a471f88de11e487c427f838e39dc0d385ff006a0704420890d124e20fc495880d036a175c2f285eb0e3e1c9c1148ebb002602243d0874104fe02b2205c2e3045e392411681c71cee069c1188eb70bfe00d40e0883f1256203441d8933108e06d469d889d0026009c044821f015a0b8423784791d5e185420584070bde142430d876d0832115429d86310c560bb473f8eb923563aaa44ec2e3045e39241168ea1038e39dc0d382311d6e17fc01a81c1107624cc42381b5045242bc3438eb9113a) (ReplayFast.packedGroup 6 0xda415a834b238a0d3c0bb879b224d459608d9164a38f0bf417d8637026207728e2c5730aea0d3a8e1c4eb0e6e141a8e0c7550a252be62458b0506262be28dfc12f0766427a8dec4bb01b944ae895817ea3771b943d2483f8b4a15242c5883ea24313c48904af589162c141878af490fb24ec43e51b989d60fa428151b7807e02f28dac151236123264a188c90a4946ce3b287690bdd447e278911e912f226444b51b18b460e040ba48bd923222f28d7c463098146b6322869320e5428e1d890a2a3570e848d4c36907ad0e9e0a583a6a34f01e473351a38a4210aa8cfc523027d466e03c813e8b5f151c2d751938a722bce1d190a2911f223c44a894311c620bc4708af3030120e644c8838a3232374416c93110591d863b0875d0bdd456e2cb911a821b0434015492592562492245c48b22b516b608d8181229216b28c7c463231b1b6c2605189833e46228a1c5a5028e16bc46c894302360e5c8a151898756427a8a4d149105d461625d86e0a3031e543c985eea29f13d48a7510b8c0e198a41bc83722160f0213bc277205d45de3cb83b10fa145b627885990a2544e61b68178a23713c4289450f87ea143a581c7a11f092bee7c38f6b04e23d7237ec8950dfa060a49cc3bf1ef9249e278850e913b238c47045b3823639da245c48b14ca1d7c44e87d30fb61f745838b031602162c14c85a50b66238447288e31132225448d881f1272249c3e886bf0de618fc3c0852d0aba2bec84ec07901da02fc57fc14b0339249e3e98b070fba2c042d2858b0b66238447188950f2e2bdc1ac892715fd24e61c283b112713aee0968087883614ea042c0850022021a57fc7db1d760f02245c11b0fba2c0484d88d9128620bc24585a922712bce28d85b092732bdc1ac83c0924f0e24579489da13a22742c3858b15fd22762a585a50b62236c49d8939113a1f7c57c875f0e5e45b48b08af722361f4439787df15f245b48b08af72236249c8bb517d8e8a1d3c2f7517792da0c1c57a82b5069e0d2c0ad90faa2370ebc88d516d8f061e5c3d4835915ed45ae417894311b2426a8b2c181072e2bca8b0c78706b21ea28adc7df15f1456615a834ea2a7046c0c05149928623628a1c82f03010e9e1d3812f032d2bfe57f874b160d44e60c2912b818e2bca888c8e12217238c44a50e18ec604bc3a050cb80fe114a85fc3ad025e428a493c9270ea22bfa75dcebb1605249e3978927213b1f745804ebb851e2bca75cc41708a9249e2c3835707020db44934eb790121ea273fc93b127139de2d4838b028e060272ac8db2141267621688c3918624ec4534927960e2bdc3c387a91012428244ec74d160d214e275853f0a0e211e86290a09057230c49d882a907f1ea42d88809a17e24e23a0c2b505f91c7e06480ec8dfb238c41b469980de03b2245c39115e506f601e81bc873f15542ce8510873b16641fa85108683025c87d42798c7618e429d4275836218ec865426d8bd2177402f81dc8433181c330416d8c121982078c46f0d2d00b60e380f1043239fc016883b1266214c4238e771d2a07dc0d3816d1d1243841368eab077a1d041cf8ea084db071c73b80f11d2a07dc10c816d1cfe00b441d89331d1209b489c4191808e00aa0b6c1911c9e086473f816d005a20ec499890701e23a540da809d21be08a4857909d0cd63ae413286250d99064610c8e7f005a20ec4998847038e39dc0788e9503ee069c131885500b23a240e881910c4a45aa10cc16d005a20ec4998853036a071c73b81a704323aac175917f0fee09e41148e4f1d12077c89c421981e23a540da827505c6086472480e31c9e09e603281d88433122c0c88e8904ea0b8c016883b1266214c10c427584ea03c474a81911d12096c1de802d107624cc443839b073a0c740be8ea11cce0d040328278873f2bcc1ba8b0c868303c474a80d704f3393c07181691c9109d60788e9503223a2412d81c71cee00b441d893310a606d40d3801b011208543399152832303c474a83bd032209e47278275012e458213ac16d038e39dc0788e9503ee06d485782290cfe09d213cc16d038e39dc0788e9503ee06d404e90df215e09d684e9163005906460b680f11d2a06d4134826722c905b60788e95063205b475583bd03223a2419e8ea122ea00b2139c2e90c4a46aa0dfc631225506460788e9502da3aac18c81c71cee07dc0da81a704b60644016883b1266214c4439177042239fc044808f0c6e393c03281e101ae0b8c0be839e832305b475580f11d2a096c0e38e770632069c75c86730426215c495883f005b071c73b80f11d2a07dc016416d8632071c73b80f11d2a07dc0d3833f1d1200b441d893310a61f2475c825f0ce6084a078c1c71cee0d04724803504ea05b407881a703220c6419f8e890372023441d893310a6085c33886731d6e1a6475c419184ea00b441d8933108e06fc0c88e88837f09d40b680f1036a071c73b81a70442088c011809d0bca1a1416191af1c9e3ae41718e7f04fa01640e6419182da0f2c13a81bf1d4200b441f892b11fe20ec49988530682071c73b81a704e646143838ebb1d720b3c339889d03be39fc72782eb032244441da427382da0f2c13941bf858e05b41e181c71cee069c72a81bf1d6e440c41e893511e609e413943438142160a13cc2750e2e3ad438f8278837f071c73b83411c92)))) (q (q (ReplayFast.packedGroup 6 0x1e92926c1390a0d1ff635587fca497153c397851707ce1dc421652498afa1292923c76b07661f42922c05b0101490e08d892f819224ba920c8bd1069021e0318086a47f1cbc580523d8aaa044c1ce523b8ece0ae4396523988d21b5426048d591aa23ca91bc041010148d60bf856b0f4948ce2ef8758918710b44618502856f04ac15b52178162485a918c09d160922ee41988bb125d48be34887a4a2071914881522d8a46109a915c03f017a006c0405103885a10ac1f385230a4204fc3b98103220548a634686f0a44f1a0425f846ca44b04bc1d9876b0601488e20b84c2a44315548e0521f8d7e1f4290ec6c901963cd290dc3810f7948663b5853aa42f119c24f5215881e12b2909c64d1197232c4795211808a1012907c7372345483630786b4926304c4498520b81be23642d8520986e61ef2903c5870e6e431685090c50a0522d645a88c4a40b1414861920391b616c2403c807123548060898758a3ff04a401551fd8d261bc28fdc52d21ad425684a8452a3f318fc3c042b7856e04028fbc615080d47d61d98196a3e7165c2de51f18ad212b28f7c5f9212547b62c387370b62431428351eb825204028f2c63703c1475634086e0a39f145c89d82e0a3430c9c4465179900223328afc02d038e0b628a3c60b080d20ae415813e884b10943b951038e5e145a212c521084943c60bf90db81be23642da44ab88b612aa868c2b505f1425629a87809757013c2034afd8d1a128a57bc4870b05250e39787a4927701040228510926b04c4499c0610a7524c6095802a925f169c8f2488f8b4a223a495c1b115f90d360d9834c923f152c8a148538b0e214a1ddc25b077524662698af6837b18140de49118366457a486c5f322f1241e0d4909491fb17f48d048f983662eaa476c1ed21b523a60d690d091cf07d487848e38356451a46bc1a72205060e2d48182839b06a40e645b58b4a16d2158c1ad05610abe0d682ae856706b415942ad835a0ab20e8c1a903a107560d481d4839f06a40e7421583560852108c1ab0421085e0d58216842706ac10943ef87b60fba1f8c3db07e10fce1ed83f28377069c0dd44ad8b4e12b2283c4eb0a0d140e2758502830f16a40c3417f8b5205fa0c2c5a9030912c62d384b08957169c25544af8b4e12ba0dcc1a703712076471881c8ff324ac3fc48259256209243bc92b10ed232e49a88ca910324d4440483d926a20f246ac93511f922d648c88b49037246440d472392621c8a456c931115903e649880f890a324c442848b3926224ba457c93b115d22c649d88b2911b250c458487b928621ea42fc94310bd200e446880291a7223448848d1911a23e2451c88d1145118646b8460882b235c20a4879921a21e2413c90d104d174649985d08fe724cc3f948cf9266241a443c933110d1c8e48f87228ba3239c2e848cd91da1742465c8e90ba115b646a856c916323442b648af91a615b2292c8cf0a4922b64668524914b232c2924461915e1182410c8ad08c1200e4588460882b229420a40f9904203e2007c803001d1ff63fe800e8ff31fe400751a58c3e074e0d481d28b5f16942d7514f824e06062d481808a1f15542cc850e873f13c41cf47f580761fd20dfc1b1037d077e0d581dea24706cc8d25105836244121a0c1b30681437e0d990dea15f06cc857440387c2100a204c3e108111cb627a872c820313dc08041e183620782110c1b3044107760d881dc83b706c40ed41d98362076228bc4f10a2d1446278851088db0f94236440587c21012203c3e1080d08a60d98228844706cc11142278366089a112c1b304493a760168e9c858706d416151018ab247525ddc3ad239d0e9e0cf83a697731d948a7477783621dda5dbc1b322012e6e1159122903f207c3ee8bba95f3011424f4a858026036244cc55d0cba1e0240fcbbb0fb604541858b9b00ee2edc5dc909b052e239444c881f01da02fc57c8a8523d3052c1d9812f0339144e2ab859d09e2044c28951e787d2109a8f2c17f0ad212b2289c7510a25478e23184a2a3c300fc03f4bbb9776477e18a8114a3bb18243ac91db8bbe19828e0c59d09e2044c8e051d9882e14ea8ebc459014e128a8eac59509ae16f28e9c93f116f238c45b48c7918e24fa8e8c60d0cc516c62d285b0a38f1654266849ca2a716a48a951598b021ef2454c931115121b6495886ca2571afc264512789ee14ea87dc76b076942c605384808a0b13ac2824b8791722052400c00f11ae20022d6c5a90b592c1e1a5815b160b06cc87d4b0189d6040c2834af9818e2e1a57bc4172319231e47188c695eb226440f48b9928622e2532c04100fd245e3c8836f22b11af60d986bc8a1f13c4287439d89e20e72430c919122d20be7f5820921610bee48c8860822b0bec08a46fd8b520a3406386fd0781122e73f8890822b2c0457c848b160a15242d291270fb22c1c2c585b111b2250c417811515ee067c532811b028e44aa4b6c103027d045657c8af507521dac4b687970fa20ad48e3410d822a04328e7c12f239b055c0ce51cb88c6160a8e4c57f0949238644a88e311c2426a8b2c79702a24562893d12705f71f9457c42f985f214e417d512795ea2be42458b051602449c57b91c9160e162c2a485a50b620e9c532814711b2250c4179164a34719148d18772a3931f6457c512795f22bd44b683a102a2) (q (ReplayFast.packedGroup 6 0x25b2107d2c1103e4ab4107899f103e2e7c546819f1006268e3f18a8e9007200c3f18bde90071f8c08d858709d616941d489a3134a2f7439b92072142236446d80df218639fc2838107020a0ddc8b28bb1028e1e1c0bf888d0f4a030406480c50cde11c44014b9f8fc62f5a007c8d1001d2a363f18bd0933f1f8c5d2830f17b9265603d80ec9057239457a80ec8e834524850420f903e068c96c8741103e083c5de819f151a2f6c08d8079179e163c95687df17b21cdc322920f118620ac419881907d2040c5e285a106ee4b2495f49918522031c076487d818e2e1242fc35b0f55208629c819c8e83477c3a047fd8c5618242f74741903e1d041d487df17c22f4c962858f06ee45949584741903e1f7c9628ba72136046c46c80df172a1a461cc82fb818e0612107c81f0fb2083a141c58306a20a0634480a30449083e4c8855d0a5a14ac21092ad103e0a044cf8bcf17b62f640cf8737151a0c3c5d183a906020bf40e482a917220a44063820f0e822eba107c11b0b52163c2758787028e0e5c0bf8831106a21f48618e7f115e0bec19b85070a061e94141820f0ce2041c34986910d9220841f74281a55a0a044c847418a5a14ac1d087408503207c0cf855d0a5a14ac3fe83a906020bf40e4899517aa2a2c2c5909b11b2217c5c7891f018e0a445d6836902a21e5c1a887d1041a1afc1404995903e477c2c392bd25891ff6953855d132a428446c80df103e1ff49628ba724d22eca4cac81f0aba43ac3fec30f256e046c85088db1cfe22c446c80df0b0e10845d48995132e1cdc90391ed24d600ec082817f0ffa2e7c5ce50eb8f2e14ac1d287d10d7e0da40a883512142237c4308be121d616845e48693256a1bc2875c68521d608924c8c99125b31f6440f491782ae245a968c60f179719e42f74991903e26440cf8a8b02362f3c84d88db1cfe236406f8bd50b164b449538bcb175a0ddc1e6916497971e1c0a387a502fe1a4c05f80c9178642ec5e552a7a54e045296bc399171d4b463978377033e2a2c5e78bd50b160f349688ba125b2057496692d6a5b30b6c15a92d7975a247c5c752d1861e1f7c5e94991903e264496852d38fbe2f82968d2d125a62ea296ac2f905b22e6c1a552d3833e2a4c5ed83cd06ee161c969916517694b4e48f8b96a5a31f7c1878be0904344544104991932226a24d3c013134d4b3e1488b90a59b0ad4965c797069d4b260638b9093534b048ef8bd8934f1684058911c9323207c4c892c123be4b124c8c81f07a6428446d8e7f218622c446c80df134e163c956842102364b044d485030a0e0f6c01d810524d605fc05f80c9018e264496492ca932326443fe52cb818e2e2a964d0bb171943fe3f990fea4cb032493284ae9353046c85088dd105a163c39787370e661cec4d4813f02060b6c95ec2b525632ecc48f8b94a4d715ac0a392b09353428446c80df11724af408d88db2186163c935863f13514aae1858114934f207c4d38ba30fbe0c3c5ec49a7903e4ab485088d911b6239406f8af52556269c963d2b7061e1f7c96249a78b1e430c283813502720414081850300760f6c73f88b1103e0f4c96089a7132a1ff45ce85a1173e4afe074817f014e05040bc4b9f817e032485d8b9e934f163c8618507026a0414281803b07b639fc4588421061e269c3fe8bc9257e4b0e96181848ffb1a4c3d687a50ad6159c3c3817f09020d6c04580c50ff94b160cf8a90a5870e540bf856b25614b063ef881ea56f067c54052aba142239457a88dd105a207c95692b69353428446c80df11724af446f886111b6430c458858f00de01d409c850507ce113c4d48bc90d264aac37a4bcd8ad212024d4c9a9134e108423784cb07de2f3445080c9248610440bf88cd0ad21b0425752bf817e032485d8bcca4d701bc09c926aa57b103420b924317994aee06480e8a57303240bf52b78e5e0f541e986e3022a0a5c185807701da067c05f8a810236032409f8b9f0206140485d82e10d722e748868693207d4ad61488b94a56716842c152b19cfe430c2c785030a0e1ea43d2803b06b61a4c3488883222a0fba957d13d00220772956c5450a962f3a955c0e701ca499424052a9a32e228e4518844a54f0c2c5d052a58dbe1b742f752a38c22101a0aac15501a60652950c9370f494a7e0649214a53b1e1c446529b87ce1292936d26d02fd4a6630a8402a52f119c2525295913a16c2949c0c91e014a463cb87d0a51f496c0bc518f899e463a946c53508a94a2e20b84c0a513159c240524f8d26493c23d528788b622323aec75d0e594a160258404a50715fc25152818c2a102293fc40f095549f62c3853f07d2481293dc4090c22128a93cc06503c145668d8838122b149de2d090c702e924be207892ea4eb49243de52098f224822401c803001d483e45488b3241d49ce23184c8a4e3186469c526f9f5e3d8c0f48f54a4d749ac282526d8a4612b2935c3e708a549a61ca8147229d499e25884af0a4649962b4817ea4c7105c271526187ce11f292fc62b0dc126761f4858d133a1412881c07922054976081924aa4b7012c20348c7918e1e9245dc11b019204fc41688baa4b3035486b52578b2e05da911c4d32445495626d85970ab216f28fac12f23e9494e20780c924a622ea415c82b0a0d494e454842aa33f10b42158501233d4946240924f8ace) (ReplayFast.packedGroup 6 0xebc96640f989de03e2230c4ed0e450f7e1ef8460882b0f7420a450d8c2a14329a1c62b268550e602e92e6a6bb11ac9ae53638b464d8aa1bc09d0441485e2d09216a86b0ebc8b24917875a245a0dec1a7037923f601b88fca8671ca42f285df0dc21cac3e852058a7e161c90247ad8aa61eb2a18c5af285f237c43086f4a2e313c48b8542d81be16a43c38e77028e147c446516586da4592a15c4f10b3a50a62c19227813e489aa13c2e105ae1c9c3ac542580f22f42a11c3e128431674a0fc1130a21507622d9214a8371d7c29d541986b24bc24e6d41913620e4c4e6541987120e1c4d64939877224e2a0bc5a302ed50560538170a827155c990541186d205441d292caa81f268451c85a101761292a06ce7f0f49471e1f083e5238d50062a98593124d4d062a0854d14a1231e39b88c6a2b3168c089875522b1422684490430dce422a73dd34114a923b673d940111da3f2c0fc8e80a817168c1f284f3281305443c88582a80f1e341f284f30b46052c2c154058b12116c96c90a0a8070f941f1918ca80339ec74b8fd303ce3faa9ffc59d0a214ff62ab8510a7f70ea416153f994160fa450848c78b1e231c28347ad8b261442286c50d08111e9e3d385630f592e3606480c7171947b62a491eca7ef158c2b585ac8fff012c30887fea7eb2d445a5873716a52a160088a84a7e7270c4e285eea55f18c430692aea7e30b2c1a74ae381962b8a9f7c1b503660d4a35ec0970d794fb634585ee91cf06a4473533d80924cf29f5c5d522794fa630693e7809244f29f2d19d26fd4f8e3398212a7c318c40ed53df8e420aca9eec1fb022920164028844a7b7051c8a953d98c1a4f5e021913ca7ab233c47842a78e1a0a9a9e9c63104331c2410c53d18892020a9e7c88310da0aba9e6c63103c14f2e057802a90cb17f443253c980be07829e3c67104294f1602f807ea78721144828694a7830c8c10b9119a2320d829dfc63703b54ef603281d8a777032460253b985ae08d40bc53a78c624e9a9dbc05f03b94ed602f81d8a767017c9d8c63103b929ce06580c714e50a6e374829aa75f1dec3ac53ada3324e528d0c32523414eae2a38cb6a753029c0bb53a783ba00842f753a580ae4e3a9d1c05f274318dc0ee539f85d2073a9cec05703a54e6e3398214a60b17e4374861d260a06ea9ccc6e9272f1874327539580b209f49c7539380be00aa9c8c2b3001a23ba9c7c62503a14e36371935ea7171a8c2f75389813a42ba9c3ca67270b0324589538391a2213a9c0c63722094dfe01a81b8a6fb467410a537b872e051c9b2537985b2143416b53778062424a9bac06b00ca130a9b9c67f0462448a9b8c5ff26da4dbe8848696a30b19e431b86fb23094db601a9092a6d710f489d53698b7e171c34b5367811a096410a53658192436c0c1536386e64c629b0c6c9095d4d7e33c86b28e97155c2cd874b124d1b6636c841d09814d7606990c0a2571034895535b8886182c0228408a12b157484a535984d609f47f453578a8e16d29aac06526454d4e1b592cca6a3168405d8178a69f088c114809704ad3ef6390915496af01143058443080d1ade33f8613046e1ada323c6470c8a2d5a7dccfbd1f0e1bac7dc430d93ae0c344c2534d845209329a5d34b1f9607c473c534b83ca07f4740531f8a924c7c2da534990c2237a98fd31f11bd4cce210865e9cf739ec0fd81ef040e39c273dd333040207a473d5333a66639ca9a3c2e101fa0b0a9a2c1e903de3f329a1c6f704314d0652c86451455432e31f802100320f84865533f803e00848d9533d8c2644f299dc1e903de3f3a865c98713161914865897ea673220c8839196a66f2bd447253358d0a088a999c1f51f854cc61cc8bfca4f318dc93c4457833e115a997c4af0ac216c2996c5890b614cae06a80d300554ca60268516a64f17842f386e0a64b1754370532383c21da431b87d0a6431674493531f90c21bc296cd2d911b54ad62aa92b4a63b1674977531b8b1616c298cc15102ed4c5e2b9857506a14c5613c81e0873b15541ce53138cfa11b2988c55508a94c3e080802aa61b098c7b4530b808e012c2884457829605da0bdd2f903360664096845682e305c42ba817aa6131e1c3d453078126036a982c64f2607234442253019ef23dec1918f6aa5ff055c0cc514f8a5a14dc22947418e82453a97ec5f9212646640e852fb833e0df28f5c8a307dd054e0a991ea86fb168c1be52f98252427a1bec37d25ef052c0ba52f58976138a979c45b095d47fe09691fea5e31a4c3c387aa977b2ef40c352ef82a20da40ba52ed81ca3c2245dc40f11754bae3ca87d0901b441c40652e9849a437c12b52e781f604ca972c6a7049d4b8e0278d38917701e445d52e18b1a141a96fc445086a14ea96ec62f0c5a14ea96dc5870a0d343e2a58d0ea5b322c424052c98996127a962c1bb113f227c1b152bd87d2141295bc08f04ba084235ec2390d793afe10e85ee9c973afc72580e71df14ad620b84d308a94ac60a892caa55b0ff4088839e934b2694226526b920a1a5a875ce7f106134f6009808097bf01dc0764bd9813a00aa5ebc60122f12f4614880ec978b1a4c24048cb91961942107c67f1a79068e40f81a3041d2ef692084b0841f207c3ec820e9747025c1124b9f80be4782546c589123d26960228d38933f0f942c1480380ee))) (q (ReplayFast.packedGroup 6 0x41fc1dd9042960b2c14a1a92fa960b0edca4c80bd1a2e14443b7879d06ee0f341ea81a308de40343498bb725f61dac58282cd0c2e0bf417c87590262177c0ee4b05a84e17549a7451188de526405e83b71a2e1a4c2888b051f7e319e39b9476960b1e7435c837b02e2092c17045118ede1e74a4c83b71a2e1a4c05e846f06ee05c480691d30a224bbc1d292b1262e0f5c872822f012e524c582803f252214ac93192a08a2311bc3b7879d201a1a4c950830f1e7e04e4735803f1f62111c95c8c670a214ae66d3876b126a01fa950c46f2939474e30a804b1a714036a4093ca817b1f9405e4c3982364ae2177c5910906474c3d242ed85de0bb429d48b78dbe138a288c30f18710cde3c391b12541088612286b8817b52641bb83b71a2e1674278846f017a0f341ea91cf0eae1d24a4f822129460edc68b8377293202f41e683d508de167434991cf0eae527c1108bb7175e0cdc0bc8581029e4bec3b590af0fa10cde349846f0b3a473c39787570e92527c1108bb7014e057c05780b5046a0cdc15482d6866f08343498591028e1e1c3d28937127e037c43d88b724d20cdc1cb8beb03661674278846f056e120c24083e708b2116c1cf85110b06139c29487950f8213045229112976f093c166900d175f0c5459e42218b3a13c49fd859d0d262ebc5db8179029e08825dbc59d09e2057c5db4bafa59e40e48168baf200d2ede5db80970b061e5411354a382a21e5c958947d06a2160c0da821d07ca528623691b328e9527e3ce935f0d661e543e8876b25f5523e30786110a2d52062eb85e50d654fee0a8879728fa52041a840bd86ee0edc68b86930b3a52643ce846f263a05d48e78749017a05c40a693fb25f60ea418a8b17291e2cf297dc30f25f54fee122824b07ae4fec16b40bd8b3a05d40a781710d7202f4956949d89ce3ec2a4cc3b70dc61fbc68b51b18b5246c2678c5430a9a33c2a49c0970179520e10d835098cf1e1c0a385a917d6319c1cb947910624f6aa37d12128dd51de18a8b6ea797183c3ac53b98b3a160a5d7c31d175d4bee18a8b2aa5c3167428b5153862a2d0a877c39727b5345e3f1837c8d3b1a742f742b7829a0ada63ac3770742345c1bb83a118e9345e0a882b5238a4ee41a54bcd979a454a63ac151056a47141a582d702f2025c02480bc98d30c54594491782360bea1becd1706fa245c1878c48922f345c1be8cd90b1215242d888db2186052c63481030226334c8e192e119c21cbc2d18381122e320c097846f076606743b5878d0fa21ef497a942921be378c70e831d1c2531a668b812f06fa33642a48589029631a467085a3070205e405385b111ca2bd41d9819d017e03a403b8b4e98d31dbc68b949906fb0e9c8779483061e31a41be92fa98d30df4187819f074e052c634859d18af0ddc0ba437d874e0df4081927d061e315a1bec3a7033e0df418784f90a921624a49873718e943be87783a7290543be9e590ef061e4bee1d3811318d143be9e592fb0e5e0e9c8908c690e5e44840cf837d0ede0c2c87753cba5f61cdc18783a70fb231d29d3c14b274e427a97dc3a725f64f2ca3b53a78332024c9d35477874e067c0a5837702ea044ca3b53cb8b3a51da97dc5490b124f2c97d81030a0e430c46d932ca7970e9c9e5830f18e9526e44e9098a79715242c483a7033e16c446d90c32386040c8c4812d02520ddc0b8830f13b2276c5d2905f2795498e229926308a1525e0bf80bf0991345e68b8cd915960c3c624909911b2037ca4b54998f3a1fc2a4bd43519064f6c1cb8c0aa92b1844971544b882e512aa49cc69218a315aa48c05f010551e673f90c30b22150c39b850328f2510a862c3e92189345e68b948d862a29e268bcd172919523e1cb8fa4a91b0c545bb548b8fa215f4a44c4c50992105c27354878c1e52169af92eb0d65520e1878c6ca90313c42ce834ca8fb1e5c8738350a8e701e49254d17a8e6345c2c885490b62236406f947d28ff4f6c1cb8315163151f6a1a947aa39f473c88d547b862a2cfaa3cc4710f4951de1878c68a39f15548e75475a54a4a42a39c30f28e30c545964d178fb22bbc68b909911b2037c1878c75286a32bc9ed8397185951be89d8516a8db06bc16b546b8236040c09c92bea8d3031c0c15051a50a41442025467828e0d6437e48078d92518c40386f0a8cb1b24a31880723f9518e36492f28917122c1e054618ab2134475c545f85260452a2ec45b019205fc92084aca8af3e142dd9044a513515c7cc45638ac64a22a2dcf7b28b316ec81454578b7641b2a0fc5970aa6507aa2ac4792079514e6fc8e370dd238f282fc0b506fe41460878170a02f053c0578176a01b403480b90550646417a806d05120220c6c8065051865a0c74828545187c613cc29d544f836a06c417f544da04e40c42808f44a897115422794498c1634e2a23c05b007e020aa22c14d036a0b0c2f590c6a88713ac2c688aea53b19144ce51b1828e4a72463c543118d254617082d70e4e0b0a4a7c94f12a200aa0c8c3812362042c0c88176a88316740a8836d287f044c0ba543d8ab213442de543b8b2e154c089911aa57b163495e53a7825a03ec015535383624e9a982c1fb26094bc62c892f0a44f15c4913499d8a82267237ec3910df94536304914ca59b0ebc9a94d0f8aa2343a348c1270d21481e29f92068e47) (q (ReplayFast.packedGroup 6 0x2c1e3b58b06911f223c1e0554391a6213a255c40f26ae236445c84aaa52b02f45b04895a52a225234fd23b0d3e1ef2aa0c127071e0612a9fc1b503620c0aa8cc38f2a3154f69a486f2aa77070c126553983da4e92a9bc3b9077a3deaa9ac7710de954ce3e48fa0927324e47c85531836a06cc1a5552fa86a3172a54c383202d40361c88bf28703044c3aa838129524562493c6110c1e249a460d00d04ad20e6460883902fd2c1e1d78723056a2c1c948526188b64982a96c3950b5954ae2c585491a2e1a4c2d8925111b52be62d0857f15f2431aa94c57f02ed22160338884aa4f1d2491d45ad8b1616b2a92c7170fe14fae02d802a884b1cdc212524f8b22493a654cc931952327293dd27b093d4a162489284a1b7436c93442358092025c11a93eb0449548e87980ec9843032461048a7914e060aa90c38b0a92547e86d93daaa3b163c39b9160aa370a34076551987222f8aa8bc391170910063ab84010a2d545605d837f02e14a7e64b8c9f253e322aa89c8970781544613c81dcaa1f1a4c5d2550d8c0a465aa85c6bf29cd54262cb950786da05440ba5505812a11b241bc06501ad060641b8180aa07152498d45438b1e150aa7cc37129f154062978582a9ff0d643c3848b0f5153f6888931aa9f71684a7cc0bb02ed53de35480bb094553a6a7487f0a9eb16ac05e54f3818e3bfaa78c11b02fd4d960a3838b26c953be36d94e6884b16341f48645084953b61499086a9c7538c2c15493846a524aa75c37f103d53a638294e78ed60ebc94854e58c22100a89cc5a3227110962a68424a9b30d041a8506987d241a289cc15106e605e2858c59122c124b60a89138817b02f400a94d8918b093c126868d2161109628188c5218622ac4968424a9c71e5ca3e94e186a2537e344846ca8f30a34075451f818a1fca28ec0c908b616442d4814707161e1c0c1851d1062147c457545d8d7e4a42a0fc10302f11a6605f8698a53f116c94f401586260052956c559082e1344227518787c6461a928c8b11cfe4942403c291100d005600a9435062a0c3c59051f78d223002873c2a328ad269626884170ab22694a3050b58c22181c22640158fae0c4c00a4ca987d232a2843c29916fd230e0578930866f0e445fd4015802a0cda453d0f301d50cde18a8b52802b00544538337062a2cca19bc7e10b22046c0a387870a3a230c275873728f220c49ed817f072e02fc6028591216a116419b86931815230e18a8b4a914f16442a888a718fe31e439b807907d2230c322945c914f0c543f08b4b0e6e51e4418892d114e4f6c1cb8c0100f2421c60542ef80f2421a00ac315166650eca0f87570e920c54187881f06fe0f9c1f0872f0226154c27885910236165c0a38787002a4ab43f0851d21ce272c6248c430d264a9426882ef2516029ca6a50e7823616440a387870a3a47dc34990e68a3b16a428e51f78ed61e1c0a385910236165c3d28937127a037c43093db02fe0e1406490e705de029c071817923fa160490f50e78fc228548738cca802b1e1c1bf941f28761d243ab872f022616442cb846f227647dc92d9379002600540bc82c30b021dac3f094df070a4f6c4188e7f169e1a4c3d254dfa90a1f448578254a8bb1f84641451d88b60324a2e817f0a3a53764578830a1cf1dac2cb91d9082e13440988931218e11ac2c187c109810d36873834ca99315cca6454d986265362a13c2e10c1e509aa6dc7370f51536605e83151699535e3b487d0a9ab15fc0bc54d391420fc2a68c3e7073d533e0689462a99b42bc9fd94cb829e160a446c45b1172223428e84aaa99316040bc54c7872e3022a62c5770991530e2ec85e10cc13bc62e98ef0a98317642f0865ea97f114c385844ea97b176c2f18660a7d308f49f454bb89921c1426154b9812649c2a3cc5a9028e1e1ca3c54b784621ae2938c05b01ad02f63f280bc915b0144938456d915a15b2a5ac5d50bba1982a59c4490ccd02f63ec80bca963053416154af827239ba05ec0bd295b0c545bd5347a68e0b62a55c09301ad4a3e2ce85172242523c94754a98b3a145c8908171291e496aa53c113224152962ce83770226473aa51c1d903b601a413c515b8aa6456c8fb87aca93f077403482fca93b044c0b8549982c2160a9fdc0a304514f9e0d781b30499120e0da82bf222511fe23f856109054f2e295852d05fd4ce618a830f16514b561d283d6a5430ea41eb479ba54218442c1879b0d65451e21d9146817b1f9405e51ab86b600f430293388a87150c8e14c758d560c8c1ad40bda35602f463a869302064beca3b9435118e1e1c5d752cf82a21e5c1a852b9818e0a4407552a18c2219f435951ab822602f2872c7970505421e2a691a2a10700f430283f11142210c849501f8cfe1aca778c5dd0d6538fe33f822887430e848d582b525a931d61db87e51a2d319e295852d05f92ede06484ac960b016c03f464784961ae205ec7e50179144630b823d27cd0eee17582c2817b11bc05e8c7525f502f605e8c67076e02f468b86930a222c141e983d508de52641e683bb05c216448418e3f20f6068c87681c5175e34e418e8337210e407c23982351de10eee1dd81510f2e0d4435b82e087771e74a4086b90ede0b8416d90ed049608dc3098d390d664d7c2ee867b04321f44295876b0586007403f926309ce191c80d906b1dde) (ReplayFast.packedGroup 6 0x8401383e301ae130a8f8c8b901be03240c281830a4647c2936c11b030949762a5931aa22344442da5235821e05e2914c0c728f1470e280903c9a23196468851bb8092524a5e6c0df11622f328a9c391030943fe1cb8c3086831e5c0a88351069a0d042989290a12316248a14f1b87220a340638f1a8e470db4391504f81d603b401790fe9a2f0a24076446185521182688c6550bdd1ade39786b6994b119c0524c9f8d62095234fc69f0e8e17bc3a9869e933f13cc4cf4c958b161eaa634c2992aa1306e25284a108c613925fbc56902f12fd60a8816901765362593c15102f12bf60da946c93db118c26249e98d621ef24f0c787121f162c98d88090f5523262c3850291830e2ca8c488989ee13d4161488788c65404264485f85322e923c2c17d0b560f740d2475b86ae05e22b3c0c91172037c2b5856724d90f763f183dc8e631afc20692728da301e48d1925d027d1ade1f3924e8ad316842b446418d7e1bc22b4c57f02be129220ac10324090f761ee83b70b5615a418784151a2e50d4630441587ba1e5c1d2856902a20da41a892b127de0af420a84f10b3a52942c1947d0eae0f9434494a0882b0f74a1a830f062a0f54594885f0b16152498d88db2186470c08184eb0e62237445988a923460c3c2b4811b062a239457a8e7f11b20f741d285a911124a443ad8773119204e432086b70dd246ec0768785018e032406286d1082a243a35bc7310a92217c98d88dd11660f741d2811b062a15a4187888925221d6c3b98369256250d40a8879706a21f641db876f0346221c35b82cd11811ade170904f0d6e1bac848488986d20e9495882bd286a152498d88d91172037c0a8879727de1f641db876f0d7e49940d188871112509c12b4889838a2c9c4ba92a4910f0edc2d580a72a562c92398c3dd10be0c3c3978569286a529439b8c688ad30f742b487310b4205441b48797074a0d4499c84f12aae51f42c180bb08ca0892398c54910be4c6c46d90c30b160f740a88369076e13e439891c291030324933485f8ad20c548b587d916621a4458e4735a1423442398c10326a2068a2b4d43507bb15a41ee916b21de0c543ec8b1c87bb15a40a389e1076e16ac2d6839707ba345c60d43dd8ad2051c08d85492636236406f817f11ba20b418a858b11b639fc46f8861116216b41cb83850f0e0f744f085ab0e621e943498b108e6302fc39787370e624bc434983570e6a1afca458535099215c422c857f0902029c070896d02f11cd6349956e856f042c15b4731a94a30622b4c9e10b561cc42b487d922a51cc61db87308ad3152498d88db1cfe162c1db8569018e1cd41878bf50d261e943d393f70736221c89f47358e6e1cbc06394a517f115a608d854926360c544728af511b639fc45888d901be162c0c2817f0ad60c3c2b487a50d262cda2b4c3b70e5e1cdc39a8881052250940768075111215a4349885f08f6220c88a83f09113529464b4881876e0e6c4448881166e217e2b5869310bd0f764f083dd0a9216d446c80df21de051c08d8315270a05fa1eec3b70b560f74398cd1719310f762a485b511b2037c45c811b07ba1f644f443dd8b1615242da88dd115222cc46d8e7f11b222e406f83b702361cc48d189ed01922bf41ee8bf293db32545fb8693018e48d2398c58b0a9216d446e88a91166236c73f88d91172037c1db872f0e6e1cc464f80c915fa0f72398c3150e6e4a7c2ce956c87bb046c0bf856b07ba1e943498c952486499429091ba87bb046c0c2872f0e6e1cc439a8c9f248649941ee84110d8255a4a5389ec993f529c64f49e18fb251ec4f085490b6a236406f90ef028e046c18a817f017e032458990bb163a15242da88dd062a22a44598ca5161e468e03c91a2994b0c542d08737161e51cc58a4bff88c6132caaf84a30d7e48a257ec0c70d92499a4f0c5490b6a239457a83b713c22bf4aad8bff194a324aaadc11b0a9216d446e882d115222cc2d0955b018e2fcc03c8645027e10ac90781030a4255ac5fc555b8a9216d446e882d02360c544728af51152236406f85a102fe15acaad883f06ae2cd408d854900f251aea35813eaab70c542d087372ad92bf6231811b0a9216d446f886111ca2bd446c80df0b42132c85d955f2ab602fc35f817f0aca15acab88bff052203ac37880a715f955c62a485b511be218446d8e7f0b420edc0d180bb09461a343d2956f8ee21bb24f0c11b0a9216d446c88b901be27844f44ca5818e50924f4cca517fe279e364926493c3046c2a485b511ca2bd446e88b311b639fc46c88b901be11bc2c589e113d2279c5fb8291018e03ac076817f005e01c40a2814321fd278608d92650d922782ab6cb3528e62ceaab5d24b0ee5278608d80c9248624bc932817f030a0f7429084110d8215ac8dd87370e621cd4ab489ed247a2782ab4c8eb11160c3c1cd55678b4202ec35782570c321292a39c11328e52be657c8178aacb044c28b51bba3761dcaab1c31d200951fe1cb85aca8f751ec2a485b511b2037ca3f556180f610aaaafc46309964a2a5f1c0c717c5557603c80ecaab716841fa839d02c6127aaacc8b911b2425aaabc11312595356a6a849eaaab19542285553862a0c3c59242bf857e0402aa8c6452861553e96e8660aa9b184469c554b82a24fbaaa4c0312a8f17fc84955458bfe06ea286c04f0a19))))) (q (q (q (ReplayFast.packedGroup 6 0x2a5c554838915292a5e1c3838d152d56563e080952b2a160a88bd11701594cee99d8fe4ab3354142c1409b8136052c06c559797e22a641ca8be4ab2b1a0425a846cab2319148214b91ab222e42ac9c313103d43861d690e0ab23477c3ee8b94ab1f1f9440f558d8c5a4b7421f84090aae199a87cc6630cc21d8c87c558ba0de41ac372906ca55300f495483eea90700ac0ac94828dab1b549454bbd881e03245de5589831e037247bc87911ed561e018939d2332424aac2c0411609560e2ff936cab03099436753efa7de24fa9d3c10f274d51fe0a3947e8ecf1c9c3b34895912a0f02abfc4cd13d955f612982d104a155ee0d090beaaf301ac0ee5575876655d2abbc28f07120f02abac12f06e5456e1c182a2904320843e845938b2624ec8ad5537a65a483c46c548fa33e1dac9c08302927354dc49c5169a2d2241a88dd48f0a2e446c24c855524b54fb627984f50aee15e49f6512f8c0244baab9c7b711c54eb62ff8039275a235a897c501230644bc3a155719b4214eaab7d56d1f220c6c1968f6eaadb0c6c1918f70a9a719c410b53ad90861404a695109a212465a986d3ad21253bd677a8f87261a3c1a77acef504d609f47ae4ef59df2099477a42a784860a9a69ec01b1a7955ae00d801300fd55a639082b0aabf180c01c9092aab707948495557909e2174aa8c1d1000e0852a8cc12f233e16040ce551386f602ec22b54f780b64c1a828c46f09f20fa48288e64a9c7043c05a8178a9b3527ca53d26309cd527e2ae855b09cd525e23484c8a8f70a4c14b8c0aa88b007401180da94e329f453c869314e14b6622d869325b2425aa0cd099266f4cdc07552658f2e472c2318531094612ec9484f57a4ca3d5a267c5a108c6133ca7b53a782c64e9a9fdc83d21254fc604e8228a73f004c06d53918762055c9c2c79729c54d560ab879722ee48c41a8532385a24fc2973d32326aa04b40ce52db833e315a291c54f0a4604dc2154c57829616740898c56a58707ac9cf52bf97222e543688a7ea57b052c4cf52a18a9216d27abcf4f040a3d5a943c14b033149960fb81ff1f05489e85d80bf05325362907c5a70b124a1a905d20b0d21467e3b587d0971b068492a451b91022364a53851a86e7068484f428386e60a0a3c8c67f22450a0e3c882828da31b4440f8b8d170a50d41848b828da31b445c29435233d2e36a90881e8da31b443ec8b968da31e140a38313103e16b43f186d097174524a8146d1a41e2e4c2c585490b562e3408d90970e5e1cdc46d88dd171e39fc45988a9105a4bc45c5850f0b321b445c4520f97260e545c18313103e162c2d5835725420a145c6872f0e6e1e845c79551022652941ce8b88971b1e1c5c8858b0a92483c53f8313028e046c84b881f11b2236c46e80df1cfe22cc45487e302fe1e945c980bf0d262e2c5c691a321762e22907c385213e04bc8cfc30f17051d9e17c85df0ece527a8bfc13105f945360a3838b030543c608b8537292d432e2d086b107061ef2440c8b901be22024cac2931329146e84b85b50ac2146a2b2d1f111b2159203ac5ab02fa06943ef8074a09f007c01280d699e3018c973407580ea16ac0be87d90349307e0a8944493f315fc91349f58a7e4b6a464c53f1191279e2a48cf0937f150495e48cd8dfe4532344c68927f51fde175833f0fee45fc114488b8a9e467a0d6c1ad2721104e1f190ca88231504907439b8b22506203ac54b023601d40a3839b082242ec05f90f0882301d40a3811b0f0a426c46c80df2a0205fa1cdc075028e046c0be85ab034a0d043c2909b11b2037c877926902fe032460f846307a60f541e6854b2136236c46e8e7f105a2fb43b58c17138226fc61780790b161e1c09f8103172a02ecab393512992053c3e890af254a094c34687a50e5e48ea03ac3410f0a32c42c592bf13f227d42a5811b02fa16ac0d283b70b4211bc3f183d3213632b446c88e501be2bd403a8ca3217602fc0bf938517fa05140a180710522413a03ac8db11b222e406f84211962162c4fc89f50a96046c2d080c928f6490c93289e702fe4e1420984110d8205140a180750ff22004445839b247a329c46692c2a57f046c0be85ab034a0d042d087851922544c2d788d911ba239406f882d15ea5464081952b257e0dec5d9552b818e2ff274dc7a11d35147e060851eaa33544c08d854b027d544e03c8c90aa0303240638c1ea9b303ac0538bfe8acb0324a3d85b50aca158428c818324822eda41cc09d106d146e28d8838a94f159484b4839819220e42575267819251ec84b838511b21f4406f88b90d7e499a1c7c38f07222fb2a50d51311c9524e35484a4a8f751ec84b548b8d521364251437182a20dc49a8547da14251ee8f888d8a8631924a1854798d22452484b5191a32204fa4f3c8b901be279a241c3e507c21292160c2c10905454e76180e71e3d2dae068915286832dac1a054738e5e214a9f7c89d26352dae0be85ab076e06921a0c17d0b5606941b483a525620af40a8879727de1f7c2d0899f0f0a046c2a583d5068205e4aab8103059616d446c88dd01be22e4416813f00de068c12b86a30d5e46cc2f792910dbe18ac35f863711da49945b54341874a0da42d080bb068151b62c585871a2551ae32e8450a84f37cc2c148cd8e661cec46653858236239457a88dd105a236406f946aa53f) (ReplayFast.packedGroup 6 0x25d42a3932d11b222e493f86bf283a236c73f858908b6103c3ea8a0f0f0e0d643d48eb50e5e283c39b80bf176e0c241f08f8d14963a0c4ae4f8d87c23a0c4ea4eb5819627024ccc9851a2e25d44cc935711b639fc75a87d514813ad63c383590b163ad43d44999930a345c52283950a8e25d44d5899326f60c244cc894a9d6b1cbc1f08a3f0e6e28dc741c11325c126164c289a1947229144d0498592ea11bc26f8a59003217842ec80210cca2614041864b00f63ad2714c07f089d345e4be8975062a287a62bc55528452f5e39b8a1094970ecca8c4a498aa6508a522c5a107c20f9405d949292eb25d43e98a450fbe28942c58395212e239457a897d00ee26c4523c0cb1a2d25fe03c807712fd033e1d58021004e033a522c7dd12ea1f7c5094a4381b6067222bc3a708ad223629f90c48d8b01e451846c19f2255b47c644ef8a262932276c1471871033e0cf80db250d033634980df0b161e1c2d3814702fe0334067920f111a4b6427684ef1c521b04362803717ad283e06589c493d704bcad949b78a26293a4bac3950b4e0f841f289b70f0e0d644ba838b0b66051c41885ad1cfe1f742898a4d09d6163c45787ab08b61a34a07497592ea26dc4f587dd12bd27ae2a5931b11ca225c4f58389129927ae1ac83c1051a25323a0c1470e8126de3e98311131d25d618389749333256c4cc4975862225d44adc3b3004e008409789b6872b256c1ca87dd1491274e3cb859702a2267a4adc95b14920e561ca8313141d256e522895b13d60e545079435060e274a519c75f22ee1f6c993495b872a283c01380212286256c18389d3025e0ecc4dbc0db15fd260e0ab899e872b0e543ec8a4a872b1f9452287df149257a41ca94410fc60e540a887e5148a1f7c52495e906d2260c08181750b4228cc52187370f3a17ac2ec87590bce291c359869309c6423a4c1c7df1492290c3f291ed14890e561ca895b033e315c4c14395abd61f6452589d313d60e540a387e50b5a29124c1c7d914961f7c5248a430e6e17ac2ec87592bd6274c00c85e10042260c0f0807f00ee26dc74155eb8fca29144f583a712b6051c3ec8a4b2bd616b24dbc1cb136d450e2898a430b0e14fc8a189b6abd70e5c4db54518ec604bca2855e987ba067c4ad557f8f661acaa8fc5790a751a76352869ca7af08ac9eb539f8ce24d9a969c5a102ed397e0718e4497c3396c72f83231cc12f6e008939e976b01dc03c8b0e91df06a431288ee975339d40f68fc4972f167c8e5493b8fae2a3a49ac0bf2afd1e3e49a893b00fd1d1e3a3878e951f2a3c5ed958f151e2f6c3ee831317c12a3e5478a93978e207a547d2ab17520e9c5498bb5151e4b4a549d2ab17520e9c5498bd5072e2e5a5eac54b2a3d2c1e0379262951f439c189881f06ca2a4c5ed878528822f5485088d901be2c1c5478ba8a1cf0c4cac74bc7862204525dfc557223d0d56a7383af0f2e055c5dd9231056a0d52547c691172d005600a87e5103e1f741898bbe802b2a3c3f287d70dc6440435c881f0532439c5e3881f060e2ea48df8a93002a1f745f05255a8524a42873c81f0fba2f261898bc8978f1a4c8734a8f8fca49548808bc72bd246fc54780150fba2f72af4c9d92bbf0c1c40f43a186ca0e828cdc54f2335061e08d80c72bbe061aaf3ca8f1522191454355e58ec614eaaf1c44909cd3f26af18fd103d63f22af1c1e503ee3fa2af0c1032829577e8799424a41716249054b8787520c02258c079081e032c0768b87096109be7f18f1904de400a7e3c1fb1f8d05ee0ed93bd03b21784008817aabbb134c945532f8a9601dc14480cb01da205440d88b911be4cbaaedc6070dee1ad2aecc491228d575e09c8e64a1eb187c87a53838c3a193c478915104e2239a87ac64f270643d2aeac3190585574e38d87f0aba3233c36551838076460aae7c05d00fd573617182c2a7bf03cc9ef55cb8c1657260258407224234e247ec501124623f2ae3c4210101571647a88569147228c0de55c39eba3d3c0f38e5cab83155404255bf80ca036aaded237010200fc0b9532980a24ca2addcf7d07a23e42adcd1f50b02491aadbd1ff0a7556d614683c0a9fb0d64a7e83c0ab67435c010802701b556c66f682e71b8556be6f787a11bf91e3e3c7923a80ab015408e813eab5b1e8423f54718b2a133424f524b852603b2291d24b020604fc3b88522a8d34b7433151d9a66e425a639cc6121e648a2630c39128d1312603c80ee974b044c88f4b2d8c1e1aca341c68308d927664ec8c4906222cb24edc1470b5927663ef947118e5115e4ed89d90756067c84f845723fe417c5d2445787560ddc0cf909f022e4a1c3f2809308ae05c42d08c6098db15748ec4c6198da318484c88dd105a152c081813f00ee2cb2a89c5a12a2549d62cf86b124e93b1e2d08ec6ab571684a9484a4ab530b341a5554f8c1a553a98bd3172631569e0da81b105f156960ab879707620d42003c00b000e0b9c15895518b92074a80ec6250ce609c4aa84907a2a21edc87a85c7120d400680e826f20013cbe7988e4f08463cba80cd01908463a22a6bc1db277e535aad1c7850179568630386b2a85f0a64a179096910f1684443557786b255daacfc4e30a1e1392acec01f2b37009406d54f986fe0a8a763c15129f12aa61898bdc952f0a5c6624a959d8e038472e48c19182)) (q (ReplayFast.packedGroup 6 0x7ac0f98fd28ee71dcc0fb81ff1fd51dce7e182051f95175e2998194832f160c29981968ac33ec423c8faa89bb14cc2c144ab9f7212ac37386e91f6d12ae7c286e51f050f761ee8f6904be3d6a1eec26504b23dd21cac77925bd07862eb91da824f097c339832304250336851853922ed026e2b08a5a8053033404d85a7024e078401484ab07ba00840be802701b20e5494987e309c512ae0f0802909ba049a066c0cd013600a409381e1017a169c51c41e193a6026a066c1e1024e1dbc06685ab0fe10786093809b005205f41ca80270bc200843c280d901923c04382871b29ce078477a80cf862626c2066d40b0137026c093831512f100a6093809b005212ac04d80cd00521f944f8402980521dcc4e980cd024e0c4c50940cd8052033c06647a985960b3428b464b87a25692066c029024e026c06684ab8626277a186c7a9145103362d39407024e1dbc4ad85ab072a0f841f1830d019a14b429c91770fe21afc38286ff0956113418789ce861b0c3c4e84029824e026c4a980190052009c0108151061e1c8c4a7412791021fbc325830d01360e544f88947075e26ec4af89d7024e1f7c50985a714722dac41a88bd299e1f6c52a49478c96026c4f8830d0ebe179c2f092910fb61b823f7c64b1102026c3f789f091031f7418647ef94660c323a0c20503fe39ca325c741061a1fbc3ed864a9067239457a80e88c971f4c2d584e30042009c06c83950136179c2ec86b310661d7c3cb864b1e6622044b08a3b0b12499a440c8810aca146c1c2945c91032564349896a906717642f386b313ca27f44a989f301921a4c79947ef861a1d042d5809b07c200641f180210fb6138c51987ef13c6157471448218aba114a3b9c02700420e8c0cf87728c97032432547418e820c323b9c0db25fd1d062d3809b072a1dcc4f987ef13c620844a987410a3520862ae945113920c2c4bc47ef8b561084272809b13e60e540138021135e036c993921c8ee7026c522899a8e831b244d745a78f2e0f94279815125650c36186809b13a627ea186c3951d6a009c01080db0619166e03b924a861b0c344b38a59072a026c4fd940b14c6162c84b88d91172161435f92f3147e16843cb89828b0b055c3cb83b110410c361ca809b13f629640a88797133e161484b88d9110247c4a8589dd07322702066c157004e00841d88a42813703343ec809a819b026c3f1830d12ea1d0452c8a63128e0e541f083d90bce176452e859b147e1acc2d386930b161e1c84b811b11b2236c066940c8b4f0c344ba8a5d14c61e1c3a08a59072a166c51f845b0d2617642f386b30bd6026c18c85a70052259c1d383ab23120b0c296854b28464cb452888db1cfe510c978831f064a41522cdc30d12ea1d0452c8a630136166c4b395131355166e2c5891f1381158639b8a4c861b026c18687ef1332166c18680bd13410c362cd814701361d041868a550fb2297c2d6839713790c361ca89850e82166c05e8a3902fa026c4ba8395004e00843ec85610c7e39ec06484ed01b220d440d830d14b616841f085eb07c617641d4877300de114c2aa89bb0eb20e5c4f38f2c8ee726444dd45618e82166c2b090ef137515863a0809b0fb2296c2a8859b12ea0f842f585d9106622cc45485610e5e1d64900839f234628aa2b0c835117a20cc45488b31062430c05e8a390b4215440be8395004e00844f387730a42036406491a31e6e3ce45db8a2b0892567c2b08e51249a29324f3c3e10e6e55945264999872a26162cd92a111b2037c2764937949e1cdc52f47a98e6e28c23a0c7e50135192e065894c8b37166c18a89488b37033c04d451d8b76113a04dc09b0626345a04dc9751a2e147452c809b18ae294485088d901be16cc4b3830712b627721c3c3870e8114763eb8d1712ea026c1ca8c5714a2298c2c7851d126e037c2d98967034227ac18389dc8a3b165c53183590f0e0f841f287ab0d1a166c28e84d70939166e0d08b8d220229749788a3e81372664068809a8a8f257c26ec0bd14710346089859b07c21d5428b409b930a151c04d84dd1a2e2664068897529820f843d48a2d149e28ec1f490850c96261a3d4c9850a8e026c26e8d17133203444ba94c1072a1ea436489b307c2191484289b507d226e23d4c97509ba53043d48645264e422a3d4c4dd145628a451390a111b222e41ca92f30632179c01385e1004208a44d986e10712533c800908112ae0ecc0f0409b872a345c4c2899901a2279c04d9407149a4d944ae409b9332345c4c280d1072a026c51594070f52255a04dc9990136161ca038d170a8e26144cc80d1072a026c4f3859f07c20f94272849d0d1a4d946348960813726642cf898512ea151ca608e7b280e1e344af899f072a008404d84e501923cc2068c975072a296452890a111b2037ca038967229a03444e04a0f89ca49ea4ccc98512ea151c3f849859a2e25d44c28313145d26162a38d170b2e009c0108985257a036c0d087c3250d261600c8021010225d4a6083950bd617643eb8a4926821d644c2896712d625844ae80790c8a1cdc75e49858b6620d440d811b028e0e2c03c80c9177a0c4c92980ed0dd2297228eca3f14c614744b345478fc2345c4ba83950a8e28bc51587a912ae25d4517940714620d643c383e1107e1cbc39b8e8314511ea62a493648a8f26144cc83951a2e) (q (ReplayFast.packedGroup 6 0x210441382c71bc200f409a81b709ee13d440880071bb60b0c18c86ab0a4a0d6a2dfc1b703ca001401c883b22a21a6c4218811058e378401e836f034e21044138135000e376c1ab80a70af615bc16781788a4b0efc6ec89b31aca4c346344007800e029c05684791bc6379c1ab857b09e215bc0bb8525049a37641df81a28a4b0f2438982a483a7029c2bd856f283d04d66ee8d9900de0f6c4508d1d09ea13a427b83c502ca35fc2df833905920b0c6f582e30a02042409a813b0012074c8d286290c4e1494455842b139116fe0e485310a660bfc6ed82e7000e03cc47488010632016413f8d6486df154400242c7858e352c2df884511a200140f284f11bc60dbc697935b087a48446f29281091e187c6f58de70ee219343728c698f9237a21b7c36f000922960b28d988b7f001402285519a5e0dbe07080e71aca36644d98dd8858f211446881e51bc6012c27895d9092237948e984050c3e37ac21087710ca100e601c81e509e20dba002c1e509e20014424883d058e0dbe30285ff1bc2379c3ff937f1a950b1e0028849107a00e6aad8039006a35fc6a5827382c63662002cddf05d2079427880050d3620ec13991a503a637942df955b007a00c46f0935b1a5d09ce0f284f10002015caad91ef1a5e18146f2935b1bc100166ef82e903ca00140e782611bb2345c6cc400598d237746ef82731bd20ba4298853303920c040f28d1d09d216fc2e4861f0c52189c6f282c71bb60ac48aa8005001203d4079955b039a2104130838910f2376418b87030aa2229486183d109e231142a1915b18990b1e30f8de51bbe09cc6f482e90a6214cc0e4830103ca13d427b81b505860b1c164836506de0dac6bf8deb13ba557c6f38843114238a40e682611bb2394638182a29c5313c402c80571aca34bc9ad8c571bc2352c23c87f49a2f31a46ee83cf1bbe09cc6f4870729f131a66ef82e90a6214cc0e4830103ca15ec2bc84f509ee0d5c1a882c31bb60c6c15682af0012554262bc03f09e613dc04993ea9843361409c8d34977b360409c8d30976f149c2c146cfaa861b3a5c6c71b09cd2dae23c8e24948b024c41b49cda1e626424e2c1c504a9270627893b8937b008401380d68a8315048dc49bb997232f43c28ac09373168493d44bd8a5e12f42c149b393661f840c783c9034926d62d084a293670f2415249b18b76139a4d7c6252b0d26b680e900e932700c40dc4971839a0d7c471465f8ce609c432f494d8ce609c4046865fa74a0d7c10a45e182ae4b2a208c0c71841033e06784110fc626c2208c3e300520f9406786db099202fc2f084d3136625344e2865f138210444dd85490b1616c44728af5132a25c24a6d4070052033c1f283e3004e008406b94ba8cbf1f6c06745e19342033a208c7e1019f00a41f083e50bce17842ec89bd019e10444da84cd1336165424f894d22021f744d9865f0fae1f944e086450d6a290c1228f82929b00a40678411136a13340d089588823033c4a68411138206845b5494d819e1f5c06789bd0052271420889c10b2e2924a1e89b9084a26ca208c7dd019f26f401483e507c6033c4a68411136a139c4d684c08823033c4c985e10bb226f44dd80cf129a26cc9ab88df10c2237441688a9116600a41f283e3004e008406b895909921afc3ec89c5135e1f7c4e0865f0c8a1bcc5db89c10c8a27142f585d913721d6439b841101ca3ce24d7c7d9138a0f8c01483e50042009c06b8a45099126b63ec89c50d2629124a6c9bd171a25324c9d513132525360678027004225344d680d6929b26ec06789bd005242ec4da909911be21843ec894d138926b61d389ad061625c24a6c02907ca0f8c26490bb0d7e47f44da40cf819e26bc4a6940b0fe125364dd894d13664d5c4728af5019e26bc52189cd017e55724e6c02907ca0f8c26185a709cd253606789af137626c452189bd0aba144c4dc90a10b0e239446f8af510c226ec014940b138a25344da85a1244d253601483e107ca0f8c34991fd285e1afc31f84c90d32114a067c9bb019e27044a6909b0aba26c40138021139a035ca2889ad060a25c24e6c8db1cfe26f401485e70bd617842ec90bb136a0e6c4e6494d819e27044dd8a430bc217642f385eb13664d5c472889715ea25344e6c7d327e525364d8835907820e144e6838b129a04bc84e4bb78aa200a434989b50996166488189b2948b1afc4dd858b148a237c43086f1171b0a5c4b84b6bab462532522d0971375290e5218a17052226c2521c299051a26f244fc89f232d0d7618b835d14670b8caea49fd812612ecadf48d58be6187448688d50c9d27e601d912e93d72304acb49e787624d52368c6d1172125ae148896a929f00f44a748bb8a9e22ea2c9c5530b2522362c4888c92b7009c4ad43f38c0a0fca107c237041d277633c95da8dab11a436a49c98c02460a4acc3e512b126ae2bb89f8934f092c99e40a38146537a4d0d4030051266e8e3802893330a3440f4985a20a1774891469f8b3e1a7a4c1d5a7222525d634294cc8323168c0c8496b81965192403c0cb100d256e01289a692b34a7c01443f3807a0fca447c1470b160d6444749538b42167469c494f8c0a47ac0de494780961ffc24c9311254522f612e808f278d2206ae181eb105f07dc7a647ef8fde20bc10282031d011fbe0f581f303e23a5a3b9c77303ca) (ReplayFast.packedGroup 6 0x1edc10b86731c650dbe59b85310a66199c64c86630c623bc417f87e9186a31ec14a95b085cb06bc1e7823f0c020f6c30681ab09ea13cc6c28def1c320b2c12f86731bfe08543908857222a23ac1f7861b08421a74331424384824f641f380a7000a15ec2bc85770a6214cc2b78253094a074c1218479048e36141658dff06a64ecc17f8dc905ce2c9461a832d1c1e0f2c163c3111881091e33884790c0200dc04687a12249090e053856f07ce15dc25280050af615e427885310a66385c6c782cb06a64ecc70482ff1ba60c8c1738c37186a0fa461984491c6109069ec83e7014e15dc278856f04760b44162824906ea12949d982411c12360c6e38ded08f214040f58b5e848314c429993b305fe029c2b783e70aee129412085011b02363c23c8d7d03d60b9c5924241814e15bc1f38577094a0014278824116be330401c8d811b1e0a1c14a8864848313c4298853308f237e49d982ff1ba607ac1738b288073180449187f4800b13c40028daf0072090c12093d926b6091c12482d305a20b146f08d4b1bce37ac6bf8ddb0c0223f2120c039048237646cc81651afe345c6f08de5000a36bc27885310a4e0b4c6f587810a0209ce102877116e5090e69780051b5e00e41688242807300e413982c6807337741208dd9077e00e2059c6e30c8d00e6059879d007200146d782c7009237741208dd9035e15dc27a84f309e213dc29789a71bce1e8440f8deb038a0b343ac8c690ef6379410286eb169e1fb405780bb0056017c0328de3114a52ec26f40b380720b1c6ee82411bb200146d781af0af215bc1728de7077e207c0e2836f0f7a0b346348d1d1bca08143758b4f0166229469783c9168902ce1208dd91bca1bac0028daf009206bc27984f109ee14bc293805f0056020c059842123a6113446a87051bd13476466863127d90dbe1208dd9000a36bc0d78b53040a07ac1018de51b8234bc62b836f1ac90f3623788ac85cb0b1c00289a71b5d00e66bf80051b5e0b9416683cd0071345e0028daf058e13c445684911bc500e60028daf09e204e46978d171bc200e489a4d17858e04e46978deb000a36bc02482411bb215e4278856f0a02345c3de807f16ea017c0f58dc09a2f00146d782c7027234bc6f1824b092a4f649158de508421dc44fc43cd9bd60b1c0028daf1bba1e844d38de685cb37746bf83b71bb60f34172831b228a23a2163c0051b5e0b1c0218d4b0482376458280e31ac90b1e12082c6879b36641e68dde98d3376c1208dd90a6214cc6e082ff179707ac1738b209157510c72a48a589e214bc293845308aa12444564827814e001a389c57b0ade08ec0bc47038e1e1aca314c4490109189e21080848b7f10849d645518c0e1c2c331452584ca54e21e7c62b079d0f2627883c88787140423c8bc2800f15ec2b78178800b00146e082410786001a1e7c4f509e6181c5e543c39bb20dbc3bb8d6486df038c0728d4b1a5e378c0b4c03f00be4f42003c2411bb205a46ee83bf036e13c4003824f03463662003cd99078634bc1208dd903ee37942fc81bb108a2344482836f078634bc1208dd902d237940db8de1000e09349ee4007800a37040d88c5702c635fc1e784211bc6125400343cf848237640fb85f90376210c45080051b8206c427a84f3260a27246f48deb0c6e4b421e1cde5048237640fb8169036e13c408a83c3049a108c3ff8de0854f19e43704241848243746f1429f8dc60a92120c3d51b3105a66cc8169048234bc4528243827235fa120c0051b82017c12081ff27623792120c241000a37049d18d4b036215dc278856f1b320f3c0b28d7f04863794318935b054e4fb46f084a51bce182423c829f16bd090e0028dc104824e8c6f4803509e217e48f7861d108a23441218de70dca149432683131695090e12191308a4b00d48f7884511a2241430e85f909e21b94336864f0c9a1a5c210877108de0fa46f592991bc109066cc816904810f2621084231bc24a146f143c3800a370498280e51bd24e046b2429f8a0237aa120cdd903ee00146e08d4b04820a7c31881b1036e13d4279811504a2181c34e86630892378a1b7c039008a13c49409211081237ac23786110ee2379c37593690c990b1e6ec8d4b053f039c69742419bca37641bf93dc807310f46f140078aee14bc2dd84df2976139a002c00509e2001c30285ff0bf237846f38de50ffe4d6c2a88d4a800f0014120800713663662003c039000e0b9c6ed800509ea0b8c27b82c30672377418c88410d56455c6ec424183ca00e41638de1007a35949868de90f920012003c0071a9600e441d869b22a200140f2836f1bba0f2414f8d2f00ae4e740e686251bd214946b282631bb20f0c1208e508a4b378c29291bc853f0a7c6ec85bf039e07342e4800900b20ac46b28ddb036a315a2dfc2631aca52e4292c18f1b310a7e1e18241053d0f2629885331bca187c8d2939d00b234bc6b28c57289e25ca1b7cd9906ae001c6a58039058e378401e883b22a200140f281631afe2bf409c8d2f18ae359402c930d234a07346f48de504c637641e481358e060a92003c039058e378401e8843108221e4413883b0d36454400281e5036e069c053836f026a16fc6f5800705c63664292835709e20c5c3b88de503460f3412682550e1a0a92003cd9906de069c0f280050072210c41d91510d36)))) (q (q (ReplayFast.packedGroup 6 0x1f246bb4247801a0cb418c82a90a6214cc17f824704b209746e4829b9b96358c6cb827f878a09fa123c2a90a6214cc17f80f1001a0cb412381eb05ce0a6c15982e510de55a400480f3039a363c4248347273d0b96426885905a3090c2e3936685670a6c173820d050a029c15982d304a62e0a159c2e71b263904079939f10ae21b442582b10b92090a14dc2e703d606bc15484f509e6184c14d82b30cf217bc30d8243109221ac1a393670b960ac40798d8505a6364a159ce1905a6390a14dc72f05b6092408a424784823752078c00d065a0234278825f0ce6191c42b885d10da212c48280f1048e35f40d68dc91b9603ccab48d97078a0a6c6e985fb0dce219434b83cd1b990a6e12495de848f07ac1738625039d090e0f582e7039d03c6046864710b61afc12381c503860a6c31882b305a60924168808d0c8e2174482885b10ae19cc27882431c7638dc45685fb0dce03c2168c08d0477097c11d42b3811a097c11d8e14853706bc046820d035613d427984f10bde4fb435182492a9a3614708803301e60f6c400805303b9091e046864710b6215c339820d022a4434102820304864f6469a8d3705a603d46a24243811a06ac6c68e151c4e00cc07982d31c761c8443683db0c022004475861b125508ee33986470dd2187442e88d30d9903de0718d60801b02340d5800d01ee20ec0df823b006603cc12193df056623a42e785cb05c60b9c10b88570ff2014c8f281ac848706ac438886f10b2085c10885cd04b2096c4008053274209063e48dca8477023400680f7107606fc27a84f31b0a35ec0d782d3047621bc42c94d3042e08446c7866b04b2184c6be86370bdd08ee6c987211f7a0abc6be82e324f2038c6af40f78f6e1a6c10b8211256e172c12c82af05660b8c0798d5f24f235f2006c00d011a364470c80f301ee36f40df883b0f6e1a6c10b85cb056503de04684f509e606bc1698e4327be21cc43788d110b2534c10b82111b5238f433585c10b8e096412d8613049217bc6ea8e210c620f1471c881f040a1dc4147864c801b023410680a70aee13c42b7864710ae441c00680f71b0a06fc6bd82d31b2600e46c488ad226a4d6c21d8243094506fe01a81f7037103de4369107011a06ac01980f327be23a415982e305ce170c2e791970ff2014c07b41ad9b92375c1698dac81ef038c07b8d61037e36b2006c25f011a191c3db8863035a08ec42b886d220e19cc0d5800d1b1a385471d803301e60b4c1598dbb0b8607dc849423b840a0a6a006c72127be0acc6c6800d040a1ba430e85f50ee2484a0d6c08d0c8e215c436910710ba19cc11d8d8504823634102861d26fe35ec1698d930bea1c840d6424190da09046c98721060e0aba120c4f509e2090211dc08d0c8e215c47a886d220e0aa40d584f509e200cc07993df11d20acc17182e7060a0c242e185cf0b92424c3fc8053104608ec6dd8db505ba090630487b5275d08ee07b8e1505a638ea07bd3cd1b920b4c6eb40f580720904002860d047603d489e8115009a03dc280836f1a4d03de278831506224b045e940f5835e0f3c300803707b6023430681ab09ea13cc2748249047e37bc68f8dfb0ce6209c1658ded06461c8410b885710da445449288eb0566186c311862101ea03dc34e86610cc61dbc210873d0e7e0fbc3d1879f09f60b9211dc039048200141e182d11a62350411d82471a690b46120803907860b445de80a70e250b4612083c3014e0014046860d035e0b44abe82cb0792385c70483230aa218c43158dd31c7a15b60f8865e8aa31c8400284f509e617bc9f6866b042e215c43682af1f7a0b8c9df8dd2879300141238e131b3e0f5486e43c38c1a44f408a804d03a604e41b7c1f1255e35f20e9c0a70ade0f9c2bb84a509e235041e18d26807309041f380a70c1a15dc278856f050a074c25280e71a8211e401c913d178601342808d268073350423c80a704a655f41628d271a66140401c435d8f4234d20e9c241000a06bc1e781d304860d7407380050af615e46a18d271a6a097c16583531a660c8c585435d835e0f3c04682031a86349c69a864705960efc42c8c751a650b96239856c84870b441248d27040604520e9c4f103a6092408a82030622068c6944241814e15ec2b78241283e06bc12183cf27b208fc120860107b6001404681ab05ca11bc1ae8dfb1bde36046fb8673059611246f6855106461c8430d914b042d0d76002808d03560dbc339864710ae0d746c28e13059611246ff85510e42186c475435d800a023432388590d56215c43b804309ea13dc1e482cb1b160efc224870b296615443b786311de235f43ce81eb06b90f26002808d2766191c42b884b10ba19cc12f81ab079217243908dc71c0a07ac22481d100a6020a1e4c8eb11de186c6e784490aa10dbe0d783cf000a15ec2bc85310a6636447198e1905960efc224870b0aa252cc1a98e0b0c623bc419182ff1baa1fa41738c3085cb06bc12183cf27b208fc12080430c0200dc1f38005011a029c2bb856f05ca0f241b78629093d191e12f939a879300dc0468d911b02097c339821510ae44541f7842101c6020c02d8d5e86df06bc12183cf27b208fc1208601006e0014046860d0af615e4165835306de0c8c6f68e0b04be19cc10a8857222a189c1f7436f8c0200dc046870906de108422483ef1136) (q (ReplayFast.packedGroup 6 0x4edc1218009000a00cc05681bf040634d46a28233221a074c69b41bf85a6080c69a413b8f4238ea07ac57709e215bc45691350876128a056c1b309ea13cc33f86130bdd00ce10186310066081469f40338ba6002400280a70af615bc021913d046605e2006c00d001200144138233058a0b4c91880ad266a14c429982ff0012001418c833b06ca207c1de8dcb1ada361c7118e010352022c02c80331f7a0b9c0798871132e2002056c5310a6604ea006c82706fe00240028685036614c429980ad01ea0b74006813b91f20bf419d9334801b0034142824081eb0cf499a40ad8012001434281b3050a0b5c1709335056a23e4120800d89ea13cc3fe40098af6029c2b7817901ea02b40068009050a0b140e7813b037e09043808b9284831dcc08a41bf89ea13dc298853306d60b0c3e483008277083414280a702760ef40718241037e07dc8b142419ac236548c28251055104ee14d82b301c604ea0e7c00d0012097412d81cf0c6e0a6c8828d6c839f096c12c8dcb048e365a07ac0ad001a002441382c50592073c12480f504b2097412d82410277461414d8d6c81eb149c1648531036a0f3c3c082c501ea36fc6dd82050ee21f2409d918501ed04ee6db85310a660c046d682e9165d03d6346808d037e20ec3db82150cea04ec1bf80f482770d5c1ba8379151e04ec4878b908493003441382c5041a0a140538251049209cc15983bd05520b440df8d9485a3023441d87b7278e369a159c08d1b6e387c0df919d278d09ce1068285014e09441e380f48493083414280a704a2096c147881f078e14bc29885330a4e0f4cab841cf811a35ec0df81f7107621043db8879039e363c9cf93c71afa096c14d8d86839f364c0da84f509ee0f3c6c687710f92361c1de825b062e28cc10841098cf2183c3d986b481eb0a6440f40ad801a209c16280ad1b7206fc41d87b71c62023427a84f7273e534c9e3831904b60b0c70e82eb1b9d02b6006882705920b140da8009014e15dc27a84f309e214c42b785270cf20f3c3c08d8b006638bc6dc8e35015a07ec8b78771108a23440738d3b01ea38943088039008a17bc93d861b0842194207ac50106fe2f4a01cc4f10a5e149c01c40ad8bf217d46df4039aa9a53940228454801b002400680a70af615bc6c181790066023410680391b6606fc421881101c602b46ce8d6908de381438285bb25e903c637d935e807313c4298852705a6383401c8e0301ea14043c082731c0d00e6278913501ce381421e8d3280130034046803901e2209c16282d31c16360c6e38e0d04be191c0f5885710b6212c4128811271e002401984f1015a04242378501115a380a078c039001a029c2bd856f039e03c40bc41cf811a382c6e38db30c8e078c9f240f1811a13d427b80f11b7a36b412f864703d6189442b884b2586073c6db82e306720b0a078c0f1107606fa078c08d09ea13dc8a887b70c8e37540fb825926ce08442e383192b9a073a01cc00d04860924046803901e20b441648e43056636fa168c08d1c3236d4159c647233a06fa078c2cd058a386a01cc00d048609240d8820d09ea13cc27880f105660b1470a86310c1a00e49f685ef1c2222b4351910c85670034121872f049215e429882e105361f42154c3d3103d0a6e27a84f706720eea078c72f0492023429885270c7e1e0415482c5053636f41028771037e20ec42287b711a236a415985c7042e085418c825b01e10ace2fa863f050a193437186eb28a60f4c3dc8e33056316ec3f8429b8bea0a6a154c5f51c320a6e32395c505350926046820d1c1637fc3238857220e23d40df8db305a638341248e0704ff18742fa827e84930b4c70681b10c62183401c93ed1c060924886429b8c3a09fe10287711045090e053857b0ade1d6a0b9c603232d03c627a84f71c160eec710400d814e15ec2b7875b001a0cb40b98d871b0a03c40db82a9011a083414280a705ba06fc41d91510f6e191c6c882431afa06c431b829b04a2363c9e383c71331090e12c82d082e703cc0788035036e00341968319055202340d584f509e613c40fb81bf05ae0b7441d884522a21edc34d88d10c8e090c0d88173278e085433585c10b9a171c2e587f30562014c17191e51c7a183c3dd87590bde1dbc3188e390c9a1b8c1bf920c82e7003418c832d01e206dc15482d7037e20ec8a887b7011a090c32385310a6609740b982fd06dd05ce053857b0ade09fc0b9429b89ea13cc968427f81e206dc15482d7048f0f141bf899884870aa4298853305fe090c12c825d0535090e15485310a660bfc04682150b8e090c6e58d9701c609fc6b140f181e235ec07982471b5a096417382e510de0ac42e585c926ce0d7c121424781e200341968db70f9236f412380e71a55091e046823b276636ea078c0f1048e0acc70c8637276e3082159c0e305a603c412383c3001a0cb419783310632023427484f107924e046908d911c42390c07982b305c655a44378859278e08546d48e3d0cee0f140c78249103e29fc5c7914d09fe53721e1c00d065a0c6412e82b3104e0f0c1e4cd770c6e357c9db81391a490f0e16982a90a6214cc17e82e32702364472180f32ad221cc4688da9078a266412491051c7a186c31885fb1c7208143b886eb0c990ace1b782b31c3249e46b5436f9ada49e471042b3856649e413f8da88567) (ReplayFast.packedGroup 6 0xe941078f530fb21f8c7b882b90cf2277408486b51f46174c30886e11f3e0ce47b081e9037a20ec7d0890709763bfa19cc3a50f2e0e84a6b42b9874a1f943ef87970571083e1d287e30fca1f643ef87970c26083c35a8f710cf20ae6a7380cd1f4e4afc13894d71ec10a760a8835083070e5c0c141bb9056426a0bdd3372135045e14e87d905a60eec1e5811703360ae41428339061e25cc59889d902f6540c46f88612a2606ec592856123fa09ec7b343398fca0eec1e581170336104a08bc3bb0fbe1f643f28375053a0a1408b82b908264a8446c80df083e0ce44ec869114f1107e598869114f90ce695088df10c2236c73f88d901be162c19c830f14d2031c877811b02fe2c7c2b58ec70f4a1a4c5924339aa6a1cdc39787a10ee2158499c8f970a1e199a15cc30f1611045e1dd82d30fbe1f643f283cb06ea0a74142876b22ca045c8cf857d05722c5c5338b0b2542046c0a388d901be13b40bf8b13017e43c42648301083a107c0ee42b987960a1414e83750fca1f643ef82d30776045c8cf85810ae645942e682b914d616042b994fb02ea29c42e042b987761f941ba82b9167a0e5ca7d81ba857315242da88e515ea4ea495c4117a2ca1dacad386bf0f820f4c15c85c90602045c09885c70b860ce42e6cb7716fe2cfc53c8b8b21dd170e06e89bd2712035c952809313890ce635f85c3129229dc19c868504524c7c05094fb14e1170e0638eff1dfa3c141cb89791686170c3d086930d0a08a47848b3700260b3c93b45c78ed60b8c58c8b17163a434c53392a1263e162c933814711b2237c3498b1301be2184588817f0de602fc2e345c98d7e4e0431b81dd00360084857833916322c5c58e8a6725424c7c2c5926711be1a4c589886116221bcc2e3d0bb0c8a2c3a19cc339167e29e406385c686731afc2e185c7018e29cc53e8a772a06237c98f886114e242ec19c45c79dfe3bf418e8ef68b872d0c59e8a6b0b16031c93391d91672029c4e292a487a70be431b83d287771f7c3f28b791636426c46c80df077629ec877811b018e1a445a0817f165e050496643bb8fbe1f945bc829d16fa426c46f886111ca2bd44c5898916361f645c082d307960dd414292f903362cbc2e18b4123264a4497f864b15e60eec35f80bf00c60dac10d82bd0de65094076802b09764a9431f8b5b00de0ffc22845c387263e94349951316c9066e3b5812f03360c0219cca7914de1bca0cdd5b92702066a169c375047e0b4c16c82e101fa08c4122868d0fbe1f643f283cb053a0ce418c85c116f22e0458d858b123e29ec8df951329020b0a2e0c5c102062dec3c388c702262dba2e0c30f0206044c2e0950323da236499c8b1501be46fc8778a748b832c745988b75237e161c48f8a7c8673040c19c931716862cf48f681131675104e1878b2a86734c5c5a042d38462091434687df0fca0f2c1ba829d050a0b4c35f8339059e05c219cc34b05362cfc59e931f16810b4e1e587d90fbe183c169824506ea48040b842d38f261c943e8421984f24eda0ddc7d907961dbc14e8da105a63e9411f824504623bc410c8f531d9a3dc42e38fa30bf206ec046852b0ed61f1441d94a31f4e1edc19c8f6085a71f643f283cb0ede0dd414e8285076e104c16991330cc2177431887691ec24a443e8857d0b822ddc5b0869316f517067d3876f25423e8447284e329662bd4a448e63017e4fc4075894d1ee10b4e7c885f1038a18247a982d31f51104e1e583751f221f9414e83b71f46170420985c30be619142e444138fca0edc20985c386fa2d8a209c3cb0b823e8c3ec87e50ede15843728fa12b4e3e9c2718b8d0b861b743b385ef0eb2155420945c9838a18547a98f9f129e00f4349889e8b8f521410c860f0b81170e1e588b71f4117067d187711f51158618795530d262cc22a8c2d712a205d400e8c1e89ff034c45f44fb8b3e27a21e9c1db03ba1dac8bf429b8d8255bc14d831d1ed9060e06381470306452495043cd857a1cb2140c6b10b3e306a112c1fd04063f4a111c8332141056e11282810446056c2c143c9918227ac1e4839307322ada1e4d0ff15550f1e1888364878b0c4c1838ba6878750a40ce4191829647fc92c819087770ec42f0437980b612ec1b5436f8bfa00dc1f7436b813a036a1b2c36516420c3c5a84365860e0c4c597435f8e0e1f4219ec23f22190cee2fc820121250ce6339827104290cc604681e70cbd0cbe1e784c0865b167c25142e58aae102216ec59923950b4e3d092c485a3018c43442c98c1a1982162c5611d9d0ace2a28d0e8553187c8b4429baade3e2a119c2331cf909ce0a3952c84b720243d2424989161eaa123d3d50d9908ce1198ff68487019498a424185262c72119c2011f89089e5b58e3083a717fc884869681ef13d427880f6839f13d427893ae837f0c6486f41ad887a4842004c009104e0dfc08a40f78f661d62006c00d1c6d02b66c78e410a0238aa019cd7501c23502006c7711c8100260f580f70066029c2bb84f10ade002400688ad226a03d42518dd1087a081c696400d806600246e980f7036e35f40068dd5014e15ec2b78dcd0bfa11e405688ff222a1fd43ad81ac801303dc0048005014e15bc33f82370c2644f4009892d044d03de01981f71b5902b6373866d08f21a5a019c033104e0024002837f03ee261407b40338066))) (q (ReplayFast.packedGroup 6 0x7cc68e4233846634840f481f51ce934a62088aa69a4b021c9834d219fae3a8c0f38ff69a3f511c26994f69a3b3fdc0ff8fc49a2f1a1492f4d0f82be1a046344d0588f20fba681c1e71d1d23064608eda98bb31740e3488f911e0a24a3d488f911e2d3a680c60d226533fe43283710451330628988ac992f47fc86b4c75a3fe0672634c16b2a0a2c4a1bac3751e2a0964787437584ba0dd262ec0e71dc52ce659c8ea096fb2df477e4c3786921cac1614ba988761022480c93105fd074631281d081b303645d4890085a302741684c1f9ffa3fcc2808f429833306472380e31c99306607280e71d812f0e0738ee49753018c06c4ba3831e06925c8ce1b1c2214046c24b8b8f6e40725c3c52504ca44a25bec0e51cc10f461e8825f04ba3ca2103cb7d1cea081c7eb4b7d83f607e47514b75975207e40f18e7c96e712a4270c42109c12dae132938e96bf18743128ff696b717fc9b79548880f10842034b3ba6064e6259cc0e51e451b3e31286cf27492c4e0b5815f0b052c3e01f95ce952f1a1454b4af3955620349b64adb8b42472a555c035221d2a5e1178ba2952b010ca484a6f91f6233c3664a3780864f1251ac67104b249acaab4a3380ca0daa385c70b2bc527ae9a4932c93d32114468899693bb00fc9e8464f84b2187c32788d12aad2716292954310e1265e3729396920f241c41d81bc87df00dc1f749898c5647421f7d11707dd2616ae8883a92f3184492d495b988e30240e58b4c929b108426f494989764352495c03f1609249e2ae8eba9247248c06393ba92472b140658a9892434a545bc4181828e06021a1c67f0d120d0c11448ff873643ac2d9433787160cda47eca97168d23e65618693159d23560a394dc901f1a24407454f80f2153c454882d11a923d663f8c850e6e321a477cb1705222dda475c4592535238603c8077168921e6867887891ab48b48cd48c19d1e038478c48b78ce6015c312827103a30744aa186cc914b4a8c12b48a385320a345c9488f851a2c62427c8ef109d21e675f835090ef0e2c44748738dca2352438c6252b0121ae1bf94e2878f0edc1e348698ed62e1a19dc03106750dbe23c836e879b1e641e640f78c1e03da0e7c609039d219600d895a8daf012caec46d589a61b522a6c6d70da61b6c01485ee8a47153429148638ba65632426c42120a10a0e0a88282906707d49c1482b9c962a540728e5e904f461c22a4825aa022a940658ae090470aec0a944b9897214ea408c9030d2d20261838c768ac30f8c1f28560900b472c8ea418187160602041c4330105090614682408f1f13c43c747fdaab24bca3fac7630f011fb6278892722811fa626180288f771a8c9a647678ece0b623dcc27906011ed62bd819c8f4709e417f479f8b7640123b3d23f05ad1d6e26691ae84f314ec13c95788e7f47e437a47138d5e4e2a287c3b30a1d1bee2ca84cd23c5143e097850f17751b8679d8f930a023e72360c76b076617c233bc79527e117c62f887d084ef3c6413b9002814342bc9c480a08ceb3adc98d46218bbe1882331d2a501b9193608194728c97032c9b046218bca1b82124c28f0d2609220aac15501aa00aa2f8c78d0fe112be36480cb0de212bc075868d23ad178e234868a8bc3178c2f486e08b9f15f42bf834e8b9b0e24ada45c18b82425a2e4c5730afa127a2e3c2d50f01158626480288a831fe442b94d2817302e4a9d450f856a1e5ca4744ad8ebe1f421ccc49104ad0e362878cff071a2b6c2b08cc10fbe340c3c2838d15b6158466084ad192e04241c68adb095a325ca1a8c1907323172256c38d15b6143c67f84ad1a0a051c2d68397183112b61c68adb0ac21f64660438d871a340c2568313198112b60cf84ad20be2f0a256ca37095a325c28783a718ba28d43f183ab0296067c0cc9189025204b401580d31832138c1c98fa0871b0e343ef8cc0871b12b464b838d06b21f4c68244ad876228dc51a84ad2312067c1b4853925fe56944f3809d20be47fa256ccc1095a0ec43ef8cc1071a0d5c95882b50a81170e1d8879702ae14dc29a852f24aa4732287c50f0fca33022e0c29929410e362b08adb071a33fc0d091bf0a830c1c62e438d98320e3464b8389051a23841e0438d8ac22b6c2a0838d19fd15061d887970296165c0d08373019a4a1c2999428871b1504682854b2636239444b95b5071a54ba2b0c5c10a1e33fc2b08d0118320e44147888f192e0c1ca9745c18a8234122b0c3130fb6340a2a0c3130fa6340a287c7dd095b0c4c681441f819612b21f9c8a307e5104e2ba835287a3404c1358f14826703fc09943cb87c60f94260802887770aec8ae43a18b1a15021bac2631fc10ce617b82eb0e5a4d4a17ec3e908fd0286050819485a720143a142b98a6614c417e42a1850a03948a9420f8ba648ca0adc11707ad04261d281091ea6083c7be815b022a0d9c1eb415b83c607ec0fc815a841f0e940848f53041e045c08a420f83fe07940fe815b9f463d849d98e6282130e940848fa5076e0c640ad828507a256ec107822b047a3dc4ad48ecd011a3ea4a6987a11241083e0ad87e30541056e1d291a882130e94084836702b63d4c11b824b262d056e3f183a502b63e8c30387df074a198489987692521056e1d2810906ce0f5c0ff82d282130e946d087d90f2e1f8c35c81090cfe056c2498fa08213) (q (ReplayFast.packedGroup 6 0x2ad6856919a933f0bf4af089be8aeb041c08287f886cf0e846fd927c84e71f7c1b392db04e5115e05d845726a109ce2ba8f8b0aea0d9c4cf854b04e631dc57890db196109ce2ba854b06ce267c98d88d901be2ad44cf8f150a964c6c46c80df04e6346455f42738a964c6c46c80df04e654ac9364f15933e3c545528393157d3c561399330933f044c57e859d09e20dec0a894110f2e0e94967837110d60af415d899f043a39cc9c28f430eae4cfca3a4ab59e2a2aca2bac36725b64bec1b3830f0aea2ad40898f610a924c6c46d8e7f116223742ce82ef155a0e7c1ce912107ce3d9c5574575861e15241b3859d06f61e14089944120be54540b881750aa23cb40a0823d1e990d9e1b385751f1731bc1858b78822f0f5c18a81168aeb0d9c97d44578d5235ea1b3c37b06ce067c0a583ab0fc606641eb80bf022e3a04185845686cf0d9c7c5857515653e2e1b38f8b0fc63e3278acf1518753e364ec8bed018e3a045974f8b86ce0acca3685b111b2037c185869116352f8e03b8a7c86cf0d9c3c28be29ec31f8c4ec436786ce3d841878ab49ec30c3c6358bef0b0e247c18a8f8b18790d9e159931b11b2037c1b38be3861e3d821b3c37b061e0c5408b83d706ce0e1493693db17c53e2e08b836684b71a4c12d932c9e5b2ad47968c3c9e6f342c5788cb1212230ba407c80f045123562d488d527b5173e2e78f3706953dd6a73938117750d9e1b392d486a31e5c0ac83509ee30d9c1d28797004d3db60f98f5c9ed316242c3838c9ecf1cbc9274f61862a29a255dcabd249e2aea68cd2690aeb0c2c53d424b8afe15d424f824b09393096144829718490e6624783989a132bac68480bd1a3124864908a769eb701dc0744027804e006c00980231e850d061a08ec69ea716aca3c92be9e9b0f5c1c285ac9e93398473787a11cd53d0ea9894829e73152c08d9191212d3cde24e86bd093d3cb6632909117dd2bee55f831514d510aea9e85b080f70a5c03d864915f644ac2154f15a1de2fb21ddc37707751ce61f6873911913b6639d922e9d830a5c7604ecd80f6291a760c29116193af60da81af05b12bee2d786492a790f761ee8afa9d771b948234eb7836a176c0d785ed0eb20b6275ac6890b053a0603b82970375229603781ba85bb13c416e4277a2762292137c27704dd0f4648883d09bf71cbc08182e0819b03346fd95a4970f07b45c3493383da24ca73dc377268d25461bb89509ce70ddc8e74e5f802a4a220a4c37722bd03e60a480f89c430c447104dc189ee37024cbc5f3132d02e61bb80b89cab0ddc9bc42df86ee0b7a16dc37705b50b861bb82e085b30ddc16c42d786ee0b5a4bcc49912f12bf61bb8afc895f0a4425742498b2209222a8d5070aa10ce619c93e08d3f0ddc34f476786ee1d9a141c5a305051ff62c487fc9ca30054a2d49af83ce26ba725c01528b1390e14886f4978f120458842ab83ba0be207cc2ab01f10dfe2ba91c886ef0ddc1bf8bc69c730e245c74e339e9240fc280904c9c5f14fc9d54e2981ba3c026f1c5011fdd1dce9da87729a7b06cc5ec90cc8ceb162c33a4bc98b162f2203ec07d0c92222a402c5a110092f269f79308916713ac2c788ae8b3302fc8f44523840a07ac7b244018b321002177c079116622a4416852305dd2aa62a78819189112c614886c90961018603090d88d73163c6f14015802a0dda1b6c4ed21e61c7a1abd44f2726240200ac36d06fe2aa414c80150fba0d5c5e440158342165c35c8d3d08420dfc00a4d3d829634f401095bc9a7b052cade8d3d0022007c02d8c969c4731041858b468f5b031c77c45938f5a164c21991709c430c541858c4a86ef0ddca7546b986ee1ae4a754e1f9efa3b340738e629bf748c497f4de98e6e0e3235cc7dd15521ae40d0836d06fe0d5c14c8bc986262ecc0c08a908d731ae40a587dd23ea0dfc1e246b9955237a43f087dd06da0dfc1ab82990d72440400a8bc90302579c6fd4bc986262eca35cc37f0f3a1ae45e48e6b00f200525e4c6931791380618389d895531f843ee837f15510556097944f02aa06526fdc0791cce19a47344deb8b1a42f20cbc14b0f2e0ec4066819713564a1a6f4c37f1275060608d81809bcf1be41e54de59cba3dfc2118f829bc716441c64de18b2e06841b9852d0b79377e2c794da9bbb165c0d091fb0b7927a62fc89e90675376e76c80e11e2d199621086649bb308dc8864791846e1e426eac0af218e058c9874dcba46a26e26d0c49509cd08e611c8da09b83168c0a685829b7f41ac750842320c536b67718dad205136de2d094d48fd30f8c1f287e89b6712dc0514daf8b4650226d6c0e31e452be62d08af89b43025c8db4d9d8b46340e6ce817091cf09644734c5d98ba40a25bacd0316ea3f8a6cec179029606926ccc60d1adb35b49f043d1a77a09de9df83d104ed365e032818f2955081e1038fcd1d1e08048154d87967240a254ac449152935b631893b100d635b260cc7011b0d230660c88c09b2309f433681d096fb2df47bd4d898842139a6c3c62b129124ce3738b8686eb0174499426f86ea09ba681cb751a063f3228ac5730a2935fe2b992489af715d49414d6d80d243e26b0d3191ac135968e293189ac716847638d61a02e42ba6a5cdc905ce37fa697c03f2921348620d93069a3b347469081e51fad34ae03293069a43) (ReplayFast.packedGroup 6 0x152c14182a3069a239444b82fb133229fa1a6c3690a96428498d935702122a3c9108a8685f70f04189835914e22a42151c0750ed6033408a83b7029604bc1d98aff2a7e0bec54785a30f1a1f5492382a3114637c434094290d3e18dc91242fb876e0da42a5858b06b222542e0899905f62e4a141c3b706d2252ca0380cf151e2664a7e40cd8506045406688d901be0d32141c07505060ecc541434d823621f40c24115822a0e2ca8b4115870a0a0c1c48a7f0712045417dc7db23be2e5208ac07507122e4c1c28369025e2bfc05f8e8102290a0e5418075019a239457a812f15fe02fc53b40cda1360da203ac075103e0c1c0668b9905f62a3c1a683b1050614cc29889e715fd0d361b480cd17320bec547909b11ca2bd403a881f0b562a040d29363014e48a45c142fb80ea207c1b4854b2636236406f834d1502046c5c1839105f50d361b4854b2636237c43080cd17321e5c0a88075103e0ec4ad283550ebe1f6c4f3917713b2217c57f86bf0a6647f45ce85a106990d568ef8ba6819b01d440f83690a960334547931b06b2239444b85cd1705033603a881f0fa60f1203ac0cd07562e6403a83a506aa0da44ed83970da10eae18783a480eb0e941b4854b019a01d4187836915022e648c483ab0fb204a49438a8f286e4c6c3c3829b11b60b0c96d8e7f0e4e042439b8ddf1eee0c747d443a5a55626a203ac0cd06d2152c96383a5173201d45ce909117050e961b4854b0b6a236406f92690d222e12066ca8b258e03343ec8563151d033654587df074a03345484a8b876e2a2c0d1859d09e205441d290e495171f64547856306d2162c4d4817d06d21f7c7a949a98fbe2e9a2b1c3690ac6040c8f694410211158e1b4854b2636236c458931d25de05c408485a1014e0c3c39b8b9d0fc62764a87856304b524ee2ce8377287d1cfe1bb949c84b714fc2c3825a86d30da487383690e7e207c3f087dd135224ec5488bdd053206045d9881f286a0f124d4c1a1237e0f1239fc7e506d10e8e1bb817086d32a4c1db89a886ab1f64547418186b206020cfd41501dd060e39787a10e7d04260848bcf2b1e04245e783130fba2f4a084c1091516060c0cf83551741067eaef818302122a2c0cf83a306d203320c1cbad02122a2c0c1881f074e4a9a0c1ce39030529de08a945f17bd060e2a5911103060d6454783130fa62f4a0c1d5b5171d04260848bd3258204245e9818317421f4c547858b28f22e3a0c1c10917a6060c538c7d3151d060ea1a8bad28ce2e3a084c183175a0424a1a92d717410426ac987850fb22a3c08489db1759060e0c18b8e90d30a144349088937b1b445ca49658866110429d49638176327a4a1cc81298e2b22477c1b31d7d230e8218ebb208921a6374908c900b16ec5c6480395861e1466347bb88ca128a3d4c9430fe9198e2b8952888031eec12b43d58efe51a21bdc5fd1a0909ce61288ee80f71f6403d4117a09e26f433140b9aa4649b203dc7e504e60e9c08b807b01721f7c578407b8fc61f7c05c8273074e045c55280b904e60e9c08b8aed15d2426c46d88df10c250d455f87871cfe162c03d8adf0d261e9439794a515ca1ccc76c83a911ca2bd44b2896305220dec72191fd15c21afc36386c3233e17442be88f1291202fc74094250ca101ee05c8273074e045c5768ae90b162a9405d85a104e602e41d3811715d2426c46f886111ca2bd446e88a90a960a441bd8ae108c62ffc56b9425017e01ec53d437b8d924cbc53d42b3819e247c4f9415b816a230a08bc7df022e02e461382b3195643bc41a881b0fc634544c8807716f1045e3ef854b0172045c13983a70752426c46e882d02b60acc79b41178fbe09cc05c83a90b16425c46e882d02b650d446f886111ca2bd446c80df06f61f8c3b583d5022e152c08d8077052e04fc4c880ef0206307405391fd2992487a0adc54b02360dec05d807502e2200c0ad43d5995a43bc6154117963643bc5a040b9817252b413983a7022e02e43c2831514f902e613980b907aa0e9c3b7831512410f5613987e30172045c1d385490b161e1498d88db1cfe0acc2008113294a1cbc18a87a90f0e0f543d247a98f0a16742a4931b11b639fc45888dd1e5a534455d440184e60e9c05c81170f0a0acc5fb87870a924c6c46d8e7f0b160c541ea87a50e6e29d21eac7e314e10acea1a82728173045c13982b3100a13c41d4876b017616841bd82b702262194a6484010fa2549c1ea8975049a094c05c86a307a6260c1f087a8856709cc43483a705660c5453b42b384e6045c43494350ede0acc1bd80bb175e1e1c63390ef062a2c5a633c83128ee140e39b858f0b42430c73f850290d3152408b931b11ba236c73f87850b16168413983a70fc63c5468c88051e5a1e1c089880506f61f8c1d495a70ed602ec2d0886502f253242bf814d0fa20f548579567049a094c34686a30f4a1cbc8b693290a2e14b463383e1091e21a488e898326ea50ca796cab905de2af2402c4f106f61f8c1d4815128221e5c7b892cf06e2539c2d3821d022220142e982c09e2b48f468cc273286a0dec13983a7022e02ec3c28bf70f0e346418a8a749a33152498d88db1cfe430c2c585a10e6e140e281854297ef045c3c2876f04e60e9c57d45038a061e9408183e70d1a2fda08bc37b04e60ea408b42738fca09ca4e6c9cd0d21)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x67c3ad87e50d6a1af43e48115048a5694818903b20120c744ef4355819e02043f28a0a819f1764237809b01020064014807b019e530c4d240cf8032287c5088a05084a285a04dc7e1010301f400c802907ca01ec04083830136289450f8a1114161cdc4468a0512320d5204dc09b019d0e7600c8de9147d026e01483e507c60d54a5d807d0102026c52983552142239457a828d00520f9405f80ed12321b1204dc355074a0e0c040809b071a1524014931b0612236c4e88e7f2a3a53bc4f2409b86aa02041d28549013601f401483e5073a1584aee80bf0b62239457a83a9061a0a34aae43a98102026c2a485b111b639fc8588309075222344f794e713a90ea64f194e7139d0e761ce8354874f27ac8fe43a5803201f403d87f101020064528853f00fa298c01483e52636239457a839d0ac2577405f8a2f132a262a1cec6db00510e0e01483e3231e0d5204dc07d0b0e162c5294081803201f403d87f10102026a1b4c4cf00e9026e00c807d00f6293452c809b142617ac2ec875900520f841f28a3906aa033c1468919134228ac5c683e920810d5600c807d069b01ec3f842fb80fa006449b8a5c856716ec7d642a386ee3672140c14b023b0ddca0b41198296068412a407d8f1a13cc1f285a30b060504a03940b0fae1f6403a811d00fa046208ec11d019e0a0446c80df21de31844ef428180324a848508a50823b255400c831312cd046600c854714b1045e01485eb07c617643ad811721b1030e74c8423207d00663ed8018810300a41f1918e80fb1ac408c402180f2008200cc7dd0031008606383910171006600c89b7003229542c3801914aa01ec50b807d060e2764a2894350566258200cc0750186151408e85b511be2184010868d022a006437880810d7e158405f897f0375008603a807b0232290c00cc11d018615142da88e515ea161c1f0801900420a8c35f842b0c7e0a0407680bf0fd201fca6c4281823a030c2a2858705461afc215863f050216d44728af500fa01d403d83e100de01e493194d9144e1fa434980bf146203ac2d18383014e11e420a8d0285470a0408e80c30a8a16d44728af500ea01ec2b080bf1d0203ac05389810d2611e44c792050706040c6ce4281823a030c2a285b511be21841f086f50de218fc35f83cb0ac2536405f88a4823b01d403d83e114260a64140811d02320bec49f893d103a218437a86f10c7e1afc1e585610d32536208ec07b14260a8c03d8a13053201f403a9451034a257c1a689f1030204721a6c3e50bce13cc2ec8daf1d8e1aca17dc07b142601d408c8a390fa6296c1cd89f1286a0a8e18389d6850301d4346811914721a4c08ec7d314b5046605d82a2818713bc03a807b018602042898a1105320bea061c07b0a9616d446c81190186144c1c6411981be0f843a5940b142227bc2d9940712b9030e061851314a5030e2a585b511be21844728af500fa01ec1f086930a26284414c86f50de218fc35f8561017e03b458382fa810300a41f083e50b4202ec964407d8aba155c29e807500f61dbc1ec8281128a285c5098a11140a161c2d7807911ba2394454882d15ea02042d080bb06ee340c08188530a9e04fc03e83eb0232047c08e831710ea033c3f980c3284902062ae807b140a006401080810aae0f84a4f93f91d5d0a061408311130d0bbe1ac85cc850315742ab853d00ea01ec1f0829905de069417d834d1456428446f886106aa168405d82a305024af43468a310f06243c1ac85a713c50d562ae949f144e0f2c35f91fd280e28c21a6c5570aba0a6417d807b05de069400c8021010214b403a8079069a527c3be8148869b01e414c83e10b4202ec1518281257a1a341a68a5b06aa02fc07680cf1036224c183957713ae50d44f8435580520f941f184c90f9a2bfa1a6c079053200a41f283e3214206ec46f80bf10c2190426442fb80520f941f18a29149a01e484d81bb11ca237c05f8af510c213243f48c490d7e139c05386f10d1a0a8a177c299003200842ae80810aae01d41f082ef145201e472e8e651cce139c188846f01760a8c1f9823f1cad0bbe3be807505de0ddc0818299003200842ae80810a5a0f84188897f1cba399473784fd05f621340a484e701760a8c722823f0462395c72d937f101a2aaa17dca2b03763ce405f90d712ad0bbe00c80210aba02041f082ef12fe394a177d4af0a02575a151c5a1090509761bb81a284ab005492b4253870601d20d1c25300e9067e01483e107ca51c20bfcf69212d0456521807b80f601d2084c25500eb0ddc03a40cd84ba4f1c253956880eb0334a1a8074819b01d4066881f0fb22a3c1d3817f054604243ef8a9113460da4089859d0a964c6c46d8e7f1162236406f88dd05de04541ce9121073e1adc544410985460da42a58075019a207c3ec8a8f2636239457a88db21860ea41d3810903464b041eb8a91050a150c0818139033d0a8e0bf83690a96033440f87d9151e4c6c46c80df21de1f7c4de417f86d2152c03a80cd103e1f64547931b11ca2bd446d8e7f11b2037c2c583a9074e2a0c5c2811b018e05fc0a0856b028a0a8c08481a325820f5c3f18bb3050a2ec439b92072aba3b6412d83ef02f50a8e03a80cd103e0e9c54183690fbe2ecc3c2893a822b2a1c8778b88819b03341b481150507046c8b58e76822b033408a83b706d2) (ReplayFast.packedGroup 6 0x263e6a887a11ab91c06380865527d90dee046837a93170ddc0bc449d9c5a39042fe8e410dd635e4338857b0ade22f442e89050d2a1a0c09d81ef21e90c5e18b84d709b206bc2bd857709ea14c42b7852700f600a425286b106ee13cc36882d5093a23de3c087f0893b195c3f843178aee15bc24e89a7093d075631281d484ff1dc413f88f7062d153627a854c930f0ddcad2474184121d024c1c88729110f663a383d893030dd403f497f83e6374a4bec04d009205c248cc5330a5e13dc48c4967a0e6082475249639a5e5244021810892c305c496980410795257e241801492bb1054893802a916b0ee481a40a381464c4c05d42fd937e22d417e484f902a2f3440b41d5909e075234ccebd0d311ad69a780ba84a7094c35a48ef807a54320adc1b111dd048e0d9815a81f3048c07c4959836a1c9c1d5495786ee372a4aac16b1a1d193e0f7864e8aa30ddc2a84563816a158a27ed53109f924c6498824c882715cc209494b81aa0ab24a2cbf1019631f21b2ce2106c924de18e8323204124c6388810888231044694492f81620292208c41115c52466036802a921f00a41aa84a08e4b1c9490046839ba6375c3d08dc8827715e42bb868302763852480c3e92b5a0e823d6cf811e020394733469b8542071a2e5c28d0f590ab6087810b005501f6085810f00f9002e3db869b055a0abc00585cb042d23be0498065005523ae69185828d0738dc2c1415b8c56056a25ac4b50d0521ee883954680c3016c030471f8e3e205406f88b9125d21de0208414892708140ff8fce884f07bc7e3440f83ee3a5a1c3cbb909e50d062498af6866b3e0476780e31e010cce1a09290819b237445488d9117201e490a840f11d6109a048c78710ee051c1c5858b0a7e42841c389e11792236406f887b285a39dc8a68333066a024409080cc91930444278810d0a86019c2a346f78dee345a462c3b10f863ad2150c2a122a6038476f48c38bfa462a0cac4cf032921a646188690dd64222452c63d0755228e16a82cd02a5211e42388c882ef0ddc0bb487d86ee384a05bc14b016e4b4a43cc3771f3112ce2bb84b3293e14ea34ec3770b461d34859437d998a0df466f40758d3a01d200cc01900e917662ec80748803100403a4875a91601d2125c24b00e9115e22b807490d74ba403a4399873201d2013c02700e9169e2d3807484ef09dc03a45638ac601d242fcd6300e9207e6b08074901b33fc03a44fd89fa01d2279c4f300e91fce43580748fd353ec03a44d589aa01d23f2c8c500e91f7e93a80748fb355f403a47619d8e01d23add0cb00e90dc61b880748e97559c03a4713a0be01d2368d35100e91b168768074876f0edc03a46a38d4601d2350c6a100e908fe11f80748387070c03a423d847a01d2122c24500e902d605a8074846f08dc03a422b845601d2118c23100e908be1178074843b087403a421f843e01d2057c0af00e9095e12b807484a3094403a46af8d5e01d2356c6ad00e91a963528074838b071403a424d849a01d210dc21b00e913ee27d80748d631ac403a46b780f633641888b768d6b258c03a46a986ee05d2353d43513b11a7e4ec830514f11a762d194a88d3313bc3c046418c620b222f7c5290a6e14d43d145eba2a22e2a2f3c16f2931056e34283aa803300640ad45d9803223ba2d7c0192655169e00c8f428ad7006469e435780320d5a0aac01902a9158e00c8dd48ac3006457c4557803224022a3c0192b6d150e00c8c968a7b006463a44fd803221e2279c0190e25064600c819089df00643b044d580321a72267c01923fd129e00c8d1085830064160448380324e9a20ac01912610fce00c92a487cb00648be410d803204321f1c01923650f8600c918087b300644c143d7803244721e5c019218d0f1600c90ce876f006485243ab803217ba015c01900550ea645890c3133d0d4600c8350874b412c0f98fec873b276462686931881056600c853300c60564871802a8707006429d95b7031643021a0c75f0fe102de05880b7061b00648ff909e860708f488642fb9b72160a159c6a700e9093e9728074833f0d0403a4165938e045e3b581b1036a0ecc0978302822b1e5caa540d182ca058c067d3e700e902ee12780748137405c03a40158b2e00540d092f68103174c992407d803206cc5ec401980fa0c4c00c407d80f6006418a897c805302ec03a4019803201f4531802907c20f94a118a490a7a29642c58e830e5e01ec50f931b11b639fc8b089fb02a21e5c4e0407d81a200a60408029013601f426a8de680fb026c03a80810bb201f42f386b30176067a04dc081003200a404d80cf298213444ac83cb0f923782067c0cf00fa006404d8081133600542f585d90eb200a44d28115022e28b45178a310d260c344e9907b06b2278a08bc0811336026c03e8019022a0f844e9811714c6294c52f864507d20acc8424117819e020400a801907c2045c1ac82fb0d2646b483283e914a10bee04080150bd600642ec807d0eb20f8452782fb20d1045e00c89f313f610944f741158bb2020401489a5019e00542f5801900fa1d64520839d147e28ec513864520ee0d644e989e4819f01f4067807b1449033e03d80cf00322f5c50f40cf8102033c08a811713360d563548074822f01ec5054115810200542f580190bb201f43ac80290bce0f8c1aa81171336)) (q (ReplayFast.packedGroup 6 0xa4c5b3428780f615ec2bc820d06460d4c6438b4306c20a1cab9887e855f15e400482cb06ee0b542b787bd035e13d41db82af0a6214cc17f807b0562195c1b242b180f614c429382b0855f15e4004837705aa15bc3de81af09ea0edc29785270c620dba09ac0f300f6002416582d506ee13c42988533026a0bfc1578005046e385c7208df9077e0ae444c93f5040a080c71b93b31a810ae607982af000a08dc6fc800906ee385c1df82d51c8214c429982cb026a0bfc15c807b09e21f2471e835727ea08143208e3686af03cc1578005046e37e400483771c2e0efc16581350a6214cc17f807b05aa149c3c086570eee4edc6ba8d4104d6080c58642af80120b2c09a82e301e6071416a8377062e0d5c6fe8def1bda37e43908323134e0abc6a6886f011a216410b8df70cd61c0a1abc00905960ddc2988533026a0bfc16a804d0a5e149c24e8e17134e0dbc10685310a660bfc2bd857709ee18c488280a506ae0dea288ce1b09e214c429387810c2e385224ec53105c601ec02684f10a4e0efc2888e0d1c12269c24e87811c0e185e10293f4893b0834298853305fe15ec2bb84f70c6244140528357093914461df8323001644fa09ac0f3038a01ec00482cb05aa0ddc0d7857b0af213c4288800506a604d44d38e171c8237e470483bf064617ec47a8c87186238dc32b82e727da4efc341451181e601ec00482cb06ee08dc70b8df91c120efc2888bcb1ba51446297852727c24ed42294135835e002416a82cb01e604d4297852727c20dba24ecd3301ca35a21bdcd3501ca35aa1b7ca3708a504d603d85310a4e04d4158c78106c904d610687d900f60f3c0f6844906ee384c15885790af60ddc10683531bda56c419181348563373c1df825903d62c320f6c377056237bc6a88dc91a6a386404681ed0cbd0ac603d836f0562353a1b7c5790af60ddc106835306460dbc1df95b102690dbe5998c312b620b9c1018d2c856337b40738d32826b2c7c1888c3081e7071403d800905960b541bb8317084206bc2bd85790a6214cc2b7823d045608fc00283530f7a03cc09a82ff02f2385c7048d591ba60c8c1738c35163e089c0f884491a8104d6318813527d905e60bc8e1106f635420bcc5310a660bfc0bc87a105920dec6a782b11a910b267018dcd05630c8c1738c3c82f338b41bd8d5c81e7002416a85790ade0ddc11f87bd0af60b2c1158353000a08f418b8421056205e407942b18a5e149c229800900be29920bcc5310a4e1e040bc81c306f635746a78d57131e0c8c3b88cb0838714c429982ff0a4e1e047168e031b9a389c3d082e70ee231da0bcc5310a4e1e047088e1b1c2a35446e484790ee207cc5b240f380120b2c7048dd305ce14c429982ff05aa149c3c0800d1c6e25fc5974009856203cc00480070a222ef2079c3770af615bc07989a702f103ce1bb857b0ade03cc0e1800481e710841bb82b10c2e00241648043059a06bc27b81ab000e144462b8d811be637b46fc8d6701e600ec1ed8323011e534c42b87f900a6268a164c07b1c2237bc70b823d27ae17f46a8800508f20dbc33888a112060a7c34b400985620b341bb84210af615e400482c9000a0d4c003849d0892384c00282cd0e020c8c702470186ee01ec2bc857b059a0d4c1df8b3305122fc224ec9a700f612743808d8d1b060c8c2fd4701835e315c380885d1c06381c7048dc70bee19c4375864e90bb01ec191885d0bf635ca42ec32300f64adc42b886d11d217ec1738dd08e0306bc02184f7134917ee1df82051665127670a8e170dd617cc338864f146e3722164c3770af615bc0e1c99f02f10026004857b0af215dc2b781c3133e0b220e1c1c306ee30820e1c5790af600242bb856f03860b266a3813911d5070e00281c300f60ac416685270a5e113c2298617062e06bc27b8531134e1c04164809302b600ac2ab8053093a17ec09c8d8e8bf7080c1df8365169e23f43a68693134112766998d411a5a0c8c12c81eb05ce25c2164c2b10a4e14bc229844f035e185c4d38701038602bc48c86310ef60b22158c4a70562364c24e81391a89127625382b1000e267c0028dfd06ee269c21081af18ae38d42248e3b146e1272253c23d000d0ac6003899f000a10842538df300f636044e488a1120618041bb8def0af615e42b789a70f7a37e43d0867113f21a546fb876f0dc60ac40ba44a7800e267c002804906ee06bc2bc852f0ade149c2538e1100f6269c0e287bd1c5617ec3d089a1215623ec3db88bd1ade315c42e844e93430a6444dc29716a5217627b852f0a4e315c0ad84531a6e373438089a0894f001c1bb8421094e36145c889c911361edc1bb8e13133e00141bb81af09e214bc293807b134e071470b899b117a1c046b58c5708a5129e3008007133e00140248377035e15e42b7807b134e071425387bd015a14043d086711352315c6af88bd10ba241434a86eb1b1611246c649a989ee14bc2938453089e349c38080e51abe056c6be89a183da421c5a9499f862e46ea253c007009206bc27884f700f6269c11a81c5133e266c25384491342269602f89a3815e00aa4d0c52f0a621c1431e93ec894f15e42bb84f50a5e149c22684a70dfe1a2a4cfc07b09e214bc2938453089e1c044cdc99b05260a5c669499b96960a645b8400786ee001a4ccc98f08f2265671687a11c21) (q (ReplayFast.packedGroup 6 0x200c70b818b005214946d98ea500b6212243ac37710f205a4437825701760d744018e1700ca2914519818b096e212658986770692158a292c37710de095c81688031fb214948cc884890df202c401416986ee3c9c437902d02d221760728ea490930ddc19d81bd20e61b5c832416986ee41b41bb886f205a3c9c7ec81691ff201640f18b6b109220f40de9065087a02120b4c37710ba00fc437902d1fb205a4a489073084210f42fc81fb27324194479803d27f521be1bb885d1e4e3f644378ea5007e08bc80881df10ae441c425906d10ea3fe40b4949120e610f42fc906503fe00f4849487586ee4e540f4862920e521be03783771e4e21747ec8ea520da08bc80881df10ae441c19d90730dae23bc832485d90ba200a436c07b054921761bb881384ae202e03d90dc900b1084286480386ee41b23ecc11311591ef67fc877720e51dc61bb8dac894b14c4252474786ee3e5a163c377058d1b76635830719ad178e36e85e28e3310845d547038d76553226ec14b09ba0672380c5db0bd21acc1ae41758a564a32086c09b021a05d21e6c3cd075513ee27d8fdc8d073aac83e842320fd197e04980d88c8340b483986e920f1185e1bb8f94862f0f2c18b82ac8adb22b488091348a2308a485792ea89f73ffc0f1903689672ccc5a98b0d28fe29b2253c6710c9d129629784f51149070e9a581ff0385127644384b31305126e7818f070dca3c121f5c3e30fa10ef63b582fe826b168409a43b7a33e4b9a128c09d012609421bdc385233e0f221a1c24d0686095a1b7c06b00d25794a51435d835e06cc05d4357a9c2160a19ec5a10d1a00a460d431781624b4a088c59d002204440ba430587661b0409783c282b3056407d90a282b31e5c1d890a302b24a1a181c747076d05d60b8817526160f2a164c597164d0b1e2d187bc857305ac89b849b18d10ac64018cc2844f1c6c7ea41f381de206c46f909883db1e1453641c383e60824738417982362ad4936413b8d6a1a1433c80ba826b00a425240f592be0462079c1131ce500de1bb81130da100be2bd83750795002e03d823d09e2002489a800b047e0a9427885770ade12941c6871b044e3552005c23f00160b2c253400b801608f42788009226a15dc2b784a51b4e2014718400b8aee15bc2788009226a08f4252857b0af2002c5cd800506ee0d4c00382d50f7a00bc04680f312c600da079c6711c22380c4ca93c0806f0b5403d8b9b000a00dc23c80f31a6a0ae470d80090e6e03d4318871723a103d629885270f0238542118ce6805f13c4004913501e9002e1bb800b094e15dc2b784f1001244d411e84a50af615e4115800506a60b543de802f01eb354c6a88d4f131e0c8c654402f8af215ec1158353000a14c429982ff0aee15bc2788009226a12943de802f01ea0b2470840f58a6214cc17f803708f203cc6a58c64805f15e42bd822b06a613c40049135000a15bc3de8179011a266434182b1132a15b4017856f0af608ac0028009084603cc09d8e131c321c644c4400b894e15dc2b784f1001244d411e84a50af20ddc16a87bd06ee002c16a84f1001244d42bd857900f608ac002835302f20fac1f480f501e6353c4c78323193903d6298853305fe37fc6e482e7058e2c92079c08d221e202c40987b7120a534c46183230f423832005c2d500de040c298853305fe13c400491351c22380c7168dcd03861e84173807b0c7e0ae44ce8c5a8013002402884f1115a06bc29885330a4e01ec00587ff1bb203d422180f305aa0b2c3c0813505fe0d9209ac57b09ee017c0158b05194903d6004800b1bb2001427888ad035e13d4279848f0ffe04d41bb857b0a5e149c22a83cf0c621b44298853305960bfc0f6400b801213c44568029001201ec005879d09e222b42bb85310ade149c07a84a310ea135c07982d511ed03ce004837701e504d6004807b09e222b42bb856f060604d2157c57b050f15bc0bb400b86ee002a006c5f30c3e28d2005c00b001213c416a800c81e713c4006400b8012002c27882cb001b22b42bd86d0801713c400488ad01e60d542bc84fb00f6002ca76889b111d002e004828709e222b42bd857900f613ec0068def1bda37e411b800a801b13c4456857909f615ec2988527067a08f41158e171c1203d400283530f0200341918cb0850f1a34079413590ea0a92079c07b0af215bc3de84f1001222b42bb85310a4e00a407a84a310ea1e0426b87f0801315ec2bc831706ee002416a82cb00f603cc1578135050e37cc6f78ded2b5e0ae423c8d4d046a002e00283530646321c5a18361060a002c43f42b999920a4e1888b66850f0ddc00482d5055e04d4346857b0ade0a1c1498205040607ac09d86830c624edc158c35d1a890a4e14382af026a01ec00482cb05aa0ddc18b857b0af213c42988293168e1a4c4cc8b4f046a2264002835327ea2ccc70d83231c190a4e1438421062e0ddc00482d5055e04d41df83bd1c22367c70785fd056226644c783ef01160a647098d6b2b12134c5b14287862e0ddc00482d505960abc09a807b052608d4002828705622d4a143c07b0526081410182b105720a1c7038d330892381215cc5111a6a112470942b1877e058c6cf429385620efc7088d5108f20a4a158c68d19922d4c10282030562354c7138d370892089a158c4791aaa355c2248d228527) (ReplayFast.packedGroup 6 0x3dea2efc3771cc115a61bb8eda89770ddc747435386ee0d4a1a5c37706950f661bb901286f30ddc807434786ee3dba180c3771fc109ae1bb900284d30ddc743426786ee3bf2131c53106022222130d0192035089e23394ca84330ddc12684950175081e0a78ca483f348944a841ed836a0b7a0f1c72705861d4c1ec41c986ee0e141a583c882e30ddc0a587e881970ddc0b885690da101669e7835a80030ddc3f08049039201643ed87d50fc6032c12b8001016a1a5a000c3770fc201240e480590fb61f543f180cb0dc6078c2ff82071e523c64726866d03f200049bb8f0f1076233c0f686cd1b0e187438a8f2483db0ddc10c8b7d051a2d440f68b4c84330ddc2c28a4b07a1081e1bb87e1039201643ed87d50fc6012406582071d4e0394817420786ee01243f081c900b21f6c3ea87e30196078c2ff86e30cda086438e8207044e4ddc5ad883b08de233c07283792056108430e8bc109bd089e1bb8e8f04d6098210cc3770faa1f8c06587151b0d078e1bb84bb1f99032e1bb86e32a4a1c1cae9822706ee094475083771e460ddc837833b1076233c336861d0d9a032c36540598faa1f6c02c805f04324e84131405986ee078c02c87e11f8a1f8c1338fe303f61ef47fb426786ee574c7fa41e386ee01643f081e30faa1f8c3ed95d31fea08669da93b70ed6174c2ef863b04ce0d7c2b9857904d2086417882d90f1e1d62134c05f14ca570410782e084cf017c17a82eb05ae0b6491b91710eb1078e1bb825700f600fc02c81c90fb61a5c1318f0f03c63f8a131c377276a09b4a7386b483c70ddc130826b04ce3fec83093b504da0ebc35a405986ee0724371804903c60d1c12b803f00f61f6c34b826900020164817826304c100061bb8f291e3219b4312808f04ca000234bc3770fb6095c03d80bb012e0d740e486d30db604ec3e081510a4a00a434b8d6b18d23bf234bc923062620921a3c37703921f8437180490e0e1f543f187db2ba641bc1bb80591e4509a61bb8f0b00b23f6a0f1c1e306ee204a128c37720d5078e1bb82330e2a40a41bb81e31fa908ce1bb93452056078c7eb41c986ee0d1c11981c9100620dc12b80bb04a209a434b483786ee0d1c119881383921c5c68e480383921b6c3838377100508ce1bb834704661b6c9c087071007095ca7b869684670ddc1a3823304ae02ec12882690d2e1ddc103423386ee0d1c03d90dd10260ddc38b892b106e08ca1a3c377039a200c03d834721ba212c7fa883781264ef488288371a561b642be924690970ddc409c10905d21b549de924710711b561bb8ff4868f073438d8803039a1b8c024885d068e014c1bb866d03a209ec82e89b31f290d1e1bb8803039a1b8c0248813260e08bc254885d0daa242c484884b068e26b242ec37720dd204e1bb881310060734371804902120dac254884910ba20ec467906f0dab19b436a486f86ee3a8242ec3770bfe560c9bb8e4690930ddc113481386ee073411381cd0e360ddc02d88030dc60124837866d0c4a24ac0848ee306d6560c254898490071c1c0e646d58c4a1b2a174c7970ced09a61bb835d1a3e53dc93894470e3a1b5432c81ee839b0ddc3f082570176012449581cd04d24e04409426984d24ef441c8f750cee491a134c37700f6200c7fd8fe304d23fc45d18f5e839b0ddc12b892b0fc201ec02481c905d217fc40987db039a40bc74789af05c60d920e6c37700f60734753826504c32c341898b1a839b0ddc03d86e300ae023c0e68ba31f3507361bb906104c20732409c07b0db603743ed922506c90ba61bb86e31f9a39d402b808f1fb61c147ea408f8cda023a0e6c37700ae552441d9151274a0734174906090070ddc34b86e31ff63f1473e866d2a9220ec46786cd16be1ef638a8ff48d2f0ddc5ba46418cda1894537869680031b34000887b1215016602c8d908a4b0ec429e44bb9e16039473a437986ee3f3481589e91d1d07be11483e322ed05a61bb8b7c811f09940e8404986ee012483c886f205a023c79380e31dca200c7cc8e1702d2068e0af816b2b2905a61bb886f205a023c79380e300523b92047c377009241e44018e5f0e0a21bc25d92f509ca11bc21081a31fb202ec12b808f18320de4248823302d1068e1bb880310de40b4024907903460de475282351785068e1bb804920f2397c401870525ea21bc01481a282d3253c832408f86ee18dc4fe8949021101261bb906d06ee202c816808f1d4a01247fc826501ce3b9403d81ef02d22c3411a8299116e4042024c37702d2023c752880b205a039c772804901ca3c9c0ad82b72779023e1bb88131ff2023c02d880b205a14948088673034605a402186bf248a2774210843d20e6190483285f70c9d023e1bb880b0a4a40440b48043205a07bc793808f0f7a3fe4a488a95084210f483990650bee4e6447887b70c8d1ef61bb8f27202219cc0f7862522d114961bb880b205a05a411a8ee50a4a1ef2409ca3702d11ef60718f2683df21bc1bb87bd1e4e40b442e837702d240b451b80851ff207bc839844920d91ef61bb87bd1d4a204c3bb81f11ff1204e1bb89670f7b05a4292c043160905a61bb8fd902d2200c29287bd1d4a016c409837713ba07fc83947bd86ee08040f387bc8a4b0ddc43a8ff910de095c0b4884929721494752484986ee21d47fc887902d221bc12b80bb06ba)))) (q (q (ReplayFast.packedGroup 6 0x1ec4b58cb30b4212ba182c07b060a1f4c65e430580f628944dd8a13060a13942d985a3054a426c46f886111ca2bd446c88b919761dbc1878c3f23d21b0405f86bf0ffa32cc2578c00860b01ec2d189bb029628043e98cbd060a13dc3f985af23d21bf2182c07b1376052c3c68b970b46284c512876f060a1bf603d86fc944b01ec512807b1376284c15287db197a540c4728af5144e47a450f4a2780f6300451382891689289e03d80bf11c203b2512c7d5197d287e61f830b168926ee03d8a13034a01ec50982a5143e26ec3ea8cbf24ba236406f8ac1144a53bc8fb8c3e944b01ec5098a25158216cc26f80c91c5126ee03d8a1f1582284c152819f00f6284c15289bb197e497446f88610b1632ec50f8ac119663004148947923fa542c61f49bb80f6284c1528cbb143e2b045128cb32132239457a8c012572029c9b187d31375289603d8a13054a287c0cf8ac0943f01ec5608c7914260a9450f8cbf0b16247c6004a1f80f6300403d8c791582284c15290ef01be23643e992a11979284e03d87dd13af32f418a8b448dfb0c3c61f42a580f632e41528c8d286a0c1c62a42a5854a284c67b42a580f632e41ac82a515a6051c37e8c12854b01ec65c82a513ad285e3f985ae854b01ec65c8a17142633dc3ed86b70532304c03d83b306b20e24152887a942f315403d83071971284e03d8cb90fa6275e1898cf4934715f41634999816a268a478c07b0b5606922d9c07b196a275c2d988f092e71e3416345b380f632d44eb87d300f6284c6778999191216cc5688cb521c225ca509cced062a2d524ccc07b196a4974472889705de30422d9c07b196a266464483130b6633b24ebc31319d916ce2d988f18fba33aa2d9c07b196a16cc06f88d9214223c24ccc07b196a50d44b9c30718a123c62898ce891371924ab048678a5e17ba393c97f08f21c9a41fce9b0975010e01f804304ad1dd611987e303f62662323c1512961000e2fc886711e223cc3db883d0c8e000c8f74517829614f21e3c07b16162c741ac8b0c872b0f1c1ca87d3166111b63c6875a872b0e5459587dd06c90e56584839514d211b492e88d901be245a1cac07b16420f1c92e8517163e0ec42898b2911be218446d90c30a96162c2d5879d0fb60a9419989d90d7e0a641d386f1072a2c943d08b0106e10d9603d8364878f01ec1e38b208a2f01ec0a58b2106b21e1c3ba8b2f107e1cbc39b8b290b3a044c28b898b05c218643d3c0292b911dd603d8513165214fc59087a70eea53f23d3c07b16420e245844775851a2c22236c07b16420e4458443958c4a0684595807b10fe052c59089730a960e542898b290b0e428444a88db070a39fc236889b027212ec4eb872f0e9a1df43ba82cd166226043d3803f0d1a095a4ebc2e113aa1b44456446d90fe052c165816302ce03f4087824d04ae285c61b867f1182160c2d7809d08da121c3c7439580f6284c0b181030a9621fc5908113021e2ca4429858721421cbc44a88db05b20e14861850507ce285c25d89d7118201e40c58b23072a425250bca65160a04b457f4a1390fe226c09c82d705b612ec3be877500862602508c1af0366094a505c57f13150ed603d83b4940b26cc261464b8ae616040bb445b88b6192a4fec0290fd226dc6bd860b175127ee86a810893e7112c4c049f18f2e0d3a1bbc3771b7d27be1bb8db68e030ddc380410d86ee043218bc377062d04461bb811086bb0ddc1ae434386ee0d0a09dc37702750d5e1bb835685930ddc16449eb86ee43f24b0c37712c1028e1bb80a293d30ddc6c3497d86ee25f2209c3770825279e1bb8d6492630ddc49846d186ee1b4214ec377053902de1bb80b681370ddc04d47df86ee1f7a127c377049d04561bb811486a30ddc1a843a986ee0ea24f2c3772601278e1bb8d02819f0ddc067466386ee198a200c3770801277e1bb92ce8a070ddc28145cf86ee173a22bc37708ad21ae1bb886a87330ddc1cc49dd86ee3d22013c377004d169e1bb85a684df0ddc137427786ee09da1e8c37707a1275e1bb8c5c91830ddc460485f86ee217a40fc377103d15861bb856093ab0ddca2649d386ee2d7a4e8c377167120361bb880c939f0ddc60f46e186ee1b824e4c377172113f61bb84fc8fd30ddc3f449c786ee4c6214dc377053526fe1bb8be0937b0ddc96947e586ee1f924dbc3772b5526be1bb958a909b0ddc42649ad86ee4e4212bc37704ad26a61bb94c88e970ddc3a5493986ee24e24d2c3772a6126861bb928e8d6b0ddc35a424d86ee0932432c37710c9267e1bb91c487af0ddc1eb499d86ee3b5a4ccc3771f8926561bb8dc8931f0ddc70a498986ee3fda4c2c37720e1260e1bb8e1a92ff0ddc74f497186ee409a4b3c3771f25258e1bb8ff292bf0ddc831495186ee38424a4c3771e4524661bb906692170ddc70c490986ee40ba481c3771d4d23f61bb907491f70ddc77348f786ee3e6a47ac3771ff523ae1bb8db482130ddc08448e986ee3d42461c3771ce902ee1bb80ba916f0ddc6c248a586ee3cea44dc3771e8921fe1bb8dee90f70ddc812487986ee417243ac3771f21212e1bb8f4a906f0ddc6cf434f86ee0d3a412c3771d45204e1bb902a90070ddc75447e386ee3f8a3dec3771f991e3e1bb90288ea70ddc771472786ee391a369c3771d951b2e1bb8f5e8d2f0ddc73e462586ee) (q (ReplayFast.packedGroup 6 0x48145444ad78362004400d80650a79283e08c86fb01b926e62d084f10aee15ec00489b9137a16ec5074ad5877e07ac5224ad38ab2113215dc2bb05bd1b76165834a80f701ec36e41c980f60722259c07b09652b4603d8ec08bf701ec2fd437b80f60dea4cdc07b13350ac603d82b0928b01ec4a248e180f62382567c07b2ba50df603d837c873b01ec1ce49e380f6278a4a1c07b12852b3603d8e2e959701ec71142a380f60a8a47cc07b11f1248e03d8922911f01ec447495b80f6256a564c07b174517c603d85f08d8301ec36043c980f60f22563c07b21f52b1603d94e8941b01ec5064a2380f6288a510c07b1441285603d8a14958701ec5a64a1d80f6287250cc07b143125ee03d897a943701ec50d4ac180f631324e5c07b13952aee03d8b46957301ec5614ab780f6331a55ac07b18812ab603d8cc4941301ec5044aab80f6330a503c07b140d2a6e03d8ccc953301ec6654a9580f63012549c07b16912a4603d8c7c951f01ec5624a8b80f6310a544c07b18fd2a1e03d8c44950701ec6684a8180f6335253fc07b199d29e603d8ce094ef01ec66e4a7180f6335a537c07b19c529b603d8cc894d301ec5a74a6380f629b252fc07b1695297603d8b5094b701ec5a94a5980f6321252ac07b1665294e03d8c3094a301ec63d4a4f80f63202526c07b181d292e03d8bf0949301ec6014a4580f62c32521c07b180d290603d8c08947f01ec6054a3b80f62f9251cc07b159928d603d8ac8946701ec5654a3180f62b1a517c07b156d28b603d8a98945701ec5674a2980f6312a513c07b19bd289603d8cda943f01ec6694a1380f6320a502c07b188d04064ac8100834b01ec0d24a0386ba12640674a0185aa262a172c55d05c9202603d880919c527fe2788009226904362ce810c93af27743878e6687a71f241e9491787ca1fd23acc451033d17b62ed81af0bda1d640f645cb8b76172a465d101033d0eb60ab83ad056a0d3a44ac4630beb4a2c0cf449d90de3aac18d8e9c86671c3c1bb43058c1a0eaa152c07b18190a3630986b2833f067c2fa88cb060a0e2424e835906661f84152858b0a960a3444a449d86661f5418289d706670ccc48b8333060a067c647849d0712305224ec3050fba0a94199819f191e1f4c67d854b093a53f248bccf9062a2d622fac30506222cd20cfc3050bea067c18989170fb62b5a48bc917054a0c140cf87d513fe497446c80df0dfa232a4ffc30513af0c4c3ed8cfc833f0c1448b82a50bea0ccc56a819f182a33944ddd09911b2255e06f86fc922f0ccc18287e10fba245a2fac305066617d42878e00922f0c4c67c45f5860a0c4c3ed850f0be9232e1998305182a0c4c3ed8c168fe30c3405a83a28e47262c361c0a7015e02d40bd84dd817e145a14fc07b053d0cce182830709ba2f9c26e872318660ccc62d87d318b20cf618a8394866701ec3f882a5060a13743618aad0762426c46f88610532052c371879d06661afc8fe86f1189e0cf4368803707ce040c9028c528e470c141c487f1054a0c1414c84dd0a9653f462d87d30e451fc626e83050fba1c8a361c30509ba1b0c152909b11b2037c18386fd17cd1c8e1898c588dfb0e4448b46c3860a0c4c3ee830509ba17d61838c5889bb0c1418984dc8b671a4c02444dd8bea1b0c26e85b3054a162c182909711ca225ca1a8ab92aee2a6a361c7dd2aea2b5a2fac3050b661b0c3ee9435192217d40c046c38b660c1415286c30dfa50d4182900d054a144c64590a111b2037c93680c717e51bf61c589da8d8701ec2d9879d0dc61fc22fac28f182d16ce18285f50fae0a9426e86c30fa62b5c14185b28d870c4c18245f5860a17d43ee831319f917d618282a509ba2b6408d909b11b2037c73b9435192516cea1a8c9089bb137415291e9017e3a045ae82a5060a0a6484d88e5112e47a405f81bb1d02052c2d99577176916ce3918b3489bb01ec15283052136237c43091e9017e0a640bd80a702961b8c3c687d30b460a8c92381030d7e1bc434682c70e5e14344298313183650ac67944af81ce1d4a24ec28d18290e9e29785771b4a38745028df6860b01ec4dd8305237e287a182c07b14260a945128cbb2136237c4308305197e12bc6008291074e15c42b985a11966139c8fe86bf291213045d18535095a17c21d3c07b144a32ec4dd814b095e30041488305197e284c152909b11be21842d983a70afa1e4c24e86d10206144c26e8cb70d7e481437883e70679137603d89bb02961b44081802914260a9450085130fe6042c65b85af240a49cc1f3841d098b13cc6bf449d80f6284c152858b2136237c4308cbb1376280465984e723fa1afc26280bf01a603548ec82ad014e278a1d3c07b060a32fc1d38c790f0e16cc3b78a25197626ec600829114260a942c5909b11be218446d8e7f140627fc24e8cb30d2647f472187a50d7e1b1c36185f5248e144c61f8cb706161ccc465449d80f6284c15289bb144a16cc3af84af0296280423182dd23961b440148cb70a6613dc27a8103240a1fcc4ab83e70b5e127460d86af07e50e9e03d85b30ebe289465d89bb029612bc6008291060a32fc50982a52136237c430854b07621e5c8bb86bf074e1bc4659868d08c62fd493284dc8b6701ec4eb44af80f6284c1528305197e289484d88df10c2239457a88d9117232ec2d984e51802) (ReplayFast.packedGroup 6 0x23340e7890b0f3a19b44778845120a1a543738af88203040411c866702da111430b416d8472040401c826f02da0d1e3b5836484df52f4137416d8cce4b7496f816d23e607ea11cc101016a1dfc3bc8239114a260409c85de847304043bf877b068e1f7411c4347a6421b5c30b423982021de43bf8047130200a4a24886d0efe00a431281691336185c27384350cd104060b1802902021decae58afd177e1de43bf80af016a08e49f4860d05b626041a381a5099e151c1ea8435230e512ca2289e8868f2bf43bc877f002a16ec4f480d9255a0f5407f8063005508e63bd82e08203058c08086090c1a0b82080d4b50cce52f40578029016a00e433091330c5a040411c843f04df00641b242398c5a18bc11c834d03f61ebc2f88c69068e131c4d9826e868f18b431784450667151c0d2426f959227a211cc5b90a3907ee4b9834c820318b44f9403983f6057c0b1816b0072040411c86070e1209144d38029015e1af48a087b30fce2ca4ae493430cce4ab449590b884731c2412284f110fe1ffc4cd89c90f661dec8ee410183f600e4384860702d6058c0af8245134e040424a8da10dae1c2c210839f118608e44cd80b5015e09bc4e487b3039d09be3848da1092a181c89b91410dc21ecc96f81ed099e069211cc87f0f7a25c48a090830f662752080c2450f1e07ec01c87090c0e05ac0b1815f005221f442591410f66446cae48985133614044af4039820207ec0b5816302be00e41378333068e00a411c8378868f12546d0844704720014473433384de00e408081fb02d6057c1998347092a0f44293855d034a56543608364868f1af41bc426f807207ec0b5816302be091400a85b90b7609bc19989e902ea51841a3865e84df4784042841b068e2b4c85a84990c5100e601c87e104dd00e638781fb048a0ccc59a89e902ea12644a380390a52105c692426f83f614f413780848a7b007c8f043478a5e13c43ff844c84df09bc01f870f02be24ac8f0956b034a106c02e853d089a126401c87c712c909be01f86f90e1e057c293892b23c255ac04281a5216e007c483853c820307ec0b5815f048a269c1068347007e040429385b912564784ab58085034a007c2ae84470a7a09bc37c90b7120f1f0c15c426f869a1f2412990b7165104061a38085068e01bc12289a7020208cc0fd816b02c6057c053826f0e1e16ec21e839f11ce21fc4ca895111d609cc4cd89070445239e01f89a7226e2604370c6e10ebe0d32370c7b303da1ab41f14629ab921ecc8a044b796524502137c347007e09bc22685350a5e2602137c347007e09144d38101046608340fd816b02be126401c8611226e26041f1876b125609bc4b7434783f60ccc25b834707a2274422a8eb91a410d1e25b81fb066609144d381010466058c2dc85550ffe0ddc24a870f068e2d0c4cd82590f66273a25bc1fb066609144d38101046608340b5816302be21fc31485b90aaa06943ff8377092a1c3c2718b430f661ec4aca89d51626491c58a84b704dd18a619983d113d205d475c8d2487a305ac0b1815f092a1c3c2dd92630c521ffa080c20d03f605ac0b1815f048a040443f9137173e0ccc1e886e10a6e453c22a84990ffe1844387957f13410f461998245118621fc2dc855d0aaa06943ff8377092a1c3c1a69595130e1ecc36089d507a22c52370c1fb066605ac0af91370362544420d84530a761b2e30883e282032e7c0fd8333048a230c0b5816302be040438783470522223a080c1b113a20ddc43e809300ca02d401489470ffe184489b802b0a6e106408089a0868f05ac0b1815f092a1c3c2dd8273068e1ffc21c86298fda1ecc4d04347892a1c3c2dd81630d1a029c1cf8b43294e05fc7b487b10a4e236c58988b108b22f1a199c19f12f20ccc1bb8495136107ee12289a70c4a23a40fd81691186177c30b8031092a1c3c35e83470c521d1c2fc91ef107621148a888cf11a2239c365918511ee1ba412f939916e642a2314c24503f6185c35e8347016a12544618169134e23a48a38967037a20ec3148421088a10d4841866926864f4c47b85eb0d9519a641b877b0ef21b8475e80870a7603ec4cc46298e1e442c59c866883f707ec314861683f702145a28967134e23a43a385f9048a18940fd84210052420c0de884511a24e6447b86790df22d1c37087b316592d1e41b816102de565430b4b4592f210f430b4acd8dfe3402461c9a7118612ec0fe87bc9187080c0fb88c2931f263c375887e8eeb108c4b843a9833e2aec5618a5f07522b347b49202846708cc3ba8988968753641a64b39892a36843f38ef0966b0ccc3ac41fb91d207ec3a343338e120cca599c6e70dca204a48cc9031232108c47e49638d2e258c211898896630b2c17c81c8965f15cc2c086a886ef11441bb819e8adb43dc2b64b2ba32a23ba594c0bb01461ec42c14b278846067a0c8c5a302961fcc04d8190964b001470e831d10f92c8e910819e9643095c80f824c963f51840cf4b1785aa0422586c23f09412c26087803f07451fc627b8546804f052c35485730762045401387f0960f105c0cf421f8a22087c9f843818eaa456439f8e8309320e02580cc6d033d2be6436887e95ef040c36848c98ab2067a04ac015034204642cb84f10aa61f0c3e3809511912b961d880f495c742ec0cf42c1843a086c1604ad9949e))) (q (ReplayFast.packedGroup 6 0x1cc25d8775102501ce0068705010e015c24884d9033e24644b1870f0dc6023c039823504d101ce13280490cda01cc0e8408f810e003424884d9033e258c382891904ca11bc38780490e361b8c10681750121015e043800d0e1e0124382871b0dc646ec050842101ce015c3f188f513120c0433689d3132e097c123405780ae204c13589090be620ca02bc08f0ce2015a047c3d904ca05d202bc057005e023c47e40e789761a5c41282690be6129a050c19f2276137c4b18919095219b44e980a1097609a4132887111a6555a050c6cf138a09c41354087801a1c3c02487050e361b8c12b88c1010e028407389090c4a39440ba827b159221ea0bac66d00ae0742073c05701ce023c47d40a18dc612ec412890304ca17cc30f866d014201440ba82770842091c9cc41758be60994371846f0c81028648185f3097609943938640810f1a5c3f180e713390216028913b115a254c0ba85550226021c1eb402f8be6193a006c02f06ee27a402c804b012602140d7800d227622b495a8555288a209a006c059134e0124371846f046a1e3c36a8251001a0de2048c4bb0d2e20940068268810b00bc4f480590072073202cc86f095e1e3a017c7070e2200bc210886f00921b8c36a885d04a217cc4cb883311e60de441e822b2a922122017c19f00f221ba004c3a300b2010458283a300b201040e48239019e198c04283350892111c04880090e1e138c1a689bd0ebe00ba004c3a30cc608e40e48059010a028419a8449088e0244020807f00be095c12e82cb001207144c0933f043a09ba048d0bb24460d343af8090827b0fcc26440a18746016402080cf2ad6150a048c7810e9e0b5459040598122016405083a3021e0abc0cd882b0c96033c2d08317044e0194067834305960ea2048c05901420e8c0cd882b076a2b1c04882d1107221ac16582fe8123093412e861300b202841d181131056072411c830d26be3bc4882809080b307641d1819b1056072418c83d1067e01f4032813d04ae0b5412080e70da63b247628ed5077e0b9c3908058848339644ee81eb0482296a09ec2370555028605082ab04ad028605083d110560e8c087810b019e076403e821d0c960eb41b2814b137a16bc1578239038a13bc49384df0c2e0efc4708e6681430e7c415819b0326076412c813d0142437c07386d31da23b4c76283bf126504f60ec882b073e0964101886b038a052c4de81c904720974346830d04e64d7c1ee83c716162c7409e89e0873f052c4de882b07460724032910500fa0ef20ecce5d033620ac1cf81d91eba07c41e8833f1ef20b9c1d7839487a30e8c12682cb058d07661d1806503b201f417582c6873f0e8c087882b0392033c1cf8065220a01f418b83bd84ba0c34778439f874620ac43582cb1ef23974087819b0392033c7ae839f05ce07c41ca83bd07a60f721dec09d271256e41d44259905639742ef8e5915aa099412c8e6d2712396a1d4c3b5158e155a048c3dd012239742ef8ad51cb102461cf820304e6299c58a8b0b09660efc04894ec873f18947ae81f1078d0c361d182ab059608dc16a810f0226192c06783552a9a0c343af875d07520f4444c84d5033e194c1bb83bf1bc90c361d182ab05960b541578113033620ac11c80cf0cc60c342af870f06ca48ec2f784d50eda1b6429d819301b90c361d18113021e0d54aa682ab05960b54067830d0e5a13543879554861b14ac29a94be858f104c4e342ab8746043c0cd882b0392033c126809d00fa019486f833f0ec20b6430782ab0e4a155c1b242ab849a20ac86f833f05b2183c3ed8b2083370aac12e819b04990aae1d1810f1056033c04e807d061a0e7a0cdc3a3021e033c0cd831702e20e7a0cdc613058e07240cd8365051a4d7c33d84ac83370e8c08782c710560724067819b073e01f418b825d049a3bc416582aa858f24e441580cf0746044c1de825d049a0d5416588ad07a20d940cd82f9058e4e04156809b0ae6467a1e8c24d05aa0ea4a3588e102910ef61d1810f022624e441581c90472040c067809d00fa0c3403282c70596220452d8ac314be47b43ed8a5c87531c3c12e439f858e24e41d182af105601941cf82cb21a221aa1cfc365003a0e8c08982cb049a30dc12b868d049a08e4415806300ce01943af84ad0a76217c3bf855d11da0ea2163c82b00ca279c1e841c9819e0e8c9b1811d050216041cf897d05aa0b2c1e582c7046e0f54415806500c60ef41da81c91c3d0f561d1839f12fa04742c082d5058e08dc3ad80cf07964d8c16582810472017c02d805d077a0cd41da81c90e160a6c43a8f7d0bf63e8a1cfc11d0b0215ec2d19363068508e612a857b02a2165c2c0834303d309540a8857b0232033c1d1897d05960f2c1cf81e9105620e40338063047214ec56383d19c3e0be41e4439f873e1564042439f8b2e16f412a857b019e25f41e5837500b6017c1d181510596046404284d104df2b1c49c82f912460f2477f41e9874625f412a80cf07960544165857b023220ac033806300ca08e40f4853a8473156c9e5836483d32b1c5988e1e820321b4080416d8c3e07a497e410180720124080887f131e223a080c101106e058c45b84f10072012405a8029289225440b6877b130627244cd887f27d221f447585bb0b7e139a0b6c4f1289225442fe86670842002447593ad1306) (q (ReplayFast.packedGroup 6 0xb5423640a5864a029409b82d923d202fc15186b72136239457a859b112e02945bf82ef16310c96052813705b247a405f82a30d6e426c4728af50b360b9c59f431f833e512422742e7a86a0b6670080a485471f7409b81a1029647d41734095812a03d2052c137014a052c1e840a5826e02942788a1f09d20f3450986b70a7e0a8c53c878705b22ab419b8a9909c654dc43e8325063e381470e83b311110cde05281370ade052c3f984f7142a16bc8f4837885b304dc0a586d102061adc05284f1143e48141f382a314f204dc0a582d90e6e289c39785790aee13d42938a15026a13cc1bc87f50c56491a16ccaf710a50a8e35b80a509e2287c2bc813702960a8c556875b0c9a1b42151c0a509e2287c35b90a111ba20b445485790ade149c50a846f06fa1d3419b921b13b20c0c3fa863f088201e4445888c814b029416c82a30fae0b6609b814b07a20b640528a79079a284c35b837d0a962f24397833713b21d8c3628a6910da28fc03b82890f1e12ec6c4841913010b660528aad14f204dc1ea82d90d6e42644728af5066e276451f8a6900ee107e144859901d90f5609b814b07aa0f460d091f507a10f5653c87a1014a2ab42c883cd14261e1c09b86b706fa16942898a1f213213ac4238853111a236446d847108f2040c1ef88b9234222cc18f875f083e0e8c1ea853b025e06347708eeb0e8a04a4161441f814a2ab435b837d026e426446c88b90a26287c44683df142a02bc05a854707ab10345838a99083e28fa16cc0a505b20f345098787026e052c50a81a10b2e005408c893b0136040c0858999143e150c4638067144e1d7c2ad854685b32ab42c883cd14261e1c09b80b502321adc84b88db1cfe1e9439786c4814b0b642d08137029628543f987e900521b4401b81a10206287c35b90a110a6481446e872f07ce20b43ef8a7923da289c1ea8467242e4a5c11380a526ba1084357913703160f7c277853b07ca0f821eac103026e052c50a82ad07aa276491283b315ad0f5650a8137023e466c3af83df081e151a16cc5a1026e052c1e680291316044c50f880f0b4204dc0a5898b0206046435b88530e5e48141f3810b252e43a404e823723d230dc16c43cd86f2143c09b437993b20cde1858a68857f2c1c2614137866e0afc51f813711b2037c87786910d4e284a09bc3cd0d6e04dc19b925d14f10cde2578337026e0de465783cd0d6e0afc61683d521dd12be15f8337026e0de465783cd0d6e548468d433786f20afc19b83cd0d6e0afc4ed925d11b2037c37e8bfa879b1f741e68a27062a29a21e6c7dd026e0f341898d1a85831644928427f867e0b020f7c1b303dd0566102827e804f056401342b982be0ae20cdc19b14c500be375802e82af055c29244a9952e207a113c5a1044d129e0a7892e86a326941a84495822a2b92168c04b05a1081e3ca85e2816302c41034111802e0442196c6b1065911563b1944e83db06bc0f6442188421392229c4210abd100e210840288131084204440588421012228c4210ccd067e22a819e889b11340cf444f889e067a1fec3fd033d112e265819e8893134c0cf443b8876067a21ec43d033d0fd61fa819e87f30fe40cf44338866067a218c431033d10be217819e888f19740cf44458caa067a1fdc3fb033d0fde1fb819e87ff0ffc0cf44438cb2067a220c657033d10de21b819e887f112c0cf44398cb6067a21ac445033d109e221819e884711240cf441b8872067a20cc447033d105e220819e882715540cf440f8836067a1f2c419033d0f7e2ae819e87bb01e444543d9933e173a1e6c3cd286a0f421e6c7dd079a0afc189946718550f5606f88d90a261cd21e8c7dd05cd0afe519869f146604dc5779435157a0c4c57687dd0d6e4974472889705de2a8a151c7d306f904de3eb82bf07a21f4c0d283d511b2037c1be813700521ac423687e9136e284c1518d7b09da14342658a9887ab426c35b43d380ee02e209bc7d70b4604da1e8c7d70fa6168c15f81a507a20f3409bc9c7236a040c09b43d185061ada1e6c31319590afe3e9948d15d904ae09582be877b1b8c1a643ad8a5e53121b7c3df102107761b781dc8753136c0cf439f854e27ea1c0c4d7033d04de3ea87d300520df409b8379860e1a9a09bc7d50d6e152c01483810faa1adc3e98f6906fa16c446c80df06f20c4c09b8cad1cee2bb21bccf3906262bb218bcf2b1dd20384755430d826200641eb43018ed214ea17fc2cb03a10b9e4ec8307061e289a080c451033e040474a42d1892234e2155c5330f6909ee7768e491dde09de2288b2684df13440cf426b8b76393a134c5bb10dd09967a78e5701ca3bca12cce6f25da3e22065c0290195094648f8a38848f25ec4bb83591319090605383a2847313ec213933a844b0f9427783cc80073e047d98faf1ee6000c7aa420d8e8208942078e7883b33ec47d986e71f0107460a88352839b1144797819e83931a0c3ac41a39042067a0cdca7d06b229aa061c0c3209505d615683d6820340f421190428123024443740e782a20ebca73898b152e277a050c513069902464a480e10ea5023e229819e80e71e5c0a8834080af13640cf4001800200e4024805700e6021e14c8ad080e700a408081a30c49015e59989090dd623f2006c79716250006006870f00021f84043800d0e36015c24884d9033e) (ReplayFast.packedGroup 6 0x46c4b6403f8622002e1be806114a6295403b836914a2050419b854b265a239457a803f04822a240058627035a108c1ef87f50e5e214c081841f034a28bc1d180a706490906289806080170da45288141066e295403b800b014e0902005c36914a2050419b8a5500ee002c120c1f30512292a005c24102820cdc1b48a510a964cb446e8a5500c20df452982dd007e239457a88a900ee1d8c1b381a5025e292c1448a4715220f54005853b07be36241f4871b1d25002e0058d3086cf39940048479047e39aa120c141066e0da4528854b265a295403082dd11ca2bd446d90c30b1201dc1b383df083e06945178f39064a040c120441f94aa01dc1b48a5102820cdc2a5932d06fa294c4728af5083e292a01fc36914a2050419b854b265a236c861858914aa01dc030803f005a071c2898767151100fe030837d14a61d8c31383df007e36941ba8b0900fd00fe030862707be0da45288141066e152c99688e515ea295403b837d14a61d8c0d2812f007e2a445238a4a807f189c2008b07008200fc003853a8803189c5838b0500fe130c2bb837486d30da40a0833686d316ac2a58a5500ee0184200862726ae237447288df11522bd4430846d14963b341448a9106d2029443684a71d2911b605f846c894f1b8c14b86491136108439886f288032954030840108db3a04206c7db0149100605f8ae312890f362b88a0a86fb0c1c1858a5485bb01842898a890b560f9c4568ad91bf6211a0a0c7dd00c313ac1898060819b029c05a80af09ba4762030c06109d60c1c61d406188022ff420080cd066e1f8405280610fae32c2066c0cd08022afc27581411376326a12acb07089246320a0c141066e1f843eb80a500c20f320bcc3550a2905060668141213623744168029017e09542d581a509d60e8c081817900de03844158ecf159e1ac41be89b706260fd4653417989d6152c0bc42558b560694275854b00f24d5c46e882d00520e8c0818179827e0c4c08d8abe828316ac06681a5213600a446c80df09d616840bb814129e20c4c55f40cd84aa0b7423685a1022e0ecc07a83370a9647a405f814b0da200a41aa836902060f3498d84011946033402b8179121e329c1f39204879b13ac1898cb084ab045c1d980f5066e029484d88df10c2095216ec117076603d419b84eb05ba029436082992136237c43084e685bb13ac16e8117076603d43ea8c9d066e152c98d88e515ea47a405f859b166d0b7608b83b301ea0cdc275854b23d202fc99688e515ea166c27583131681095608b83b301ea13ac37186c10532139a0bcc029079905962ce811313150186275816500c20cdc2a5931b062613ec46c406180c213ac0bc8313193505e60bc8255119205942d580bd0d26165c2de826f1946201c5fe417989d60a6412a88c902ca16ac05e806102f2044c0878bfd12d60e440638ca301722c1c137806f063d09560b284eb0b5602f42c88693023609540bc8103233613ec41442558b5602f4253840d04a905960b28afa80c3059457d84eb0dc60b7418984cd05320182266c79d069901862d0811b13ee143403c871f19461334733802900c22582286c8c9070216f2200c31309d505e6275829902ca069416e8c9b0d26143437a84010c7e2ff44b58391018e328c0bc80b904de2c1c2dc806f033d1436275891309f7037c37e8bfc88030b7464d85910d2613ac0b2829923fa1afc20089a9094f029c5fe8391109e4ae2200cbfd06f6031c09c80b885bb05940d285a1023613ac14c840100f20c4c38f8ca3099a118c01491e3093e184416e86d1081b05045fe8391030d0b761f3807902060574027854f0812206416e80ed0f8224d2200c8c9070210340b1815d0802129c08984fa894f168424f8577242e129c3b5844f10ee14ea253d217081e0ab2200c40d02061b8c1fa804f07ee100427d84a70a5e0f941f08227055913ee3ce8eb6894f13ac14c85a102ca13a423389b509f6160c3c187930f860fcc346846701ba129c1188f1b17fa231c5fc44fb88ce26d427a83f301ba129c1188df687e70fcc26044e98ed62572200c76b003604c4207853b13fe1002206c5a10ed61e7443284e90bda00a44c5800713de05341fc802b082a1032275ca59062a2952274c3f527fd05963b586e305c605941d980f50be20cdc2a5931b11be218427382910532292a273c2e302ca0ecc07a833723d24e2435f86e30d861bc434684e590da097226fc463057d136e3f080a489b31c5c436440190da1002041c375010614ea1bec02906f9135e436800889a70da4052432581de4aec14b8a91014a111c19244d187be1fd2265c5a3034a1aa2263c1a5074511b68f4814b0f1a11b4368924727120b5412944bf8da20e8c25dc14b034912be1aa80a4881b103c29d43d5881a479c58343d18faa02921e6c3f500ae12821bec853240a1cbc1f387de86f300a42034337967a0c44527432588922c1c22642e787ca113216ccb07098d0a8e0a585a30e4504de58384c8814b04dc05283b305b1029609b814b05b2045c8f480a50b461e3492382a3097e370450b42a385ce04dc16c91e9014a1e34923938902960a8c19b832509c50cde09b82d923d20b9c052878d248e4e2435f80bf02960a8c35b8325066e32643fe8ca0866f04dc16c91e9014a1e342d1924702960b9c9c48325164a50a2192c2530da2))))) (q (q (q (ReplayFast.packedGroup 6 0x362427183df160e151a046c409006b0f940cf4031863221aa017c4e3000700c441d87b7006a000c01782091eaa3dcc0ff81e51f5e3d8c9d187771f66077c780403184123d5401888ef1f5500d600182091eaa07f4733400380063e0401a886c800708247aa80311f5600bc0de883b0f6e00d40528f730c2e0a1405d824d03b20a44046876f005205cc1238fa12a663ecc00185eb024e4f8cad08f631f1e0c64205408d84123d540188fab037a21043558035014a02347d786e91f6600bc7b986170b8a54ca0b9c2091eaa00c47d58605007a05cc30b408d83b208240178285049a02ec01a8f5500623eac302803d0c2e00a404681738f3a227a046c607069a3bc49998202806b08247aa80311f5600bc7b986e3006a00747c080bb037a20ec467808d1f5e1be47d9825f0ce61874366408d841200bc01a8173017500d638b803103ce08243718711006a1c1c7d98b9f1f5e08247aa80311f5600f40178f731ec649bc2f5883b23dd00c6104802f0062023426c81d381761264126408d806200bc104808d09b202ea046c031011a05ce38681f6811b00c45ab8e670c1600bc1048f551ee6185c0fb82451d9e02340708f0103a61ddc4c98f631076210419887b70d563ecc0b9831d2a6500c60fb8209005e0994084861100621cfc97183a282e7085c1b0866b0f3a1aca018c265041200bc0848faf006202940b98da504a6125c1fc850d069a0f7c3af826d05521f0c35d8761005e185c00581eb036a0f2a154c02f1ee6185c7d0835104ef0c74005426d881e0dd40cf4265806209147d880a51f5e1b947d99533005e3dcc30b8247870a0c74100c9df001505ce1048f550bf2185c324864502e6012c1228fb10052101c202861509f23ed43d082d322f505ce01782091eaa3dcc0848ecf0c2205cc2378af282e7101c02291a6806300bc1048931005e08243718faf1ee6012c1228fb10ce200c40b995c700b6017c7808f6324de0aa20b9c209048a3ec47d78f5503fe08247aa87071f66265c479883d2a8900c60178f730ce2012c1048f551f5e17e430b8e670062080419d8b5b02e621142378fb5120a474c494850b0c2a42ac28495070d52101c3ce82470796103c0cf420983ee08f4017861707460b2c0f582c70015079e7d78e6704ee3eaa017c02f046207da0e9c1e704023d8c3bb8fae805f00bc0e98209049f0a7c12b41d3845607da017c209005e0cd41158209005e0cd411880359f6202947678f55006a185c3838fb30cda05cc7da81d308de0b1449483a282e717fc3d093c302e500be05282091d9e185c0178f8126e63ec41158f550e0e3ecc33687171f5e093cac193710746211423782c5120a24a448687a11f69093e7d78f55013a49bc1008065277a399c06b90bf04d900be142802e841308bc0fbc02f1f01046e1488a48805f046c01781d9877e185a017c02f03b20d7400e8009016a02bc0148203014e2b0c55d90991eaa3ec447285ff15ea07dc18c8a45041203a405f80c70a86298a104c01d0c2e45d49bb41f7803a080c561802f001200a455d909911ca2bd446c80df010e076405d835d016a02bc053800b03ee3c040749389035a3ecc3bb8b871ec507de05f854314c643bc52241d9803a0024014802f0406029c34686bd03b2029414c829115862aec84c85891eaa3dcc46d88b10fca11fc22e845f26fa06f20ecc01d001200e435e80b5005e093c35281d90ffe254c27884132882091c086840f02262e943a484d5088a251c1ba876d0aa107667aa8fab0e121be40de86051f5e2cec7d9402f8012269c7d8802f0237189c8d3402f805e3ebc00e82030012185c0fb80af005225f40d78da3077e2aec56185892132236408d87ad0a863c045ab8a63117a3eac42c84710d560d6c8d883628237007400480290c2e06bc10183bf15762b0c84c88e515ea236c86181f70ce202bc4d3897d014e02fc49580e902361dfc2098acd14ba297c0ec8fb30e7204e412f91ed0fd5046e09c8f3d055a044c08d42038b2e23242de402f805e00240fbc2351ee500be00489a70c7e06b40178f63270218dc19b402f8ce200ba0f8c1d10646002a0f5cf7306463e3a00ec01d040600740fb81f11eb900760f5801d0c4e08242118f8083d7397400ec26506ce399c0f582090e121bfc1ae80bb00861834313807f087e10dc222801d00ba0f849f6853b0f8e1dac3b28141053a0b0a1b4d4e700150d9e38a820885371c5405241eb853607dc0f5882f1eb907ae0f581e51e9d0c969c484c085bb0dd4ae341f784124ecc1048631220a08243d681f70e2a09920fbc20903ee0b7419287ad1b361c546cc41f7841218c40fb8f4f03fa4edc72e4337a76e1eb2192c7770411099614b80a483ef08243bb8631276e07dc13242dda7660822136c26d04510a6e11a8008848346749f1420985ba09047c182090536397216ec5231eda3e0a14dca371ead09061028f57040607ac7348a371ec906b6434871d0149050614d834b0015046e207831e80c3111c052403f88820b9a005c03f00ee01841be8395001604bc3b1807907be47a491283b32702467c2bc8278801700fc03b8a6b02820cdc005909b11b2037c08d403f80c21f7401f411b8dfa2c2a01fc061081a0cdc1be803f072a002c14c81bb017e47a40058299066e426c4728af501de029c46e882d0a9600fc0d28a6b0746) (q (ReplayFast.packedGroup 6 0xd604280350a5201ac00481790d364e04044821b031e01940268a85079a1302032c06b0d3602248828065001200d40d883cb013e05941eb82db0b461df4107408980d61a6c0bc8085045a01ac0bc825d0c261a6c0048035036219ec4d4872b009a027c1d5406b810a269c0d6823500d64efc3ac826106ee0bac12381c880d702144d381ad046a1f2410d4035838a00d44d381ad010a08d49df81ad011201ac03481010362021c05281990a9a14ea0ccc2f705e6086a044c1b113320adc8f24085836201444ff861912a602144d38029035a22b42038637022651bc3a484130756067c340806b0795021630c89ff00a206c434d803500ca4e04042820905ca0f2c01b8453033100d60bc825d0c261a6c03281b1011201444a983d70226102401a9104811305e434d800902021d641308089000e26a411d822d845a1d64130837703920a7413b423b843607440c78ac7277a0bd43d1408986ee4e0403281b105960ab4044821b220a4ef4433863905ea09e4a8f81d100160c8c705823b1c0d086e1a582bd0015027e31b863b0362174c03282ad013e13040d6816702ba044c5db81990812485c10d81a101b9086e22987b10fb63bc20ccc1ad0eb20f7c46488ad06aa1ac41a6417982f21a6c02f93a1276608dc0d64179a7021e443bb81ac813b01f4005810f03660274096821b055901f6087809d025a01f418c814b0332059c08780fb013a14dc2998179117e203a0bcc09d0a66043c0a5819902ce1f044ba410f82f2043c07d809d26ba133c0d780cf126221b207dc0b704be0aa4498814b05660664154825f01f602dc04e85390a6e14cc29681af009a0e0c2be853906bd0ace07d82a904be027429c818b0c960d7a154c86d01f5097e05b817982c6120c0da814081f70274096814b01f6058c241959b033103ee05b8073013a04b408c824d009a05e427180fb0316002207dc0fb049905e605b824d04ba013404e812d0012062c38780fb80fe1a6a05bc09d025a0dac058c09d025a299405b80b1013a01cc0d980f5090614dc29680fb129a1c3c38a808f0fb2095a07dc14b0332059c0d98483013a04b4150810f02ea086c24e800a816f02c404e80730366120c07a812d09c60a8453291671d2902c6436809d025e1f6c1b24073813a04b409780fb0a6601cc0da80b703160ab41138c370161034610d800a80e7027429c85370a6614b40a582a90332058c15980d100e6013c2a38467044e097c0bc874b00ae0b16089840884bf027429685390552052c0cc816303420acc03985330a6e0344027854701620f9c0968103014a0b1424782a10ee2086c005849d01fa571c21382910532097c521920514810b1604e852d0a720aa40a5819902c6068415980730a6614dc068804f0a8e089c058868704ae0b1430c842108760b5434c81fa80e7052c1548199056603440d081630b42027409785390a6e14cc2968073044e4a5c90b87b10e1e0d3421087c10f2613cc22094a30c7901ce0a582a903320acc06881630b42027429984cf009a093412b880f00e60f62159c2a9029606640b182b310d9024624e8091062e0c746ed42c58b42027429c85370a6614b40a584a10a2a013c113834f0a8e203c0d781088567168404e85390a6e14cc296814b0e361c440bc84a1044e0d3c027880f0a8e06bc49842a9813a062c05b81b3028103f6811831b2069027657f95850226427c0b3816315fe052c08782a905661c6c38b82c500fa019c04e80fd059e0b4c0cf833580f20522169c34905a502760a589f105520acc57f909f02c6059c08982c50296027440786770a620d7a162c7170e221c6c0878931058a06bc165800b057a22b430c81790946119c204817500ce067c169c52b06bd0af63ac81c906ee0c7418d901920150ace84f82a90226058c0a582bd05a624c412e82c505961c3c37c870900b20edc00582b305f21fbc1ca83c706aa0e4c45681c885a70af40878aff0216427c06885af0552059c0b1814b013a01f403282d30df21c2435283550cfe38fc252835685a7095c991880f215e0b4a15ec10f15fe427c154811302c60ba412e82c50e1e1c24005805902f255343ac81c9063a0982154c10b021e044c84f816702c60dcc57f814b057a15e443680d10b5e0ba4126825d0f62184c154914083873af43bd81c2864b0e54183897a857b21b415e42d38a621f4215ec0a50216043c089909f02ce058c1b98aff029603442d782d3064a0cd4126809d1c7e0d3c15e80871bee0d5c38186b109e6040431582c6866b016405282cb264608dc0058087126e4012192c25d04ae027416a9323243642bc16342d382162bfc087909f01a216bc0b3816306e6052c27182d304ba095c04e93231372203a169c42109c6052c1a08487091e1ac4293852f09ea26e43a5808f058e048c12642c7895a0d32162c6dd12610b0e3448324855315f42bc8793069a0b1421082a905850b162bc85c90a2a013c30884f308120b94431803485870d341ef87be855310bc1f284c484c7261c00540fd813a03f42b5806504c6203a132c0870201097e1fa844c80c7018c06b422f8fe200aa104c8c90aa610220ffcf351e621b9479941fd80ae21b20fbc22f047a094a0f5c26f0005079e4648b07063d079602095c683bf0a641488a9483b34cfc1ba41738016024474e8d3b0646160c3448e88824f) (ReplayFast.packedGroup 6 0x47dd8fbf1eb20cec42288d1132e3f0438292f510da0962000c04b083610f421d81d7014200cc0bf807305a206940418001014a112438d80dd02d21e8402e8f848003012c20d843d0876075c050803302fe01cc16881a501061b8c0fd86e30bb617542e9891703b621b40438b030001020e0d2808304be0292041c4490e0a0374041425f8bb617542e986e303f6245c1ca830714b501ce01b80a104ae1c6c039420f834a26f20bfc61505a2097c039c0370142083a019c033014200dc0398037014200cc12f86150baa05fc35a83b1013a0b820bfc0370096075c050803304be18541ff82770892029c05f805707ce0a140758817103622c446f817f16d22d846f58b6e84ef176c0a58073015e06540b182e084db02ec19f86b484bf028401b82d100e71c6c12b403382960284025843b085e10f420d80a504be138c248848d090a05c43688073031e06343e587c904da00cc3728d571ae6038469f403380663562136cd431aee03846ad425f80960284217841b006e097c2ed861507fe07ec130826d0ebe151a136c0af041d09862ed84f70aee16bc15587c90991097e050803705a2083e43682568143012c21780370c22123c12f84490142052c13087ff292a083c4d483a31316168c0788b21058e26cc2644261829611242478611083613c42ce82608143184413682d10226097c30882d10096112424795c90f660282136c48f034a019603283a284d319e4a4b41778b3a06940bb4261a382450212fc48f0e1e138a072cf7d1cc6039477f422b81761ffc126420f8afe15c497182d1131503c630880f083af202c01b804b087a10ec106418989e24b8c0034111855614ec0c485828097044401b81d7041e253411582610b3a097c0a88269009607842ed86a50c2a02ec08986a9223e0b7c15d81a50a5a0cfc2d78afe84d300dc12b892d0c221c62130c037021e100c352825684bf08ac0eb803704be07842ea86a50d69097e11581d7006e1c3c12b422b8e36075a107c1d7006e1c6c1cc41e9813a06920ebc111006e362443683988223075c308848f080e100c2a985bb0221075e0eb88050c2a07842dd83a283c3012c1bc41d7806e50ec08781090b2e16ec04d89c70e2608a42ea8408821f012c0148404810710447818f0710e63c1202ec9d70f42039478240518892029201bc0371982014202cc3b10015014601b88ad0c320144203841313fe06bc5d28113059a0174041936b0b761cfc49d810d2a122cbc4d38235047a15fc005810f110a0162087c3e30f8a1a2a041c05d006e22b430c8051080e104c5d282cd0226254c4ff81af0ada020c087819f0a6e103c2b183d6821f01fc1a383748107017430c805112a600dc45684070826044c4ff8431035e020c29d830d06c9020e29c87e12a9d017601b88ad0c320144203841300ba27fc0d78ba51146052c0b28999081e02bc2a3812d0226254c35482cd01061f1c57f4083831e056c17c836480bb00dc456861900a2101c2098ba5059a27fc0d781a50e7e0434a208235047a002c0a0800326d60164563888480b327944df80e502d23bdc1918efa806f00dc087805900520e043588595065a35ec50089a280b300dc087838111960fd430c805104121f84107800b035e0f9c014811903ae016452f8a5b14c615143c381470fba078452e8a930a0620c461c405987ce06bc028820f001600dc08783f50052186410481d7023216541c087e1014a0a5c03b831503d201646bd851509461b4423282d5059613bc3c0875d08820eaa02cc0290c32014401b82090b2a083c00589ff035e08dc11f86a309de0174742869b00b20c8c4428e8d05960f5a02ec05113fe01fc02e808283d302940f08077052e28e41b68a9a83c3137c2318b07160a0fcc0f0819e83af075c18883130fba2e020ebc7e1014a0a6401481190702002c1ac831103d2075c1e0838b0fba0c4c53d41e9830229d20ebc8911cfe430c1ac87870052163c3d5868d1af61b4408185450a09043e01b87e10c320144204810f0a261142087c61900a2102408787510eaa00dc107800b0c4e075c0f480790fc202940438e9683d31f8405286270c9219145c08a5d005207a403c835904d1075e3f0886c821f18640288409287600de01481d70012014430c803705ca083c00589ff021d075e0288619006e0b94107800b13fe075c087c1a50a26052c20486d105aa01f40c6875f021d075e0288619006e0b94014823f0a2627f41d182d50381043e3c084310a7500de014825f006e08fc11580510c32254c4f1861900a2254c4ff81af05aa0b2c089840904c214546bd89b5044e05dc2328175034a103c087818d136601b419c819f0a561cb41d581d706c9098630c8051022610240fe40378052097c0288619001206940a580370da2102416a809d031e1a6c247805703f5097e313843d00a201fc4ff841706ea18640d7895304be128c23283e284bf06bc35183e2847710a428c842c845b1924821420f845a083c3cb80510c3227fc014895306e205444de8adb2646160c24295890d3508b63cb822b04370bfc1b8420f8f2e189c21e820f047a08fc1158d7b06a60b2c1b8420f8c4e10f4028807f13fe105c213826d0f2e27fc1b8815126461aec3e781ac833320fc74c4179875e002a04fc71b014902266d7800a810b09843ac406b8e1e0292032c1132929))) (q (ReplayFast.packedGroup 6 0x110c0524225844a002a0e8c1d10015039e073800a86fb0c6471f421f8632087a1bdc49500150de63718b2083f71b8c0fd437786320f1a146c6e30519055e0ab800a83f30c640fc41e38632078a1b9c319101d0dc618c851086db1b8c380436b86320dea1a1c3190685009e013800a81031b8c04042c98592002a1b3c9eb00150d8e37185e0825704ac00542a78dc60a9a1afc69d0015045608a800a86af1b8c1ce43558632250a1a9c5d900150d4622b80a4869f0eec005434d8b4e002a1a5c6e31ad90d26abd800a868f1b8c6cc42738dc609ca1a2c4fd00150d0637187ec867f1b8c360433b8a1e002a19cc5c300150cde4e3800a86630c641e4432d8dc6521a192c31927e10c6e18c9388862f1b8c8a0430d8dc6568217fc76100150be64d6800a85ef482400542f5a4720292179d50700150bc6562800a85db1b8ca5b42eb8dc63bc2172c92d00150b7e89c800a85b71b8ca4242d586321a22169c00b0dc61e6a168c6e3290108863718220858f510400542c5a6c6002a15ed43500150aee8da800a856f2eec00542b5933e002a159d17700150aa618c8910853b0f14005427f8f32002a13cc345001509de3cb800a84a71c5c05242298e0e029210cc705014907f637f80a483bf1be405241c38db602920dbc319045106c638680a4835f0d4c005415182a2002a09dc33f001504d615a800a81970c641da405785220a640ef88bb1459005e00b85bb002e1f8426b4017803206bc00b89b7047e002200bc0cb00ae005c09a81af097e06940ae809d031a06c420c8423003204ec1a687c70b8d06c63e180190276015c1a687c90f8e0b2c0d8852f068213920d8c3df0032023c29d82770c1a11049f641af826a06ba09dc2d50fbd04d609a84bf0196168400c81b1034a057404e81fd00ae029435886af0d4608dc118834d0f92231409d8dbb1b7a1ba46d841b18b42006413c41358b42006409a81a5136e271c04d8e3f036104d60db80cb00ae04d44368218826b05c425f809d1592052c0db8253002e032c2d0813504621f240e14135897e02740a585a1003204d494b85770762203a129c4bf0196112c2d080190d62094c09a837f0aee083c46280b684f326dc4e3809b1c7d07f609a83b10d11070e0db805704ae1abc351834d118a16141d9813b122212920d8c1b7035f086406581fc802f007c00b807f1422033c065801904f206bc0d88acf07be023c29b845503860c9213cca11019e2b3c3bd8ebc84ef11043bd838684d710e427740cb84d6032c26b426b819610840d2814b0da202740c787c30f92221a065c71b00320d5406589b7026a097434481a50762027212fc7470c4a1ba447b421d94c6276c56141ff84fe155a0f0c1510685075e1aa817683a700dc58641cf843a002a0d9c56f0aee127a0cdc8c9089d05de0bb84a0832f162ca1884b2831313bc3168660807f0f7c01f417f819e1684113817482ef00dc12b416180160f1c1cb819a827713d40e784411d7a0eaa032c04f0589009609d80290232029400c8025017e27b4032807902c221b474a41618c4e04ea012c0a5027600a408c8019006e05dc0b0801f0362009400b81b301ae571c78b8ec31e1a3cd478883311c9d05de308860b141e07fa0b0c029023200640b4806702c216e4389820880cf27b48d7852f00ce107406b83ab0f26089a0b4c5a100521a8c3dd41618052046406e8019027605a4022816082d3046406e8d7107c60b740b0c0791c9d04ee0148119014a006401b83f91192232c1fb889501ba21b40e98a0304ae0a8433f83e302763c7c79a826b0dd2109c798413b8032037409982a100ca260474a40658522077c14c8064826737dc6b880e31aa904c60f08176821b069400140f1888a0292072c4f107c62212064c5530349020e308860b035901a630884f10ffe0622032c0c91459012e03482f10265006600085bb00021f5c00c804b000209bc20d8597002a02741c08929009e052c08c809b085e00dc0398197237e13d473d401980ca05a4025841b0002165c04d826f07520e0421d842f006e039404180810952042416884f10031020e05280830822096406380c91529039609d80a480cb012c20d80010b2e026c1d4826f070210bc21e80372626075c71f8065049a08ac278817f0b02058488f87b301e21c04086813102960dec072413182624862072c0dd076a039212cca2d157225ac547417f89e22ca43f64065809600041c0806482d3012c20d80010b2e026c13783a9070210f401b817f2626075c0b48065848a01920ebc151138e1ffc2788daf0fd905a630880a50532002c71f824d045613c425b814b02c2037488f81690f660d642088ef882ff012c000859701360ea4052826f070210ec01b817f0277028c2558257027602040a887c113820b420bfc04b00020ea443640a186b216ca041c0dd093500662cb809b0bc2188425a87c909521f143e081090a76160c00c8647028101ce3e187c72b3217a42a34063a17e002a000c0010096106c21e842f07fa0fd401981130b3a13c4050803715fa3954031810d0aa204c4176876b0f71018e57e80af034a151c267876b02be069457e80af2946018c411899900da03544d64063901e202c05d405d899e018a019c73f09760592000c17f014225cc01981a500e60b44014817f0142075c025843b087a106c01b808313ba) (q (ReplayFast.packedGroup 6 0x603583d101060004032854b00ce16c446e82e1020604c2035c00d0a9601941e880670b6223740418001006e3a0c0358079038e20b445488db21862b2c04f81590616296c52f83e901020e820acc00d00ca2b2c03c8395150e0fa41d0888b040a3a4a098c00d00f220b42a580650a9e04fc08f8acb07d22a1a035c62701050006041813100f2136c313817102b2027c000806b111a3a0c0b4415982b205c619a808282b30f44041813105c601e426d80650a96019c2d888dd105a22a404f8001043201ac741816907d2222c74981591d6505a61e8806514e2290c52f82890331056e26d80bf01d2029c325803f135104c60068065081a044655b83151575020e088814b026247a48df815b0106070c3e0822903fa077c0b4825d06360cea0b4c00d135653dc0b58955176e14bc0cf4083801a0f44088813102b647a405f83b3013a045c2a5806500ce16c44728af5248e15f43c987951352095406680a729ee03ac3ac8285010657220adc3b3013a47a4028821917b6511492389a902b64892098c131081a0526032833d1451044626d81a50006014414d806b013e0864088413380ca28ac2768a7e8223136c0d2801d01ba03c47828f0904ce04447814131881a038a088cf070f4221ca078c0651245038e032830b061e2972030c3df00c21fd206cc07714b503361bf80f1075501961e880648163016406640a580322534209942080cb0194189840d06222e02032c30700ca0c441ca406580ca0c4c20680a524ba239444b83111636173415e40a589b60c445bc40918c4e47a44958b05079a09545ed408d8296058c2eb85e6811702bc2a384f7133102064bf806b0f423ac2005c4590015019e006858b0b1229b2032c3590579015e16781d0808b02f4515402d946a00a60068aab017a2892012ca8d1455005e10e8a5a801b009400b84af005200346bd84db034a1fa2012c017095e003401480a503a604246bd85a109a601941a889b5016215dc4624017801a021c014829f00ce000c1508e9502ee1a8c3578df703ee005c08c83bd00ae12fc31387c300820f7c0ec817e802f00340438029053e3b7c0338f1f0006022c01689ed002e410c2378081008a190c1f781a5004a40f2040ca73270d019e14f800d005a00a40bb86a30d5e033c040806500cd020603280dc805b0a7c01687c90052002402bc02903d212fa022c017001a08b2016c59501b20204098804500ae02440168209011a038c4028ba481c703642ca8131008a00b401480370632177414f8029101a0932048c057008a005c006875907ea023202bc045026203642ca8029005a00dc02783190b2a04c4022802d006e17740488087008a04c4014800d00ae0a8474a4091805220340844057805204c4006804504620b243e48090805b00a400b800d0942172424f81cd04f615fc07180e102e604040168231035d0116014800d0222011402b411181b200a400b800d022213c487b85530f8a04cc1fa84a105ce0a9a088c00d002e044406c802909420a9c31a839f06c6020435183e30b2a127c2bf81b30fd204ce2dc82dc822304c406c808106c61654014800d006e082420483190b7a10cc2ee86330f921f04088813302920c040ec8415287215820a4c00d010e0a7c6fb413382621654014800d08ce128c113857b194a08c40994111855604442338546826303640148130811b03640408029006e0c6400b800d04120232098c11901b9048e11780d681b31b7c14f800d00521654231849f006e1bec35780cf09e60f8427a81e1239501960a5817103ae1b4202bc04113dd005e00b829f00ad00fe0eb81a4802f005c30385a100ae07dc006802902d2033c1f1803f049a00dc1259217036617244f787e92396048c032869b03ae036201fc029019e005c2d08057007e003411b8131093e052401283cf0f820d0a0a4c189002e015c01f81f7077a1dec014800d037e0a840068148831300342d080290262127c1f380170d1a015c31f81f700de109c9ad823b1152245437686bf004a144c1de413185aa00fa091c5b90efe0ef2032c1d90559015e01f80570245005e006801680af00340d880570052042416a89b4807f019401f8123801a00a40524065807e094a02bc00d27d2074a01fc029053e07fc0c480650b420b940a88607001a033c126803f0b9209fc14e8279009e048c220809d004a04c4204403f83fe062412680d1019e019417f85a105ca05443518607001a083c0998adb0dee07bc0a8800d0b420b9417f80cf041e04cc56d82a102061a8c303821b0912089401f80570c4e3a5210dc1512565083e2d0800d03ae037423191cb097a0cba0ebc18f013906260068237006e172410d4065853e003403281b303fe181c043838106963f24006846f1fa2253c81e40658b420b940ff860703ee01941fa8eb7053e0934068804f0d46181c8b981890c62075c1b241ff801a0a7c0bb41f78fae167c00686b103fe07dc6bd898b094615dc0e98109041e231404e439f919211320ffc00d0d62005e0148176801b00a400b400b801a002a0ebc1ff001502960eb80a486331b8c1cf41978632065a0c4c6e30311058618c8160804b1b8c012439d8dc64bd210dc21b0015049e371812682e70c640b943998dc636221c3c6e309c10b0e18c82c287071b8c271402f8dc600ba12ac25501490e06371845086ff) (ReplayFast.packedGroup 6 0x2d405784dd01d5024605f819480cf0c1c03340838f1a168c3e9812f02960a548f483b305320c6c1968b2480c7054415b806303ae035404882de80cf019c0414001849e00020cbc25f000101a60cb8000801b003403442598002003412c40a181420002039c00d00e50cb6006839d00010c7e5e28000824f00040068126863356440004317801a0e64000430d800200341c34301800200341c1411b8002003408d42ff88b60002017c001001a00ba17cc00d08090bd6006831e84cb099400041e7801a079a178c001001a0de20fdc1fb00010a36000800d05190bb6006959885d70004006836c810f021c00042b1801a0ac2051c00d01450a9e153800084b7096c00042e7800200341ab42e5801a34220c1c18300010b8e5e8800085bb273400042db88560002169c00d12410b467408000859350c400042c78962000215ac00d0d710ab60068592854700344aa42a1868e000214fc29f00010a7600688f9000109ce1398000853723fc0004299801a0f0a14bc001001a0d02124c24900010a5619f80008527003419c42918b820002147c001001a0cb2145c001001a0c5a144c42500010a160069494830f061c000427f801a0c34000427b801a565213cc9af0001099e00682f884ab26440004253a5720002125c001001a0bb211dc001001a0baa117c807000108b6000800d05b508a600682d30001089e00682d1000102ce000800d0165088600682210001088e4b58000843b4a74000421ba8c6000210cc00d2851083e8fe800084130e6c0004205800200349c641ff801a26aa0fec6c7000107de14b800083df0a6400041e9852a00020f0c6e50001077e349800083a71a3c00041cd801a1fec00041c7801a2aea0e1c00d155d06fe006838c8367003455c41b1801a2b7a0d7c00d15b906660068c628313003455b417f801a2ad20bbc00d141105ce0068c5e82e300345554169801a281a0adc6ef000105663788000829319240004135877a0002099c00d14d904c60068b6082571b2400041118de60002083c28b00010416147800081e70a4400040f18dea0002074c00d17d1038e0068b10814b00345244083801a02941898082814b00340528313001a000414c8d071a1628f42a585b511b2037c0718adf0766027a071c00d0dfa3072052c31318c5027e04e82a281071f5c685406b801a2a72033c00d0fa60a4a030c00d0022221402d806080cb060415e406189e20c7a028c00d0a4e14b40d2814b078500ce0008ba50a261d541de400180ca136c03381a500021cbc030806b0a96020c49d857f0066029c2c5931b11b639fc3c387a50d1a1d243ab88e515ea000c00c80a5284201442948079013e03a41ae80bf0279020e03284db00ce06941634065801a018426d8067034a0004397806501062ae4518888d00060144078806700ca020c518806109b60694000872f10a6040c1d180a70a9601ac98d88e515ea3d6c531408380c2152c035931b11b2037c0328083028e13b4877878729e2030452180010e5e0184035858b0a964c6c46d8e7f0f4a169442388b30bfa19bc238836e81070034030854b00d64c6c46c80df00021cbc0328083070a15942d693f724da051433a80c7018a038c524806100021cbc42383db10a6136c03381a500ca2234001835b00a2220c506857481c701842a5806b2636236406f8083070a49b406380651485020e13b800d00c2152c041838d00ca0d9c521920b026a2a1a041c00d00c2136c03381a500021cbc032885302062cbc1b3813515960184000872f09b6019c0d2885302060e8c053888d00060144078812a80d7136c03381a500c2000439780650106426403588d911ba239400180df11722bd41e88a21144628ac5388853108e04144468103020e0fb402883a314fe04cc053947d257630e428d856724865014179838500e2051433686230a420ad423091788107003403283d114d901ae289808300c2136c03381a50006019403582f1004b009452640cd88264ffa041c0010a261d540794067881a01941e8808300c2019c85080e3029200043978847019a236c73f88530b0e04443c387a508f247a405f812b8272088a088c0e306760522079c06514de0c3c56040cd801a0194088409182562662033c06501220334030806509b6426c4728af5000200cc0898755014e019c05780b501e602940ac80ef050a0034053806500c2019c0ac84f12136239457a814b014627040ad81310a7a189c03f851708261f1c1ba4159801a0184032909b11b622c403c807708262aec549926127fd029600684db014904c613b87c3093903ce00684db006e508420980790c4e25340e34091801a0194088806509b6024401980cd95020c5452f4091801a0004032809100de01e403b8051160e0bd407991d30a121d240cf897b019903ce032844f0826297a048c061014e42644728af501de019404882a505122972048c0612132239457a80e9017e0c3c18a91e90729020e537831514b50186206806080d71d54000406180ca136c51283151585000603284db07a2000453b806b15062b0c03b808300c21dac1d991e9057a103404e8a2501221cdc7568803063a087c7454061801a020c000806509b62b0c03b806b15062aac0d2802d00c2189c4264083881a000403284db010328141878a2480d700342ce80f280030004035811305c1)))) (q (q (ReplayFast.packedGroup 6 0x1df4016888d068e29c2016c5ab034a016414982b3089a09ec19682aa80530d7c007c03f001e019c01480450a921e1499688db11ca430c57a806b00e2168c16282bb05ee029c081802d0e5e094c4fa8b23148501c602285ab026901ae02285ab026a00fc3468067008a152499688db116216ac1ae800f0f0a162401482c5014e269c1228481003a116404488371b2a03dc6d586032589011601f8067017a003a014c04500ce003c0148785005b16ac0324029805a00a2022c03f005200b42d580670a924cb446c80df001e1e1403a8045160e051c0be8bd529e20e1405f806b03f601c40db8685292d01c603a8141040e0b3c26583a3029a02d40f1406b8052003c033802d0f0a01145ea83850f1a01d40be86ad0d420df40a081b507d61b7c1818330805b003c0be87d7005900a601f8067001e53d401f800f02fa0d74012802880cf01ac007802902fa04c415e806680d7019c007804500d609bc03882bc80d7003c0be8067008a000c03987d7054a01ac15e80c701e643bc1cb8835010202e2039c079014a2972038c1870549019e01f8a29001e01140388a6f00ce077c03982a501e61a4416e8835010301bc4308b1f0c7e03c2039c00f145201e416e82a480e300fc00787d7005216241b18a28801f00fc022808100e628e40338a251432287450d814b0b461624031878d14520a9408f830b01e6152c84d809f11b6237447288df00b222c44168af510c202440c787c9075a160c22c808d24361a34078815908f612042fb81fd014e02ac054898b020603e48cd813f0ca201c4007408d807e01140398a390296020403385a31436289415280f3013e426c4728af50122063c46d90c30e5e02544c580a7189207cc12f80cd150204e44fa4073810201cc0468134812b025404e87c90f66168c0a58281031e0eb44628b16812b058c0c8409382960164131809d0d7a262a046c045011a018c187833c80c7020c031408d822e0c3c4e540818102011400a81190fae0684aba8103014e07ac089803f011a29bc54081df05f9023601f8079043a0c3c5434081947201ce18a8a62808b01cc0228259007e01140ef80810b5602f454d822f0549011601f8073025202042d5804514dd02163e682a280e702042cb814b002a04640d08047013a02143e1809321ae02342998537013201ca049c081002a027404287c90f8e068408c959d0126025406d88851b520204094801506f655d408181690f0e05c4095813282e300fc0ef82a5118e290a0b4ca7f02562932042c015013a0decaba8119008e06840a585970a4e14b42a988c921ae0c3417c94f70126042c1b987c30f920bb42ea85dd0bca44dc33295d504f20214191905920b6078482b41298fae02060b48129010105a601f81692132236445c82ff025228ec18782a482d304a4099ca8b061e2a6a094c135005e04a415e4131807e162412841298106069208ec317056d046e455803e81d3000c071c31716020c02052c1f70c4e0cd2047c19f0032023a035c03f053a077cad18a6e80cf0d745374065862e000a01fc03f00ca04cc3eb806502e2019c01f813302d201ac1d9811b013d01ae032817f00ca0d92033c06500d605c484d88d911ca037c57a806680d701940c44067814a01940d9803f026643bc1298151014e1f4c158811c80cb019c01fc03f00ca0c441ca8307007d019615e8065007e01ac07480e3034206c2074c7dd01c7038c01f83110261038e01f83590b160c44148838901c501ae01f81ef0301019601f812902e603a4032925d11ca225c15e82ef00d505ce01f806524ba236406f83110dfa038a074c03f00ca497446c80df060e04a40e186fd01d101960cc8173033200fc09481af026207a40324173807e0c1c0b941c7853e0022094c199038e15c42b7800306020c5c583879d026a0f7ca0d812d0252074c1d1809d0f92064c26441d393320a7c17541c7807e07bc0a586a9013a01641ac81bf853e18920ccc199037e000a0ccc7dd007e06640f7818103630c4c0d841bf807e00640e381bf03320d6415a8119002a027405381ef070a53fc4b3862507821cec11e889311d2206c62492a883331f7401f82bd06260c1c0cc41c78aa643dc00c9420807f00fc0c4c7dd0311061e0a38397030d00fe0c481c7007e074c185817e83a707dc0b88513037e42844728af505a201dc05f80ef23d2029c263403f82e2062428981bf2142236c861853f0b16040c01f850680ab1afc159403f82e206243af8513037e428446e882d0e5e162c02a803f02ef0f7c3c0403f82e2040c03c831723363ce4001811f036600fc8f4817e80ab144c0df8103240a428446f886111ba20b445488510e761ccc29f858b02ee18fc1ee92a9038e07dc1688077061603c416d820b00aa074c13e81d48313062418a81c686cb0c2c0e3425184a20a921b1d479054904de0ef909911be21840ac86bf11b6430c45885912832120448080bf08b204da1aec79d02690d6e1bb8357861628ea145c15d02ce0a2a1a8cb0704de0e7a1a5d1c31e8d0d1e0ef82c0819b0c5c00c80cc868309bc2fa431b862e0c6a19fc60f03990cee583839e867318440e641e784de079a19ac29f1d290cbe45a878e86370c0400c8b0703450ade58383008123052c2d1828100ea1aa40538047012203aa14ac6bf02b1097e3e482d8849f052c03e898b014e) (q (ReplayFast.packedGroup 6 0x2c1d980128017003c3e9800f0fba021c01f80230052005c31f800a802f008c014801b002e012401c8027834a002200bc017004600a400d8001004e058200bc0230052006c000887b004e005a014c03f0b12006c00081df053a247c5264027807e008c2c4800f00261d8c16483df004e37c481c823b00e6077411c40278046006c009803f00020c842c4854b265a009446d8e7f0f52003a011c03f0036003c009876300020d5453b8ac304e6077c81c807300ce181c2499036803700fc17580130002003c09780f5010e2bfc05f801b14ee2b0c0ef85910f0e01dc076881715ea39fc48e87a501e21cbc31f814909a1006e01f8013025e2bfc05f82eb01ea021c04e800f0ec60004a0c80a70062001c01b80e300e601aa009c001001e009c01687dd0ebe00a43e9803500ce089c14786070c22504c02b8045049a0dc400d80130046575402a809d010e01fc4ea831b01f901560228009001e00b43ee88f112b50116007802d0fba256c00080290fa60bac04386c3066223c47be403584ae02ec04b8370805300b400787dd0ebe009c00080cb010e00a41758055006a095c05d90451bf2025c05a8126806b000400787dd004e00d412682f106fa181c308801b002601fc18d8264806b0bac00080cb010e00b400787dd12b6029c05780b5006a150c05f817a806b00fc35e868d005a003c3ee895b2132237c4308070805b0004007802d01961d7c3ee8087006a3fa46e18317023a0c0407187d30f920f7c27f818d05d6151c05a8008806b009c000800f0552076c05d87d3047500b60138001001e00b415481db0176174c033402d810e003c3af802700021f8c7f28331063a02747ef821f214e07e2013c03f0002003c0138045006a1f4c03a82e703be29340168a5a80eb009c022800f0ebe00d43e98073010e3fb2039c613045900d60078027008a1d7c3ee803500120004065818d010e3fa46e180e280cf1d7c0394045806a0024022800f00ae1f743af895b2142237c43080670d1a08dc309807100e71f4c11640718002032c0c7808702b201c41ab8a4480e309c413e8f1280cf00fc00787dd12b6011402b90a111be21844728af511b2037c01a8009006e000412e87d300aa01240388067072a296c1c992690f0e096c531872f0296021c6fc8e332072059c462407186b60002033c10702b203c413e81f505c500d600780350fa61f7402a803512b6011402b90a111be218404389a7046a009c803815901e209c431f83a51489015e5218a5f03962a1a02ac03f03be0b9c52681cb14b50116289800e806b021c4d38235004e00dc00787d30fba144c01f80011fce3f7c7f68dc50fc60cac19481df08e229c408d8a76805b041c1c98fe4804f003c9f093b5006a1f7418d4001807e003c0008513005209dc3ee82bd14ee2a0c0ef829f12b609cc0138009005a00dc0e2804527c2076c9da82750476030c0d140459fda3f9c6e18237051607447a082cd1bc500b6013800f0fba00041398ac3057a256c14f802905e2095c2e986070c22076c1198fe723563f0a013c03f001e1f740008273057a256c14f8a41005229dc0ef85131506009c1ef8045016600b2022cdf929463fb2016c03f001e144c3ee80011506290414f802704e62b0c15e895b005229dc0ef811502a200b43bd843908824f8417082251fda370c0b79136805b1dcc1064027807e0fa408780f3062e40f2000c2bd000216ac02a8093034a00040138029008a09fc007802d0b56000c18b83df0381015601380290002011413f800f0ebe00b42d5856f02ce070429680e8808b0004013800f0ebe19e415980450ade059c2d5800f005e000c08e80e319e2525a022c001004e0544007875f0cf20acc89b8045048a058c0438d9a808b16ac0d28336805b09dc19f81cf00ad00a63e9800e804f003c3e98001001e16ac013833f04fe2efc01686bd04c608043e48067010e00a2016c03f0002003c3af868d0b560e8c84c88df10c2021c0d2805502b1009e01f8001001e1d7c33c82b306d2426446c80df005a021c013402d949a2b043488a2a804f16ac000800f0ebe19e4159802704ee054433e89c10053069401f80010b560e8c00180a7048a0c040228137032d009e01f80010d1a18fc043800b81e2526c48d40018002071c0a8800100161aa42ce80a700520114033803f2132236c45881df058211fc2808f3e801700fc08a8277014e00040148589008e05bc013909911b623944588af5005a094c52681df001500b601f80a714560a74005c31f1b4e11642f34001807e00a4000802d149a03cc06c81f2800300fc000800b0b5600a413b909911be21844728af5001e00b452680f300e20c5c14f825d01a201cc18d863f088210e43bd811106a61afc5dc813b095901ce079811500de010c0768255017e055c5154071949a03cc14f806b807e5154822402d807e003c2d5875f2132237c4308087041e1afc15981a48003002c01b8000801700fc014909911b622c4053800b07ce11fc0ef8066801700fc0b1816b014e00a484c88db1162162400793fd005a01140058067807e029c08a909911ca2bd42c48a4d04a603cc0588a2a801700fc0b180a703be0c7c056800a808b00fc007875f2132237c43088e515ea29c4521825301e628c402a820e805b00fc0b58163001e4ff4053875f2132236c0a8872f0ef6) (ReplayFast.packedGroup 6 0x4014010911911c5008600081ab0b52051c1958021115e03140608831278e39dc42b81210ff1007e000803f002e003400181ef047e269c11b80370f1e37d481e8edf200a02a423b8473003e26a400d802307160cac46a4023807e001401b903d04220b3442b95a320922494300834b0e85008600085a9028e453419594dc803f00040f78017047e37dc309800305161e3411f82370596006e00081ef200a1e3c0f89022802f0a7c00280010036000c0f7817d0f1e37dc7e88017000207bc6fb8611003e1af4178802102ba059414240218b4626a41a182de803f1844115824d0b3a03240b1815f0f4e1ecc14b401b800a000401f800d03de16a414f878f207a3f441ed8605034e00f400d801f200a093405388ef1076210442187b70d5622841b0838b028e0cac45380c10a3e0854090845d1cee20c441a9443103631241f8401f800200140f78fd10f1e2cac000803f000a07bc35e8edf08e611dc33f8fd1007a069c30283db1bea1e3c2d48147006223bc78f883b1082147c89681211cee20c406f88af11b20c9c3c4878b212e408c2e880bd0c361cf4824860f12b1006e002800103de0a7c7e88df70f1e000c00bc257208a02ec057816302be05ac7a388d710821aac1b983608027189c16c400d800207bc1c883a7001a004c00b801b053e000400281ef0f1e40f45958fd080370a7c00080170722000c0f7817d206a40f41ed801b1dbe31cc0578163134e365c11a81450286035c7a390451fd24014029803b0352150200dc03f000207bc81e83db002e031c1c880a9015601ac11b90050356006c41a8c61030a050c092880110b6085c3358673051a411c0ff8088803700fc00081ef00d608dc802903d08f2206c430951b00de040431f82a102b609c47f44017800200fc0638391000607bc0a390ef18e620d4053881b10c2546c0378017020200c481e806b0c7e0a8411b847902b63fa41389004802f00fc00081ef1366072483e863f08f203c2006c001006e0e44001817d001a051c8778c73106a029c4308013006226cc00b801b003e04241618535043d007e43c868d0462184480a832320a606d400f85e50d420fcc29a822c803f00040f7829507d5006e3c6879505d20ce408440178afa11ac23482d503fe035c08487d1003e1b2a009c001018e07bc007c29f1e3d003601f8005000205f40018391018e07bc1d3800d034a16ac3ee80bd0fae2022006c27702a20da40bc8f2b0432165c0d24005800200fc3ce81df00260014082829f0b2e00340a8800f003241146fb8228801f00fc000800d02a2004c2cb8005053e04140ef879d002e41146fb913704fe003c1a883190042006a007c03f00020a7c00b8005020a1e740ef90450026165c00681511bee44dc13f81010476003c06e82a71e3e411c9ac82bd2791005e01f8001001a004c0028223001e005c06e80230fba0af457083091561008e000829f000a172c0094017802609bc2dd80168037003400d4017807e000400681510026165c14f8005020a077c3ce83371f0a366c35e913704fe379400b80130b2e00341798337053e001400794b903ca017c77a401b8002004c3ee800f057a0c1c55940178f920802006c001007e00141ac878707120922002c001007e004c0ef800503de0a7ca2b4005807e00043ce823b0026003c0028205054e183c30886070fba500400b800d04de0a24552830705360af45f6400d80261f74a008017001a0cea00bc03f002616ac0078a9f017a308a006c03f0002004c3ee800f07d20a244af8aa506b21f2415e838f20f9001614f8001007e004c00681ef0b2e001430386110c26176c725835902a21fcc00d883b0f6e008c9f180170d7a16ec76f90431fa20404055802501a205d2012c05300be05b47f44023802616ec823401b802616ec81e88ef1fa1005e3cf8012801b000400980050c22184c3ce81ef001a088435e8e51003a3dfc7b58f871e9e0d6412081bc801b004c2cb864b002e0cda002c0010f3a073433e867f0cf619ac00981ef0b2e005c0a89137000a084c42b9107003600347128df7047e23bc17d401b8002004c2cb879d039a054489b81ef0cfa19ec00c829f284e16ec4778337016636c200bc03f000207bc007835904120dac24540138002004c00781ef034a06fa009c00106ba004c00181ef06b2005c14f8d9b0ebe038c08a8277000200740f78359001e1e743898009015e02cc35e805d1e9e07447b58ef9009621547ae4017807e000400981ef03be0a7c7c24013834a003e01f8001001e0004009879d0296165c0d08015023207bc04d8003013a02d405982210d7a18946cd80190b6e3d3c175801d1ed60d647bf803d0372065426783490f9220ec1218f870bd63d72009c03f0002004c1ae879d0ebe077c0f7801706b2082449f893d12822074430889702b20f0435f838500fa12b414781ed0ae6093a00bc00103de052c3ce8013044e08ec1ae875f00b2098c1a2828f0496181c0e0832f062e0f7a009c03f0002003e0ef8049014201641dc8001007e07bc0ef829f2071000614f800080171f2404e4001810e003c3e9803f0016000400b80250016003c000801700261d8c3c380230036426a011c03f03be0004007806907bd006e01f81df0b12236c46f8e7f10c21e940c18c948017003c00580170fba28d41398ac314820e1406383d2802f))) (q (ReplayFast.packedGroup 6 0x1c2cb8005000200c4004801d0342005408c809b0006008c4a5830c8013001c00285ab007e1f740144007800a0004043831700f2043400381bb017e00e48f48024800f009c002c007000a0684000831700160b1c03c80a500650016003814b1276003400380010012000c18680150232011c0a58017000a042c3b18154801b001c0008009002a0464053810301e60114554400980ca0002003c0f30002001c18b800b01ba013c0074007800201e40048255000d002640a80df00a2001e01d87dd003d000600080070fba00ec014400780021f744648597000e00240d080150232026c04e87c90f8e00ec0208035004604ac06d8da91109002600087dd000e013c01d8007003e00d402892410095000614f8001000e00ba000c001000e021c1808df7026a1dbc00480110f86004c126801b006e184c81e828b1e8e0b340064013826a0f7c33f827f067e0702008c087000e0c0409a876f0ebe08b414780730c224124126903d009a043405b8f46801337dc3c786bd057240143e18247206900060038087060237dc09a8009015e00440518b130f860002008c00902c63d1c3b78df70f1e00dc11a903d200a091c81a8085035a1dec006c04d2091002612b80370041001e005826f0012001c09a800d0ebe0a3c0bb4007800e0036005826f0022003458381350f921d7c1ef801309920eb4331818d2835004e0a5800b031e064c14384b8800f00440068b07013a001c0068011013a26a40a58009160e0674853852d025a023c009834d053e010a009c01102960674097800d001600640438013005a0a7c81c8edd009240ca000c32f0001014e141800080a31bf40004005800a01ea027c0050821013600289f8807f02f401f404b843600fa024c479007d01161f4803e80830014530403d8622000201dc313000100e61838000806b00146864033800a2db2018c005138500b61c4800080570e440004029800a30ba013c005185100960028bee803f0014578401d800a2a9a009c00500020c1c5f74011801a002c13781a5055e002c004826f00220c6c00681a5074601043af83df13010046005826f02690036004800b04de029c0088135063601bc0064011801609bc09a80af053e0bac05a84cf0012002c137831b07be2c1ca0d84f50aee315c130813c801b00fc002800103de00940f980ef1852255c40a4009853e0004005826f086a003400981ef160e00442b48d4d001204d4a0d818d07723b72008c0af05d600340058423160e007c008812d01aa01b40118029003a009a014cb070016108c00680d5025a01b4175860d054213d42bb813c804f0bac006851701761fdc16b401f816a0034175800b160e09bc21a8013003e02fc011814b0056133c28b808b0a8613dc0a992dd02d64324394827f060a09b2011c04702c6150a00fc001007e00140f79419060e31c405a84e880270034005843504de2c1c053829f002603540698023019e007c12b4023814e033c30382f1003f04d43bc8007009a048a009c001007e0a7c009800b087607bc5838f1d08f200747904013814e00340058435084609bc58380bf01c21364009401d84d209fa009c00103de20ac4608d31026a506c0c683b91d210036006800b04de0a7c013400d853e0014053800b04de00345f18024801b029c31f800d007e0004002800b03de09bc35f81111236227440e9099245230a2006c00d001610d41378b07075a525c0098001007e00140f780a72832031c58e81a50039004e00282eb015e02d41728b7b04d60ccc00e400d800200fc00280a7001607bc13780bf065a03aca0c881515d6037caa0914d06d231c2005c005001a007c583800b0026043410188c902c602d40148969005a00c4011911f12560bd2018c02d0026007c086800b29722c7a016c001007e0014009800d005225a4005801f021a080c0b188c9014e2c1c0f782d9057e1afc2bb845908d200b458f839f00de0f9c01b80ef102e22c423e858d15ce0fec1f181d9055a266407f82d6805b0014000800d002600a400580a703de18fc088891b103a2f8c077402980261f5c08640238002182400f8013021a07bc31f800b014e02fc0758af5123a044435f85f508d202bc05a88c92972079c07280d68027002c01180010026007c58381ef002a000c0c5829f1bee00a400080130006063c0f7829f1bee002c05a80d5005a15f42348031069e0d32018c0010026000c0c781ef053e40d43c783252ac500b63c68b128027002c05a814b003e0afc2b880130d5215f42bb82d91bba002c583802d053201440198b0f05e900b600f825e8027008c005c013003e2c1c00582d90bea001c0eb86628017004c00f8b07005a0afc00583cc805b002c003c1190296001c1d1898b0316168c014c13507be506a009c01f021a165c00983cd13160afc0a780d7003e004c1e682bf021a0d044648b070f8a0182009c01f021a2324583802d002200a4008810d003e232402d84010f8a004a016c01f160e000c0d2802d0082013c0cd402d803e000c0d288c9160e01fc014c11305e900960008005007e07bc0f98aea8047058c001401f800207bc31380790669005e00280010626344a006c00103de000c00b801f001a058c01b829f004301ac76f400d803e005c006829f000200fc00281ef0f1e37d48228f47006e01ac81e8edf07b611c423a803b046a) (q (ReplayFast.packedGroup 2 0xec01e8a7a800b00f401c83948007000c002803917d5001600080030fa60af40418c27007e2a82001c03b000200e43e98c6f0002000c3e98a570b46021c3c6919f000a020c031826701f6039c1808df6800b04340d28ae9065a00aca7940038002000c1d987d3007a0b4a001c001007200ec3e98c6e8003) (ReplayFast.packedGroup 0 0xc3eb80008007000400180050012020c3e9800680130af4002400780a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39443 : (runProg 6 (evenMask 217) (s39443,get4 s39443 0) p39443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6355 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h28 h40 h64 h76 h78 h84 h87 h90 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s39443 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,(R Z7554 u40 40),(R u1 Z3 1)⟩,⟨Z1005,Z4554,Z1005,Z1005⟩,⟨Z1774,(R Z5542 u87 87),Z1774,Z1774⟩,⟨(R u49 Z2530 49),Z6502,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3599,(R Z7805 u40 40),(R (R Z189 u72 72) u76 76)⟩,⟨Z1171,(R Z5210 u22 22),Z1171,Z1171⟩,⟨(R Z1967 u40 40),Z5712,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u113 Z2718 113),Z6801,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z455,Z3814,Z455,Z455⟩,⟨(R Z1411 u92 92),(R (R Z5322 u22 22) u84 84),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2175,Z5824,Z2175,Z2175⟩,⟨Z2872,(R (R Z7062 u16 16) u40 40),Z2872,Z2872⟩⟩,⟨⟨(R Z747 u16 16),(R Z4284 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z5415 u84 84),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u109 Z2327 109),Z6186,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3102 u92 92),(R (R Z7337 u16 16) u40 40),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3405,Z7635,(R u65 Z27 65)⟩,⟨(R Z1089 u87 87),Z4581,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1837,(R Z5570 u87 87),Z1837,Z1837⟩,⟨(R u49 Z2586 49),Z6618,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3639,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(R Z5230 u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨Z1992,Z5734,Z1992,Z1992⟩,⟨Z2769,(R Z6850 u40 40),Z2769,Z2769⟩⟩,⟨⟨(R u43 Z525 43),Z3842,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1470,(R Z5353 u84 84),Z1470,Z1470⟩,⟨(R u43 Z2222 43),Z5943,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u49 Z2902 49),Z7114,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4352 u22 22),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1599,(R Z5448 u22 22),Z1599,Z1599⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6262 u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3176,(R (R Z7371 u16 16) u40 40),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3493,Z7671,(R u65 Z63 65)⟩,⟨Z1135,Z4644,Z1135,Z1135⟩,⟨Z1878,Z5664,Z1878,Z1878⟩,⟨Z2633,Z6694,Z2633,Z2633⟩⟩,⟨⟨(R u8 Z302 8),Z3688,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1293,Z5268,Z1293,Z1293⟩,⟨(R Z2043 u111 111),Z5762,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2790,Z6892,Z2790,Z2790⟩⟩,⟨⟨Z618,Z3879,Z618,Z618⟩,⟨Z1504,(R Z5370 u84 84),Z1504,Z1504⟩,⟨(R u43 Z2244 43),Z6014,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2971 u26 26),Z7203,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4412 u87 87),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5481 u22 22),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2491 49),Z6350,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u128 (R u127 Z3239 127) 128),(R Z7395 u16 16),(R u128 (R u127 Z3239 127) 128),(R u128 (R u127 Z3239 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3540,Z7773,(R u65 Z118 65)⟩,⟨Z1153,Z4722,Z1153,Z1153⟩,⟨Z1913,Z5683,Z1913,Z1913⟩,⟨(R Z2676 u84 84),(R Z6770 u16 16),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u8 Z354 8),Z3762,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R u90 Z1359 90) u92 92),Z5295,(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨(R Z2098 u72 72),Z5784,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R Z2836 u87 87),Z6984,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u78 Z702 78),Z4240,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z5392 u84 84),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2299 45),Z6110,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3033 107),(R Z7312 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z988 u87 87),Z4517,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5506 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),Z6422,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u128 (R u127 Z3298 127) 128),Z7492,(R u128 (R u127 Z3298 127) 128),(R u128 (R u127 Z3298 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3341,Z7576,(R u1 Z9 1)⟩,⟨(R u28 Z1009 28),Z4559,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1781,(R Z5546 u87 87),Z1781,Z1781⟩,⟨(R u113 Z2550 113),Z6518,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z194,Z3608,(R Z7833 u40 40),Z194⟩,⟨(R u8 Z1207 8),(R Z5214 u22 22),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1975,Z5718,Z1975,Z1975⟩,⟨(R u113 Z2726 113),(R Z6812 u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3820,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u28 Z1420 28),(R (R Z5328 u84 84) u87 87),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨Z2195,Z5830,Z2195,Z2195⟩,⟨(R u128 Z2877 128),(R Z7066 u16 16),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z751,(R Z4302 u84 84),Z751,Z751⟩,⟨Z1574,(R (R Z5422 u22 22) u87 87),Z1574,Z1574⟩,⟨(R u45 Z2331 45),Z6206,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 Z3124 45),(R Z7341 u16 16),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3432,(R Z7654 u40 40),(R u65 Z32 65)⟩,⟨(R Z1094 u87 87),Z4600,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1860 u40 40),(R Z5579 u87 87),(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨(R u49 Z2591 49),Z6637,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z251 8),Z3654,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1254,Z5247,Z1254,Z1254⟩,⟨Z1996,Z5741,Z1996,Z1996⟩,⟨Z2776,Z6854,Z2776,Z2776⟩⟩,⟨⟨(R u107 Z551 107),Z3849,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1474,(R Z5357 u84 84),Z1474,Z1474⟩,⟨(R u107 Z2228 107),(R Z5966 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2934 113),Z7142,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4359 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u127 Z1605 127),(R Z5452 u22 22),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6282 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3181 u64 64),(R Z7375 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3500,(R Z7676 u40 40),(R u65 Z67 65)⟩,⟨Z1139,Z4664,Z1139,Z1139⟩,⟨Z1882,Z5668,Z1882,Z1882⟩,⟨Z2647,(R Z6725 u40 40),Z2647,Z2647⟩⟩,⟨⟨(R u8 Z309 8),Z3716,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 Z1340 90),Z5272,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R Z2048 u111 111),Z5766,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2797,(R Z6921 u16 16),Z2797,Z2797⟩⟩,⟨⟨(R u45 Z637 45),(R Z4192 u84 84),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1510,(R Z5375 u84 84),Z1510,Z1510⟩,⟨(R u43 Z2248 43),Z6046,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u90 Z2982 90),Z7234,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z936,Z4472,Z936,Z936⟩,⟨Z1659,(R Z5485 u22 22),Z1659,Z1659⟩,⟨(R u49 Z2496 49),Z6366,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u128 (R u127 Z3246 127) 128),(R Z7405 u40 40),(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3553,Z7780,(R u65 Z128 65)⟩,⟨Z1157,(R Z5196 u84 84),Z1157,Z1157⟩,⟨(R u109 Z1930 109),Z5694,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2680 u84 84),(R Z6774 u16 16),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3767,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u28 Z1365 28),Z5304,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2102,Z5796,Z2102,Z2102⟩,⟨Z2847,(R Z7010 u40 40),Z2847,Z2847⟩⟩,⟨⟨(R u78 Z711 78),Z4246,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u78 Z1548 78),(R Z5398 u84 84),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2310 45),Z6126,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7317 u16 16),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨Z993,Z4527,Z993,Z993⟩,⟨Z1742,(R Z5524 u87 87),Z1742,Z1742⟩,⟨(R u113 Z2517 113),Z6438,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u128 Z3303 128),(R Z7506 u40 40),(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,Z7601,(R u65 Z19 65)⟩,⟨(R Z1063 u22 22),Z4568,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u43 Z1801 43),(R Z5552 u87 87),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2554 113),Z6574,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3615,Z7849,(R u1 Z213 1)⟩,⟨(R u8 Z1211 8),(R Z5219 u22 22),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1982,Z5722,Z1982,Z1982⟩,⟨Z2745,Z6821,Z2745,Z2745⟩⟩,⟨⟨(R u78 Z503 78),Z3825,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R (R Z5332 u84 84) u87 87),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨Z2203,Z5858,Z2203,Z2203⟩,⟨(R u128 Z2881 128),(R Z7089 u40 40),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z764,(R (R Z4313 u22 22) u87 87),Z764,Z764⟩,⟨Z1580,(R (R Z5426 u22 22) u87 87),Z1580,Z1580⟩,⟨(R u45 Z2337 45),Z6222,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3141 109),(R Z7362 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,Z7658,(R u1 Z38 1)⟩,⟨Z1125,Z4616,Z1125,Z1125⟩,⟨Z1866,Z5653,Z1866,Z1866⟩,⟨(R u113 Z2605 113),(R Z6658 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3670,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1278 u26 26),Z5251,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2021 u40 40),Z5750,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2780,Z6865,Z2780,Z2780⟩⟩,⟨⟨(R u107 Z558 107),Z3861,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1484,(R Z5361 u84 84),Z1484,Z1484⟩,⟨(R u107 Z2233 107),Z5982,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2947,(R Z7158 u40 40),Z2947,Z2947⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4384 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 Z1614 127),(R Z5460 u22 22),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6302,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u128 Z3186 128),(R (R Z7384 u16 16) u40 40),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3510,Z7701,(R u65 Z71 65)⟩,⟨Z1144,Z4684,Z1144,Z1144⟩,⟨Z1886,Z5673,Z1886,Z1886⟩,⟨Z2652,Z6746,Z2652,Z2652⟩⟩,⟨⟨Z320,Z3733,Z320,Z320⟩,⟨(R u90 Z1350 90),Z5278,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2080,Z5774,Z2080,Z2080⟩,⟨(R Z2813 u63 63),(R Z6928 u16 16),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4208,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1516,(R Z5379 u84 84),Z1516,Z1516⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6066,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R u90 Z2988 90),(R Z7298 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z959,Z4484,Z959,Z959⟩,⟨(R u128 Z1666 128),(R Z5495 u22 22),(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R u49 Z2505 49),Z6382,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7428 u40 40),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3560,(R Z7785 u40 40),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1161,(R Z5200 u84 84),Z1161,Z1161⟩,⟨Z1949,Z5700,Z1949,Z1949⟩,⟨(R u49 Z2688 49),Z6779,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z406,Z3793,Z406,Z406⟩,⟨Z1400,Z5310,Z1400,Z1400⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5802,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2864 u40 40) u64 64),Z7032,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z718 78),(R (R Z4260 u84 84) u87 87),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u78 Z1553 78),(R Z5404 u84 84),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2315 109),(R Z6146 u40 40),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u28 Z3067 28),(R Z7324 u16 16),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R u28 Z997 28),Z4536,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1755,(R Z5532 u87 87),Z1755,Z1755⟩,⟨Z2522,Z6462,Z2522,Z2522⟩,⟨(R u128 Z3316 128),Z7531,(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3394,(R Z7612 u40 40),(R u65 Z23 65)⟩,⟨Z1068,Z4577,Z1068,Z1068⟩,⟨(R u107 Z1818 107),(R Z5560 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),Z6590,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3620,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u8 Z1221 8),(R Z5225 u87 87),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1988,Z5728,Z1988,Z1988⟩,⟨(R Z2759 u22 22),Z6825,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z3830,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1466,(R (R Z5336 u84 84) u87 87),Z1466,Z1466⟩,⟨(R u43 Z2212 43),Z5866,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2885,Z7109,Z2885,Z2885⟩⟩,⟨⟨(R Z774 u111 111),(R Z4324 u22 22),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1589,(R Z5443 u22 22),Z1589,Z1589⟩,⟨(R u109 Z2360 109),(R Z6242 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3150 109),(R Z7366 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3467,Z7663,(R u1 Z43 1)⟩,⟨Z1131,Z4632,Z1131,Z1131⟩,⟨Z1874,Z5658,Z1874,Z1874⟩,⟨(R u113 Z2616 113),Z6678,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z292,Z3680,Z292,Z292⟩,⟨(R u90 Z1284 90),Z5259,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2029,Z5756,Z2029,Z2029⟩,⟨Z2784,(R Z6871 u40 40),Z2784,Z2784⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z3874,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1493,(R Z5366 u84 84),Z1493,Z1493⟩,⟨(R u107 Z2240 107),(R Z6005 u40 40),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2960,Z7165,Z2960,Z2960⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z4400 u87 87),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u28 Z1626 28),(R Z5469 u22 22),(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u128 Z2480 128),(R Z6326 u40 40),(R u128 Z2480 128),(R u128 Z2480 128)⟩,⟨(R u128 Z3199 128),(R Z7389 u16 16),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3522,(R Z7719 u40 40),(R u1 Z100 1)⟩,⟨Z1149,Z4700,Z1149,Z1149⟩,⟨Z1890,Z5677,Z1890,Z1890⟩,⟨Z2666,(R Z6765 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R Z348 u72 72),Z3758,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R u90 Z1355 90) u92 92),Z5283,(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨Z2087,Z5779,Z2087,Z2087⟩,⟨Z2819,(R Z6965 u40 40),Z2819,Z2819⟩⟩,⟨⟨(R u109 Z663 109),Z4224,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1523,(R Z5386 u84 84),Z1523,Z1523⟩,⟨(R u107 Z2273 107),Z6086,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2993,(R Z7305 u16 16),Z2993,Z2993⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z4498,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1678,(R Z5500 u22 22),Z1678,Z1678⟩,⟨(R u113 Z2509 113),Z6402,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u128 (R u127 Z3294 127) 128),Z7457,(R u128 (R u127 Z3294 127) 128),(R u128 (R u127 Z3294 127) 128)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3585,Z7791,(R u12 (R u8 Z159 8) 12)⟩,⟨Z1165,(R Z5204 u84 84),Z1165,Z1165⟩,⟨Z1962,Z5708,Z1962,Z1962⟩,⟨(R u113 Z2708 113),Z6788,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z429,Z3800,Z429,Z429⟩,⟨(R Z1407 u92 92),(R (R Z5317 u22 22) u84 84),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2155,Z5811,Z2155,Z2155⟩,⟨(R u128 Z2868 128),(R Z7056 u16 16),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u78 Z722 78),(R Z4272 u84 84),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u90 Z1558 90),(R Z5409 u84 84),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u109 Z2323 109),Z6162,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3083 128),(R Z7332 u16 16),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z1001,Z4543,Z1001,Z1001⟩,⟨Z1770,(R Z5536 u87 87),Z1770,Z1770⟩,⟨(R u49 Z2526 49),Z6478,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3321,Z7535,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3327,Z7569,(R u1 Z4 1)⟩,⟨(R u28 Z1006 28),Z4555,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1778,(R Z5543 u87 87),Z1778,Z1778⟩,⟨(R u49 Z2531 49),Z6506,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3601,Z7813,(R (R Z190 u72 72) u84 84)⟩,⟨Z1173,(R Z5211 u22 22),Z1173,Z1173⟩,⟨(R Z1969 u40 40),Z5713,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u113 Z2719 113),Z6804,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,Z3816,Z459,Z459⟩,⟨Z1412,(R (R Z5323 u22 22) u84 84),Z1412,Z1412⟩,⟨Z2176,Z5825,Z2176,Z2176⟩,⟨Z2873,(R Z7063 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R Z748 u16 16),(R Z4288 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u78 Z1565 78),(R (R Z5419 u22 22) u87 87),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R (R u109 Z2328 109) u111 111),Z6190,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3105,(R Z7338 u16 16),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3412,(R Z7637 u40 40),(R u65 Z28 65)⟩,⟨(R Z1090 u87 87),Z4583,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1853,(R Z5574 u87 87),Z1853,Z1853⟩,⟨(R u49 Z2587 49),Z6622,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3641,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5231 u87 87),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z1993,Z5735,Z1993,Z1993⟩,⟨Z2770,Z6851,Z2770,Z2770⟩⟩,⟨⟨(R u43 Z528 43),Z3843,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1471,(R Z5354 u84 84),Z1471,Z1471⟩,⟨(R u43 Z2223 43),Z5954,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2916,(R Z7139 u40 40),Z2916,Z2916⟩⟩,⟨⟨(R u78 Z819 78),(R Z4353 u22 22),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1601,(R Z5449 u22 22),Z1601,Z1601⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z6269 u16 16) u40 40),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3177,(R Z7372 u16 16),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,(R Z7673 u40 40),(R u65 Z64 65)⟩,⟨Z1136,Z4652,Z1136,Z1136⟩,⟨Z1879,Z5665,Z1879,Z1879⟩,⟨Z2641,Z6702,Z2641,Z2641⟩⟩,⟨⟨(R u8 Z303 8),Z3708,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1306,Z5269,Z1306,Z1306⟩,⟨(R Z2044 u111 111),Z5763,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2791,(R Z6895 u40 40),Z2791,Z2791⟩⟩,⟨⟨(R u45 Z631 45),Z3881,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1505,(R Z5371 u84 84),Z1505,Z1505⟩,⟨(R u43 Z2245 43),Z6018,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2972 u26 26),Z7206,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u90 Z926 90),(R Z4414 u87 87),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1653,(R Z5482 u22 22),Z1653,Z1653⟩,⟨(R u49 Z2492 49),Z6354,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u128 (R u127 Z3241 127) 128),Z7399,(R u128 (R u127 Z3241 127) 128),(R u128 (R u127 Z3241 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3545,(R Z7776 u40 40),(R u65 Z125 65)⟩,⟨Z1154,Z4724,Z1154,Z1154⟩,⟨(R u109 Z1918 109),Z5684,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2677 u84 84),(R Z6771 u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u8 Z356 8),Z3763,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1360,Z5296,Z1360,Z1360⟩,⟨(R Z2099 u72 72),Z5786,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2840,(R Z7003 u40 40),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z708 78),Z4241,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5393 u84 84),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2300 45),Z6114,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3035 107),(R (R Z7314 u16 16) u40 40),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z990,Z4520,Z990,Z990⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5521 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2514 113),(R Z6426 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u128 (R u127 Z3299 127) 128),Z7503,(R u128 (R u127 Z3299 127) 128),(R u128 (R u127 Z3299 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3372,Z7583,(R u1 Z12 1)⟩,⟨Z1012,Z4560,Z1012,Z1012⟩,⟨Z1782,(R Z5547 u87 87),Z1782,Z1782⟩,⟨(R u113 Z2551 113),Z6522,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3609,(R Z7834 u40 40),(R u1 Z195 1)⟩,⟨Z1208,(R Z5216 u22 22),Z1208,Z1208⟩,⟨Z1979,Z5719,Z1979,Z1979⟩,⟨Z2731,Z6816,Z2731,Z2731⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3821,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u28 (R u12 Z1421 12) 28),(R (R Z5329 u84 84) u87 87),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨Z2198,Z5835,Z2198,Z2198⟩,⟨Z2878,Z7073,Z2878,Z2878⟩⟩,⟨⟨Z755,(R Z4304 u84 84),Z755,Z755⟩,⟨Z1575,(R (R Z5423 u22 22) u87 87),Z1575,Z1575⟩,⟨(R u45 Z2332 45),(R Z6210 u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3125 45),(R Z7344 u16 16),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3433,Z7655,(R u65 Z34 65)⟩,⟨Z1122,Z4604,Z1122,Z1122⟩,⟨(R Z1862 u40 40),(R Z5581 u87 87),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2602 113),Z6638,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3656,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1266,Z5248,Z1266,Z1266⟩,⟨(R Z2017 u40 40),Z5744,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2777,(R Z6857 u40 40),Z2777,Z2777⟩⟩,⟨⟨(R u107 Z554 107),Z3854,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1475,(R Z5358 u84 84),Z1475,Z1475⟩,⟨(R u107 Z2229 107),Z5970,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2937 113),(R Z7146 u40 40),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4360 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u127 Z1608 127),(R Z5454 u22 22),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨Z2435,(R Z6286 u16 16),Z2435,Z2435⟩,⟨(R Z3182 u64 64),(R (R Z7377 u16 16) u40 40),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3501,Z7678,(R u65 Z68 65)⟩,⟨Z1140,Z4668,Z1140,Z1140⟩,⟨Z1883,Z5669,Z1883,Z1883⟩,⟨Z2648,(R Z6732 u16 16),Z2648,Z2648⟩⟩,⟨⟨(R u8 Z310 8),Z3718,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u90 Z1341 90),Z5273,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2076,Z5770,Z2076,Z2076⟩,⟨(R Z2808 u63 63),(R Z6923 u16 16),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4196 u22 22),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1513,(R Z5376 u84 84),Z1513,Z1513⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6050,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2984,(R Z7259 u40 40),Z2984,Z2984⟩⟩,⟨⟨Z941,Z4474,Z941,Z941⟩,⟨(R u128 Z1660 128),(R Z5488 u22 22),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2499 49),Z6370,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u127 Z3250 127),Z7406,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3555,(R Z7782 u40 40),(R u65 Z130 65)⟩,⟨Z1158,(R Z5197 u84 84),Z1158,Z1158⟩,⟨(R u109 Z1931 109),Z5696,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,(R Z6775 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3769,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1397,Z5305,Z1397,Z1397⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5797,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2853,Z7014,Z2853,Z2853⟩⟩,⟨⟨(R u78 Z712 78),Z4248,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u90 Z1550 90),(R Z5400 u84 84),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u45 Z2311 45),Z6134,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7320 u16 16),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u28 Z994 28),Z4528,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1746,(R Z5527 u87 87),Z1746,Z1746⟩,⟨(R u113 Z2518 113),Z6442,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u128 Z3305 128),Z7507,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3380,Z7602,(R u65 Z20 65)⟩,⟨(R Z1064 u22 22),Z4572,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u43 Z1802 43),(R Z5554 u87 87),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2555 113),(R Z6578 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3617,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u8 Z1218 8),(R Z5220 u22 22),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1983,Z5723,Z1983,Z1983⟩,⟨Z2748,Z6822,Z2748,Z2748⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3826,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u28 (R u12 Z1432 12) 28),(R (R Z5333 u84 84) u87 87),(R u28 (R u12 Z1432 12) 28),(R u28 (R u12 Z1432 12) 28)⟩,⟨Z2204,Z5860,Z2204,Z2204⟩,⟨Z2882,Z7095,Z2882,Z2882⟩⟩,⟨⟨Z767,(R (R Z4316 u22 22) u87 87),Z767,Z767⟩,⟨Z1583,(R (R Z5427 u22 22) u87 87),Z1583,Z1583⟩,⟨(R u109 Z2356 109),Z6226,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7363 u16 16),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3463,Z7660,(R u1 Z40 1)⟩,⟨Z1126,Z4624,Z1126,Z1126⟩,⟨Z1867,Z5654,Z1867,Z1867⟩,⟨(R u113 Z2612 113),(R Z6662 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z283,Z3672,Z283,Z283⟩,⟨(R Z1279 u26 26),Z5255,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2023,Z5753,Z2023,Z2023⟩,⟨Z2781,Z6866,Z2781,Z2781⟩⟩,⟨⟨(R Z559 u76 76),Z3866,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1489,(R Z5363 u84 84),Z1489,Z1489⟩,⟨(R u107 Z2234 107),Z5986,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2952,(R Z7159 u40 40),Z2952,Z2952⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4388 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 Z1617 127),(R Z5461 u22 22),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6306,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R u128 Z3195 128),(R (R Z7385 u16 16) u40 40),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨Z88,Z3517,(R Z7706 u40 40),Z88⟩,⟨Z1145,Z4688,Z1145,Z1145⟩,⟨Z1887,Z5674,Z1887,Z1887⟩,⟨Z2659,(R Z6748 u16 16),Z2659,Z2659⟩⟩,⟨⟨Z341,Z3735,Z341,Z341⟩,⟨(R u90 Z1351 90),Z5280,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2081,Z5775,Z2081,Z2081⟩,⟨(R u127 Z2815 127),(R Z6929 u16 16),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u109 Z657 109),Z4212,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1517,(R Z5380 u84 84),Z1517,Z1517⟩,⟨(R u107 Z2269 107),Z6074,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u90 Z2990 90),(R Z7299 u16 16),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z960,Z4488,Z960,Z960⟩,⟨(R u128 Z1667 128),(R Z5496 u22 22),(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R u113 Z2506 113),Z6386,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u128 (R u127 Z3291 127) 128),Z7429,(R u128 (R u127 Z3291 127) 128),(R u128 (R u127 Z3291 127) 128)⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3561,Z7787,(R u8 Z148 8)⟩,⟨Z1162,(R Z5201 u84 84),Z1162,Z1162⟩,⟨Z1950,Z5702,Z1950,Z1950⟩,⟨(R u49 Z2694 49),Z6781,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3794,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,(R (R (R Z5313 u22 22) u84 84) u87 87),Z1401,Z1401⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5804,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7053 u16 16),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z719 78),(R Z4266 u84 84),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u78 Z1555 78),(R Z5405 u84 84),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u109 Z2316 109),Z6150,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3073 u64 64),(R (R Z7326 u16 16) u40 40),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u28 Z998 28),Z4540,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1756,(R Z5533 u87 87),Z1756,Z1756⟩,⟨(R u49 Z2523 49),Z6466,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3317,Z7532,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,(R Z7618 u40 40),(R u65 Z24 65)⟩,⟨Z1076,Z4578,Z1076,Z1076⟩,⟨(R u107 Z1819 107),(R Z5562 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2575,Z6594,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z231 65),Z3632,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1223 u22 22),(R Z5226 u87 87),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z1989,Z5729,Z1989,Z1989⟩,⟨(R Z2760 u22 22),Z6827,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z3831,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1467,(R (R Z5337 u84 84) u87 87),Z1467,Z1467⟩,⟨(R u43 Z2214 43),Z5869,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 Z2886 128),Z7110,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R Z775 u111 111),(R Z4328 u22 22),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R Z1594 u63 63),(R Z5444 u22 22),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u109 Z2361 109),(R Z6246 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3151 109),(R Z7367 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,Z7665,(R u1 Z44 1)⟩,⟨Z1132,Z4636,Z1132,Z1132⟩,⟨Z1875,Z5660,Z1875,Z1875⟩,⟨(R u113 Z2617 113),Z6682,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3683,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u90 Z1286 90),Z5260,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2032,Z5757,Z2032,Z2032⟩,⟨Z2785,(R Z6872 u40 40),Z2785,Z2785⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z3875,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1494,(R Z5367 u84 84),Z1494,Z1494⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6006 u40 40),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2963,(R Z7179 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z4404 u87 87),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1627,(R Z5470 u22 22),Z1627,Z1627⟩,⟨(R u128 Z2481 128),Z6330,(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z3202,(R Z7390 u16 16),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3524,(R Z7720 u40 40),(R u65 Z115 65)⟩,⟨Z1150,Z4704,Z1150,Z1150⟩,⟨(R u45 Z1892 45),Z5678,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2668,(R Z6766 u16 16),Z2668,Z2668⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3759,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R u90 Z1356 90) u92 92),Z5286,(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨Z2092,Z5780,Z2092,Z2092⟩,⟨(R u127 Z2821 127),Z6973,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u109 Z664 109),Z4228,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z5387 u84 84),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2274 107),Z6090,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2999,(R Z7307 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z4500,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5501 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2510 113),Z6406,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u128 (R u127 Z3295 127) 128),Z7458,(R u128 (R u127 Z3295 127) 128),(R u128 (R u127 Z3295 127) 128)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3589,Z7792,(R u8 Z160 8)⟩,⟨Z1166,(R Z5205 u84 84),Z1166,Z1166⟩,⟨(R Z1964 u40 40),Z5709,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u113 Z2712 113),Z6794,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3810,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1408 u92 92),(R (R Z5318 u22 22) u84 84),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2169,Z5812,Z2169,Z2169⟩,⟨Z2869,(R Z7057 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z723 78),(R Z4274 u84 84),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R u78 Z1559 78),(R Z5410 u84 84),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2324 109),Z6174,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3089 128),(R Z7334 u16 16),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z1002,Z4544,Z1002,Z1002⟩,⟨Z1771,(R Z5538 u87 87),Z1771,Z1771⟩,⟨(R u49 Z2527 49),Z6482,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3322,Z7536,Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3328,(R Z7572 u40 40),(R u1 Z5 1)⟩,⟨(R u28 Z1007 28),Z4556,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1779,(R Z5544 u87 87),Z1779,Z1779⟩,⟨(R u49 Z2532 49),(R Z6510 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3602,(R Z7818 u40 40),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1201,(R Z5212 u22 22),Z1201,Z1201⟩,⟨Z1970,Z5714,Z1970,Z1970⟩,⟨(R u113 Z2720 113),Z6806,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z463 12),Z3817,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u28 Z1418 28),(R (R Z5324 u22 22) u84 84),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2177,Z5826,Z2177,Z2177⟩,⟨(R u128 Z2874 128),(R Z7064 u16 16),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4296 u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1572,(R (R Z5420 u22 22) u87 87),Z1572,Z1572⟩,⟨Z2329,Z6198,Z2329,Z2329⟩,⟨(R u45 Z3113 45),(R Z7339 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3415,Z7652,(R u65 Z29 65)⟩,⟨(R Z1091 u87 87),Z4584,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1858 u40 40),(R Z5577 u87 87),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u49 Z2588 49),(R Z6630 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,Z3649,Z244,Z244⟩,⟨(R (R (R Z1252 u72 72) u84 84) u87 87),(R Z5232 u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨Z1994,Z5736,Z1994,Z1994⟩,⟨Z2773,Z6852,Z2773,Z2773⟩⟩,⟨⟨(R u43 Z530 43),Z3845,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1472,(R Z5355 u84 84),Z1472,Z1472⟩,⟨(R u43 Z2225 43),Z5958,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2921 113),Z7140,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R Z4355 u22 22),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨(R u127 Z1602 127),(R Z5450 u22 22),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6270 u16 16) u40 40),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3179 u64 64),(R Z7373 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,(R Z7674 u40 40),(R u65 Z65 65)⟩,⟨Z1137,Z4656,Z1137,Z1137⟩,⟨Z1880,Z5666,Z1880,Z1880⟩,⟨Z2645,(R Z6715 u16 16),Z2645,Z2645⟩⟩,⟨⟨(R u8 Z305 8),Z3712,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u90 Z1338 90),Z5270,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2046 u111 111),Z5764,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2793,(R Z6918 u16 16),Z2793,Z2793⟩⟩,⟨⟨(R u45 Z633 45),Z3934,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1507,(R Z5373 u84 84),Z1507,Z1507⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6022,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u90 Z2976 90),Z7229,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u90 Z927 90),(R Z4416 u87 87),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1654,(R Z5483 u22 22),Z1654,Z1654⟩,⟨(R u49 Z2494 49),Z6355,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u128 (R u127 Z3242 127) 128),Z7402,(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3546,Z7778,(R u65 Z126 65)⟩,⟨Z1155,(R (R Z5193 u22 22) u84 84),Z1155,Z1155⟩,⟨(R u109 Z1924 109),Z5685,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2678 u84 84),(R Z6772 u16 16),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u8 Z359 8),Z3764,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u28 Z1361 28),Z5300,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R Z2100 u72 72),Z5792,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2841,Z7005,Z2841,Z2841⟩⟩,⟨⟨(R u78 Z709 78),Z4243,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u90 Z1546 90),(R Z5394 u84 84),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u45 Z2301 45),Z6118,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7315 u16 16),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u28 Z991 28),Z4524,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5522 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),Z6430,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u128 (R u127 Z3300 127) 128),Z7504,(R u128 (R u127 Z3300 127) 128),(R u128 (R u127 Z3300 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3375,Z7584,(R u1 Z16 1)⟩,⟨Z1042,Z4561,Z1042,Z1042⟩,⟨Z1784,(R Z5548 u87 87),Z1784,Z1784⟩,⟨(R u113 Z2552 113),Z6526,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3613,(R Z7837 u40 40),(R u1 Z200 1)⟩,⟨(R u8 Z1209 8),(R Z5217 u22 22),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1980,Z5720,Z1980,Z1980⟩,⟨Z2734,Z6818,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z492 78),Z3823,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u28 Z1422 28),(R (R Z5330 u84 84) u87 87),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨Z2201,Z5850,Z2201,Z2201⟩,⟨Z2879,(R Z7076 u40 40),Z2879,Z2879⟩⟩,⟨⟨Z756,(R Z4306 u84 84),Z756,Z756⟩,⟨Z1577,(R (R Z5424 u22 22) u87 87),Z1577,Z1577⟩,⟨(R u45 Z2334 45),Z6214,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u127 (R u109 Z3134 109) 127),(R Z7345 u16 16),(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3434,Z7656,Z35⟩,⟨Z1123,Z4608,Z1123,Z1123⟩,⟨(R Z1863 u40 40),(R Z5582 u87 87),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2603 113),Z6646,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3665,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R Z1275 u26 26),Z5249,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z2018 u40 40),Z5747,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2778,Z6861,Z2778,Z2778⟩⟩,⟨⟨(R u107 Z556 107),Z3859,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1477,(R Z5359 u84 84),Z1477,Z1477⟩,⟨(R u107 Z2230 107),Z5974,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2942,Z7150,Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4376 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1610,(R Z5458 u22 22),Z1610,Z1610⟩,⟨(R (R Z2456 u40 40) u64 64),Z6294,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R Z3184 u64 64),(R Z7378 u16 16),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3503,Z7683,(R u65 Z69 65)⟩,⟨Z1142,Z4676,Z1142,Z1142⟩,⟨Z1884,Z5670,Z1884,Z1884⟩,⟨Z2650,Z6739,Z2650,Z2650⟩⟩,⟨⟨Z315,Z3719,Z315,Z315⟩,⟨(R u90 Z1342 90),Z5274,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2077,Z5771,Z2077,Z2077⟩,⟨(R Z2809 u63 63),(R Z6924 u16 16),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4200 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1514,(R Z5377 u84 84),Z1514,Z1514⟩,⟨(R u43 Z2250 43),Z6054,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u90 Z2985 90),(R Z7293 u16 16),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z957,Z4476,Z957,Z957⟩,⟨(R u128 Z1661 128),(R Z5491 u22 22),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u49 Z2500 49),Z6374,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u127 Z3252 127),Z7425,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z139,Z3557,(R Z7783 u40 40),Z139⟩,⟨Z1159,(R Z5198 u84 84),Z1159,Z1159⟩,⟨Z1939,Z5698,Z1939,Z1939⟩,⟨(R u49 Z2682 49),(R Z6776 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3773,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1398,Z5307,Z1398,Z1398⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5799,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7016 u40 40),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z4254 u22 22) u84 84),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u90 (R u78 Z1551 78) 90),(R Z5401 u84 84),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u45 Z2312 45),Z6138,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3045 107),(R Z7321 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z995,Z4529,Z995,Z995⟩,⟨Z1748,(R Z5529 u87 87),Z1748,Z1748⟩,⟨(R u113 Z2519 113),Z6450,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u128 Z3307 128),Z7508,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3392,(R Z7606 u40 40),(R u65 Z21 65)⟩,⟨(R Z1065 u22 22),Z4574,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1807,(R Z5555 u87 87),Z1807,Z1807⟩,⟨(R u113 Z2556 113),Z6582,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3618,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1219,(R Z5223 u87 87),Z1219,Z1219⟩,⟨Z1985,Z5725,Z1985,Z1985⟩,⟨(R Z2756 u22 22),(R Z6823 u40 40),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u90 Z505 90),Z3828,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u28 (R u12 Z1433 12) 28),(R (R Z5334 u84 84) u87 87),(R u28 (R u12 Z1433 12) 28),(R u28 (R u12 Z1433 12) 28)⟩,⟨Z2205,Z5863,Z2205,Z2205⟩,⟨(R u128 Z2883 128),Z7098,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R Z772 u111 111),(R Z4321 u22 22),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1584,(R (R Z5428 u22 22) u87 87),Z1584,Z1584⟩,⟨(R u109 Z2357 109),(R Z6234 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R (R Z7364 u16 16) u40 40),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3464,(R Z7661 u40 40),(R u1 Z41 1)⟩,⟨Z1127,Z4626,Z1127,Z1127⟩,⟨Z1869,Z5655,Z1869,Z1869⟩,⟨(R u113 Z2613 113),(R Z6666 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3675,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u90 Z1281 90),Z5256,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2025,Z5754,Z2025,Z2025⟩,⟨Z2782,(R Z6869 u40 40),Z2782,Z2782⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z3868,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1490,(R Z5364 u84 84),Z1490,Z1490⟩,⟨(R u107 Z2238 107),Z5994,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2957,(R Z7160 u40 40),Z2957,Z2957⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4392 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1619 u87 87),(R Z5462 u22 22),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6314,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R u128 Z3197 128),(R (R Z7386 u16 16) u40 40),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3519,Z7708,(R u1 Z89 1)⟩,⟨Z1146,Z4696,Z1146,Z1146⟩,⟨Z1888,Z5675,Z1888,Z1888⟩,⟨Z2660,(R Z6758 u40 40),Z2660,Z2660⟩⟩,⟨⟨Z344,Z3737,Z344,Z344⟩,⟨(R u90 Z1353 90),Z5281,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2083,Z5776,Z2083,Z2083⟩,⟨Z2816,(R Z6930 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u109 Z659 109),Z4216,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1518,(R Z5383 u84 84),Z1518,Z1518⟩,⟨(R u107 Z2270 107),(R Z6078 u40 40),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u90 Z2991 90),(R (R Z7301 u16 16) u40 40),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z962,Z4492,Z962,Z962⟩,⟨(R u128 Z1671 128),(R Z5497 u22 22),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u113 Z2507 113),Z6390,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u128 (R u127 Z3292 127) 128),(R Z7455 u40 40),(R u128 (R u127 Z3292 127) 128),(R u128 (R u127 Z3292 127) 128)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3581,Z7788,(R u12 (R u8 Z152 8) 12)⟩,⟨Z1163,(R Z5202 u84 84),Z1163,Z1163⟩,⟨Z1960,Z5703,Z1960,Z1960⟩,⟨(R u49 Z2699 49),Z6784,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3795,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1403,(R (R Z5315 u22 22) u84 84),Z1403,Z1403⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5808,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7054 u16 16),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z720 78),(R Z4268 u84 84),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u90 Z1556 90),(R Z5406 u84 84),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u109 Z2317 109),Z6154,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 Z3079 128),(R Z7329 u16 16),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨Z999,Z4541,Z999,Z999⟩,⟨Z1768,(R Z5534 u87 87),Z1768,Z1768⟩,⟨(R u49 Z2524 49),(R Z6469 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,(R Z7533 u40 40),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3397,(R Z7620 u40 40),(R u65 Z25 65)⟩,⟨Z1077,Z4579,Z1077,Z1077⟩,⟨(R u107 Z1827 107),(R Z5563 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2576 49),(R Z6606 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3635,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1242,(R Z5227 u87 87),Z1242,Z1242⟩,⟨Z1990,Z5730,Z1990,Z1990⟩,⟨Z2764,(R Z6833 u40 40),Z2764,Z2764⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z3832,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1468,(R (R Z5338 u84 84) u87 87),Z1468,Z1468⟩,⟨(R u43 Z2216 43),Z5903,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2889,Z7111,Z2889,Z2889⟩⟩,⟨⟨(R Z776 u111 111),(R Z4338 u22 22),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1597 u63 63),(R Z5446 u22 22),(R Z1597 u63 63),(R Z1597 u63 63)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6250 u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3158,(R Z7368 u16 16),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3489,(R Z7667 u40 40),(R u1 Z45 1)⟩,⟨Z1133,Z4638,Z1133,Z1133⟩,⟨Z1876,Z5661,Z1876,Z1876⟩,⟨Z2626,Z6690,Z2626,Z2626⟩⟩,⟨⟨(R Z296 u72 72),Z3684,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u90 Z1287 90),Z5264,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2035,Z5758,Z2035,Z2035⟩,⟨Z2786,Z6876,Z2786,Z2786⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z3877,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1497,(R Z5368 u84 84),Z1497,Z1497⟩,⟨Z2242,(R Z6007 u40 40),Z2242,Z2242⟩,⟨(R Z2968 u26 26),(R (R Z7182 u16 16) u40 40),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z906 u22 22),(R Z4408 u87 87),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u28 Z1630 28),(R Z5476 u22 22),(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R Z2483 u111 111),Z6338,(R Z2483 u111 111),(R Z2483 u111 111)⟩,⟨Z3209,(R Z7392 u16 16),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3525,(R Z7770 u40 40),(R u65 Z116 65)⟩,⟨Z1151,Z4712,Z1151,Z1151⟩,⟨(R u45 Z1898 45),Z5681,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2671,(R Z6767 u16 16),Z2671,Z2671⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3760,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R (R u90 Z1357 90) u92 92),Z5287,(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨Z2096,Z5781,Z2096,Z2096⟩,⟨(R u127 Z2827 127),Z6974,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u78 Z698 78),Z4232,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z5388 u84 84),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u107 Z2276 107),Z6094,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3028 107),(R Z7308 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z4504,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5503 u22 22),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2511 113),Z6414,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u128 (R u127 Z3296 127) 128),Z7463,(R u128 (R u127 Z3296 127) 128),(R u128 (R u127 Z3296 127) 128)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3591,(R Z7797 u40 40),(R u12 Z161 12)⟩,⟨Z1167,(R Z5206 u84 84),Z1167,Z1167⟩,⟨(R Z1965 u40 40),Z5710,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u113 Z2713 113),Z6797,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3811,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1409 u92 92),(R (R Z5319 u22 22) u84 84),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2172,Z5814,Z2172,Z2172⟩,⟨Z2870,(R Z7059 u16 16),Z2870,Z2870⟩⟩,⟨⟨Z724,(R Z4276 u84 84),Z724,Z724⟩,⟨(R u78 Z1561 78),(R Z5412 u84 84),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u109 Z2325 109),Z6178,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3090 128),(R Z7335 u16 16),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u28 Z1003 28),Z4548,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1772,(R Z5539 u87 87),Z1772,Z1772⟩,⟨(R u49 Z2528 49),Z6486,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3323,Z7537,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3337,Z7574,(R u1 Z8 1)⟩,⟨Z1008,Z4558,Z1008,Z1008⟩,⟨Z1780,(R Z5545 u87 87),Z1780,Z1780⟩,⟨(R u113 Z2549 113),Z6514,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3606,Z7828,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1206,(R Z5213 u22 22),Z1206,Z1206⟩,⟨Z1972,Z5715,Z1972,Z1972⟩,⟨(R u113 Z2725 113),Z6809,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u12 Z474 12),Z3818,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R (R Z5325 u22 22) u84 84),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨Z2178,Z5829,Z2178,Z2178⟩,⟨(R u128 Z2875 128),(R Z7065 u16 16),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z750,(R Z4300 u84 84),Z750,Z750⟩,⟨Z1573,(R (R Z5421 u22 22) u87 87),Z1573,Z1573⟩,⟨(R u45 Z2330 45),Z6202,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3115 45),(R Z7340 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,Z7653,(R u65 Z30 65)⟩,⟨Z1093,Z4592,Z1093,Z1093⟩,⟨(R Z1859 u40 40),(R Z5578 u87 87),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u49 Z2590 49),Z6634,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z247,Z3653,Z247,Z247⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5233 u87 87),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1995,Z5740,Z1995,Z1995⟩,⟨Z2775,Z6853,Z2775,Z2775⟩⟩,⟨⟨(R u43 Z531 43),Z3847,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1473,(R Z5356 u84 84),Z1473,Z1473⟩,⟨(R u107 Z2226 107),Z5962,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2928 113),Z7141,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4357 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1604,(R Z5451 u22 22),Z1604,Z1604⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6278 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3180 u64 64),(R Z7374 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,(R Z7675 u40 40),(R u65 Z66 65)⟩,⟨Z1138,Z4660,Z1138,Z1138⟩,⟨Z1881,Z5667,Z1881,Z1881⟩,⟨Z2646,Z6722,Z2646,Z2646⟩⟩,⟨⟨(R u8 Z308 8),Z3713,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u90 Z1339 90),Z5271,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2047 u111 111),Z5765,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2794,(R Z6920 u16 16),Z2794,Z2794⟩⟩,⟨⟨(R u45 Z634 45),Z3962,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1509,(R Z5374 u84 84),Z1509,Z1509⟩,⟨(R u43 Z2247 43),Z6034,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u90 Z2979 90),(R Z7232 u40 40),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z932 u84 84),Z4470,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u128 Z1655 128),(R Z5484 u22 22),(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u49 Z2495 49),Z6358,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u128 (R u127 Z3244 127) 128),Z7403,(R u128 (R u127 Z3244 127) 128),(R u128 (R u127 Z3244 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3547,Z7779,(R u65 Z127 65)⟩,⟨Z1156,(R (R Z5194 u84 84) u87 87),Z1156,Z1156⟩,⟨(R u109 Z1925 109),Z5693,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2679 u84 84),(R (R Z6773 u16 16) u40 40),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u8 Z365 8),Z3765,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u28 Z1362 28),Z5301,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R Z2101 u72 72),Z5793,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2844,Z7006,Z2844,Z2844⟩⟩,⟨⟨(R u78 Z710 78),Z4244,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1547,(R Z5395 u84 84),Z1547,Z1547⟩,⟨(R u45 Z2309 45),Z6122,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3041 107),(R Z7316 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z992,Z4525,Z992,Z992⟩,⟨Z1731,(R Z5523 u87 87),Z1731,Z1731⟩,⟨(R u113 Z2516 113),Z6434,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u128 Z3302 128),Z7505,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3376,(R Z7599 u40 40),(R u1 Z18 1)⟩,⟨Z1056,Z4564,Z1056,Z1056⟩,⟨(R u43 Z1789 43),(R Z5549 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),Z6570,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3614,(R Z7838 u40 40),(R u1 Z206 1)⟩,⟨Z1210,(R Z5218 u22 22),Z1210,Z1210⟩,⟨Z1981,Z5721,Z1981,Z1981⟩,⟨Z2736,Z6820,Z2736,Z2736⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3824,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u28 (R u12 Z1423 12) 28),(R (R Z5331 u84 84) u87 87),(R u28 (R u12 Z1423 12) 28),(R u28 (R u12 Z1423 12) 28)⟩,⟨Z2202,Z5854,Z2202,Z2202⟩,⟨(R u128 Z2880 128),Z7086,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z758,(R Z4308 u84 84),Z758,Z758⟩,⟨Z1578,(R (R Z5425 u22 22) u87 87),Z1578,Z1578⟩,⟨(R u45 Z2335 45),Z6218,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3137 109),(R (R Z7347 u16 16) u40 40),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,Z7657,(R u1 Z36 1)⟩,⟨Z1124,Z4612,Z1124,Z1124⟩,⟨Z1864,(R Z5584 u87 87),Z1864,Z1864⟩,⟨(R u113 Z2604 113),(R Z6654 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3668,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R Z1276 u26 26),Z5250,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z2020 u40 40),Z5748,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2779,(R Z6863 u40 40),Z2779,Z2779⟩⟩,⟨⟨(R u107 Z557 107),Z3860,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1483,(R Z5360 u84 84),Z1483,Z1483⟩,⟨(R u107 Z2232 107),Z5978,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2946,(R Z7152 u40 40),Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4380 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 Z1611 127),(R Z5459 u22 22),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6298,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u128 Z3185 128),(R (R Z7383 u16 16) u40 40),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,Z7685,(R u65 Z70 65)⟩,⟨Z1143,Z4680,Z1143,Z1143⟩,⟨Z1885,Z5672,Z1885,Z1885⟩,⟨Z2651,(R Z6742 u40 40),Z2651,Z2651⟩⟩,⟨⟨Z318,Z3721,Z318,Z318⟩,⟨(R u90 Z1343 90),Z5275,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2078,Z5772,Z2078,Z2078⟩,⟨Z2810,(R (R Z6926 u16 16) u40 40),Z2810,Z2810⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4206,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1515,(R Z5378 u84 84),Z1515,Z1515⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6058,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u90 Z2987 90),(R Z7295 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z958,Z4480,Z958,Z958⟩,⟨Z1665,(R Z5494 u22 22),Z1665,Z1665⟩,⟨(R u49 Z2502 49),(R Z6378 u40 40),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u127 Z3255 127),Z7426,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z141,Z3559,(R Z7784 u40 40),Z141⟩,⟨Z1160,(R Z5199 u84 84),Z1160,Z1160⟩,⟨Z1943,Z5699,Z1943,Z1943⟩,⟨(R u49 Z2687 49),(R Z6777 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3774,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1399,Z5308,Z1399,Z1399⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5800,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2863 u40 40),(R Z7022 u40 40),(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z4258 u84 84) u87 87),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u90 Z1552 90),(R Z5403 u84 84),(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u109 Z2314 109),Z6142,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3052,(R Z7323 u16 16),Z3052,Z3052⟩⟩,⟨⟨Z996,Z4532,Z996,Z996⟩,⟨Z1754,(R Z5530 u87 87),Z1754,Z1754⟩,⟨(R u113 Z2521 113),Z6458,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u128 Z3310 128),Z7510,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3393,Z7608,(R u65 Z22 65)⟩,⟨(R Z1067 u22 22),Z4576,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u107 Z1815 107),(R Z5556 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),Z6586,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3619,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u8 Z1220 8),(R Z5224 u87 87),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z1986,Z5726,Z1986,Z1986⟩,⟨(R Z2757 u22 22),Z6824,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z512,Z3829,Z512,Z512⟩,⟨(R u28 (R Z1435 u26 26) 28),(R (R Z5335 u84 84) u87 87),(R u28 (R Z1435 u26 26) 28),(R u28 (R Z1435 u26 26) 28)⟩,⟨Z2206,Z5864,Z2206,Z2206⟩,⟨(R u128 Z2884 128),(R Z7101 u40 40),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R Z773 u111 111),(R Z4323 u22 22),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1586,(R (R Z5429 u22 22) u87 87),Z1586,Z1586⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6238 u16 16),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7365 u16 16),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,Z7662,(R u1 Z42 1)⟩,⟨Z1128,Z4628,Z1128,Z1128⟩,⟨Z1873,Z5657,Z1873,Z1873⟩,⟨(R u113 Z2614 113),Z6674,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3677,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1283 90),Z5258,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2026,Z5755,Z2026,Z2026⟩,⟨Z2783,(R Z6870 u40 40),Z2783,Z2783⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z3873,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1492,(R Z5365 u84 84),Z1492,Z1492⟩,⟨(R u107 Z2239 107),Z6002,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2958,(R Z7161 u40 40),Z2958,Z2958⟩⟩,⟨⟨Z883,(R Z4396 u87 87),Z883,Z883⟩,⟨Z1625,(R Z5468 u22 22),Z1625,Z1625⟩,⟨(R u128 Z2478 128),Z6318,(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨(R u128 Z3198 128),(R Z7388 u16 16),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,(R Z7718 u40 40),(R u1 Z91 1)⟩,⟨Z1147,Z4698,Z1147,Z1147⟩,⟨Z1889,Z5676,Z1889,Z1889⟩,⟨Z2662,(R Z6764 u16 16),Z2662,Z2662⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3756,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R (R u90 Z1354 90) u92 92),Z5282,(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨Z2086,Z5777,Z2086,Z2086⟩,⟨(R u127 Z2818 127),Z6950,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u109 Z660 109),Z4220,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1519,(R Z5385 u84 84),Z1519,Z1519⟩,⟨(R u107 Z2271 107),Z6082,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2992 90),(R Z7302 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z982,Z4496,Z982,Z982⟩,⟨(R Z1672 u92 92),(R Z5499 u22 22),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2508 113),Z6394,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 (R u127 Z3293 127) 128),Z7456,(R u128 (R u127 Z3293 127) 128),(R u128 (R u127 Z3293 127) 128)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3583,Z7789,(R u12 (R u8 Z158 8) 12)⟩,⟨Z1164,(R Z5203 u84 84),Z1164,Z1164⟩,⟨Z1961,Z5705,Z1961,Z1961⟩,⟨(R u49 Z2700 49),(R Z6787 u40 40),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3797,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1404,(R (R Z5316 u22 22) u84 84),Z1404,Z1404⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5809,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2867,(R Z7055 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u78 Z721 78),(R Z4270 u84 84),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z5408 u84 84),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u109 Z2322 109),Z6158,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3080,(R Z7330 u16 16),Z3080,Z3080⟩⟩,⟨⟨(R u28 Z1000 28),Z4542,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1769,(R Z5535 u87 87),Z1769,Z1769⟩,⟨(R u49 Z2525 49),(R Z6470 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3320,Z7534,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3399,Z7628,(R u65 Z26 65)⟩,⟨Z1078,Z4580,Z1078,Z1078⟩,⟨(R u107 Z1828 107),(R Z5569 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2579 49),Z6614,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3637,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u87 87),(R Z5229 u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,⟨Z1991,Z5732,Z1991,Z1991⟩,⟨Z2768,Z6849,Z2768,Z2768⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z3837,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1469,(R Z5352 u84 84),Z1469,Z1469⟩,⟨(R u43 Z2218 43),Z5907,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2893,(R Z7112 u40 40),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z806 78),(R Z4351 u22 22),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R Z1598 u63 63),(R Z5447 u22 22),(R Z1598 u63 63),(R Z1598 u63 63)⟩,⟨(R u109 Z2363 109),(R Z6258 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3165,(R Z7370 u16 16),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3491,Z7669,(R u65 Z62 65)⟩,⟨Z1134,Z4640,Z1134,Z1134⟩,⟨Z1877,Z5663,Z1877,Z1877⟩,⟨Z2628,Z6693,Z2628,Z2628⟩⟩,⟨⟨Z300,Z3686,Z300,Z300⟩,⟨Z1292,Z5265,Z1292,Z1292⟩,⟨Z2038,Z5759,Z2038,Z2038⟩,⟨Z2787,(R Z6885 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3878,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1503,(R Z5369 u84 84),Z1503,Z1503⟩,⟨(R u43 Z2243 43),Z6010,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2970 u26 26),(R Z7184 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z907 u26 26),(R Z4410 u87 87),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u28 Z1636 28),(R Z5478 u22 22),(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u49 Z2490 49),Z6342,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 (R u127 Z3238 127) 128),(R Z7393 u16 16),(R u128 (R u127 Z3238 127) 128),(R u128 (R u127 Z3238 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3536,Z7772,(R u65 Z117 65)⟩,⟨Z1152,Z4716,Z1152,Z1152⟩,⟨(R u45 Z1899 45),Z5682,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2675,(R Z6768 u16 16),Z2675,Z2675⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3761,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u90 Z1358 90),Z5289,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R Z2097 u72 72),Z5783,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u127 Z2830 127),(R Z6976 u40 40),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u78 Z699 78),Z4236,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5391 u84 84),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R Z2294 u76 76),Z6102,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R Z7311 u16 16),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R Z986 u84 84),Z4516,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5504 u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2512 113),Z6418,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u128 (R u127 Z3297 127) 128),Z7489,(R u128 (R u127 Z3297 127) 128),(R u128 (R u127 Z3297 127) 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3598,(R Z7803 u40 40),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1168,(R (R Z5208 u22 22) u87 87),Z1168,Z1168⟩,⟨(R Z1966 u40 40),Z5711,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u113 Z2714 113),(R Z6800 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3813,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1410 u92 92),(R (R Z5321 u22 22) u84 84),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2174,Z5823,Z2174,Z2174⟩,⟨(R u128 Z2871 128),(R Z7060 u16 16),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4280 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z5413 u84 84),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u109 Z2326 109),Z6182,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3095 128),(R Z7336 u16 16),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u28 Z1004 28),Z4553,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1773,(R Z5540 u87 87),Z1773,Z1773⟩,⟨(R u49 Z2529 49),Z6498,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3324,Z7541,Z3324,Z3324⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39443 ok39443)
