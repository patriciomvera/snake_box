import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s25386 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008922877850550356) (lf 57349) (lf 57349)) (node (lf 59927477723179) (lf 927853678659469358) (lf 59927477723179) (lf 59927477723179)) (node (lf 7584096335) (lf 950367286131720252) (lf 7584096335) (lf 7584096335)) (node (lf 2023543) (lf 103366442483772) (lf 2023543) (lf 2023543))) (node (node (lf 900812294652502150) (lf 7822338305145354944536) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1499191) (lf 8855364999165921312826) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 792711609138135052) (lf 15101272265) (lf 15101272265)) (lf 2089185)) (node (node (lf 2080563219) (lf 927851479636181022) (lf 2080563219) (lf 2080563219)) (node (lf 1548461) (lf 9150539935839179931724) (lf 1548461) (lf 1548461)) (node (lf 15906676933) (lf 6936741461720796839950) (lf 15906676933) (lf 15906676933)) (lf 3375445)) (node (node (lf 1026915284316102818) (lf 7822239236948668891180) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8412670170696942895236) (lf 950352989795991572) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132507057873101) (lf 828760198977306660) (lf 132507057873101) (lf 132507057873101)) (lf 113262784528414))) (node (node (node (lf 1335443) (lf 864774695634059288) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 1117024657037197358) (lf 130304007577765) (lf 130304007577765)) (node (lf 1990867) (lf 6051171642093026263048) (lf 1990867) (lf 1990867)) (node (lf 1693419988264583272) (lf 1071964475265761348) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5167489029) (lf 864783491727163422) (lf 5167489029) (lf 5167489029)) (node (lf 9076653869361651925158) (lf 8265042170506912530496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056395) (lf 828753600296828940) (lf 2056395) (lf 2056395)) (lf 3293443)) (node (node (lf 10268893321) (lf 1008922871206674462) (lf 10268893321) (lf 10268893321)) (node (lf 69823216705583) (lf 9372062995410194464846) (lf 69823216705583) (lf 69823216705583)) (node (lf 16577781927) (lf 8707709957593427836942) (lf 16577781927) (lf 16577781927)) (lf 3178861)) (node (node (lf 1384489) (lf 7600959372857044434988) (lf 1384489) (lf 1384489)) (node (lf 128106595147913) (lf 1044957720103157796) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129856700463) (lf 8707718976887310499876) (lf 62129856700463) (lf 62129856700463)) (lf 105564055535662))) (node (node (node (lf 10000375941) (lf 864774695634190360) (lf 10000375941) (lf 10000375941)) (node (lf 34637770711055) (lf 8855355989767643299894) (lf 34637770711055) (lf 34637770711055)) (node (lf 974931) (lf 828753600028393480) (lf 974931) (lf 974931)) (node (lf 8523833403) (lf 1062952878501363772) (lf 8523833403) (lf 8523833403))) (node (node (lf 5301985295) (lf 102258474074142) (lf 5301985295) (lf 5301985295)) (node (lf 34638710399027) (lf 8855392024062220468288) (lf 34638710399027) (lf 34638710399027)) (node (lf 1843417) (lf 1071953477733564428) (lf 1843417) (lf 1843417)) (lf 3195173)) (node (node (lf 12550627475) (lf 7822194198753371848744) (lf 12550627475) (lf 12550627475)) (node (lf 175926223028284) (lf 122607358771208) (lf 175926223028284) (lf 175926223028284)) (node (lf 136904835899561) (lf 1098975076034707476) (lf 136904835899561) (lf 136904835899561)) (lf 3539321)) (node (node (lf 101716168319113) (lf 8855446056262632734764) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893197963) (lf 950367284923760682) (lf 13893197963) (lf 13893197963)) (node (lf 1144046262788374734) (lf 7010609516003201613862) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 1080966176089964602))) (node (node (node (lf 13355835527) (lf 7822257240352062128152) (lf 13355835527) (lf 13355835527)) (node (lf 102816619585683) (lf 7379562422871689527354) (lf 102816619585683) (lf 102816619585683)) (node (lf 2023623) (lf 855785093397463048) (lf 2023623) (lf 2023623)) (node (lf 1941693) (lf 8707908145663846449220) (lf 1941693) (lf 1941693))) (node (node (lf 12013756563) (lf 900822184887795742) (lf 12013756563) (lf 12013756563)) (node (lf 7010609527555859234970) (lf 9150512912042392404040) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8929278100447367282850) (lf 8560172032700990390284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506487)) (node (node (lf 1843353) (lf 7527172394363048755240) (lf 1843353) (lf 1843353)) (node (lf 1630403) (lf 1004407179904008204) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 792727003911766052) (lf 16040960235) (lf 16040960235)) (lf 927848735823216664)) (node (node (lf 90067113590792198824411146) (lf 1080966172666970158) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129756131000460) (lf 130856850423918) (lf 129756131000460) (lf 129756131000460)) (node (lf 1085498367919587504) (lf 846777896424407082) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 918844288233209928)))) (node (node (node (node (lf 1106053) (lf 1080987068958376032) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 1117004865827602478) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583932489) (lf 1071979319478042684) (lf 7583932489) (lf 7583932489)) (node (lf 16712130803) (lf 130854233178222) (lf 16712130803) (lf 16712130803))) (node (node (lf 9597722763) (lf 9371864807339775852568) (lf 9597722763) (lf 9597722763)) (node (lf 101717107957927) (lf 8855392020763685584954) (lf 101717107957927) (lf 101717107957927)) (node (lf 1007709) (lf 8707502790911056789516) (lf 1007709) (lf 1007709)) (lf 17114800321)) (node (node (lf 12282175639) (lf 1117002666804314142) (lf 12282175639) (lf 12282175639)) (node (lf 35738356244511) (lf 9371954907919625748556) (lf 35738356244511) (lf 35738356244511)) (node (lf 15369543845) (lf 101166882078734) (lf 15369543845) (lf 15369543845)) (lf 3318163)) (node (node (lf 1368103) (lf 8264979109117012951084) (lf 1368103) (lf 1368103)) (node (lf 13490512007) (lf 1004407180440879124) (lf 13490512007) (lf 13490512007)) (node (lf 16175177957) (lf 846777896021753892) (lf 16175177957) (lf 16175177957)) (lf 123158389325854))) (node (node (node (lf 2483101701) (lf 1080947480969068568) (lf 2483101701) (lf 2483101701)) (node (lf 6936768500368374268044) (lf 7822257256844736544822) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 102762974726248130400632900) (lf 6936615357632695353352) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130805) (lf 1099008063262589036) (lf 16712130805) (lf 16712130805))) (node (node (lf 13758472331) (lf 1080956277062172702) (lf 13758472331) (lf 13758472331)) (node (lf 9076653868811560468630) (lf 7600977398250670227520) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 828755799320117260) (lf 6510321749) (lf 6510321749)) (lf 3293453)) (node (node (lf 14563877013) (lf 1117015860944044062) (lf 14563877013) (lf 14563877013)) (node (lf 69823216672799) (lf 9150666041026793046100) (lf 69823216672799) (lf 69823216672799)) (node (lf 66528037642313) (lf 8781713106670514438158) (lf 66528037642313) (lf 66528037642313)) (lf 3342701)) (node (node (lf 57727112224777) (lf 9371846803936382615596) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906121) (lf 122607359016998) (lf 128107668906121) (lf 128107668906121)) (node (lf 110621361578709332567638062) (lf 792727004045983782) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 139648916504622))) (node (node (node (lf 13221666949) (lf 954846689523777560) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594852366) (lf 8265069186607118663734) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 974871) (lf 6936741458422261956616) (lf 974871) (lf 974871)) (node (lf 2056379) (lf 1062957276547874884) (lf 2056379) (lf 2056379))) (node (node (lf 113259295359110) (lf 113254932529182) (lf 113259295359110) (lf 113259295359110)) (node (lf 94902964506261946789871642) (lf 9150593972437638709312) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 106994141370981130044981282) (lf 846777894411141132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162407)) (node (node (lf 1548443) (lf 9371720700947792756776) (lf 1548443) (lf 1548443)) (node (lf 12953575609) (lf 1004406080123928584) (lf 12953575609) (lf 12953575609)) (node (lf 132506789159081) (lf 9002812830075578630164) (lf 132506789159081) (lf 132506789159081)) (lf 3359103)) (node (node (lf 128105521225897) (lf 9372026947921477763116) (lf 128105521225897) (lf 128105521225897)) (node (lf 5167947789) (lf 1071972721200316458) (lf 5167947789) (lf 5167947789)) (node (lf 62129856946281) (lf 8707908129171172032550) (lf 62129856946281) (lf 62129856946281)) (lf 918839888039215168))) (node (node (node (lf 1122313) (lf 9371783742546483036184) (lf 1122313) (lf 1122313)) (node (lf 1089971177395601554) (lf 8265006138411358617658) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777753) (lf 1071957875511640072) (lf 1777753) (lf 1777753)) (lf 14093884496544902398014)) (node (node (lf 5704458261) (lf 1080966172666970142) (lf 5704458261) (lf 5704458261)) (node (lf 9224218816401005428890) (lf 8855446071655795523656) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7047258181) (lf 792723703900438542) (lf 7047258181) (lf 7047258181)) (lf 3375425)) (node (node (lf 319523) (lf 8855355982071061905448) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 1062965519932293132) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16846282987) (lf 7010528450110397169700) (lf 16846282987) (lf 16846282987)) (lf 1144003925751349272)) (node (node (lf 102815948431499) (lf 918839882200645678) (lf 102815948431499) (lf 102815948431499)) (node (lf 113813078204559) (lf 1062965522482430002) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880243) (lf 7010609518202224869418) (lf 16577880243) (lf 16577880243)) (lf 1117002671837872200)))) (node (node (node (node (lf 1597573) (lf 1144037463741677664) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 1144027563506122798) (lf 97318390292621) (lf 97318390292621)) (node (lf 925773) (lf 1099008065611399276) (lf 925773) (lf 925773)) (node (lf 17114783987) (lf 1044938479454978108) (lf 17114783987) (lf 17114783987))) (node (node (lf 10403045515) (lf 8855446045267516456984) (lf 10403045515) (lf 10403045515)) (node (lf 105015777091735) (lf 9150593969139103825978) (lf 105015777091735) (lf 105015777091735)) (node (lf 1007643) (lf 6272631652368769122316) (lf 1007643) (lf 1007643)) (lf 2040001)) (node (node (lf 1253401) (lf 1008918473160097822) (lf 1253401) (lf 1253401)) (node (lf 69823350956087) (lf 8855392031758801862734) (lf 69823350956087) (lf 69823350956087)) (node (lf 7449927719) (lf 1044931880103510030) (lf 7449927719) (lf 7449927719)) (lf 3490145)) (node (node (lf 88859811120685952352403462) (lf 7379562415175108132908) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486430125394151096454) (lf 116010289233956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507057627309) (lf 1071957877390688292) (lf 132507057627309) (lf 132507057627309)) (lf 139648916504606))) (node (node (node (lf 4630618117) (lf 8264898033328603856920) (lf 4630618117) (lf 4630618117)) (node (lf 8707709974640019669132) (lf 7822284278442500816950) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134704738771093) (lf 828743704423596040) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712114361) (lf 1071957878330212402) (lf 16712114361) (lf 16712114361))) (node (node (lf 112711552835717) (lf 918828887084204062) (lf 112711552835717) (lf 112711552835717)) (node (lf 136901614297241) (lf 9150503900445091135552) (lf 136901614297241) (lf 136901614297241)) (node (lf 778319) (lf 8707628891700623392780) (lf 778319) (lf 778319)) (lf 3490073)) (node (node (lf 14564139161) (lf 1144050653250650142) (lf 14564139161) (lf 14564139161)) (node (lf 105565935583414) (lf 9372063005305799114848) (lf 105565935583414) (lf 105565935583414)) (node (lf 108807751456828358694338600) (lf 6936714443421567451156) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375473)) (node (node (lf 101716705222823) (lf 7822347323339725979692) (lf 101716705222823) (lf 101716705222823)) (node (lf 8560262138234951729288) (lf 1044957720237375526) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 140203907735783) (lf 101166882275366) (lf 140203907735783) (lf 140203907735783)) (lf 927841584031490102))) (node (node (node (lf 2617319431) (lf 7379517368183718068248) (lf 2617319431) (lf 2617319431)) (node (lf 1080969475564863656) (lf 8855392018564662329398) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 2023641) (lf 101166882029576) (lf 2023641) (lf 2023641)) (node (lf 16846315707) (lf 1099008063799459948) (lf 16846315707) (lf 16846315707))) (node (node (lf 1006739465) (lf 139646432821278) (lf 1006739465) (lf 1006739465)) (node (lf 103916399648939) (lf 9372062987713613070400) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876131) (lf 1062950676525318156) (lf 1876131) (lf 1876131)) (lf 3162411)) (node (node (lf 1548429) (lf 7084387486198430908456) (lf 1548429) (lf 1548429)) (node (lf 1581247) (lf 950340894631034892) (lf 1581247) (lf 1581247)) (node (lf 8855486620552901755048) (lf 7010609506107596963860) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473791)) (node (node (lf 8560118009301034123428) (lf 900819985864507438) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130305886871749) (lf 116011094638652) (lf 130305886871749) (lf 130305886871749)) (node (lf 1657386792662171752) (lf 855780697632653354) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 1008911880586788928))) (node (node (node (lf 92919001325703) (lf 9150449835259330035736) (lf 92919001325703) (lf 92919001325703)) (node (lf 7852236851) (lf 7600959380553625829434) (lf 7852236851) (lf 7852236851)) (node (lf 8120967257) (lf 8707709954294892953608) (lf 8120967257) (lf 8120967257)) (lf 17114816703)) (node (node (lf 10268876933) (lf 918839882200645662) (lf 10268876933) (lf 10268876933)) (node (lf 4094124077) (lf 9372026963314640552008) (lf 4094124077) (lf 4094124077)) (node (lf 7315693605) (lf 8707601871202370748430) (lf 7315693605) (lf 7315693605)) (lf 3547567)) (node (node (lf 1400995) (lf 8855446054063609479208) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 122607358820366) (lf 112713432342661) (lf 112713432342661)) (node (lf 15772246187) (lf 801737501701455908) (lf 15772246187) (lf 15772246187)) (lf 13086605342)) (node (node (lf 1053936882281627786) (lf 1080969471201902638) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1071978770998050958) (lf 116011631575108) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121131123) (lf 8707718980185845383210) (lf 8121131123) (lf 8121131123)) (lf 1008918479804039244)))) (node (node (node (node (lf 1597575) (lf 1144050655733727352) (lf 1597575) (lf 1597575)) (node (lf 130303739125925) (lf 1144030862041055278) (lf 130303739125925) (lf 130303739125925)) (node (lf 925793) (lf 828739306377019400) (lf 925793) (lf 925793)) (node (lf 16577781943) (lf 1062953977476120638) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624500363) (lf 9372026936926361485336) (lf 13624500363) (lf 13624500363)) (node (lf 105015642841255) (lf 9372062984415078187066) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826971) (lf 7010501415318493364236) (lf 1826971) (lf 1826971)) (lf 1144050660901912768)) (node (node (lf 1261056275853262856) (lf 1008919572671741982) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 34638576148527) (lf 9150593980134220103758) (lf 34638576148527) (lf 34638576148527)) (node (lf 15638257831) (lf 855785093800116238) (lf 15638257831) (lf 15638257831)) (lf 3309923)) (node (node (lf 819747502366670982) (lf 8855301941074556616748) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 57729259970569) (lf 122607895871524) (lf 57729259970569) (lf 57729259970569)) (node (lf 8855504637150434525356) (lf 8560136017098110894116) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1008900885470511148))) (node (node (node (lf 9463472261) (lf 8855211858086892765208) (lf 9463472261) (lf 9463472261)) (node (lf 61026049810471) (lf 9371810780636921724982) (lf 61026049810471) (lf 61026049810471)) (node (lf 1098997070630109332) (lf 6936714436824497684488) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9187586568371679461560) (lf 9002857882564526833714) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2080497675) (lf 1080958476085461022) (lf 2080497675) (lf 2080497675)) (node (lf 1116998273120780440) (lf 8855365002464456196160) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1827023) (lf 855780695619387404) (lf 1827023) (lf 1827023)) (lf 3473695)) (node (node (lf 3959676955) (lf 7084324435803647606824) (lf 3959676955) (lf 3959676955)) (node (lf 139650863194294) (lf 1004392885984198664) (lf 139650863194294) (lf 139650863194294)) (node (lf 136904835915945) (lf 801737500627714068) (lf 136904835915945) (lf 136904835915945)) (lf 3408249)) (node (node (lf 128104447402121) (lf 8265096202707324796972) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893214411) (lf 950357389318963242) (lf 13893214411) (lf 13893214411)) (node (lf 140203773452495) (lf 1071953479478394918) (lf 140203773452495) (lf 140203773452495)) (lf 900827140340645946))) (node (node (node (lf 11208302727) (lf 7084387477402337886232) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 9150593966940080570422) (lf 1466419) (lf 1466419)) (node (lf 1728663) (lf 1062946278210371592) (lf 1728663) (lf 1728663)) (node (lf 2056381) (lf 8707746011679214305340) (lf 2056381) (lf 2056381))) (node (node (lf 10134659219) (lf 1008906378532012062) (lf 10134659219) (lf 10134659219)) (node (lf 105015911211163) (lf 8855355999663247949896) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892515) (lf 8707709956493916209164) (lf 1892515) (lf 1892515)) (lf 3457327)) (node (node (lf 10551960982613777399830) (lf 7822284270745919422504) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581241) (lf 122607358803980) (lf 1581241) (lf 1581241)) (node (lf 1925227) (lf 9002866873271107174420) (lf 1925227) (lf 1925227)) (lf 107212584501272)) (node (node (lf 1400875) (lf 900822184887795758) (lf 1400875) (lf 1400875)) (node (lf 129756131049668) (lf 127558315540584) (lf 129756131049668) (lf 129756131049668)) (node (lf 16175194289) (lf 1071953479746830378) (lf 16175194289) (lf 16175194289)) (lf 1116998271643877440))) (node (node (node (lf 756688309476966532) (lf 8855337958876459368472) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4093943829) (lf 8265060181606887161914) (lf 4093943829) (lf 4093943829)) (node (lf 15101272277) (lf 8781695088973470040072) (lf 15101272277) (lf 15101272277)) (lf 140204578824383)) (node (node (lf 954846693886673028) (lf 1080969471201902622) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685107373) (lf 9150512914241415659596) (lf 12685107373) (lf 12685107373)) (node (lf 16443580645) (lf 8560036925811680657422) (lf 16443580645) (lf 16443580645)) (lf 3293509)) (node (node (lf 88255274378863047984037892) (lf 864785690750468140) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289221) (lf 950363984509779982) (lf 117111747289221) (lf 117111747289221)) (node (lf 13429734148749317144620) (lf 1044931881579905060) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 105564055535646)) (node (node (lf 33538124898341) (lf 1008916274136809518) (lf 33538124898341) (lf 33538124898341)) (node (lf 647245) (lf 130856850489454) (lf 647245) (lf 647245)) (node (lf 16712114405) (lf 101167016575026) (lf 16712114405) (lf 16712114405)) (lf 1080977173353726030))))) (node (node (node (node (node (lf 90117) (lf 1144030864524427348) (lf 90117) (lf 90117)) (node (lf 59926403964941) (lf 954875276826345518) (lf 59926403964941) (lf 59926403964941)) (node (lf 794703) (lf 1062965523153518652) (lf 794703) (lf 794703)) (node (lf 8523817079) (lf 104465954111550) (lf 8523817079) (lf 8523817079))) (node (node (lf 900812294652502148) (lf 8265060162915189489688) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11437512784544503578646) (lf 9150512904345811009594) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711885001) (lf 828740406157099020) (lf 16711885001) (lf 16711885001)) (lf 2089153)) (node (node (lf 3691241495) (lf 954873077803057182) (lf 3691241495) (lf 3691241495)) (node (lf 1564735) (lf 9371900864724097204300) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 8560054940210190172174) (lf 15906676901) (lf 15906676901)) (lf 3391829)) (node (node (lf 8412490009117514285188) (lf 8855256905078282829868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172895966150788) (lf 950357387842568212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507057873069) (lf 6936777502612443775012) (lf 132507057873069) (lf 132507057873069)) (lf 116559171977246))) (node (node (node (lf 1597587) (lf 900803493189894168) (lf 1597587) (lf 1597587)) (node (lf 103915728511117) (lf 1144046255204073518) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728659) (lf 6124958618387998687240) (lf 1728659) (lf 1728659)) (node (lf 1693419988264583256) (lf 1062977067220303976) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5167751181) (lf 918826688060915742) (lf 5167751181) (lf 5167751181)) (node (lf 9076653869361651925142) (lf 8855337980866691924032) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1663131) (lf 6936723446222775697420) (lf 1663131) (lf 1663131)) (lf 3350935)) (node (node (lf 12416393367) (lf 1080980466318344222) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705567) (lf 8855446078252865290324) (lf 69823216705567) (lf 69823216705567)) (node (lf 15503777959) (lf 8781505941087655018510) (lf 15503777959) (lf 15503777959)) (lf 3195245)) (node (node (lf 22542605918217) (lf 7822320301741961707564) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906181) (lf 1062965521542905892) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826438094895) (lf 9002866882067200196644) (lf 69826438094895) (lf 69826438094895)) (lf 123156241842222))) (node (node (node (lf 11074117765) (lf 900803493190025240) (lf 11074117765) (lf 11074117765)) (node (lf 61027123585063) (lf 9150503894947532996662) (lf 61027123585063) (lf 61027123585063)) (node (lf 679959) (lf 6936723444023752441864) (lf 679959) (lf 679959)) (node (lf 2089211) (lf 1071960077756121148) (lf 2089211) (lf 2089211))) (node (node (lf 43433863667727) (lf 105557411610654) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638710399019) (lf 9150539929242110165056) (lf 34638710399019) (lf 34638710399019)) (node (lf 843877) (lf 1098975075497836556) (lf 843877) (lf 843877)) (lf 3227941)) (node (node (lf 12550627467) (lf 8264916056523206393896) (lf 12550627467) (lf 12550627467)) (node (lf 175926223028284) (lf 116010825875464) (lf 175926223028284) (lf 175926223028284)) (node (lf 128108474212521) (lf 828760197903564820) (lf 128108474212521) (lf 128108474212521)) (lf 3187075)) (node (node (lf 128105521160357) (lf 9150593961442522431532) (lf 128105521160357) (lf 128105521160357)) (node (lf 8634004080183119200394) (lf 1044951123436044330) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1144046262788341966) (lf 8560136018197622521894) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 1080971125435793466))) (node (node (node (lf 11208417415) (lf 8264979098121896673304) (lf 11208417415) (lf 11208417415)) (node (lf 133603213631667) (lf 7527136375461634375738) (lf 133603213631667) (lf 133603213631667)) (node (lf 1630359) (lf 882806691161735176) (lf 1630359) (lf 1630359)) (node (lf 137455329968316) (lf 9003074065242245660740) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 7748434236364146507923) (lf 918836583665713182) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029098) (lf 9371873840927309676616) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 8707908114877520871436) (lf 1876069) (lf 1876069)) (lf 3359035)) (node (node (lf 1843393) (lf 7822320299542938452008) (lf 1843393) (lf 1843393)) (node (lf 1663171) (lf 950367282910494732) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 6567806592340562624548) (lf 16846266603) (lf 16846266603)) (lf 1008895936929988632)) (node (node (lf 90068884532267570048622626) (lf 1116994970222805038) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1695823) (lf 116010826219570) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 882806693443436586) (lf 16577896691) (lf 16577896691)) (lf 927851487487967304)))) (node (node (node (node (lf 1138821) (lf 1117015863829921888) (lf 1138821) (lf 1138821)) (node (lf 59927477723149) (lf 1144026463994478638) (lf 59927477723149) (lf 59927477723149)) (node (lf 630857) (lf 1098994320172548156) (lf 630857) (lf 630857)) (node (lf 17114800375) (lf 134152768061556) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403029131) (lf 8855364980474223640600) (lf 10403029131) (lf 10403029131)) (node (lf 101717107957911) (lf 9150539925943575281722) (lf 101717107957911) (lf 101717107957911)) (node (lf 761883) (lf 8781289767206029213708) (lf 761883) (lf 761883)) (lf 17114734817)) (node (node (lf 12282159251) (lf 1144024264971190302) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956091) (lf 9150666036628746534988) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892455) (lf 846773496498847758) (lf 1892455) (lf 1892455)) (lf 3375457)) (node (node (lf 88858040197222780681601030) (lf 8855274919476792344620) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15503843527) (lf 1062965520469164052) (lf 15503843527) (lf 15503843527)) (node (lf 132507057823949) (lf 855785095276511268) (lf 132507057823949) (lf 132507057823949)) (lf 131952334995486))) (node (node (node (lf 4630585349) (lf 1116976278524903448) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486564) (lf 8264979114614571089974) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 102762089264516544363790356) (lf 8559928836122088685576) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712130793) (lf 846777896961278002) (lf 16712130793) (lf 16712130793))) (node (node (lf 112711552835723) (lf 94561087356958) (lf 112711552835723) (lf 112711552835723)) (node (lf 106115288719513) (lf 7822338327135587500096) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321741) (lf 6936741460621285212172) (lf 6510321741) (lf 6510321741)) (lf 3375385)) (node (node (lf 101715094446217) (lf 1144037459110920222) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823216607263) (lf 9372026969911710318676) (lf 69823216607263) (lf 69823216607263)) (node (lf 66528037642281) (lf 792723704303091732) (lf 66528037642281) (lf 66528037642281)) (lf 3162479)) (node (node (lf 97318121824421) (lf 8265060173910305767468) (lf 97318121824421) (lf 97318121824421)) (node (lf 1044953874296258756) (lf 122607895887910) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 110621361578709332299202606) (lf 828755801064947750) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 864791194952532022))) (node (node (node (lf 13221798021) (lf 1008889885857529880) (lf 13221798021) (lf 13221798021)) (node (lf 106114751766697) (lf 9150512902146787754038) (lf 106114751766697) (lf 106114751766697)) (node (lf 1777875) (lf 7231889363602151653384) (lf 1777875) (lf 1777875)) (node (lf 17114816755) (lf 1062977067757174888) (lf 17114816755) (lf 17114816755))) (node (node (lf 13825597578) (lf 116553870065694) (lf 13825597578) (lf 13825597578)) (node (lf 94905178124558541550665754) (lf 9371954901322555981888) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 855785093665898508) (lf 1892581) (lf 1892581)) (lf 3211559)) (node (node (lf 12684845205) (lf 837761893560336424) (lf 12684845205) (lf 12684845205)) (node (lf 12953575609) (lf 1044957718224109576) (lf 12953575609) (lf 12953575609)) (node (lf 136904835670185) (lf 846777894948012052) (lf 136904835670185) (lf 136904835670185)) (lf 3383707)) (node (node (lf 128104984289417) (lf 9372062976718496792620) (lf 128104984289417) (lf 128104984289417)) (node (lf 7315496973) (lf 1098994318964588586) (lf 7315496973) (lf 7315496973)) (node (lf 7584211053) (lf 801737502104109098) (lf 7584211053) (lf 7584211053)) (lf 927848738507571264))) (node (node (node (lf 2751668233) (lf 7379562404179991855128) (lf 2751668233) (lf 2751668233)) (node (lf 1089973376418857106) (lf 8855301948771138011194) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510288981) (lf 1098979473275912200) (lf 6510288981) (lf 6510288981)) (lf 14093884496544365527102)) (node (node (lf 10268876947) (lf 1116994970222805022) (lf 10268876947) (lf 10268876947)) (node (lf 1548349) (lf 9150593976835685220424) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 6936714440123032567822) (lf 7047258149) (lf 7047258149)) (lf 3440961)) (node (node (lf 352291) (lf 9150503887250951602216) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 1098994316951322636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943819) (lf 8560054952304818077732) (lf 16040943819) (lf 16040943819)) (lf 1144021517937393688)) (node (node (lf 129205167038635) (lf 927847081589604398) (lf 129205167038635) (lf 129205167038635)) (node (lf 131405532717199) (lf 116011094704188) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315699) (lf 8560136020396645777450) (lf 16846315699) (lf 16846315699)) (lf 1144024267454660680)))) (node (node (node (node (lf 1138823) (lf 1117024659922944112) (lf 1138823) (lf 1138823)) (node (lf 130304007577771) (lf 1008922871206674478) (lf 130304007577771) (lf 130304007577771)) (node (lf 7584096329) (lf 5239505895649074839560) (lf 7584096329) (lf 7584096329)) (node (lf 16577880247) (lf 1062952877964492860) (lf 16577880247) (lf 16577880247))) (node (node (lf 11476787339) (lf 9150593950447406153752) (lf 11476787339) (lf 11476787339)) (node (lf 135802505339063) (lf 9371954898024021098554) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825608356753915930) (lf 792723703766220812) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1974497)) (node (node (lf 1261021641035644936) (lf 1080976068271767582) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 35738356146207) (lf 9150539936938691559502) (lf 35738356146207) (lf 35738356146207)) (node (lf 16040927463) (lf 1062946278613024782) (lf 16040927463) (lf 16040927463)) (lf 3514795)) (node (node (lf 100616656707719) (lf 7527136367765052981292) (lf 100616656707719) (lf 100616656707719)) (node (lf 1646665) (lf 122607359000612) (lf 1646665) (lf 1646665)) (node (lf 15906676941) (lf 1098979475154960420) (lf 15906676941) (lf 15906676941)) (lf 139651063988254))) (node (node (node (lf 2483200005) (lf 774702701878804504) (lf 2483200005) (lf 2483200005)) (node (lf 8707709976289488437388) (lf 8265006136212335362102) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 134704470204565) (lf 6272631650169745866760) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641238713) (lf 1098979476094484530) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13758734477) (lf 927836086473162782) (lf 13758734477) (lf 13758734477)) (node (lf 136901614182553) (lf 9371864829330008408128) (lf 136901614182553) (lf 136901614182553)) (node (lf 1040479) (lf 801737500090843148) (lf 1040479) (lf 1040479)) (lf 3359007)) (node (node (lf 119309428007049) (lf 774711497971826728) (lf 119309428007049) (lf 119309428007049)) (node (lf 1144019871287689398) (lf 9372063014101892137072) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 132506789404873) (lf 7010501419716539875348) (lf 132506789404873) (lf 132506789404873)) (lf 3482023)) (node (node (lf 97318121824393) (lf 8265069181109560524844) (lf 97318121824393) (lf 97318121824393)) (node (lf 1044953874296258696) (lf 1062965521677123622) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507192058063) (lf 846773498109460518) (lf 132507192058063) (lf 132507192058063)) (lf 1008906383028650038))) (node (node (node (lf 2617368583) (lf 8264961083723387158552) (lf 2617368583) (lf 2617368583)) (node (lf 131954281685164) (lf 9150539923744552026166) (lf 131954281685164) (lf 131954281685164)) (node (lf 1777815) (lf 846773496096194568) (lf 1777815) (lf 1777815)) (node (lf 16846250171) (lf 8707718990081450033212) (lf 16846250171) (lf 16846250171))) (node (node (lf 122893) (lf 837769590141796382) (lf 122893) (lf 122893)) (node (lf 103916399583387) (lf 7600977402648716738632) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925351) (lf 1071957875780075532) (lf 1925351) (lf 1925351)) (lf 3195179)) (node (node (lf 12684796045) (lf 8264979106917989695528) (lf 12684796045) (lf 12684796045)) (node (lf 1581245) (lf 950350790235832332) (lf 1581245) (lf 1581245)) (node (lf 9150634525732254580904) (lf 7231970434992514236436) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3506559)) (node (node (lf 8560081976655523119240) (lf 1008906378532012078) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 112713566560397) (lf 122608164405308) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192107241) (lf 882802295396925482) (lf 132507192107241) (lf 132507192107241)) (lf 1008911876090257472))) (node (node (node (lf 110511187370119) (lf 9371810764144247308312) (lf 110511187370119) (lf 110511187370119)) (node (lf 3422855189) (lf 8265042167208377647162) (lf 3422855189) (lf 3422855189)) (node (lf 6510288921) (lf 8781496930589865377800) (lf 6510288921) (lf 6510288921)) (lf 17114783983)) (node (node (lf 14295441557) (lf 927847081589604382) (lf 14295441557) (lf 14295441557)) (node (lf 4362575917) (lf 9372062992111659581512) (lf 4362575917) (lf 4362575917)) (node (lf 7852564517) (lf 8781388847497343172622) (lf 7852564517) (lf 7852564517)) (lf 3178821)) (node (node (lf 1466531) (lf 9150593959243499175976) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 116010825924622) (lf 125908377215173) (lf 125908377215173)) (node (lf 9224444023324234301610) (lf 101166882258980) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 100066497314846)) (node (node (lf 8633913990596238000266) (lf 1116998268757737518) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1071978770998018190) (lf 127557510299752) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121131093) (lf 8560172049193664806954) (lf 8121131093) (lf 8121131093)) (lf 1117004868713644108)))) (node (node (node (node (lf 1204363) (lf 774702701744472088) (lf 1204363) (lf 1204363)) (node (lf 130303739125901) (lf 1080987063388209198) (lf 130303739125901) (lf 130303739125901)) (node (lf 696403) (lf 6936606350433440595976) (lf 696403) (lf 696403)) (node (lf 9372063017957968363702) (lf 1071961176730878014) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 7453250302387237781643) (lf 9372062965723380514840) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015642841239) (lf 7527172407557188288576) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728715) (lf 8560027917512914272268) (lf 1728715) (lf 1728715)) (lf 3195139)) (node (node (lf 1261056275853246472) (lf 1080977167783411742) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 34638576148511) (lf 9371954909019137376334) (lf 34638576148511) (lf 34638576148511)) (node (lf 16577847527) (lf 1071957875914293262) (lf 16577847527) (lf 16577847527)) (lf 3178857)) (node (node (lf 1035927981128999074) (lf 9150449846254446313516) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 7047028745) (lf 950362886474530852) (lf 7047028745) (lf 7047028745)) (node (lf 1957999) (lf 8707709969688055742500) (lf 1957999) (lf 1957999)) (lf 1008913530458210348))) (node (node (node (lf 10000343173) (lf 9150359763266782461976) (lf 10000343173) (lf 10000343173)) (node (lf 34637770743823) (lf 8265042165009354391606) (lf 34637770743823) (lf 34637770743823)) (node (lf 1098995421161226388) (lf 8707601867903835865096) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056315) (lf 8707718984583891894322) (lf 2056315) (lf 2056315))) (node (node (lf 2080497671) (lf 1116987273641295902) (lf 2080497671) (lf 2080497671)) (node (lf 9150449853405433495704) (lf 9150512907644345892928) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 2089183) (lf 882802293383659532) (lf 2089183) (lf 2089183)) (lf 3490079)) (node (node (lf 1269907) (lf 7379472340983537303592) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 1004393985495842824) (lf 1581121) (lf 1581121)) (node (lf 128108608430249) (lf 101166882127892) (lf 128108608430249) (lf 128108608430249)) (lf 3424633)) (node (node (lf 101716705222821) (lf 8855392013067104190508) (lf 101716705222821) (lf 101716705222821)) (node (lf 15772262603) (lf 116010826154026) (lf 15772262603) (lf 15772262603)) (node (lf 9372026984762366017742) (lf 846777896155971622) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 927848738104918074))) (node (node (node (lf 13355786375) (lf 7379535382582227583000) (lf 13355786375) (lf 13355786375)) (node (lf 3959873587) (lf 9371954895824997842998) (lf 3959873587) (lf 3959873587)) (node (lf 1827015) (lf 1071953477465128968) (lf 1827015) (lf 1827015)) (node (lf 16846332141) (lf 8707908141265799938108) (lf 16846332141) (lf 16846332141))) (node (node (lf 12013707411) (lf 1080963973643681822) (lf 12013707411) (lf 12013707411)) (node (lf 138001528610987) (lf 9150503904843137646664) (lf 138001528610987) (lf 138001528610987)) (node (lf 1990891) (lf 8781496932788888633356) (lf 1990891) (lf 1990891)) (lf 3359031)) (node (node (lf 10551960982613777399822) (lf 8265006128515753967656) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581233) (lf 950357387305697292) (lf 1581233) (lf 1581233)) (node (lf 7449976939) (lf 792724804888477732) (lf 7449976939) (lf 7449976939)) (lf 837759151089598488)) (node (node (lf 32438747504683) (lf 918836583665713198) (lf 32438747504683) (lf 32438747504683)) (node (lf 112713499443340) (lf 129756533489772) (lf 112713499443340) (lf 112713499443340)) (node (lf 16175177961) (lf 1098975077511102506) (lf 16175177961) (lf 16175177961)) (lf 1116999922857476160))) (node (node (node (lf 900803497552822404) (lf 9150485864056349065240) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7852236837) (lf 9150503897146556252218) (lf 7852236837) (lf 7852236837)) (node (lf 14564368585) (lf 8781713103371979554824) (lf 14564368585) (lf 14564368585)) (lf 9408965512754617893054)) (node (node (lf 1237015) (lf 1116998268757737502) (lf 1237015) (lf 1237015)) (node (lf 1548475) (lf 9371873843126332932172) (lf 1548475) (lf 1548475)) (node (lf 15638241477) (lf 8707610878401625505806) (lf 15638241477) (lf 15638241477)) (lf 3342661)) (node (node (lf 95119098552453) (lf 1008900880973807660) (lf 95119098552453) (lf 95119098552453)) (node (lf 125908377182341) (lf 1062972117136277518) (lf 125908377182341) (lf 125908377182341)) (node (lf 110016382146554406048989228) (lf 1062946280089419812) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 107215269134366)) (node (node (lf 24741897609229) (lf 1080973869248479278) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510207049) (lf 134154580066420) (lf 6510207049) (lf 6510207049)) (node (lf 16712114389) (lf 846774598292176946) (lf 16712114389) (lf 16712114389)) (lf 1117005970372755534))))) (node (node (node (node (node (lf 90119) (lf 1144030866671910996) (lf 90119) (lf 90119)) (node (lf 33538124849165) (lf 1008918473160097838) (lf 33538124849165) (lf 33538124849165)) (node (lf 925775) (lf 1062972120223285308) (lf 925775) (lf 925775)) (node (lf 8121147447) (lf 127555698294888) (lf 8121147447) (lf 8121147447))) (node (node (lf 2885787659) (lf 8855355973274968883224) (lf 2885787659) (lf 2885787659)) (node (lf 11437512784544503480342) (lf 9371873833230728282170) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564270233) (lf 6936615359831718608908) (lf 14564270233) (lf 14564270233)) (lf 17114800369)) (node (node (lf 10268893331) (lf 1008916274136809502) (lf 10268893331) (lf 10268893331)) (node (lf 35738356244535) (lf 8855446073854818779212) (lf 35738356244535) (lf 35738356244535)) (node (lf 16443547845) (lf 8707628892800135020558) (lf 16443547845) (lf 16443547845)) (lf 3539285)) (node (node (lf 1026913085091496068) (lf 9150404810258172526636) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893181639) (lf 116010825973780) (lf 13893181639) (lf 13893181639)) (node (lf 15906726093) (lf 7010564478907416199204) (lf 15906726093) (lf 15906726093)) (lf 116561319460894))) (node (node (node (lf 7158066364012550996100) (lf 927825091356770328) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 1144050653250650158) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 6272532570977943535624) (lf 1744981) (lf 1744981)) (node (lf 1693419988264484952) (lf 1071984266475061352) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 9887797121270128132100) (lf 927833887449874462) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076626847213796245654) (lf 9150485886046581620800) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056347) (lf 8560036924712169029644) (lf 2056347) (lf 2056347)) (lf 3178765)) (node (node (lf 10268876937) (lf 1144030862041055262) (lf 10268876937) (lf 10268876937)) (node (lf 34638307647519) (lf 9150593983432754987092) (lf 34638307647519) (lf 34638307647519)) (node (lf 9076870068535266164902) (lf 8707908115977032499214) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244397)) (node (node (lf 57727112241189) (lf 8265042159511796252716) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502109321) (lf 1098994318561935396) (lf 119310502109321) (lf 119310502109321)) (node (lf 110621361578709332567834702) (lf 8707908128071660404772) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 123158389325870))) (node (node (node (lf 13221601413) (lf 918817891967942680) (lf 13221601413) (lf 13221601413)) (node (lf 61026049777679) (lf 9371864823832450269238) (lf 61026049777679) (lf 61026049777679)) (node (lf 778263) (lf 792727002032717832) (lf 778263) (lf 778263)) (node (lf 2056435) (lf 1098981675520393276) (lf 2056435) (lf 2056435))) (node (node (lf 9597698182) (lf 109955994992670) (lf 9597698182) (lf 9597698182)) (node (lf 33539064487979) (lf 9371900858127027437632) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 828760197366693900) (lf 876645) (lf 876645)) (lf 3309861)) (node (node (lf 1269909) (lf 8855211866882985787432) (lf 1269909) (lf 1269909)) (node (lf 21475369022) (lf 122607895642120) (lf 21475369022) (lf 21475369022)) (node (lf 136905372803273) (lf 6936777493816350752788) (lf 136905372803273) (lf 136905372803273)) (lf 3219847)) (node (node (lf 128104447385737) (lf 9371954890327439704108) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 1062965521945559082) (lf 1679437) (lf 1679437)) (node (lf 1144045712696983758) (lf 8707709970787567370278) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 1116994973108994106))) (node (node (node (lf 13356032135) (lf 8855274908481676066840) (lf 13356032135) (lf 13356032135)) (node (lf 837769598262853778) (lf 7600923351756606799930) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 2023575) (lf 1044936277747367944) (lf 2023575) (lf 2023575)) (lf 2089087)) (node (node (lf 1220629) (lf 954865381221548062) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029082) (lf 8265096218100487585864) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315726437) (lf 9003056020057410568204) (lf 7315726437) (lf 7315726437)) (lf 3391803)) (node (node (lf 15033958552) (lf 8265042157312772997160) (lf 15033958552) (lf 15033958552)) (node (lf 1613893) (lf 1044951121422778380) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 828755800930730020) (lf 15906726091) (lf 15906726091)) (lf 1008913529116033048)) (node (node (lf 90068884478223274941366282) (lf 1144016568389681198) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731087) (lf 122607895986226) (lf 7449731087) (lf 7449731087)) (node (lf 16846332147) (lf 1044936280029069354) (lf 16846332147) (lf 16846332147)) (lf 1008916280780783688)))) (node (node (node (node (lf 1204357) (lf 1117015865977405536) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 1008919572671741998) (lf 97318390292645) (lf 97318390292645)) (node (lf 7584096333) (lf 1062965523690389572) (lf 7584096333) (lf 7584096333)) (node (lf 16712130791) (lf 855787295105073212) (lf 16712130791) (lf 16712130791))) (node (node (lf 11476770955) (lf 8855392002071987912728) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669491) (lf 9371900854828492554298) (lf 135802102669491) (lf 135802102669491)) (node (lf 1007691) (lf 792714907673067532) (lf 1007691) (lf 1007691)) (lf 2040049)) (node (node (lf 12282159239) (lf 927853678659469342) (lf 12282159239) (lf 12282159239)) (node (lf 35738356211759) (lf 9372026965513663807564) (lf 35738356211759) (lf 35738356211759)) (node (lf 7449944167) (lf 855780695753605134) (lf 7449944167) (lf 7449944167)) (lf 3408225)) (node (node (lf 88859811084653856798556166) (lf 9150422824656682041388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893165191) (lf 1004393987374891044) (lf 13893165191) (lf 13893165191)) (node (lf 16175177933) (lf 1044936279626416164) (lf 16175177933) (lf 16175177933)) (lf 131954482479134))) (node (node (node (lf 1409392645) (lf 1143997876691779608) (lf 1409392645) (lf 1409392645)) (node (lf 8707655931444491223180) (lf 9371783759039157452854) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 102762974726248130400632852) (lf 8707502788712033533960) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712114409) (lf 855785096216035378) (lf 16712114409) (lf 16712114409))) (node (node (lf 11610988677) (lf 864785690750451742) (lf 11610988677) (lf 11610988677)) (node (lf 101717107875993) (lf 8265060184905422045248) (lf 101717107875993) (lf 101717107875993)) (node (lf 6241820749) (lf 7010528436916257636364) (lf 6241820749) (lf 6241820749)) (lf 3408153)) (node (node (lf 12416393353) (lf 1117024657037197342) (lf 12416393353) (lf 12416393353)) (node (lf 106115691405495) (lf 9150666047623862812768) (lf 106115691405495) (lf 106115691405495)) (node (lf 66527500509225) (lf 6567779561946705330196) (lf 66527500509225) (lf 66527500509225)) (lf 3211631)) (node (node (lf 101716168335525) (lf 9150503889449974857772) (lf 101716168335525) (lf 101716168335525)) (node (lf 972888033719779464) (lf 950362886608748582) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 140203907735787) (lf 6936741474914936373286) (lf 140203907735787) (lf 140203907735787)) (lf 878307492667850806))) (node (node (node (lf 7231862348606289805445) (lf 1080947480969199640) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 132503030833321) (lf 9371873831031705026614) (lf 132503030833321) (lf 132503030833321)) (node (lf 1827033) (lf 8560054936911655288840) (lf 1827033) (lf 1827033)) (node (lf 17114816747) (lf 1071984267011932264) (lf 17114816747) (lf 17114816747))) (node (node (lf 13825597574) (lf 123151745138718) (lf 13825597574) (lf 13825597574)) (node (lf 94905178124558541550600218) (lf 9150666030031676768320) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 882806691430170636) (lf 1925349) (lf 1925349)) (lf 3227943)) (node (node (lf 1220749) (lf 927833887449923624) (lf 1220749) (lf 1220749)) (node (lf 12953575601) (lf 1062965519663857672) (lf 12953575601) (lf 12953575601)) (node (lf 9150666052579048063176) (lf 1062950677062189076) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408255)) (node (node (lf 128105521160329) (lf 837769590141796398) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551661581) (lf 14161477808) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211049) (lf 101166882308138) (lf 7584211049) (lf 7584211049)) (lf 954868685058244672))) (node (node (node (lf 4899151881) (lf 7527136356769936703512) (lf 4899151881) (lf 4899151881)) (node (lf 4094058533) (lf 9150449853951027707962) (lf 4094058533) (lf 4094058533)) (node (lf 8120901717) (lf 7231970428395444469768) (lf 8120901717) (lf 8120901717)) (lf 14093884494345342271550)) (node (node (lf 117108257235091) (lf 1144016568389681182) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362575931) (lf 9371954905720602493000) (lf 4362575931) (lf 4362575931)) (node (lf 7852630117) (lf 7010501416418004992014) (lf 7852630117) (lf 7852630117)) (lf 3506497)) (node (node (lf 1351843) (lf 8265069178910537269288) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 1004392886386851854) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040943787) (lf 8707628904894762926116) (lf 16040943787) (lf 16040943787)) (lf 92369915805726)) (node (node (lf 837764100167843978) (lf 954868679756480558) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1071978770998051014) (lf 116011228921918) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9224480056519836713138) (lf 8707709972986590625834) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 927853686511222860)))) (node (node (node (node (lf 1204359) (lf 1117024662070427760) (lf 1204359) (lf 1204359)) (node (lf 103915460059301) (lf 1080980466318344238) (lf 103915460059301) (lf 103915460059301)) (node (lf 794697) (lf 6272523563778688778248) (lf 794697) (lf 794697)) (node (lf 17114783975) (lf 1071960077219250236) (lf 17114783975) (lf 17114783975))) (node (node (lf 13624270987) (lf 9371954879332323426328) (lf 13624270987) (lf 13624270987)) (node (lf 101717107859607) (lf 9150666026733141884986) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827019) (lf 828752500785184780) (lf 1827019) (lf 1827019)) (lf 1974465)) (node (node (lf 10330573011789929414664) (lf 1117004865827602462) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823350956079) (lf 9371900865823608832078) (lf 69823350956079) (lf 69823350956079)) (node (lf 16577798375) (lf 1071953477867782158) (lf 16577798375) (lf 16577798375)) (lf 3539297)) (node (node (lf 127005875314855) (lf 7600923344060025405484) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047028805) (lf 950357388916310052) (lf 7047028805) (lf 7047028805)) (node (lf 15906676909) (lf 7010609514903689986084) (lf 15906676909) (lf 15906676909)) (lf 774711505823563816))) (node (node (node (lf 4630683653) (lf 7084324427007554584600) (lf 4630683653) (lf 4630683653)) (node (lf 34637770743847) (lf 8855301946572114755638) (lf 34637770743847) (lf 34637770743847)) (node (lf 1098997070630109380) (lf 792723703497785352) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16712016089) (lf 7010609522600271380530) (lf 16712016089) (lf 16712016089))) (node (node (lf 918828891447050372) (lf 954857684640038942) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 864792845495894168) (lf 7822347334334842257472) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778271) (lf 101166882062348) (lf 778271) (lf 778271)) (lf 3408159)) (node (node (lf 7969822186296669536392) (lf 6715389554328785485864) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1144019871287689398) (lf 950336496316022792) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 132506789404841) (lf 9002749779680795328532) (lf 132506789404841) (lf 132506789404841)) (lf 3252619)) (node (node (lf 128104984289447) (lf 9150512896649229615148) (lf 128104984289447) (lf 128104984289447)) (node (lf 1044953874296242312) (lf 116010289283114) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 140203907735759) (lf 1044931881714122790) (lf 140203907735759) (lf 140203907735759)) (lf 1008913531129298998))) (node (node (node (lf 9597689991) (lf 8855256894083166552088) (lf 9597689991) (lf 9597689991)) (node (lf 131954281685160) (lf 9371900852629469298742) (lf 131954281685160) (lf 131954281685160)) (node (lf 1728711) (lf 882802293115224072) (lf 1728711) (lf 1728711)) (node (lf 2056437) (lf 8781505966376422457404) (lf 2056437) (lf 2056437))) (node (node (lf 122889) (lf 864791188308672542) (lf 122889) (lf 122889)) (node (lf 105015911276715) (lf 7822338331533634011208) (lf 105015911276715) (lf 105015911276715)) (node (lf 1990887) (lf 7010609501709550452748) (lf 1990887) (lf 1990887)) (lf 3244331)) (node (node (lf 103364428988556) (lf 7527136365566029725736) (lf 103364428988556) (lf 103364428988556)) (node (lf 12953526449) (lf 950352989259120652) (lf 12953526449) (lf 12953526449)) (node (lf 9150666052579047833768) (lf 8707709960891962720276) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3539327)) (node (node (lf 8560118005452542083208) (lf 1144014369366392878) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130305886871693) (lf 116011228856382) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194345) (lf 1044931881982558250) (lf 16175194345) (lf 16175194345)) (lf 1008913531800387648))) (node (node (node (lf 110512261111943) (lf 7527172385566955733016) (lf 110512261111943) (lf 110512261111943)) (node (lf 7852154917) (lf 8855337977568157040698) (lf 7852154917) (lf 7852154917)) (node (lf 8120901705) (lf 8707745983091911983112) (lf 8120901705) (lf 8120901705)) (lf 17114783935)) (node (node (lf 117108257235077) (lf 954868679756480542) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953559227) (lf 8265069198701746569292) (lf 12953559227) (lf 12953559227)) (node (lf 6778560549) (lf 792724803412082702) (lf 6778560549) (lf 6778560549)) (lf 3195205)) (node (node (lf 1351717) (lf 9371954888128416448552) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 122607895691278) (lf 117111478853765) (lf 117111478853765)) (node (lf 1941613) (lf 846773497975242788) (lf 1941613) (lf 1941613)) (lf 107214597963806)) (node (node (lf 1053944578863022218) (lf 1144019866924613678) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8781650092016033906830) (lf 127558315606120) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114419) (lf 8707908131370195288106) (lf 16712114419) (lf 16712114419)) (lf 954876383787122766)))) (node (node (node (node (lf 1335435) (lf 83565970964504) (lf 1335435) (lf 1335435)) (node (lf 103915728511141) (lf 1117015860944044078) (lf 103915728511141) (lf 103915728511141)) (node (lf 1745107) (lf 8559919828922833928200) (lf 1745107) (lf 1745107)) (node (lf 2039929) (lf 1044942877501489220) (lf 2039929) (lf 2039929))) (node (node (lf 1155085) (lf 774711497837576222) (lf 1155085) (lf 1155085)) (node (lf 135802505322675) (lf 7600959383852160712768) (lf 135802505322675) (lf 135802505322675)) (node (lf 2056403) (lf 8707601870102859120652) (lf 2056403) (lf 2056403)) (lf 3227907)) (node (node (lf 10268893333) (lf 1117005965339246622) (lf 10268893333) (lf 10268893333)) (node (lf 69823216705591) (lf 9150666037728258162766) (lf 69823216705591) (lf 69823216705591)) (node (lf 16040911047) (lf 7010609502809062080526) (lf 16040911047) (lf 16040911047)) (lf 3211625)) (node (node (lf 1035920284480454790) (lf 9371810775139363586092) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128106595147973) (lf 1004406082002976804) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826572574799) (lf 8781496945983028166692) (lf 69826572574799) (lf 69826572574799)) (lf 1116987276527599660))) (node (node (node (lf 11074084997) (lf 9371720692151699734552) (lf 11074084997) (lf 11074084997)) (node (lf 61027123585067) (lf 8855337975369133785142) (lf 61027123585067) (lf 61027123585067)) (node (lf 974937) (lf 6272640657369000624136) (lf 974937) (lf 974937)) (node (lf 8523833459) (lf 9002866889763781591090) (lf 8523833459) (lf 8523833459))) (node (node (lf 3154370575) (lf 1144008871808172062) (lf 3154370575) (lf 3154370575)) (node (lf 1116998273120665752) (lf 9371873836529263165504) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1843297) (lf 1044931879969292300) (lf 1843297) (lf 1843297)) (lf 3522847)) (node (node (lf 1269899) (lf 7527046293573482151976) (lf 1269899) (lf 1269899)) (node (lf 175926223028284) (lf 950352988990685192) (lf 175926223028284) (lf 175926223028284)) (node (lf 132506789388489) (lf 846773496901500948) (lf 132506789388489) (lf 132506789388489)) (lf 3449251)) (node (node (lf 97318121808009) (lf 9150539918246993887276) (lf 97318121808009) (lf 97318121808009)) (node (lf 13758980235) (lf 950362886877184042) (lf 13758980235) (lf 13758980235)) (node (lf 1144046262788374758) (lf 1044936279760633894) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 1008908582051905594))) (node (node (node (lf 10134610055) (lf 7527109335172172431384) (lf 10134610055) (lf 10134610055)) (node (lf 3691405331) (lf 9150666024534118629430) (lf 3691405331) (lf 3691405331)) (node (lf 2023647) (lf 828760197098258440) (lf 2023647) (lf 2023647)) (node (lf 2007277) (lf 8781695117560772362300) (lf 2007277) (lf 2007277))) (node (node (lf 10403111059) (lf 1144014369366392862) (lf 10403111059) (lf 10403111059)) (node (lf 102816351084699) (lf 7822347338732888768584) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 8560145011103226118156) (lf 1925315) (lf 1925315)) (lf 3408183)) (node (node (lf 10551960982613777367054) (lf 8855301938875533361192) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 565315) (lf 116010825908236) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 828753601907441700) (lf 7315742763) (lf 7315742763)) (lf 864780748853870616)) (node (node (lf 25841543503883) (lf 954865381221548078) (lf 25841543503883) (lf 25841543503883)) (node (lf 129756131049612) (lf 129757338796140) (lf 129756131049612) (lf 129756131049612)) (node (lf 16175177905) (lf 8707664936990316838954) (lf 16175177905) (lf 16175177905)) (lf 1144019869408149568))) (node (node (node (lf 900812293645844612) (lf 9371846792941266337816) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7852236821) (lf 9371864826031473524794) (lf 7852236821) (lf 7852236821)) (node (lf 16711885013) (lf 6051171644292049518604) (lf 16711885013) (lf 16711885013)) (lf 2089209)) (node (node (lf 2080579607) (lf 1144019866924613662) (lf 2080579607) (lf 2080579607)) (node (lf 12953559213) (lf 8265096220299510841420) (lf 12953559213) (lf 12953559213)) (node (lf 15638241445) (lf 792727002435371022) (lf 15638241445) (lf 15638241445)) (lf 3375437)) (node (node (lf 125905692598437) (lf 1116987273641312300) (lf 125905692598437) (lf 125905692598437)) (node (lf 7822338331541218279556) (lf 1071979316391034894) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13429720636300764741676) (lf 1071953479344177188) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 109964249595934)) (node (node (lf 59926403964965) (lf 1117002666804314158) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583948873) (lf 134155385372788) (lf 7583948873) (lf 7583948873)) (node (lf 16443547861) (lf 1062947380406353970) (lf 16443547861) (lf 16443547861)) (lf 1144027568137027662))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080987066810892384) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477723173) (lf 1080976068271767598) (lf 59927477723173) (lf 59927477723173)) (node (lf 6510190665) (lf 1071972722408276028) (lf 6510190665) (lf 6510190665)) (node (lf 8523800631) (lf 129754721550444) (lf 8523800631) (lf 8523800631))) (node (node (lf 2885804043) (lf 9150503878454858579992) (lf 2885804043) (lf 2885804043)) (node (lf 105015777091763) (lf 8265096210403906191418) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711884953) (lf 8559928838321111941132) (lf 16711884953) (lf 16711884953)) (lf 17114800353)) (node (node (lf 10268893319) (lf 1080973869248479262) (lf 10268893319) (lf 10268893319)) (node (lf 35738356244527) (lf 9150593979034708475980) (lf 35738356244527) (lf 35738356244527)) (node (lf 16443547813) (lf 8781415869095107444750) (lf 16443547813) (lf 16443547813)) (lf 3391835)) (node (node (lf 1026915284114751620) (lf 9371765739143089799212) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503794375) (lf 950362885400789012) (lf 15503794375) (lf 15503794375)) (node (lf 15906726061) (lf 9002812838871671652388) (lf 15906726061) (lf 15906726061)) (lf 123156241842206))) (node (node (node (lf 872488965) (lf 1008889885857398808) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 7084387493895012302902) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327135043605) (lf 792711608869699592) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693419988130267224) (lf 1071986465498316908) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 11610988683) (lf 1008898681950502942) (lf 11610988683) (lf 11610988683)) (node (lf 9076653869361651826838) (lf 9371846814931498893376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021966727823514) (lf 792727002301153292) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3244301)) (node (node (lf 12416393365) (lf 1080987063388209182) (lf 12416393365) (lf 12416393365)) (node (lf 69823216672815) (lf 9371954912317672259668) (lf 69823216672815) (lf 69823216672815)) (node (lf 1908841) (lf 8781695092272004923406) (lf 1908841) (lf 1908841)) (lf 3309933)) (node (node (lf 57727112241161) (lf 9150485875051465343020) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 950352991003951142) (lf 128106595131529) (lf 128106595131529)) (node (lf 110620845065368920025317422) (lf 8781713118765142343716) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 136350381572142))) (node (node (node (lf 11074183301) (lf 927825091356901400) (lf 11074183301) (lf 11074183301)) (node (lf 61027123585039) (lf 7822347328837284118582) (lf 61027123585039) (lf 61027123585039)) (node (lf 581655) (lf 828755799051681800) (lf 581655) (lf 581655)) (node (lf 2056427) (lf 1098982775032021054) (lf 2056427) (lf 2056427))) (node (node (lf 113259295359110) (lf 112155286683678) (lf 113259295359110) (lf 113259295359110)) (node (lf 34638576115755) (lf 8855446067257749012544) (lf 34638576115755) (lf 34638576115755)) (node (lf 876647) (lf 8560090967907697573900) (lf 876647) (lf 876647)) (lf 3326245)) (node (node (lf 1269901) (lf 9150359772062875484200) (lf 1269901) (lf 1269901)) (node (lf 21475369020) (lf 950362884595482632) (lf 21475369020) (lf 21475369020)) (node (lf 136905372803241) (lf 7010564470111323176980) (lf 136905372803241) (lf 136905372803241)) (lf 3416479)) (node (node (lf 101716705222793) (lf 9150666019036560490540) (lf 101716705222793) (lf 101716705222793)) (node (lf 7315497029) (lf 1062972119015325738) (lf 7315497029) (lf 7315497029)) (node (lf 1974385) (lf 8781496947082539794470) (lf 1974385) (lf 1974385)) (lf 1144016570873266234))) (node (node (node (lf 7305658333200028598407) (lf 9150422813661565763608) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1089973376620322978) (lf 7822284280641524072506) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798002143725928598) (lf 1062950676256882696) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 14093884496544902529118)) (node (node (lf 5704425491) (lf 1008908577555300382) (lf 5704425491) (lf 5704425491)) (node (lf 9224227824150619963546) (lf 9150539933640156676168) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852597349) (lf 6272631653468280750094) (lf 7852597349) (lf 7852597349)) (lf 3350935)) (node (node (lf 303139) (lf 8265060171711282511912) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 1044957718492545036) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726059) (lf 6936741473815424745508) (lf 15906726059) (lf 15906726059)) (lf 1080953530968047640)) (node (node (lf 90068884532266470469812234) (lf 900825483422728238) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644899552838074382) (lf 950362887414054962) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662515) (lf 1062950678538584106) (lf 16443662515) (lf 16443662515)) (lf 1117002669690388552)))) (node (node (node (node (lf 1335429) (lf 1144037461594194016) (lf 1335429) (lf 1335429)) (node (lf 103915728511147) (lf 1117005965339246638) (lf 103915728511147) (lf 103915728511147)) (node (lf 794701) (lf 1062977069569114216) (lf 794701) (lf 794701)) (node (lf 16712130743) (lf 882808892869345340) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624254603) (lf 9371900836136794882072) (lf 13624254603) (lf 13624254603)) (node (lf 105015777091751) (lf 8855446063959214129210) (lf 105015777091751) (lf 105015777091751)) (node (lf 614427) (lf 8559955859918876213260) (lf 614427) (lf 614427)) (lf 2040033)) (node (node (lf 819738705199775878) (lf 954875276826345502) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 35738356211743) (lf 9372062994310682837068) (lf 35738356211743) (lf 35738356211743)) (node (lf 7047274535) (lf 882802293517877262) (lf 7047274535) (lf 7047274535)) (lf 3440993)) (node (node (lf 88859811120682653817520134) (lf 9371783753541599313964) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503777927) (lf 950352990869733412) (lf 15503777927) (lf 15503777927)) (node (lf 16175177901) (lf 1062950678135930916) (lf 16175177901) (lf 16175177901)) (lf 136350381572126))) (node (node (node (lf 2483134469) (lf 6346436649659320827928) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486540) (lf 7600923349557583544374) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 134704738771141) (lf 8781289765007005958152) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712114393) (lf 1062950679075455026) (lf 16712114393) (lf 16712114393))) (node (node (lf 13758472325) (lf 900814488306286622) (lf 13758472325) (lf 13758472325)) (node (lf 136901614297257) (lf 8855355995265201438784) (lf 136901614297257) (lf 136901614297257)) (node (lf 794719) (lf 8560054939110678544396) (lf 794719) (lf 794719)) (lf 3424537)) (node (node (lf 14563877001) (lf 1144046255204073502) (lf 14563877001) (lf 14563877001)) (node (lf 140200551866551) (lf 9372026976508780085344) (lf 140200551866551) (lf 140200551866551)) (node (lf 108807456308923179341512744) (lf 828752501322055700) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342703)) (node (node (lf 128104447402149) (lf 9371864818334892130348) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044945627757707400) (lf 1004406082137194534) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507192090831) (lf 8707628905994274553894) (lf 132507192090831) (lf 132507192090831)) (lf 927841584031383587))) (node (node (node (lf 1105927) (lf 1143997876691910680) (lf 1105927) (lf 1105927)) (node (lf 105564995944616) (lf 8265096208204882935862) (lf 105564995944616) (lf 105564995944616)) (node (lf 1777863) (lf 8707628889501600137224) (lf 1777863) (lf 1777863)) (node (lf 17114816699) (lf 1071986466035187820) (lf 17114816699) (lf 17114816699))) (node (node (lf 113259295359110) (lf 131948911902750) (lf 113259295359110) (lf 113259295359110)) (node (lf 105016045559987) (lf 9372026958916594040896) (lf 105016045559987) (lf 105016045559987)) (node (lf 1990885) (lf 1044936278015803404) (lf 1990885) (lf 1990885)) (lf 3326247)) (node (node (lf 1548437) (lf 1008898681950552104) (lf 1548437) (lf 1548437)) (node (lf 12953575601) (lf 1004380791624548364) (lf 12953575601) (lf 12953575601)) (node (lf 9150666052579048063144) (lf 1098979474081218580) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3441023)) (node (node (lf 6789194545579406164104) (lf 864791188308672558) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100344827939107644646129676) (lf 14966784176) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194665) (lf 846773498377895978) (lf 7584194665) (lf 7584194665)) (lf 1008911876090232867))) (node (node (node (lf 4899282953) (lf 8855301930079440338968) (lf 4899282953) (lf 4899282953)) (node (lf 4094058517) (lf 9371810782835944980538) (lf 4094058517) (lf 4094058517)) (node (lf 5973385241) (lf 8560136001704948105224) (lf 5973385241) (lf 5973385241)) (lf 115457101795695841518534718)) (node (node (lf 14295408787) (lf 900825483422728222) (lf 14295408787) (lf 14295408787)) (node (lf 35738222026797) (lf 9150666034429723279432) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315693637) (lf 8560027918612425900046) (lf 7315693637) (lf 7315693637)) (lf 3522881)) (node (node (lf 1368227) (lf 8265096200508301541416) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 116010289053710) (lf 125907840344261) (lf 125907840344261)) (node (lf 16846250155) (lf 8781415881189735350308) (lf 16846250155) (lf 16846250155)) (lf 10939121694)) (node (node (lf 1053944578930204834) (lf 1008911876090232878) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 999912930287337614) (lf 122608298688574) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2007157) (lf 8781496949281563050026) (lf 2007157) (lf 2007157)) (lf 1008918477656555596)))) (node (node (node (node (lf 1335431) (lf 1144046259834699888) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 1117009263874179118) (lf 95119232770189) (lf 95119232770189)) (node (lf 925769) (lf 792710509358055432) (lf 925769) (lf 925769)) (node (lf 17114783927) (lf 1098981674983522364) (lf 17114783927) (lf 17114783927))) (node (node (lf 11476885643) (lf 9150666008041444212760) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669479) (lf 9372026955618059157562) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056415) (lf 6936714439023520940044) (lf 2056415) (lf 2056415)) (lf 1843393)) (node (node (lf 1261056275853262868) (lf 1144026463994478622) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 69823350956063) (lf 8855446074954330406990) (lf 69823350956063) (lf 69823350956063)) (node (lf 15638257863) (lf 7010564466812788293646) (lf 15638257863) (lf 15638257863)) (lf 3162467)) (node (node (lf 127005875298439) (lf 8265006130714777223212) (lf 127005875298439) (lf 127005875298439)) (node (lf 4899512329) (lf 116010826104868) (lf 4899512329) (lf 4899512329)) (node (lf 15906480301) (lf 7231970443788607258660) (lf 15906480301) (lf 15906480301)) (lf 1144006675268616232))) (node (node (node (lf 4630814725) (lf 8264916047727113371672) (lf 4630814725) (lf 4630814725)) (node (lf 25841409253391) (lf 9150449851752004452406) (lf 25841409253391) (lf 25841409253391)) (node (lf 972894631594852500) (lf 828752500516749320) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712016057) (lf 8707709977384637136946) (lf 16712016057) (lf 16712016057))) (node (node (lf 1171471) (lf 1008900880973791262) (lf 1171471) (lf 1171471)) (node (lf 1116998273120780456) (lf 8265069192104676802624) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1843423) (lf 846773496364630028) (lf 1843423) (lf 1843423)) (lf 3440927)) (node (node (lf 1269787) (lf 6862963506918730334248) (lf 1269787) (lf 1269787)) (node (lf 139650863194298) (lf 1004379691844468744) (lf 139650863194298) (lf 139650863194298)) (node (lf 136904835915977) (lf 792727002838024212) (lf 136904835915977) (lf 136904835915977)) (lf 3375481)) (node (node (lf 101716168335497) (lf 9371873825534146887724) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302231115) (lf 122607359049770) (lf 5302231115) (lf 5302231115)) (node (lf 140203773485263) (lf 1062946280223637542) (lf 140203773485263) (lf 140203773485263)) (lf 864793393975787578))) (node (node (node (lf 10134560903) (lf 9150404799263056248856) (lf 10134560903) (lf 10134560903)) (node (lf 1080969475564863656) (lf 8855446061760190873654) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 2023635) (lf 1044931879700856840) (lf 2023635) (lf 2023635)) (node (lf 2056429) (lf 8560172059089269456956) (lf 2056429) (lf 2056429))) (node (node (lf 106505) (lf 900819985864507422) (lf 106505) (lf 106505)) (node (lf 138001528610995) (lf 8265060189303468556360) (lf 138001528610995) (lf 138001528610995)) (node (lf 1892547) (lf 8560136003903971360780) (lf 1892547) (lf 1892547)) (lf 3326251)) (node (node (lf 10551960965571011592206) (lf 7600923341861002149928) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953526449) (lf 116010289037324) (lf 12953526449) (lf 12953526449)) (node (lf 9150666052578913616040) (lf 9002857866071852417044) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 89620398456856)) (node (node (lf 8560118009301034123400) (lf 864793387331960878) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130305886822541) (lf 122608298623038) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192074417) (lf 1062946280492073002) (lf 132507192074417) (lf 132507192074417)) (lf 1080971125838446656))) (node (node (node (lf 110512261243017) (lf 7600959361861928157208) (lf 110512261243017) (lf 110512261243017)) (node (lf 7852154901) (lf 9371846811632964010042) (lf 7852154901) (lf 7852154901)) (node (lf 8120901657) (lf 8707908112678497615880) (lf 8120901657) (lf 8120901657)) (lf 17114718399)) (node (node (lf 14295408773) (lf 1008911876090232862) (lf 14295408773) (lf 14295408773)) (node (lf 12685107373) (lf 8855365009061525962828) (lf 12685107373) (lf 12685107373)) (node (lf 15906709733) (lf 6936723447322287325198) (lf 15906709733) (lf 15906709733)) (lf 3227973)) (node (node (lf 3020234789) (lf 837764092583591980) (lf 3020234789) (lf 3020234789)) (node (lf 125908377247941) (lf 1004406080526581774) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129722466349) (lf 855780697230000164) (lf 62129722466349) (lf 62129722466349)) (lf 102265520603166)) (node (node (lf 1417261) (lf 927851479636181038) (lf 1417261) (lf 1417261)) (node (lf 6510207053) (lf 129756533555308) (lf 6510207053) (lf 6510207053)) (node (lf 16443662549) (lf 8781713122063677227050) (lf 16443662549) (lf 16443662549)) (lf 1008919579315667022)))) (node (node (node (node (lf 1597579) (lf 837753097467183128) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 1144037459110920238) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728707) (lf 8781280757807751200776) (lf 1728707) (lf 1728707)) (node (lf 13872496543863466164312) (lf 1062957276011003972) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5167489035) (lf 92362064068638) (lf 5167489035) (lf 5167489035)) (node (lf 7010591510958326464662) (lf 7822320312737077985344) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728667) (lf 792724803277864972) (lf 1728667) (lf 1728667)) (lf 3252619)) (node (node (lf 84122774184073) (lf 1144027563506122782) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576082975) (lf 9372026966613175435342) (lf 34638576082975) (lf 34638576082975)) (node (lf 16040911015) (lf 8560136005003482988558) (lf 16040911015) (lf 16040911015)) (lf 3342697)) (node (node (lf 8486322021408760414342) (lf 7527172396562072010796) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 110514274869385) (lf 1004407181514620964) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826572574767) (lf 9002857874867945439268) (lf 69826572574767) (lf 69826572574767)) (lf 102265520603182))) (node (node (node (lf 13221568645) (lf 837753097467314200) (lf 13221568645) (lf 13221568645)) (node (lf 61026049810447) (lf 8265060179407863906358) (lf 61026049810447) (lf 61026049810447)) (node (lf 729111) (lf 792724803009429512) (lf 729111) (lf 729111)) (node (lf 8523833451) (lf 855787295641944124) (lf 8523833451) (lf 8523833451))) (node (node (lf 5301854223) (lf 100059182383134) (lf 5301854223) (lf 5301854223)) (node (lf 1531963) (lf 8265096213702441074752) (lf 1531963) (lf 1531963)) (node (lf 1585320401457348696) (lf 1062946278478807052) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3178789)) (node (node (lf 1532059) (lf 7600833269868454576168) (lf 1532059) (lf 1532059)) (node (lf 175926223028284) (lf 116010289004552) (lf 175926223028284) (lf 175926223028284)) (node (lf 136904835899593) (lf 1062946279015677972) (lf 136904835899593) (lf 136904835899593)) (lf 3506553)) (node (node (lf 128104984289445) (lf 9371900847131911159852) (lf 128104984289445) (lf 128104984289445)) (node (lf 15772278987) (lf 1004406082405629994) (lf 15772278987) (lf 15772278987)) (node (lf 1080995317913796814) (lf 1062950678270148646) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1008913531397734458))) (node (node (node (lf 11208351879) (lf 7600896311467144855576) (lf 11208351879) (lf 11208351879)) (node (lf 7717969971) (lf 9372026953419035902006) (lf 7717969971) (lf 7717969971)) (node (lf 1826967) (lf 846777894142705672) (lf 1826967) (lf 1826967)) (node (lf 2007229) (lf 8781713131959281877052) (lf 2007229) (lf 2007229))) (node (node (lf 12013723795) (lf 864793387331960862) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109995) (lf 8265069196502723313736) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925283) (lf 8707718963693170966540) (lf 1925283) (lf 1925283)) (lf 3424567)) (node (node (lf 1581209) (lf 9371810772940340330536) (lf 1581209) (lf 1581209)) (node (lf 1614019) (lf 950363984375562252) (lf 1614019) (lf 1614019)) (node (lf 7449960491) (lf 6936723459416915230756) (lf 7449960491) (lf 7449960491)) (lf 918823944382414872)) (node (node (lf 58827026571307) (lf 1008908577555300398) (lf 58827026571307) (lf 58827026571307)) (node (lf 1062962225558880396) (lf 130856045117550) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175145137) (lf 8781451913285289263146) (lf 16175145137) (lf 16175145137)) (lf 1144021520621748288))) (node (node (node (lf 7379454317793297612932) (lf 7600977376260437671960) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7852040213) (lf 8265069188806141919290) (lf 7852040213) (lf 7852040213)) (node (lf 14564368537) (lf 6272532573176966791180) (lf 14564368537) (lf 14564368537)) (lf 2089201)) (node (node (lf 3691192343) (lf 918844280247222302) (lf 3691192343) (lf 3691192343)) (node (lf 1581245) (lf 8855392030659290234956) (lf 1581245) (lf 1581245)) (node (lf 16443613413) (lf 828755799454334990) (lf 16443613413) (lf 16443613413)) (lf 3457359)) (node (node (lf 774711505958748292) (lf 1144008871808188460) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8412634141899923931268) (lf 950349691261059092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175177963) (lf 1098975077108449316) (lf 16175177963) (lf 16175177963)) (lf 112161125400606)) (node (node (lf 33538124898317) (lf 1144024264971190318) (lf 33538124898317) (lf 33538124898317)) (node (lf 647241) (lf 1004407183125233724) (lf 647241) (lf 647241)) (node (lf 1117027414004498644) (lf 1098976177425383474) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 1008922875703066708))))))
set_option maxRecDepth 524288 in
private def p25386 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9f408b4fdb85f60b927ecc939126a22741878fbb128e12bc23881031f853e3e2488f8e9faf10740798fd588fe10e2378c4a90be63dfa377c6f10ddd3f4e73587110e261cfc3a8c5f30c451bfe3a887330dfd3f363028e729f773f347dd4fa389660cac7d14fd1897a05927e7c421094d3f36346841912893ea620e8fa89f97022c0124fc99cd625027d2c6e90dda1d2c38986b30e223e940ac4f8b9f1603f438a81590d7b1bc435e46df8e7a1b7a7e3c70f0d5f1cf43574fc58c1a18242704fc39f7a0d122fcc3410c8204e4374874b0bf13ec63208fb11d063e3a7e0cf7302b13efe12c82e49f7b1ba4376874b0e261acc3888159091612fa7ddc68f12853ee61888f879f0e3e4a7b7cf6f0e913ede2da83ec8c9b11cc25781391d160562325c64d0c9613827dac41d08713ece1b684349f63040c7c04faf8dda3de40ad4fad883a10d27d5c7130e213ea607984389f4f036c1324e8b9d16045a041c38908cd0206040800901053e9621f84be9f47167c3354fa189663e822fcc4b30bf13e8625f870b0e9617e635987490bf13e7e7358f9d8e221c4c37683448d5b11bc20d86ac9f3739ac7ccc3411f2f1c4438986ec9f2b1d2c3a44f938966181c18886689f231c2c7354f8f8966181c19486689f1b0c544994f8b88e612fa7c4c6691f0f1d243a586e906813e1607880eb00493e0e1c283b29efb11bc20d84a91ef93a7e74f842c9f0312d4184813902b13df60748f7c9eff106c2358f7d885a3dee74f8e6a8e071d1c3a646ad885a045c38187470d5917e60ac84490cd117d62fa85f909c13de638986ba9eef0c0c0ac4f758c461c44389873e9ee70d047b8c6b31edf1d2c3744f6d8212185c1514f6b913a0c4c4994179806e05e27b4c47b086d3d9e1b684369d270f047494f65811a3b1a290c5230a42119a79dc56d0b793c6e0b78f1b052e119c2918f3a9e3705bc0cd82b70c1a3c6a070c4db09be03841354f6389be134c02c819c9ec31cfc358c7130d613d7e27b854e9ebb13e42a74f5b8ace023410d81f29eb3025c2534f578906119a7aac56307a93d4e2b381ee9ea314542f4829d0cea18ac30d472982e61ca27a7c56104613d362af823f010e07927a5c519036a3c0a7a4c09507d23d1e0628f4580ba119a7a1c5130b793d06043823703c93cfe2ec834f04a93cf630784830a9618e279dc06503393ce609380f89e6f072412a4f358da21afa799c1730bce09a237cc7090df13cc636486be9e5f05cc267826887ab0f542534f2d870e0eca795c3d3094d064611a82c303c60784263800503213ca628a84e09e4f08440f94f0f8b923c3a792c3890049029604280a49e470d74213836a9e43171c2a74f1f88f6119a78ec5c704a93c6e29184669d5301247544f19828605040124f178cf216f278ac4db0b793bfe28985d51dfd1a6e34d80069e2715bc253438386be0f5c1c14e6982da39a21e8c3d1094d3c4625083dc9e1f156c2868f0e830b05b40c24f0f8af2132439087430e2d061627e81849e1b140c785c16d03093c261af83829e0f01942334f058a26153a781c05f03393c06283818182da0602764c16d1d913b0e0b68ec28e53036c76946a38d461ca2364c7430d911b360b6804b0a12061234fc69f0d993bfe33b85bc9dfb158c2b284a69df717ac3314ef986c6129a77bc4e1004a065c27080250c323bd608682a69de70e3c0124ef1803607a4135418782da141c2f38187001a09a2777c6cb0da71d143694edf835605b477781830996133476f4eef8012002c0ce84d303e13bb62b381f09dd705b400581869dd305b40c34ec582da3b12773c35f009614241bf4ee58cee1a62771c35f009614241c04ee182da13f40c046d18e861b4276fc19d002607c276ec35f0706009476dc3bd07b93b6675081548e4f15f405286a98e4e1c243544ed788f610e237bc7350ded3b5600a801b01893b4e2f3826a9da3021410180a482ff05b40bf4ecf82da012c28481829d9b1c94361c7350d853b2e2b8809903e53b2628385e704d600340c34ec78ada07c2762c2cf1d870994133800d099e061a760c16b00a608dc0c640cd8e961aca065c0cb0026033275fc173027604fc1354ebd80a2143c0c64ebb8a9a06fc27b82309d7304f475bc099094d3ad604a84a69d67180c3128eb1868a155e39d873d0dd515562ab84cb0aa93abe25b841d08f2119a74ac4b91d290e8e1d1839d08cd2d862b685be96bf2d7c5b084669d5b15a42dd4eab85d20ed6329865109c10ebe1da844f075d3aa61af84330a0a0e0a753c16d0a12061a752c6750d31209605e88248ad315ac2b484a69d47121409a4825903a03044124ea1827604f40124e9f8e1a3a763a387029d370d447014445889211143344e9989720e141dc83ee9d2f12dc74ac38507e53a4e1c284b707dd3a4632486629d1f0ee41ec45c38ada07d22e0c5c309a61702746c1191d171acc3a586aa9d13185c19b4e87896a04e4320815b1d0b19a4741c6bb0e261d4a740c1ed03e20b8e09f856f0ae2129a169c2d3012e07ca170c2e3094a0b8273fc55d0af139f6286855f0b4d39ee27c854c9cf30bb41a04e778b0a164c2704e758b0e16542704e7384b60a0a738c4770c4539be187808e9cdb17342e58e5a9cd712bc23584a9097d023e08181588117022c04784a69cd3011c0c34e6781b609a2732c16702f1) (q (ReplayFast.packedGroup 6 0xdb47fd442b88563fd674e870d097d3f96282837e9f7b3f942144fa587720fb277ac64106362272350c4eb1cc916fe2b485be8d3b1a8434e47099ef21d4c384866c8327064c77a4f7f81fa4012753c04b1d4d3d4e3248fda9e8317cc20d4f2780920dfa778c59f064e19b276ec5fb1f593af630786389d770e141d54e87807600fc21b4e81821a1d2e02d84668217042c012474780923b723a2cebb0aa912be2578fbc8e8712bc7d2419182d2064239ec1711d011cee2548f7e8e6b0c8c743472f84fa3fd20bcc4f502f11cae0b88f528e4705c4793466982d23d0225ac01d1de110b60d38ebc82b712d40ad418b82d2062a0c6c169031907960b581e483c305ac0f041e782d6079a0f1c16b03c50da61ae836886d70d741b5441b883610b2214c41b085112ce259866882af12d40ab415d896a0572335c4b30cd5199e25986668cdf12cc33743e789620f9a003c735000d1a6e3a2869a8deb1d1437a46c18e8a1b0238fc7450e451c6639e873a89271d1c24946e38e961b8a373c6e70e5d1c5e373871e8df71b9c37d44c98e861322383c7430e55132638b84c88d3b1c6426444938e0e124a003c69d000d404630189378c8204e449b500f8a1e063e0b4818ea01b040c0acc4b502b1402e16a81ef09b607b4804c01b04d533d623d8cf48cdb12cc3364e718c0a39c2737c4b51cdd3e9e0b98fa69ed310747b44f4d82d63d3279ec2af1e793c0e0b78f029ecb05c47b24ed382e63b4a5b0c51f16c1170e0b885c287030d7c1c045ed884217b2169c17105a5038e21180e2830705b40c1419f82de067a0f6c17103d906760b7819c833705bc0cd419982de066221dc41d087510de20e843687870d8c1e1437d86be0df21bfc35f06fd0fbe25c83ee87230d841c841f582e207d20f7c17103dd07ce0b881f283e305c40f843f189720fc21f6c4b907d90fce25c83f287eb12e41fa467b897619ea135c17304d509a60b9826884cb05cc132426782e6099a733c1731ccd3d6e0b88f5a9e9705bc7a54ecb82e23b2a76fc20d1dbd401e01f8078a00b03a408b5003870e119a800c01501f13ffe1dc83dc8c9b03f43264ffd807201e27fdc65d07c110d620e85fd08693f260748fc89ff3180c49e4ff789720e142334ff584fe36227f9cfe10d693fc61d084669fdf042409a44bf895e12fa7b0c1191ec218927f6c4b501fa05622abc557067d3fae7b783448d6710fc3594fe98c8e19142704fdf894a198a7b5c4b31ed53f7631287370e931d2c25987490cd11c0e32084b3063a181c33446e58e061b927d0cfa1087e10f444e4fd58c0a1892215c41b08553f4e7b383469f9317cc3564fc3896a3fa27e0c49b08cd1ace25a83450dd21bac3a5873d0d661cec0ac84490c493eee072843988fa10e24bcc32b12f11c262cf89788d43001c38486a09f1712d47c54ec782e23b1a7dbc0fd022d3ece20e8fd49eef12d430084491eee0a8a047c4b50652023a7d7c0bd12f13bb61c28fb6823705c47764113823610fc08947319f2a1cc27c4c6db0dd13d9e08b8e858d5e1baa21cc41d087133d620e8fb2929310747b349478dde0d1a4a2cda919ea08fc6dc443586e610d24a1c315068910e62fd84388e671bbc1a246d98e661b624a0c58d0cc524fe25a8fc092730c2407e83411ee23e02417c4b5017a3ebc1a14711905e25243408710905f1c440b1882e926f0c8c44ec4b31d090a8623b82a0905f3eec4a389390c0612cc3888161113a20bc18b80fd1f921d2c499c6e906891e567f286228e2712cc7c447118e223f7c4a18fbb128e11c43888603113a057c41780fd12661aee257832b017a3f240ae874b0d761c2c38984bf0ea612243344711928624e43ca89371292052425d82eb0c8619fc4a2893f0e221c4c3768346927f39ac4a0840d0802107449f4f8d8772129a49bc795128624e425782eb1f76251c17d89371ed719047f5493581da00923cac9430f2a24dc49c889d06123fb23cacf8d126a1e547b589388f2b193c3ca4f8d9f76251c4a18939095e25243018f8d126e19041858fc29f1b252449a89391f1a19243ca4d0d9fba188a3cac13f0f2a0b9a49ec4711fa51e5644e87951266093c05e8bd717aa34340498e80926b250c49c8935060624f44a4832f113a24dc7f6c933027212bc05e815b1fda1aca49ec3031f76251c4a18939095e180c49e89370c823f0e7f78668927b250c44e8fbb128e0c0c49c8471095e24f441780fd1f853f26359874902b21244334493d9266227449c824f017a24f425c80cb16e124f6324813f1f9224cc44e80bd179a342425380cb0772103c49e4fc9926a192409f83030f2a049c143834502aa0ba4376808d0e263a04388841d1f910a8608b8f610c450a7e14f846505413a1674281589fdf1d247f6c74b0dd239e27f5c60306163e227f4c1591fcf3dc41a24fe59d3a1ce27f1c1391fc53b5e20e8ed69fc70a0c16586dd1fc31d1c372493b88360d9c21446db8e961b6a49ac93b126a3f7e3418948926b24d449d889d06520d641a88fd986b6380a74fc41b095239ac2f98e9e9f633e5439b46118c221854270493f894e24fc1dc893c927724d449c8fd9113a0c3c7dd894702c220bc23b82bb096e13043498681128a095c4a48fb11d662f3420284110b9e105c49b8527127e24f4703893b027e19241c283d107553f667ec89429fbb) (ReplayFast.packedGroup 6 0x455e25d83090616234273ec3e51cf9455602c8198a243016488fc519033922965c98bd9034a2ea244fc8a5113d073e88f80932242073a452c4b9018202f445247098c0e1c228a9c4bb05aa0cda8a8c31706220c2c4695127a24e2df28a7c197054945362549060a2970ca418e88dea29312ec4eb88c3064627d28a3c33705454516028912ca2870c6c53751418366016428f819ca27f12ec19b513d89760c54189830711d944ee028818ea2730e6c29751378972032a890c4b9224144d625c84bb0b8144ce286852ea263014c122912ca25f08e4896c511031944ae7608eef1e99449e25c84bb0ada449a894c0930b85227e25c889f017e2532893c51f0b8944964ad895707ee2552891c52f0e2e1b3a890c055018d447e25c911d8126017c067407f8906121c03f411f823e42da88dc0291cc9446634a9106a22f13c488a8ecd0af544560178e649a8744546a182791b014456137826d1a5d444e2d1866aa223037c14d82689dbb11f476e45b38b660e2c1f643778772162c1bb83d89e1f139478750298c8240a2887c0b302a9443665b8d750412384a885c1ef03ea02341195109807e13ec1d3837ea20f159c28182190b314416295852912c9199e30186669b7b03cc21b4d5b9b1a31940d18dbc987f356c0d481a5187d356e6ad8c34a20735fc1028cc2a1eb38446bc81f91ba935b66638e67191d32c66588d6d195607f464b4d6d840643d2658ccd91b3607ec6f64c9d993a07fc1028d6c993b32c40fc8c9c9ac736141618d62a203174c7af50ff8122031287ec15f107143ee00b80190c2143e66e88d7703f2383287bc50303050ff640487e507fa1fda87ac2091acd43ce021817e9ab7069c6ad503d837a05fa164c139207a0c6c16450f18a0639a2877ce331a8609fc6c050ed8a060602164c6dd1fc20b22875c5150c3543a62a48f82a10b011c0258436a0ff040c302847106524214839d073097d252623d8cf5129217bc072907ea1cf11ec7c150e587120eb2871c477022d41fe302907e9f6315241d946678c463ec433350e188f6252286fc5650785437623d83b2a1b7038c01250d989a6153286bc041008a10da84bc043212d435604480c8a1a711cc25f50d18a5e433e38b86c6a19b12841ec50cb89b617fa4c8c4a91321432613882828df71bec1b450c7841234fa150c5ef0541430681e90c1208143161368d468f2b1e54214503d820640f2861c13b0786129a860cf790dc142fe0f690baa17b1b0c35350bba17642f46e78205194d42f60fc81fb196d42ee6ba8c9303fe358285cc1f903fa384a85bc0d9021d42d626a85fea167385c66181ff1bb540060049000a163011c857c5071dd142b6005801b01f142ae2f98b26a15317cc52750a78b1e08aa745c0fd1d163fb2852c0491e11428e24484bea143165c119509f8a2e1454233509d8952106a84dc5070bfd42662c6858f0169425e28182271dd1425607f8116a127192417250918be612b481a508f8c06181452d508d8bd2399a845c5e71ccd422610d811aa10f192417450858916122444e5083849608ca840c1eb09c141fe07f82a0a0fb0c3c081907b895e0d0282dc13f20b53da61ba80f71ed141e62c68e8ea0ef16341ec4545890615141d550718656167c8388feca0cb167c3364839a0ca20e42ea49c98c820c8425948398d22272434a8838939341dc34a8683117227244e380fd204d41de34a89baa0eb02340f850739f1e1c2a7fec0591ff9267e2078415133d41ae195906aa0cb17540b19064a0e33a0c336506f8d221752814c321205141b6192906b817a0572834c571013207c2833c31f02b541962ea8683083220dc4dc89c5116e03f434889c3204f180c81350638dc21b7c7bc808f8e9e023a830c139064619047d0505f80863ba282ec6030c4541660059058a0b7193c17246b180d6411c39f86b1023141660548ed89eab0eec1ed83d9028e3d5237dc6fb0d8d415e2dc85b709c14156280837e9deb0e44233470982063bd22eac5d502c21c22829cfab097d414638c8622a09f193c33d504da0660552825c461076541261c283eca08f14ac313504580e2041c159504389460f727fac0450a0a0e024cbc0bf02b526467fa841a8bab17544c88415132d40be81786629db70cbc33d499984c617b2227c44f08c604d2159c487056604d24c9c5091e1117564cc8997132617524cac58d01523b6a4c9c70900e6264c2c68403132a3a641dc83dd015203122eac5d51327103c4c945d58e1212142018995070a0ee41d985d507d9410618d8139201926664cb8419133140fe3248f8ca07b0c6c7e6503b8ac2166281cc4a10cc540de05f8734a06b1e5420d5033808a0dfa818c089016940be25083de80f700fc03d45418a9615041bf4ef582723bd2816c05500f5020e02e80828d5b03a4356502b9fd2129a814c59f0cd53ebe08b899d8892188a4cdc52707611c260b286930e1122b61dd83d88e1326640b28709115925e624884b2906b022c05a47098d1e266c340899d0c0620d407e89791f5e1c227c7c0cd1f2a023e7c7808e8e131c240ae50278be603a4150502589c2408e1df85af07d940862ad84e50a5e1c7e2bd871f0e39407e05e832b02ba3a0c259501d86ca0eaa80ac0a92029406e32090198c0612ca80bc56907d60f0a80ac3bd07b5404e07f8118821704340854ffb99ea))) (q (ReplayFast.packedGroup 6 0x47ee06d826aa09b10ec76b91fb2099488e30c86131ce948360b1920c833703f480f41998332066c0318520a32711e47da8fe5232548860ce80630545487e79982e4a43b02640fa521b87123c7a90ccecb094d485e1368d92a42b05cc1308ef6a4270d7c3f6844d086d48468608a5aa41f425c0aa520d867610448f0520b9c0209bc6fc5209827e193c1735207a0b647440b98024a40b015403c52039c8a09e46c95201842247c28ffc505008a3c2214ec29d0536119a8fec44d094d47ee27f8501087547e6236847515c947de1c483b2a3eb11ec87451f38a063ba28f8c08d016947be0bb8d74a3db07a417351eb8a0e3c2a8f1d1e306460cac4ef51e3a3c62a4a8e7ced7239d1ade1928a1e811f1adc04751e98c06471a8f3c4b9070a3c7a8f2c0bd143d1dd629684ad06ce1dd28f1c31f143d478634a8bb0a0370c8c80d4faf88e212fc38787190d5e3eba5d8cbb1081e2b1a8eec32b13e1429628090a4a3a7181431151d18976193c75b82e6a39f3b9c21d4bb182be2ec28e6c5ef1fad4726302893c9763473449384ab105211dc8e483c5097e1c2c3878f950e321abc5d888e90d0624bc30191d29ff31a0c4974bb188ee1e343c582ff027e1924341892f0c062ec446d832d05ce0b9413082631ff2188c49185ef1ed210d433185670b3207a41ac8ef69763192409f82ff01fe39c487185ef01ca198c0aa8351176147368e691d10d06473a8e8d1cd0d0647442078b2ea3a34744324813f01fa0bfc301840f14ae418c194828304b2476e1a882e4a39b47748ed80fd0d06103c8e651df83b60b328eed1c923b6192409f82ff065a0b94131826105ce1a0c2078b2f1f922c8c20e8f69086a0d64404817114360cac5f784a70ae2026477b51db912212ac34188990c0611c425f870b019a3e54426832b0966476624891d7817a056a8eac415120d474e4e488cea3a3103c5478a570e121a0c59751cf9122226483f8854a39b2cbc8088a8ea3973f1c86951c98816103c57451c781fa24da8a8c30f061228b246ed15111ba23b27e4d19508923f228e2c6030b3e3dbe18a8f6ea387002400580c4a38312047c151bf817a0c4c7f3815c9d670c5c8db843f1d651ace09c83090d6646e27c4c3451f120a0a8dac2ed1271343607e8603062e34340668f95236946f61798346a3770c5c49f84910e2546e609c83091f8534363748d0d06813f262568fc881df03bc07b80249a1b11dc39b86ab1a1946de3018317068a3f0c37484910e9146d618b91b3a03212447f651b1861646be7f59190a35b03347ca815b092240627b0c4771ec1463e09c830905de463a71dcd7b2172375a71bc6050c0628e26eecd2119e207e468242c59bba37c471d82c51ca5377671b8ded0582377271bc2c7058638da8d5c1f3099a3ba2861c01b0846430a3bac46d0ee946a66bc847f1fca3ea28d3ccc3084e32328d2ce1f0406374a8d1c10501c546860838066a33f25944ba86030f2946760b9816f0549466e22b842104d60a928ccce0f1c2e109c69e51978712019a46ec30911b93ef627d8f0896eb015401c807c96e711b43a8462796ea2dcc23346218c4210f43134529895a11b429483670eeb3ef431347738ee61dd4012479588ea12b41b385f30f29432e26690caa32b11dc074909091bb0c1418588dc96732ce45d451178412445a164c25b0591457e189882ea2970c448a55149a2be4522778c6071de141b6081906c9fab11dc7ea501388ee404a8bec50522f944062899100823f015c08f503d807a40f2776c09303d905e625d8eec82cf059c0bc519388f210da21ac47b08694646320830b2031463e7b9815a9e3f107478f518d883a462e2539017812a405a8c4c4791f59461e25c87ec87eb16f41fa4183837a060a8c2c323230712cc8c0c44902b105d60ba8cb1040e327216cc2d9094d38c60fe8e069b7b12ec20f8361132f185c71847ed86c6107c3f1c13f0c92129a2a2c323132d0fde2a28db50fda0fdc20387e28fdb1fb41fd87e09b6b0d7c1b190769af311fc6de4c3f987e315c6bc81a31b6915161af83610a8945fe243841f06c2183c718c10908cd36467188d9104da390a391c08d0e4545f62198380934312e425b89a113660ffc4d249a1880610544d04f8b891212447c5517ba2d22d2c8bccbd3172607e45db51758012004c05a4bdd97a62e4c1038bdc968345b45a04383808a14041c15089955a2f1e2058aa0969f2db41028b4e977f07b40f7800b22e92df606185a316f92ec65a582e6974307c41744b8d82e605c41744b4b811a422258dc4b9097612dc58d841515c52cee59d8bbf03fa301259dc1f9040e2f1a216c16908592ce62ef8b3b171a2e840d38b3896772ec459d81a516952ec60d181a9176145de02c8078a2df126424b84bb22de0b927b7c3451ede19b25fac4af06892eae5d58bf5034a2e6287bc04321ed45d62668182a2e702340f6517189fa010c0c1516f851e0ce28b6c519033545ae19c82e4a2d32d645c9820517a5459e27e81c5007a060a8b2c3170616238a7afc51917b3176c7af4b4197262d040d48bd8a287450c47e51638646289a8b0c059033d457e89e915f06560c8446f515f897623f418f8a6e9ec303f47b0515780be066289ed13d22ad45761958a6e97532ea45a081a31725456e05f89eaa2b3156c2bd51578976455c4f283171181) (q (ReplayFast.packedGroup 6 0x254e176915e8fa70f3c93d87d30326023c30b923f090a0424543841d1fee0fe453f47d38326023c1e7923f241a1f4a49dc313126f2f1c8df47d3895a11b493d87d312a649fc072893b13bd1f4e93d84250c2e25bc321867b0606277c3e9893692df48d43824193811e185c91f8109090a12ec1e2813f0c9e0cbc0c9841d01e63b5c7fb84a70cbe49aa0c9c08f032619fc2f9836788222c8a0c9c08f065e185c827813f247e12146de83cf06ce1ce44b7927f055a064c07880eb029e284c903831317d91ce6382831314251c161a287390dd610fc382493ba06a1f4e22491be8e730d1493686eb08921c1638c91bf07f21884295848c86cf11b4047832f247e193c09f8617090a36f408483cf241a0f141b3919d1eda098438287d324fe064c07280f1029e05347c2909105ce481c22481e916ba46fc051897a8e0b413c327813f097606843828bcd1fee0bec93584a68e0b176412a4367895a11b4047832f0c2e413c1e7836706ca10a438286ef0e720d123e9c08f0cfe10444b84367811e0f3c1b3873986261c061fc8411091b286c2da8a0c86cf0f3c91f83450dd61c643108527025a0eba047c08f0e722a4c1e7923f24f2123439c8aed011e2a4c906923d164e12b41b385f3027211d42148701019a47940ad4739811e0f3c91f87390bde3f5c7d44739a41a023c91e8abf079d023e047923f0e7217bc7eb90aa8e7312340478aed079e48fc1e28739251e2c9a39cc475095a0d9c2148e9d0e72188c224924c811f3acc1e7813f091a48fc04785ef1fae1f4a047c3cf062e180c91f83c525020bac7df91f90c461cdc39c87191f2a3a7404784b3149e28ec244893a9f7f35e48d480f324493ace91f90e9079e49cc24683c50be6467c7598fbf250e284a759c52d1d65467e9478ae4a1d30f3c801c317157d3efe1e2919f251e25ba7d4c5f323622a1a787c07721d12f1e224926c957f180c8db8a33887e49b249bca870dfb11b4936448da47e12141e7848d0bde3ea437e47d38be62c9c5278103236d1f3e30c90028dfb17cc37e8b26891b0f3c246843f237e46dc50f46fda4e6284a246c3cf0dfa188c3a086ef09191bf62248603249918f610b91f0891b492c1a243cfa52e483491f8bc7090a4a5449b86490f9e1f4c1e28acb0c0628cc9498abf083a3da46bc80f306ca49f404e92492532188c310843f1f7e46b40ae86fd0d7a1d54259866d0912123431e83f9079e2adc78784b9253707dc41a5299878a483449b8a3325262afc9248acb0e6e3efc8d65293a41a2b2c3018b7325261cda7dfc0bd13dd28ce9068acb0c0624dc32482fb027e3efc5194937926e4a5e33f8411176124de906923f178e121494a8a69159648f449b52958bde17cc7d48abe926f190480c874f0e32180c311843f126d2f1e9068bc6a52727bc948c0bd065646b2947c47f01e646a486b927ca51b3a1c09a528b85ee0552944c617065e413a943c47f01e646a47439282a50b1cdc3a086db0dde0a0c13783408d6714ac35947958c0a1e52941c109055a04d27b2cf6505cd3efe0818fbea5030c5c30191bb068210fc82886eaa4ff042403b82ad1d4549f609f82fb02a949e623f8fa90bde49ea91fd20d24f248fa423c0bd108d3ac618b8eb116e5211e05f8846a4f704e418482ed24fa10fc49f5279a4f2465493d527d861204e41768e79127e498437550378c0640da93dc6930d02104444c9273109949e68ca8693082221ba93bc2fb1d213f9e09c83091fce056a93ac48b0912056c7419018a3bb3b9c8ee837ea4e70c5c05e8345235a1ba2938c2eb020646ea937c52b0c4149b67588622a4bb0c5c92e526b8c9e474417392698ae20f0a933c3b5094d499608191bea4c31c644ce525d8626213a8cac681232949661458466a4af11e47da524589020e141d64f2586c23c928cac411232a03f48db919501fa46fc3498a22a3bb140411551958d02104492c9257232a0f1409f86490d262b3c8ee9244a4b31a4c92c525785f646568ca92570d0203f48df91b713c9495e8da9195a4c246543408a6ea32b4984301919514ce03f423c8603078a497493192651f6a051492b9244a4cb180c23b85ef0c461cdc92b91b2a4c7197c0a78fb4a4bb18ec92e52618d0203f4808869308222b3a92fc0a70215497680f89d6a4b70c7c4fa52599f922b0292bc32b13ad3ade75b873c8a9b13dc2a6523b861248ea925c3172495495625181549f7f0ce47df8f60a4a746fc4e9525186260c3c4e9524f81fa46fa926d1bf143d492e1898a1ea493192417d813f06060b9413187d50fa227bc1958acb0c2e413c17d8649027e0b9c2b684bb083a4744253873d0786415c923c5fd0b2a198a922c60301fa11dc8d987370d56188c08b85ef01ca413433151b3819a3e548d952438bfa162433152418c0a11dc37486eb0db61c6435782831ce209dc08b523fa41a059291ed23d14d20c5c549523d86120c8c565523b861e28aa91cc4a502a948d691a923786260c244ef523594d20c7c4f75233808647aa90dc10b2435350e6a18d891c5609cc6a543f589ae0d8426e836307e9134626884d90a9d48c62369034a45f022491446b78d6e296a71ec2731c7948b608482a6a457087c81e522980aa03124c9c04b1325489e26684d30a9d418e0238f0a9ec3418c19482828e6301ac7b045d18e621742912c04502a9) (ReplayFast.packedGroup 6 0x1aec0b280bb0c3e19fc08085f314a9187e7eb85ef0cfe040693d8a2c81731eb418b84bd0d76059405d858d08e20404821861f0c7e39ac2f980b88c7f46c4514461f9fae03cc2f7815505d64a02080c6030f5a12f435d8165017611c40a6815102023f5c2f7861f0e6e188a30fcf95252246444e641018b1a04040598159a086443a080c67f206a41f42c68471020239ac38580b91f2a17bc80c863b0cc5040651491e5130102ee25e86bb02ca1eb42c68471027e192417d867f0cc617bc05d810124fa0394079899114a904060a680b3130e46f43768fab1cd6295420190e11636478205dc4bd0d7605942c6864905f6198c33f813f017649f40758f3322d502ee3d68317097a1aec0b2858d0c920bec33185ef08e205340598101017239ac8e5928081731c2c05c80bb23590406059831720fa192409f90e123c246f44d040b98c06171c385870d0e1e03347ca9291235a3a7438c90190cda02dc05f80b90c3e1244244863f0b3614342d381590e5a040458f8a470f5e1ec4214841b006a1a6a3d6c6bb0f5a41fc518867f249128c683f8605027e192417d8b8d0cfe1f7c49e8ac506ee28be2018abc8f5b1aec3d6867f1c6d1eb635d87ad144e28bc33f8a38945f1cd405e89ce8f5b1aec09f867f1c6e1eac3d6893d14620ddc2018a2ea3c310747958d789f1b15241d54b1f87720fc21bbc41d09720ee42d98376961b12e47c6437986f210da35dc6950d75162e25c83b90b663a3c2c585811f9d1aee0af84710d06106435d8899109a02f419592910e1649d425f46bb81fa12f419d841923c211c458686030d762c7c5038415054227ea58fc60301fa11c435d8faf14292c3625e833b083247843418b0d1f5e2cac20a8af11dee100c58f4ef787724932124c0bd0656167c1244cf5886a3da477b42a1a1c233d407282a0a50b165c7ef910ea4cf128c0a383dea4c3159c1ef50678272419a92ac3b92091494e25c85b31f9d0dde1bb9266a4a30ee42d984b9070a408c7e7858b06de3a3a7e7c4e1076a3f3a926c36d21c205341ed5067817a419a924d0c114dd48fe92a83daa47b09840714fe19fc21d3291dc459020e3f2a1c5c38b08cd48d629686249fbb19047ee4faf895203a42f98fae9fc33f841665225880e279a90dc5011e1148465d88aaea41b04fc5c65207959e47a45354edb8c2e3b6a8bec04922f94796177834297db188c39fc73717da1cfa8e5c2f3130146869088a92a33f3a2c7db848b2395458e37386cea2a310dc7f28fb4a25b023c4b350e9a0a61bb27eec6031fb942ae023817ea15339dc331507d88e241f2848c103061e05727cbcf971cd5013624280f5009941f637486ed17db3e547d58beca09f05cc0b782a8964f0c3c593504188922dca81ac31722a140562fb8998933b14ac4ce500d81de3b5a7d4c7150dde0d9a370c471061e41f44b782710dc13db60b9817105c13d1602391ea880302dc1f743fb8802104c1fd8a80880329c42008a7492b325649378ac09d6718442334e8d996a080c6e6415781fa3a340ab4e6f80c23d125f6d0a320312f36177915e978f096416547018e020d02593c3131399151609c8544957f022c1e14a4f80be0312026c3751d0e435c842804c92771c2c49d889c94930db46bc4a3b88aa129a519c69f225926762ab8620928f0db48709015128d25c609f84a6928f3da490d80ee8dc3181408182830dc23eac7bc894692df474c39b873f019a3eac4a3ce6f1277122c25f47758b2202cc1ee4739928e1d02382c43f13391c0649f86eb087e49821e7c31306890d9e1848e78856f11c483e408fa47e058404742858652458a0c9d01b14c105e6175915e811f064c91f81790bde3f5c047867f06cd064e2f98178831302f47f3417982f20f3c91f83c5031218141878193050a0adc23a86230e6e1d044b780cd0dde40341a0813705d63efa15bd27b14e50a16142847524d90a161e2919e83270c3c15b4189831225c41e74189831205e41e7927b081629ca0c4c08f065e48fc30b8179079e0f140c48193050a4a1c8fc893b14250a164b2894f08ea24ea0c9c08f02f20f3c2368617065e413c33f8193062627e42948a1a832749b422491bf0e010626047904f02f20f3c91f83c50e0a0c4c0c4928f0e7106263ba89f882f3064c1e7923f02f20a140c48103237e43044ef428582f2064c1e78285020646fc93d89de92df49ec54342b78206181423684ad206a4a143114285a4f628aa0bcc193079e48fc0bc85ef1fae0a1408191bf0be6284a142d23f031317bc7eb90a882f3023c327813f02f2064c91f84bb079e25bc92882b712e2040c8df894f142601dc20e8f6901e6129c08191bf0f4a1e8c1a286e9019a1b6c1fc815d050a0a0c50680b7031209641c283c12342468c0124971856e4944519925292df064c1e7846d24a249b415bc4490c0a494a0bcc193079e05e491d83450dd2033415b80bd20da3f9c51542b793a641044ef4179879e064c91f8485011e0adc18991bf08220d1421f84490206295c375871907f2189452485270b6a05e41e08f8324523a5215bd23f056e17bc7eb8a130be60ade1e781a1032648fc906861d056e25bc92889d314260d1430281031ed203cc76b86e923d61b6c14182fb04b2350a4b7c3cf08da49444e987d38c0a49b20c9c193079e48fc3e985ef1fae17cc54381391426)))) (q (q (ReplayFast.packedGroup 6 0x24fa05cc1930d7612f40b280b907f603ac0798fa91cd6062440240eb87f602e425e86bb02ca064c20d8e6b01d60bac09c895722be2012075c41b1cd60fec05c84bd0d7605940c980eb02aa128c1ee859724f2252a075c41b1cd60fec05c80eb0c8612f435d81650976064c0a380b323c2252e402841912a1106e0c98fa901710fee33f80ea817302e425e86bb02ca0424075894b1cd60fec0a680f3029e049c0a281290cfe36f44bb841a87f702e40c980eb097a1aec0b2894b1cd611c425f848b0c8612ec4ca867f134227b4175814907f6457c4ee43fb883a292425383b907f527b60aa84a307ba106c4dbc65d1fad268605c80eb097a1aec0b2894b1cd6265433f86430976051c8f0841a929703ac32180b9097a1aec0b28109032611c438687151d3a1bbc33f894b01ca0534079814f024e05140948dbd12ee26842cb86630bde42741e789dc92ef185c8ce8643065e3b6c17282e704c60a9c2b689ec929702e40c980eb0e2a1bbc33f870f0e321c2c06684bd0d7605940848471132a0d1c17589b702aa04dc09d8a4713c225dc94285ef1da6188c9378f77055a252a523c31323ad26de05989a1879e25da4cac99124f925de8de89769303165c118495182722f344dd48058832285220dc4191511100620f8ef881d71aec30e84bd0d3202e40c9898712a2260420d858d01d639ac38a86ef06ce064c4c389511302163405c841b01d639ac3868e9d08e217cc0808365100903ae546840102720c241b382ed027603ac374874323461b8c2448bc688370bec2c686490cc617bc20d8f9f08e224dc50c441b8c3a0bec2c686490cc617bc09f847106060c4c17282630bfe14147478a19095239ac38687151d3a1bbc20d80e5221e100c8de89b6900b3a3c2018a84880320144018a8d08062c541dc83dd015202cc0578025137e0e34200918e93031aec30e84bd0d32064c18b907d12a226044d085f31cf249cc4ee49818326163418b860308e2192417d86630bde260417d858d0c92198c2f7899492a31aec30e84bd12a21a6251ed1e124f925464c3819301721aec20a89cd1fae17bc524840324f629dc079813f0c9249f4059895123c212e44db4a2d8e1e1c6438291bf13fd27367eb85ef134311c4301831717d9265630184711ee9260625f8489096641443a747359f5e2a320c9c6bb032639ac39a89870cfe265239ac1931cd61aec39a8987130216344cac7b11492257a4c0c3e107ba0ee420a895906da268239ac1931cd602e435d84bd029a051c0b287350f6243844afc41915811ec620a841915451cd620a895f0e6a28f43a98f790f611cd68708aa714c2180c39a80bd13cd257e6da80b30baa254454f87cd24a225662018ab492af11fc93145938896108c2c98024832710540c94951827e28c405780b301520bec324858d171a11fc909924323c200947748bdd049e164e03892828327261c38787190e1a3a7438580cd01721aec4e689950326254433f89810b2617cc3d84593819a11c44af8959213a039423880cd12be256408083650b2619841ef83b908062ae482389568b2711c40aa84a3027a2564080836507be164c2c2859703e6175412b81812175257e93f80e5213a1ec63d88a6692a3064c32180b90c2e12ec4ca86bb0e1603344c381090e1e1c6430e814d028e054405980af0cfe17544c0848524fe05fc12b89510bde198c1eb83d508aa108c21083ab075a09ac7af812d05492546238895105e210648f7895c8327265435d80b90e1603347ca8987139a1c3c38c870d1d3a11c40c98a3d095217cc20d810106ca28b4072927f12be16341f04a2d88e21aec3858f95017203344c389cd132a28f43868e9d0be604041b281930e1e1c640a6815124fe28b4250907712bf254480d8acf208e257a4a8c95114d528f6562901b14cd28b630e84bd145a1a62517c4210bfd28b67ca84710b1a198c2f78a2d02020d947478a3d203628ba51ec40314c9064e0c98aa6932b02e44c38109027e0bec3248b8d132a12ec30b867f065e3b6c3f6905b05ce098c2b6899124fa049c15389ed8a3e2d8473b84e10772198c28283de9323192476d832f1321265635d870b130e1c3c38c861d097a28f493e812501e203ac0948699027e0bec3248b8d0b1a198c2f789ed132a3c941d985270c4128f609f82fb0d7602e438580cd130e273438787190e1a3a7430e84bd029a02a40578699146219245c684710b1a198c2f789ed090a3c943108a2d0a4e40740804a3184c2468a516d05d158927b6553929113cd27366bc836d139a26064c08a60939b35e41b680f3027e49f432491e1097226862018a9c92a3411c4a84991827e05440598f64930f1aec7e8461f829e187a4c1c2fb0c3e49f24c0d06713cd1ec683389ec82b301cc75140b982b21b8405c47af8b2e198a05cc41901711eb62f991d28173056483f860501721aec56784bb218224f45358ac1027e193c20e84a707721cb62018ab88c7f12a47a0461f87c20f742199038885304fc9454159897a1aec0b280b902b20394079841908e23a7c5284159885202cc2cb830102b110a621480b90c3e02e421484bd0d7605940a68125029e049c20c898305e6317c06b8cc88c3f10644c182f3068e1bb47d58e6b14a210548708a3c88531aec05c841914690406254842881770c2459340b98f5a1b8405c87ad097a) (q (ReplayFast.packedGroup 6 0x15c490e46b188ee1ac23d8c3bb0ae51cfe20c840315011176195898286cf117425e816501721cfc1b3870b0d2a291a39fc0b913c2105439f8ef70832100c58e473f88322bba1b3c0cd01720d9c8338a250a3f04e47ca80cd0c8246121b3c0b9022e03344338a9901fa41ac4f1411786ce12ec3f682fb0cfe045c09f867d0a3e04244ca8991024e25da28fc51f06ce12ec3f6813f0c920bec5c6811701721cfc586842308421ec42dc8e770cc619dc90f47b1827e02e408b83670a3e2ad439fc4bb0b161cfc73584030e16283c525473f94a6499450b458b8c9204fc0798a3c8a3f0d9c08b815f017219f433f841915990d9e1b3859b05f6192408b813f0e7e1ec4084858b0d1a2c6c30782b10b82147c18189bb153e0d9c39f81170f620bec324858b0d1a183c158813f0212147c1818f9c93772734374870b1cd610641dc834305e626ec4a0c0b30b2e0f722c5c11702be1cfc17d813f097a250425c87ed0b161a623d8c73f027e192417d811702be02e4522868d163629322c5c3b90c922e342c5473f86ce0bec324811702be04fc05c87b102121cfc3468b1b0c1e0ac428f830312be28dc20c8ace946f260c20c89f08a3f0b9c153851f1e751cfe09f864905f62e3425e87db15760ee434c858b8b1a1cfc2c586630a0a494a3d8c11702be02e43d8868d163628dc4afc70b1cd6257a51bc419163d1ec6324813f15a228dc55d8f8f161a1c2c20e8e6b15850d9e3248117027e1ec458a836716361a345f687150dde100c5938344930703348ec8982964f0c5c1898a10949b2c9c5268bed9cd6100c20c8b10949b1c543778403068a0c3c18b8a4c962b1ec4324813f06ce250608b80b912822c525e6ca4915c1250608b815f05f6192405c84bd0e2a100c3778bcd01ca03cc589873b0bde250434c4bcd94aa46f44da4a4585f6192409f8a45164f2c9c5864a45948a1c2c58ace6b082a100c5708a49162529162018b211f1e292a3d8c11702be02e458a868d148a49543d84bc78126293a593c9dd22d5291658d868d164e1c2c5224b27819a3e542018abd157227ac19591d91f452c7e5678f8f14692c6e0798438962b192409f83671577100c55d4afb958629245524ab58c9e0d9a507c0cd20da283a54fce6b08322caa544c2f30685295609f82f7221d29167358958822f045c25e868302c9045e25e8117145b0cec0b249cd819a3e54335866d09224602257c3170dd21bb42578f951f56428c22242af855e18e208bc4bd022e05924c2c22f1e1a08a24c1cf95019a0cac222906a822f045c34a86910172106444b411793c202e425e8165022e1a4420c8b3288bb12f40e7c69102c905de27e8e68822f278408b8177097a05940a7814d027e19241a8835b05ca036c07c8047214220e40a78649144e04fc25e8165029a0d441ad82e722d227320bbc177029a165c4c14177897a05943488176822b3f1c08a4177829e192451384bd02ca053405c8359039e3fec51681771475073e0a78649144e254425e8165029a04fc05c835106b60b9c522845f08ba12e48b489b5130a271c38880bf0b3a0a9c0e79126948b04fc32489cd05cd289e85890f10cc5045e4f080b9097a0594513869108e603f4523870f0d5e045c0748a44948f39ac522c4191651289e21c80b9144d28ee1ac835b1ae528b620a89a6944f107409f840313da12e481f4a0784c648524f6c4191639278625e869502c92776211842104d12016061880493431aac35780cd0e1e26824e6ceb70846107424d90ad01f207c4024926093630cac2cf8f8b0cd61d4c7d58f791343434c2458fec92a311cc07e83290c0e41cc7c5848b11391cfe32985af06cd1b8600c801f06c203141f7436789720ee451d8fa4817311c405c83fb0e7e261c33f86e112a212ac25f87150dde0d9c20683cf13c125464a889a08dc302e439f83fb0dc219fc203840f136239ac20c8afe93631c5437783cf0832281a4d0c471068a1ba437586ed095e033438c8fab0e0a12fc73585ef09163f5c0ad80bd14051b8633f86e1081e1064520463f88e218fa4b7c67f0f611cfe35d80b907f612f433f84192421101e25d813f0c86107425382fb171a1fb419786171db60b9c8e8926b202a415c923873c87f702e41fd84070e7e261c2078a7d24f617bc2f98fd716051cfe1fd83170a6741f41a244078d76187425e869901720fec4c38533080e1cfc20789dc8e7f04fc17d8649171a3f5c21a85f7081e11c47eb85ef12de35e41af841d090a2914084840315f612e41c287cf204914ce4c3840705f619241fd80b908e2180c18b907d0a6627344d084ab097e1c2c7ca91ad0cda02dc2cd8e950682188c2f786630b1e24f417980bf136114ce238873e880f0fec05c86bb0c3a12f44c3869905f604fc7df847113da12ac25f870f0e2a1c643778533144e17cc2038a2c944f0bec32491bd137e163c3318a190bde1c148df49ed85f604fc7df89a113bb2c0c49e844913b746fc50549a18c0624f49398a0287f7261c05c86bb081e11c44d08ab30c063f5c2f7862307f61cda4d0caab1cd60fec385493b9f1603f42388603236624ea4a8c3130612276a4a5c51b0c3514f62428dbc832714f40c9463d808618f2402c31302b90c7e18f8a268a6711c425584bf0e2a1bbc20dc31706890fee559929113d1064e29984e083130c3c1a240eb81fa) (ReplayFast.packedGroup 6 0x15e62ad84f10af23b3488d45ab992a32a40fe8cd08b5316a426385aa952f0c2454b502f843a3c02812c6e70dad407630786170d3139ce1068252806b139c1cc80348f5b07048f5470388da1eb218ec7030e9e1b7c18e86071ce53be677c82e8a02f46fc39848bb91761a0425e8731117a05840b1883d249e1752740ce811d0e01e20adce8302b522ee25e8731202e22ec8e28693164e22e245dd0170d1e12f43988b271175405e0b185d49ff70c542994e7381fe39ca7f1c3071cf13f76385870f0db61abc141826f21293c1e84290ae8d373c1c34d4fc787ba3ea60448a4c9377412404a92288dbb26ec36e4a37805628da4ddce9d13753e9601d80f882af01ac09c81569f470f2c88b4fa184b63f8a7cec0911f3329340654f2b8a1a14bc38d86c9047210b241ac0451e5620d2745c1f71d153e5e23f8fac9e47069c2878399005613bc55d842d0aee448a0bfc1f702fd00d601a8f229f2307dc7534f8180a2143c0d3818e9d1713f482f4e8583ee00f40bf4e69896e12ec34c4d97808a0dfc76b8f0894bf071c09582bc830700f40c14a5d807e415252bc5031cd2473a528c5990c8e022a44ec5eb04d50fee48b889d07f6058458449db81fe490244ec88901fa276a3a6c2ef23bd110e8d4837c8883110c220889c8d6b056c7418fa2888b1d3435a8641088a3e0208cc43d02312906079847f026928d6320866a91b70c0412741139d0a044a0adc0bd0656056a0a0c2e105ce05047994551a13e1542257c4af11b526867cb82ed1b2d21560748e8a895f297452b84af14be19f47c844af94ba29043328699148228d452e8a571342215458d8a5108d60c5c25783449343290451a831714ba295c23989a11f6e0394074843914a129765208a3502c2215446d868114be1a3c6868a5c9483236c0af885502c6295c518840f14813e4605c8a5c9f1f165c8174f8b82e605bc14f4a3789d228da002c5110abe08e40024ec18d921b4476084c70cd127362cf89cd079d3dde05c808e9eeb0db41ec4f6f93ba399c2f584a69ecb0c1c8f24f618be648c27abcecb0ace3d640f94f418ce2129a798c10323713c6e210826a917f2abc47c808f159902ee05d8f1b11a60c1c45f4f1b860a0c3446049978976265a786c2031ac1273e4eb88c30636273a4bec109066125ee082923a9067180c5b9473192f625f40b088328a5714ac398497d92f625f4340897e92fb22ac347897d02c634342ea4ef9827e0b6c75b4ef78aa2153c3078f569cdb39b472e85cf1cbd27d66ba90b91b9d1cbe4fa872f2405360613d8d809deb09c45404e2b9b1209d47154edb837e3b8274fc0251e3247b2098c1310246119a698c12b1a613a3e014913b1e623992697c1bb1a5d39de10e903c9a6300ec0e39204833334c40cc4e4585a209aa71cc4f10412445271bc109054538ce21e90529b7b11cc6cfcf99097d365e1858340939b2734374433d80ca06720aec30d067a3dc40ae4d878842415a6abc6e9095e1d0c7ca8979887a25e26a9c11d01b203e2164c2f10591352e180825281633a1c8a840ab815602c40124d4986423f721c0c4fb070135161e3839706d134d60fb85989a630a5478d4d2f843a0602696c085196315740f34c9d9a5a3274658827b04da3522696cd2d1a5e367c13b8d829a5f09bc13e8d869a5b34b469882711a6932c664e8d4504ea355a64ec27f04f209cc71c4c918026002c03c4bed99623274105820119212f362e59158831b063401980371aa5063669880351b2d00160c6800503c90576061810302b92d062428f25004a01cc1d64b27862e11744994b218c0e3d8258fc28704c92c5600e800f01692c4e28290329623005400d80c895f72d040cc4ac38bce099a3bac3b90ee92af6272850f0736173c2974abb89d210b41b486f50d952ad60e38a9f825a01e2522c09303e91bfe52286fe8adf15bc0f94a819c66485c7224a4d87da0fc41c680c4949700f40c24a479a5e09dc6c94a45948a32fc102910c948b081c1048cb68dff35ec649820b22191a6e2908ef48cf715bc0f7466f862a4192247c6170cf5111e2d18f6e87cf05740ad84470892123c24883e70dfe19ba0cfc00d001209a426a819e813f0d7436586f50d36027c1b44a3d801a002c168821503e6136c1354a3787320da22e1c2d50b85283e10c91f293eb352c6a7827b1a5d27b617d82e692bf0a7c26a861324411cfe09c830902b50d9e05c873f06ce27b40af8117082a39ac4fa8a0f0a3e2c6c346895e941f2a9c5248ac493eb29845248a6693db057c20a8e6b15f51cfe39f867d13d927ce084860f148927b638580cd13da419c507815f0a3e27d24f6c73f0cfa045c507815f14de28dc38549598b2e0c04331473f941e057c38580cd022e02e4536906713e51a2639f8e6b13da1a24201841916361a34588473f93da1a242018415083225647d481170e7e1a344f6495982be045c5328a9d157229244ac8f910d0a28f2522c2b1233928f628f8abc946f11744eb468993da0d9c25e868902c927b605c8a37080619fc4f64a37880602e4507815f022e28f451b8139164219047d084a9162610545e64a3d88062a0a51bc32306122b42507c4bd141d28c625e8111141f0594341836691bb40d446e49e18946405a4ddc46b213926660a08a30820311ac08049958c2626624c8c47123f1260e89e914892ef))) (q (q (ReplayFast.packedGroup 6 0xd340c682bf066e013c06584b90cf2129c1a6818d057e0cdc02786771f39118e23184c38cee0fb20c7c34d031a0afc198825503923d2c370418d8d460d3412a81cb0342094c0fb8f4b031a063c5d68bbd0f862d1a0c7c18d0b36063c0f34381894e0b5e3248643066d079e351834d04aa06fc1298231009e032c25c8f9d03c7195c253418f831a166c0278fa9019506360c6818f069a0cc414083370d461efc12a81cb0342094c0fb8f4b0cee37bc6398dc719b6021436086cb2276130c263911b1e6a079a0c7c34d04a61a8c0c68255037e08c406584b90392013c09f818f180e129c16b8d90831f158477f418d869a0954044804f0392032c0a38beb0f75013e35187bf069a09540df81c90396068412981f71e96032c25c849b0942128c1e083e907d60314004804f00ba1b4c2ba8231029a063415f8e430ab6063c6218c4903c608e451986d4831f13c488d86bf0d921b446dd80051bc106362ba834d04aa06fc0e481cb0342094c0fb8331066e0a0430b8467098218d40b28a411d46198c1c08e7b031a142c22086bf0d92063c6e38c430b9615e2369c34d04aa07240e581a104a607dc36982bf06620cdc140861708ce13040b28a4102523a8c1c08155044a37146388e5f1cb2144427a8e8e8da707dc36982251bda37146388e5f0f87157c11c81e31dde4512369c1f70f861f543698c43225e3122369c0d7194632ac11c91448d831b04369911b098a079a3e1c6cb0f861f5663980d719b51f0e36987c3188631242af81e28f871b04369911b098a37840f381e3010a328a0f1c23903c51a8e3df834d04aa06fc0e481a104a607dc065821304221f0c4bb83eb05aa390466483cb09e238e436386a3179a36423e1c093149a2fac3e147cb9d120cc23e1c4b907d60b6489447bf869a09540df81c91b111eee25c8a4d0a26129c2b48f168c17183c30583388f7329040b242d985b60b623dac6990c5a198a309c6131e511eb68d38cba8f4b0c5c4e643f58032007c06283f48f27007c00c80c48f1b461c011478987320daa3c2c3171aad1e0605d89ce8efb00ac55d4167806e059a3bdc215177d1dae04992288ecb13bc6a246e188461b8235dc01f0d7516ee1b185ba8a8b19442a243f587ea008a3b0c49b13c11d6601e87ac8ea7089c87b4099813249a22c9cf8b19e9107e20f85928e7f11d491a46fb82062c82370c45923351aee00e90588b771b84011459d86024a122a2c61320290a1618b82848a7b19444ca44dd838647aa0b3c4f50df6059a222c04507060f5c86e9054888313c473243fd9b1a069c6ae43f79b6235cc0d28e04876f13c488d4361993e33041228c8086bf36dc71382451a25033e61f835e8047008c32486bb019d008e01183f706c2100c3df436182c20ffc3dc8441080a1f0a1afc6ff0e21033e22280230f7e033c1af8810819f1994222878900461efc1fb84dd003e135c00c87ed0f4a033c2e28b7c86bf04fc25d864f0801008e1db85bb07fa0d7c1b0802301721d9407e90110d0620421fec16300450d8601183f702c6100c3c4435f82be008e222875307fa16741fb802306be02fc39f86bd0eaa46441b081650a7a20421b0c161017e1cfc35e8755232246d4340876a86bf15141fb84050f19008e2a2875307ee008c20290c1095d008e0088023003e00643b9859d07fa1d4c2228305068a1bac38c86af06be0d843c4848102c21d647ea877b2025151622283fd0a8a11040b245458a8a1d4c1fe859d083e0d842428161132e46c440845458ea60ff42ce84450a8a05843da8f310f111516220835f06c641dc2a2444186be00441b08019090211043b0477b80d2266a3a9c3b70b7716ec1fb8403101916ee1db869307ee101440a45458f12023c3f843fd87ee100c2a2877b07f91516340877b0b3a0edc1fb85bb0f1a205440b91910ea63de42a2477b8ef61e041db87e9097a1df40478db50fc11e061db877b0fd21f9405c877c8e9b0c1c3a6477b87fe0fda3b8c47f086d1d8603c83ac82af11dc0ab459d8b3a1f5c2ddc40507ed16761db87db07ee19fc3ef90370ef511061af836109023e321dbc67d076e1a3c2ce84450ec21104347876508de1e2409c832310a9167634887de8963364c8778275148d05d60ba8bec895b2a046c08e2a8883057c22044938296129a220c68f076e0fdc20187d4876f1a3c249844507ee16741db867d10210ede3b08641076e04e425884ad0881167622287f10b3a36d4404459d888a1dc43b2849302720c242ce87b502060bb449f459d8b8e121c1fb84dd083e0d8426b899722fe0ac440885bb0b3a2fe2249c4450f121dc40b08758888b100c1fb44418616111422084928ee31e041858641236a0fdc1af8edd0f0a1a3c3c48e6b0e163e5488987708f0346d433e87928ec30d7c76e88008d7712dc09f840087ef0fdc25b87ba87ef292c3fe83f70ec21aec3e587f708e60d7c3c083171a1a467c3fd80e90fe9292e25d87bb8f761e041fb87610d7646d43e547bb8fda1eea1fbc3f702c21fda1fbc3f70ff602e43c047f59dba1fd235dc6910ff6292c81a86bb0fed40d625b87ec94971eec52587f50d061ff41af90350d221fec30191c70f01292e52587ba9b2743bc6a782731b25292e34187fd0f021a5c8a687f68ff3071452543f787ee10643fc50359af21d8235dc6bb0f013b3624e849708cd) (ReplayFast.packedGroup 6 0x10741c0405f8196013c00c848508c63cfc256404f869a0b5c0c7804f097a0d3406584b902ca017c305848702620fa48e1806108aa127c2618337067210042ec8f3f04a60bdc2348b8d083d11a61a6805f0c1600640c7804f097a059424380cb026212e41f4806108aa130c19c82b10c7210042ec833704a617bc8e191a90852039439d840f082a2b52030c467094e018487f43e988b204244be8339027e3d02098c4b90253126c7a4405fa386063c1a6804f097a05948d480cb0606017c19b86990bba176432482fb0802198c1e085ef025202e409880b5049a0fa4735870f0e2a1c6437783450c4214a429688a087d3103c487413181720bec09f815501ca1cec47a88cb1ff62492094c40f0a15017e33f86710cee19d41a6818f009e12f40b28019019612e412982550602017c200849b09460f041f48131245203140ea805d043e119c094815488030fb47ce8408831f032c1dc834d031a17742ec8fc6831b2504129404f819612e41a6804f06720cc433a86770ce204fc204818d02ca063c200848707da126c1e08f46880329644948a1d24ca2b220c7c34d009e0ce4198813f031a063c30e84c70c6a3ddc46c8795124106360658671081219dc1f6849b0319013e02784012386058481684c1027e006476a834d019611a4360825304aa0bdc32484090cf210a439b80f920aa19748c44679a38602249008a4f0cf20ba239bc34d04a60bdc76a91c3019612e4214844f01f20a44149841d08cd1b06349840088d3013c200816109823b548e1834d01961a4c09f84b904a639cc17b821f0c9210a420482e901f2107414e4401a3860d34027813f065e032c18180b70c920bec20483fb0bba17643468e910bde1cdc93e920105d2100423486c116122c1c556860324d91cde1f683c109360d340b28109027e0cbc25c83030252119c200860105d21cf412686c116122c1c56b891112ce46b439b873e8d83102c31ac6c115d50fee1fd86348d170f2c60643fb88161044574404f8f26006476a91c3069a032c19b87cb0cee19c40c7804f02ca042433f825304aa0c04156805f233a0a947698663044208940ea805507f5063e33891c3019612e41a6841d235205948c98145031a170a027c34d066e19c433b87cb00323b548e180cb0d1613040b0804f04a6095402f902d0e8a075410f80f9031e05542518a4c8e8b3b548e184b9052203e40c780c5149a01847e0404f869a0cdc345804e80bf017c52790ff012a10241f646d38112293a360cf7712091a8e20a841915b119e614381d48b871074253444f869a094c1188bc7089d14a65508aa5017223ba256d0491f060f049144463890a01dc7c1444f869a0954129801904621dac0ea441f811205340a3841f094d102625c845507d2129a200c4b90a520a721fdc1251db10d8e1fd8b0e85b7493c4fe40198bbe0062159c14d0e5d079e2048e2b150106360f383c1018900661a6825306020062027c34d1a9500661a68255037e094c06580190566013c198833705b6126c1e080c50d0219f402e81650252063216dc1450b8612b2027c019028a013c1a682550392094c7a580cb0972118c19c836302e2024c16d82d503d60314200805d054a113c3094363869a118c1598019028a053412a81bf04a6032c25c823109ee0d8c1c085c388aa0fb2256c4b907010d8e1a68339028a470c06584b909360d8c25083c1077e0fa490682e90216184c06d829d0252059475780f888c700640a2814d069a09540df8253019612e4197864f08024834231823105d213dc2e1849b07820efc1f480c50c221a0402e84ad08cd170e0a284b91edd14a624d83ec895b04a40b244638126031402e8061069a094c0f582d50c9e483406584b90032051420082b3009e09541f6849b03ce05940948eb3089f06fc0e484f908133bd425641e780ba018426081e6856700640a2814d009e0d3412a81bf0392094c06584b907d6144c2dd82b3081219e42db84a7241a3f3c27b84f90462024c2e184ad04da2e5a204c5bd1e763d3a159c5bb01960fac00c8145029a0d3412a81bf0392094c25c8331066e1f2c89484630cf208c48ce84a709ee361a00cc34d0196006422a849b0566130c19b42b38032127c1a6825302aa112c12a81c90396116409a8165044a1a3c210841d1d2213e42ff4019869a006415984090d310ace1a682550396059482282b3018a113c4be4409869a00640b282550392072c2048ea312fa0174062844f811249f2204c34d04a6102409f864f089e0ba4108927c889f1024327834d04a6295409f8019019612e48c5834d04a6059419782550392072c22780cb07da0f0421480c5044a00547998e90898f2814556891124ca28fa204c4c723860d3412a81c9003205940e5897d1482032c0c7840909463e72204c253221e05541128a4d0942198c2f784090a5218d6582841715ad14a6294854d8832244a294c0b90a17105456d4409881e142c57584091659142e7bb8905124214a449344c7869a094c06584b90a2644a433c87450166051c8c540198982470c0c780c500ba018400c8017069a09540df8253019612e4233909f0f9604fc214821103ce0ce414e8eab09f232720f3c4b90cea119a0c7c013003a007c0448ed8831b185c25c89971fee427c030854d018a02240498230809f063c02780cb031a3ea40f3418d831e)) (q (ReplayFast.packedGroup 6 0x1b025c0cf2507652df64348309105906361f28245031926660768998968316345a08f748b5f16bc0f58a3c871712e430c838a96830ef4870836d01da2d022dfcb0d0b7d24fe184893e8e271904389437981ea0de25aac41d1d012cf6070856896431c4c1a08449087a3d9a089c06b0226250a589c1eb03d213840128619229d2c0e2428f0e8bf30c5c2fc4b01862a0c2c4604aff862a0c5c4664afd862a0c444e94ae9862a0d0a56cc5a31a292b56122894495771c245474ab58c1e38da555c51d1d592a7e2e080cb0b46348a19ec4670a420cf2540d08d08cd293e1838d9e830b08ac0c2822e949b08ac919822e94970c4c50d4a4788ee0c3407f8605068a0c7c93686eb0d5e09dc84a415b8656056a51ec3bf0ae5280e1f689f58942128c172415b82b641923b5c2f90ed5243e18884730682280c7dc488193ea2aac4408afd121e02e43488b009407122487448819102058c55549f5921e27d4501888101722bf2519c58f24ed280e3468b0093eb2bfc50189f50f4a2c0a4fac88115fa02e433e8b0093c304e48af488191021a045814881921e1a3c5808d0d02c222024e7cfeb1f2527364e689cf1b32082c64d49cf840e082466b49cd99c636941028e5a9393069462042d981320b624d1d1730dfd06160218184933705b40b98c9c932b080c633473784ee37e22d5c7371bce16ac0fd8d8e92d3440c70b49419a5609f46bf48cba2f61c42058c47f025602c2450cb131af1186e2f1861a902f09fc6ff481596fe2e5413b8ba48faf1f5c69b481198a607e4622480d9a7a09cc6fd480983f209e469b48019baa32f40ff8e108ffb383c65d81ff1ba51fee4fa87fb1af608046b047fb93ea081c71d47f79c0232d41058e0683e702340f947f5801647aa3f8ce011b9a07e46b947ed865622523efc7df23c62334190892a8fd3305c64f81a719791f969058d3a8fc32f4c5ac81ff176d1f7e8f188e68f271e4c6b947c388fe1f0a3edc64103b60c847f089c88f873a9c3e147d7991a080c69f47d583de07b42668eea8f671ecc51e8ee88f873c1c7d645d38ac2174c7a14325864a1f0c1048f0c8f87324c0fe8ca68f771eec6bb47bf8c8a40242b74553a13e154a3ddce1903fa37423d9c4cd099e1e5680481f28a0f141c82f426584ce099426d801b03e51e4e7188dcc8f0304fc1734249827209223bec4d51e291dae32487ae8d6b106420789688493190435a41d983b209220acc10702b1199e24486668e8b19fc19b43259af6375c0fd8cbe863f0c347c4431983e241a40f78143094d0b4e1699218817702ec3c0831f06320c9446f431f863e235239fc73f0e8a35a41018c988e8b08240fe8cac8e7f337c6d081fb1be11cde2d582030412359237cc13906121d0c1a046c5a3123c9c92b46c18b924082345c68b0d370c5418b88c48d1727fc189890a8cf313ac0d48e648ce311f423342918522119a31ac72f23f6079a20fc41f0aa918ce4f987b28c430654153460b82121a6c154450b83ce049c64e44fb81d217cc6a744f3801a01f2278c6390ff21cba263c047030912b62118f1a88c7190418583410e2638cc376440d971630442138c0c83a307441fb871087930f2434543b1807a070454f42d78386061204ecbb505ae2e3c20682d7171e027410e849f093a10842118bbb076209ac134828705cd0ec616b8b8f013a08745de8bb905ae2e3c137827117023d145e5409d85ae2e3c04e8f0105ae10345c7409d85ae2e3c5e5809d076210360dd8bba87630b5c8558b8e813b0b5c5c7849f177606ec04e8bc309fa45c46978154813b2e0416b8b8f177606ec7678bc1084e103459e84550896149c1cc83b1013a43cc5aa409d883a268c24d809d01460f6c56a440d97760b5c5c7903d05ae2e3c206849f043e08740aa440d807a1074211812b01f10b5e20e842317760b5c231840d1701118e0198463178613ac16b8bbb025a2ed40e3835501020e4c2638ba7034a143c25686c70e2e3c7429744c785ae2eec09681c70102118c22a844b22ee00fc1d54469807e486a231cbbb08d22e04231827f179511a616b841d08d22eea261c39301010b5e5da8b3d00520b5c5dd84c306aa09540d081c9036212b45e18ba70d8e1c5c55e80d7178a08945aa44c38052171c2ee8bc509e2177c5e181a9095a1b1c38b85d91792143489c44ad85ae07dc5dd8e6509e613ac5e584631785107e27d83ac85af0b5c13d841f177911a6211840d82563e921f5c3990ef90b5e5e5865d081a0b5c5de8bc504120faa231c421083a13e431985fe881b10345e5444f893e0552206cbb517760d5c3188bc509e2108420e85ff09f2141445d8bc3089e2f0401b8bc3176a2eec22a844b0e2239940e381b10d8a1b1c59e83b1174e1be438b83990a1e28dc4d2840d0a5d113e5dd81a103520af40968b3c883f1084211827517720bec1354401836644821f5c15116a90fa62108423059e09aa1c0c2d7174608045c742d7840e07e45e2418f889647f20c6c5112262458c2d34131826206346538201196d063610582031b9d04c665f8dd703fe384a030ce8d1c0d017e286802903520e6c8688e64809f0d8c559401981960d340278019077249542ec818c8033032c02783850032470c25c834d00be05948e084c1075612b402a922f156a48140de83eb0bb219dc87f8253066e10a417b844f214a) (ReplayFast.packedGroup 6 0x10ea47ac31711e91e1618b878492630a0c13b90e2924b3fcc166491d8e12296247dc4031551230e18588c291eb0d0c3c2c6e90f0a03347ca848b0912460a3a6c48b09121d3246ec1510649223e182834090e7122c24486e30e9921c620a8841881e2a6a410c5ef1fae2a1a356c4cb21691a5e7b9906c8aaf46d44864479862e155c419429381fe1ab2142c8dd0509095e340868f04ae0a4c34b82eb05f60c042ea847902c221c443988590c0604e4420447985261a5c12b81611041095e149869705f61a0434782570d2612f423c888f082223ea12bc69304ad11e6566920711f1095e14986970602175417d866108f205441ee83e11d963a9c1928257038e16aa166c641059922261048d76905b0c5c580405780ae016c757466788ee180c5c685f30ccd13ee416808f111111e6340829305fe1a4c27d88f905260bfc34984fb159e1a3c17d8acd14d6406c3a784790e3220cc560488f95662b4227dc69305260bfc27d86610cb21a3c17d8301117612dc0b0815102921044447825311e923ee4788ed5156123d647a92190649223e15e8ea703860f841d7888e91eb2cfc06b8b5691ab133486c488f882e2a6a27dc2fb09f60bfc19b44fb85fe0a4c260816102a2053c32f868f05f6498c4478ad1158a13ec439488f911e318406b8cca911f223c46a88f509f623ea142c285228628e2461c323118523d619180fd204e29b2447c8f50646299a142c285111d235642c8323104121063ed8840911f452c46a4805879e3dc4402486185623fba415c30711a10a4e0b082928e73181c8dd429385261ce4349868f05f620ac175868f0d020bec48e815105d610444308bb9111d24764988939153121862028860911f29ec49c891490c324742fc8a8290572a54496473985261a3c340889b05f6219c17585f910550a4e430873885230a4c148473985f61a0430e833b097a0bac26092630e72013c047882d1f922492430c68108f2218423c82fb111e11dc23c82fb0cc20bac0a88fff068e1bac3578eb112721efc202891e9d6323b47bf8a8c911f223c43485f324f620b2430c2fb10c111e623c926290c30bac39cc8611ed611dc3018d0d0e7217cc47248618c0646c440f8eb110c13b56301808f238e298a461c3211185320606b8c80956723f40478ab2932b265460c418983123dc48484995932a311a574c45d0dd22ba2768caf308162c3a61ecaa508162ac2122c23f048a30f2759c0d501ae322a14bc0a71d42053486d4295852a0a5a675cd0103f633aa751cea318351d96015876493df0fe42078ab693d327a491289ee9d5704ec253497192e23d5a2f6cfe90bda39d2751cc4903f630e2747c03d1e1535862b38d609d1b116409a4e2b9c5636ca4aac40f12a93a262088b089d0306bc27e806380c645b273ec12d1ff937fe6ba8c5303523842032cdff18a5018e28c911f00ca018a3b8d1eb00963d143b84e7ba04a1d820f8c1f703e11c7e27286bb0aba1c7a729c2351ca50ede1db90cf0d75394e00c8e528e97015c3a54e73807a47aa715ce2b1ae9018e0318ef69b773ffc0654d899bc239040fe8d88834736ec62f81a31b11395e284804b1e1609347744d239b3a07f46f74d1d8012348a636ce731cae0e6c636423b84763472739c395072e31ba71cc40b081e25926d6ce391cb508ee11d8cf7046a340211dc241047636b26f4cc3918e207f46244d1d9a3a370411b8de89c8737a46ca81fd1ca538ee6908c85041233aa71ccd9903fa37aa71bcceb03fa3402719c08321a919c620e86709c63051c2b48abe9c57068c6294b8f971e32da6ffc0d51a152fb6097812108cd0b6604c82d917d907be0fb81ee9b2713f47824abf957e35ea6c3c0b322e10c6e081831a80ff400403f4771a1361dc415e4c0b8ab60632600cc0b1802109c5c340058da200126c0c50d0a22370a6bdc147094d02960fd80a49ac31cac32483188d531aa47684d5d83920d5412a4d578ada352a6a7c0a5217a44525d1c39b1745029601780a49a97084483a4d45811a1cf214bc29708cd1a8e20786a29a47132c0ce45c98b9244ca67ac1bd0d99337e0fb91f2995b14048194cab88de3dfa653ca05011e287205ac1f701692fe60358bf8993707dc12b48f391e602f48ad48f391e603044614973a25a25ca64ccb09011e2cc2603ca3f011e29625fcc06d12c92a568da8a94927f04e449f49778ace25dc5f6cf5903e92f3607084a697970c1c4674a97979a2f2c54b8ace97932f24559830914f92f3647c892f061623a25e5c317064629aa5e4c3170646298a5e2c9771e252f0e0478b2c9783220c413808f112515be0fb8e910cc615bc3fd4bbf999236240fd8de0977b07dc1294bbb979e0cf25dcc6611ffd2ede1ac83511c7d2ed622e89f08f130ee47ba43b5876a1e224c5c67f1315188630c8620975b042c8f34ba7a4962bfc495448d82fa08ca05fc0bd017e12325d2c58d20f249547ff8ff50cc52e3e62980d11a152af682a8232888f246c22388ce8e731ce431147bf8d261a044974789a1020b9a16fc2df0f7d1d9627487888ec317345c746bb834e2af233cc0290cf116d601587648b63004c35d437988fe0de22d6c4950ec1008e2d885ad0b6a008c270409f804e027a18dc31b1f4129460538a509747069c795485588de21524bdc45f12f52e3e11f8e7c971b03a47b046c18a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x33c008865d064d00460268109083a11fc1fb86190716134c007801103b2435c84280f506f60aac1568fb30bee10ec067819900160de41fa841d04aa163c118865503ea129c16c8248809b107423f81090016003c008837921ae421407a837b1f6617dc21d80cf07ea0fdc00484e11fd239d425382310ada013487f83f0809b003c07a8fb30bee0044067847f087639d4193810903b20ab41558255083a11fc004804d0722265c00680f51f66033c007837b0bee004427090850876435c73a823103d63b4c19e810903b20aac15683790d260944892433d819e04240ec82ab01ea10e423f90d7009a0de419e85290cfe11d2294c379009a12360b083fa88eb30f40b084290a5227a4295852d08ea2b2c6a48a68867b107423f8109210a03d41bd8439009a076415683f70aa60aac743848d04a2185c33f833d04aa30fa246c0cf01ea3ecc23f90d7001a10a476943f587ea138473a85710461094606783f70212076415682ab01ea10e423f90d7009a0de420e81610852066419b82a90c0212342958ed104a212d2295c0b911fd12d64f18b2711d509464618250891b2c4c4b98aff04a30bb438940cf887603d41bd8439009a1074084847f03b20ab41fb85531f660aac84290d71d0e0de40b0927d04a21754067899f131227148d889c2819f19fc067425181ea10ec23f90d724fa04240ec82ad05564214005824f217d033e32e841d203a0cf412880ce887703d432f8fb287ef03d47d9865f093201341bc8fbe87eb134c1c583c285fb080467342c1858231f41058cf08583081c1028c8884c307fc69b84271ba5092e0ff8dd084930b7415441d988fe0762123c9a30ff5076607a928c82fb19747cb4143828607a4843415b95f60fda0abcc5d04da30da060c69102c603040ab8a1d0182055c494815f02b61a0c598817d04921a54596417d8d062cc444980fd20d61ae436c82fd0c920cb409f869505ce076459641578182055c34a84191259055e34180c102ae1a54518841902f7103c585415786760d9c5d840c18182055c125868306b205ec3ef8e9a82f703040ab824b02be056c34182fd06b20cec324832d027e1a54172826302f62c4c5e08b8d02fa1044488417d8c063ddc0cd8a0482f71e3405985970919030634a83510172055c125835902f6030420c88cf167e23a2060c68302ae092c0bd82fd06b202e44688ff9018223b425c8e011c06091c16082c31c1237e46e6877d096a28e40fa417b82b61a0c1fa80b902ae0bf41ac833b0c9204fc00f82e505ce07ac0bd8419161e02cc21d417b82fa05ec503415786a21b7c341835902ae1f7c7ec415782b61a0c0af86df06b21a540ab83f505fa192409f801f12be0b94173826103d614ac49388270cce2e8c2c989208a570d6434a815f0a56286c1958fd88a57180c29588310336253a295c60306b21a0c295884b0fda3f620abc8951256287c5978975162603f405e86b102ae17bc3b58a928dbf0d443aa80b906b21a5436f8419119e23a41ad8b3e8eab057c05c833b0c9204fc34a841910522c3c7d7840312462af448d46df81721d5235ec47f0d9a42148f58f96864f421486b823282b7058c193815b11b21a5420c84ae864f058c0ad8695064e24b420c8928864f1a0c34a815b02be0bf435e83270dbe2eda35ec15b0d7a181434a833b082a10645878907129224f4491475588323fe235ec15b02be209c34a841910511a8e20788c682b7056c351895102be1a0c34a84af02c6274c52d891d10a6423c0cd415b8d4625440af815b02c629620adc1630d06214c84780fd02b51a8e351895102be058c3418103112628745988607203e1a54248907116591a8e4a8868314861a540b18abb0d4641b435e87551de24682521c6050206058c0adc13f011e1a545218b09160a28140ad901e9487192417e8a5512b2422c8ed495182be02e44a888571462103c52149518d0602e419d83671762254455a4abb943e1c244ef424984922a42351cabb165d0fee35183fa8337066c0adc49102b52ee6056925e975b3da45d64bb182be103c4434247847a091c1218dcd1a122f1c6d84ba38c3a15540408bf9220a31925c6cbb1160923fe207841511fd247648e8a90968302cc88785912085247648e8928967f0c847014b3d978a07d2568c1e71f4e1cba562c07523ed1ade07680e2891b1234568432997ae2f5419e43278d6e0c9c19488cc8d6f1adc4954551958a1542589cc9912552c3e5d88912956b103c587491d923a2cc24b9ca9111ce023c53c454d881e153218dc6410c0e0c6a3faca4d03ea1fd488547ed8fda209a333c92b124e233433389289137012455a44fb89f6226a333c59f0ccd229e4b988a695f7455457d401f803e004c005801b123d2c066ca82731c69280e1c28a028dbf423c41388d9119a24ac49380ff064e3bc43a787190dbe4324738495f84c6257a568cf6d045e08cc0f481eb02f613840858620923f3db474f411588e603f408a90d28b4314dc31c44f38e523b4c09a801509e50306065891f0b821684060835b1a292b163158ff0957b10745864ab59dce2af2559c5cd174520366da880c939f0c444e7465388463aaa2e4c4e50b9116be32985ae86f717f41bd4a9585622ad2535c3d71959299e0b88b12901b0de45a0480990122032528c0a914a128e62568b3c8877165c841437b86f6) (q (ReplayFast.packedGroup 6 0x12ec77c905a839f19f407ac1cf117a073c07a89af081e065a07ac1cf03a220f407a870b019a073c0cb81170491094605c819681eb073c0cb8e6b081e105407a89af149226a2124c98f20ce25fa0e8c197097a0744111c11102c9083e07f900483a31a0c0e881cf1179074634181cf032e02e434889ca839f074407a8197039e1054457840f083222c445c840306da41e445941cf83a203d420e8197097a02e40e7879d041e05942018d7901e626d425c8223131a418420c84ab138e10544d6880d134d088e09f8649106a49f2107c1970172073c332833b06ce07d20e7c1d101ea065c25e8b1b039d07d620789ac83d702e441d41e98c9217ec76e86631e7a41520ecc6030ea107460ec819708d612a425f87150dde07442ea8943115507660e885d5062e3e7c0cb41d588d612a425f870f0d5e32aa0e8c425067643f20cbc8bb032e17540e88989116e0bb40e88989032e175409c915f0e61065e0e8898902be20dc45b8683138a47a40cb89c283a3074441b815f03a9075e7eb80f483ab1cc445b81d51386175433e8b271389075645b85d503aa0c4c39841d58baa07544e284bb116e023c4d581d1106e162c07a846d0be649b4224901683ab1cc445b8b270ba9074608881d503a21a0c4e241d183a2065c45b41d1822207440eaca2d0ba907464e18603022204fc3cc879b067620e445b808f01fa26ac15089a507fe105c4d983771381065e0cb906e8333362c13d8e46832f1a344e087a50e61065624584890595064e74183e682fb3da47928f1e81eb03d445d89b881eb22d407a89bf02fa061441c417d82fa03d44df81858f0a106a0bec15f0ba903d605c867d137903b61cf83a508cd02c60598980812f05c4840404d8022042423f841d09ae136430c804d01621f3c25b84bb092e126404b80f51332057c07682ad049e0be40be81e9004a1a640cb818482fb0b9c143908681db057c058804d01da1f0c127819500ee14ec0ea40ed81ea004402680b1083a11fc08487cf092e26640af817d09320e1c30c84d709aa132c0768299030a44d4292853b04a905f630c84d7021218841538197049e0be448f40f582be135402680b1083a11fc08487cf070e03d426b84d309b2064c7eb84bb0cbe0eac72b8433066e260c5ff8b9f04f22e2207ac097083a11fc08480b11cd21f3a04bc0b10c3211fc2fd809681631354008817d03320744058826b002a03d2058c1d1033205f40af80b10d7a013430c84d909ae0044084847f083a19244cc81d705320b5412a858f030a08c4233808b1de5075e324861909ae247c0cb838f08ce061412a41d1809a057c058824e8333057c05888db009905f60af80b1009a11fc20e81090716186426c84d7002205f430582a9092a12640cb80cb0d6e093c01281990446083c04d4199816201340af81090c3205f4154824f032e004407a417d82be02c4026824f02be02c4026817d05f21d1412a417d8022042420e847f0c3201340be828f02be02c412a8199030b116c2ec85df0a4905f60af80b1009a186426b84d509960044084847f083a0a942908499227e093c35b80ed85f2299c84340b1809a04241568621069a004405880ed00e20c0407a40ed855a042452040b1809a094c29a82ad0c3204240ca862108fe004407991510162116c2ec85248163094c33f858b066d01364ab861909aa134c008810908fe107402687c3016205f415382a5179e1f3c84f846703a20e3c07682d50f2903b626c84d708fe107485d87fb14d63e5c21b865b01da3f2a0bec619032a2eea058c619021211fc20e82ab055a02c4290828f0512125c24c82e513060ca2058c2ad05620aac02687c308fe06140eb80b102fa2ea4452812b074e10da0bec04d0f860aac15882ad030a232c0eb40b18f8602c4388916914d605f2058cba9114a02c42c6855483af12ec25b8bdd0e221a640968b38830b0ab402687c30c32136426b8011021211fc20e909f08ce0e3c4db81850dfe1c4461f812b1db106167eb86550022107423f81090f9e1864233838f1fae136426b808b11420094076843707a6194a026c61909b2135c26a84cb021211fc20e804d030a3a447d98f970cc603b48fd84971d9a1f3c290838f1e4e0a9405582ad20c608ca0c2c04d0182135400885fb03b20614156877103ae0a2411982ad149a023423f841d02120e2c26987f5133207aa0ebc233055a2934046849908fe1074084838b03ae1adc0f5c4d909ae0094065845b025a019a0ebc0c109a645bc3fa418583b212ec02680c10c32135c26a84cb002204240c282a3054a065419b8a4d1332299a0c2c1d9092e013426b84d3099600440c2819505321fd400f8a06830b07642fd80c1009a39a430c84d909ae1354269810908fe0a9c0eb85350326061416a84f283af186408482a703b20304026801122a629340eb807700e203d20ecc011083a11fc08487cf0c320666233838f01eb136426b80f323523a8488740cf819e388c2e58e24819f173c2e68e26809b0134113865d01e901362cb858f01821864008810908fe1074026821b0cba3e5c06791dc809b165c114804d01eb165c2c780c10c32042423f841d1f663e5c44d80cf8f9e39a404bc2b10b410136008865b009a12640798154809b11fc20e81090716026430c84d909ae1f3c23384a722a20e3c04b8934802311fc07a8fb30876) (ReplayFast.packedGroup 6 0x3a82194c5bb1ce90c9e2dd84e0804b16ec0124321864236940fc8df48643081c1008d6a8637030483a43058402374a12dc25b1afd0bde490808f16490b9e4a08d7485b3030412380f48333066471f411f9d8e05d2009c01324ee2b42009c1e70e5e2b4408f80db01f2399c328845f027e11642298fad07a20b64009868102c90b6626d84cf01821a542cc411f823a1cba009c72f023e003c56881e701b6399c32884531f5a01241738e9109b6117c22c82d901e604fc3f190b707a2004c82a83c305ee1a642ed90e685ef47042e98e9685cf16ec22f845900ba3c6475a802485b31cbc0f38e6708a6119431c8ad11f5a0124748865109b6117c22c80f3027e1f8c85b83d1002641541e185d31d290b2e461925b11f9056e0d0815a858f2e5c5fd827517c50b16243863885571cdc69d42a9895a2f32152cd4d1c5e09dc72842a3a18e323212dccc3041238a211dcb93092507d61048e2904ea37f20d1ccc304ea32ca010c19500420fe42018b04832b1014208841915e9008658b840f15ed005e6db8e1f07d6388a007c2a3001e005c3bc401d8b1e03d200bc00f05460aa43db8195002e1f6411d801d0f9a2c6c010401d8f6e1eac0d181f50f56040c3db801d04b605c40b681730cfa1f7419a86071ac609ec36e828283eb1eac3db825b02e205b40b981f504f20cc46b141f58f6e1eac0d1c67d06361f720cac2a3001e065415487b6832b003c15187790476003c15180170fb227cc010c75d003a04e4326885501ca0bda00ec3230cfa1f7200bc2a3001e06543bc400f801e0aac11d82a905ce1f12007c2ab004208ec088801d054605c40b6800f02de005c17681f5054a0b1416382cb01ea429c12682bd00f2068c3cb42cba37a08ec01082a5058a11cc37486ed0dc63eac25f874d0f510b1e0a7840f082a0d8c87087ea858b08ec01082ab05da05b40b791b10c820c2c2318b210682122c37486e31f2a0b34165866b0f4e076c139823901ea0c046af41f5804246d4155823b003a1e0c4d08faf0cfe2062010c01d0d1a07d43c7801d0cfe08ec23881f5058a1d5c3c8860323221d3c38c8b7300424172162c2a90eed07d60fa823b003a1a3415480b90f8907d600e868d03e90aae346801c83eb0654184823b054a07d440c42a58cfe00720cac0b9047500868e68782803b008400e823b05460654184830b0f21065625e8e790dda3eac73582a50556065416386310d3106560b8816d03290aae176816d02e6266c28580e5055619042fc8b210ead0a96176814f0d3210e440185f90f0506560a6865d02e9008600e823b05521f1c0c28776803b0b1416c8305003a1e2c8da927b239a1d9a00ec23b05463f4416282d9060a0bb40b781731fae17bc93d801d0c2e0424152904f055a0c0c4ce876c803b08ec16283050bde49ec17684710042003c00e8017032a1dca182c23b060a0b1216cc2c505b208ec182c2a905cf02e43bb42d9858a08ec16c84a901721e0a16cc23b05da1be42388a4f0edd0b1633e823b0832204a155c791236a1da2154c2fb055108ee17382ab05b208ec32182c50f7a1e1c09c915f0f450b9e340823a858f05b40b98d4285570a8c11d86810fa108ee15182e705560b1c12b82a904ae0cdc3d0877902e205b400e816f02e6005c06280bd047633b41368d1685ef10e43e642e785560b1c17382f704ae0aa43bb91af0d1e1e3a17bc2e7058e0aac12b82f7055246d468687c502da05cc1a2825101ca32743188d4285ef0aac173816105ee1d6c17cc2ed0bf10bde12b82a885cf0a8c16382ab04ae05c40b9879105ce1f1c09f908685cf1f74176813901d605843b442c78556095c151817102e60c0c17082c70fba1f1c1848790858f05c40b982ab04ae0c0c17082a3058e1edc19087a0858f05c40b9825706060b8418a830b0f3d0aae15187d1101e0aac18a87a285570a8c3e8880f058e0b647c382a30fa2203c15582d985d60bb415487bc85570b1c19f86e91f2a0aaa163c63b0c821ef4162c2fb24190aae80c880b0c661d8c59080e501d210e43ff422b84561fec07a42a385fe0a8c1a780c101ea05c40b687fb02da05cc1a582c68553192490642a38d2a1a0c0b8817305c2030407a82a305520aac0fc816d14750aae3e087c709be05c40b684d902e616f43cf859f1ade09b46ef42a982e205cc17087c10d061f1c26f84d90b7a1e7c154859f1bdd0aa60b8817305c21f043e384df02de13642de879f0b3e395411a8dc68547030407a817102da05cc17882a305520aac6c181fd058a0d5c163c65d03cd0aae15480c101ea0bc416383571c7d0aa606080f505e205c41ab8de08547030407a82f102e205b40b990bb0546359c0a68808854705c40b682a3058e43e2151c1731bf50a863b580f484a31bac35786e91f2a03347f689791f6d08c63948efb23f508be17b80f483eb1e141a241eb86b61fea0ebc30101e904c6098822f01e907466b88d7f04ee34aa0bac23102ea03d20e7c1cf1182279418b89d6839f073c189915c839f23b418a88de832f0c244154195860a223c12d86e90dda1b8c7d58195097d03d60eb81cf032e03d40e8811703e9075e12880f483a3074407ac19701ea19fc20c88b883a3074407a81d7131610640cb41d7832e10640e780f50d06175433f89c724f617bc2f981d683a3073c0e8819703d6206a124c64f027e))) (q (q (ReplayFast.packedGroup 6 0x95c3028fcd16e62a1a306c60724e1147e7c883de86470c8c09c81db124a419a1edc64905f61e021c5c4e50a1e069c29742ef9c3236dc11a8dd682c7134c1dd838a822b0fd4338410186ca3dec080406d905201b444c86810cfa02fc4c3889680db1994306882907b60bbc0b1811500d90bbe33282fb027e0bbc25743db90ca20a428f870b07b6058c73586678d1e02fa306c69102c620a2036c68f00da02fa0b1c89707b617cc0b19003112d136605982491ffd058e44b886f0172058a1edc66502be223408ac1150cca058c0af886f10522c9c42641158cca057c414841d0cca057c007811510ca41842558403110a1054445887909720ee41c2847b086a43843c4836d1d320f6c1d68a5100aa03ba08ac41d0cca057c09f8649081e100c4428b0d111501b60af806d11322234735870b08ba2132036c06d249e075450a406d822a01b45678b2b1f5e1a44599411581d22b0405c8691165101b626f80fd0952409c39d81150bde01b403584d90d22045c0bd44d9959a2a8c79e895c82bf057c0b084d88c13182430683790652198a26cc69909b202fa0fbc337152907ce0fb81f28cb707dc6a2411f83ee047a0a1c1f70f6503d60a180f4848f07dc1234653a48e03d2212c42501e9025e04b80f48ca32d0407a40ab815603d200fc01f01e9030606080f48c9f07dc8184297852e03d21fbc3f701e919360fb91748c9707dc6b045af8b5e03d21dac3b501e918fe51980f4823707dc08d42df83ee0b7a0bbc1f702ed141e0fb85068c7707dc3ea431983ee0c62132c1f704c90b4e0fb82d28c6707dc7ab463183ee45ca310c1f72155184e0fb8ee08c2307dc52b460b83ee40ea0c1c1f7030518067c780f48bf307dc76d45f583ee3c022f6c1f720bd17560fb867a8ba71dd407a45bb930a03d22d0c1f720d116760fb8b148b3307dc513459783ee42ba2cac95901e9164e52a80f4885310a407a45918b3a03d22c7c1f71d6d161e0fb90f08b0707dc395456f83ee47c21c7c38f01e9154e0fb91aa8a9b07dc8b34535a21e03d2296c1f71d8d14ae0fb90ec8a5307dc776452183ee42c2285c1f71d9d13fe0fb8eca89e707dc762444983ee3b220c3c1f7030d0d360fb8ec286530ca407a43498b0e03d2113c22701e9088611080f4843b087407a4217842e03d210fc21f01e9089611280f48437086c07a40b3816603d2056c0ad01e9086610c80f4842b085407a420d841a03d2109c21301e9084610880f4814f029c07a418183ee0602127c1f7049d07b60fb81ec865b160c07a424d849a03d218dc59101e908ce11980f4845b08b407a43018b2a03d2114c22901e90b260fb873c85071ebc07a42498b2e03d20b1c163017d049e27f8326817f249c0938b05017e1a445e14127817e030407a8127151e0bc43418927165e04e43488b2d0c061f6c50d4127817e049c1a680bf124e049c50d80bd04921a0c5978649027e0bfc4038283210e27745868b170b82032c56c42838c9204fc17f80c101ea402c834828309a6136c2b3841b06921a443f290cb144e2f742e14283818241a48058649027e0bfc07a8449063616c40498a271a162d3c5b789710dfd049e05f86830492192409f82ff05ca27745868126849302fc17f8649065a1e043418b2f124e04fc50d832b017a049c586845908ae2de45e38359054d049e4938a1b017a2cbc1958a9f162d02fe49382c9165e02fc33e8b2c817f02fc257850b158d02fe12480f5011e2c142cb80b3050617bc27982c9165e2b1c111889124f62a3c1979289085236ec05f81271a310a0e1648b2f0c86092407a83010f5e19f4141450ba4ca286a279ca4b158d0bbe37d82590672424a164c927158e2c9c50d4283965a023c5824253861a1a5a124cac705e6249c14182fb03ee09245638a1b0626094c5748e0d065e2cba141c927158e2a3c177813922be286a124c4f3165a286c2578249151e076c16489268493249c2578ac705e60bec2798b2d03ee286c186833f0dd61c643818b23083a1ba436d86050206142c1418b2f04b20922285c927095e040c39c8ac689e72b1c1798a1b0cfa2cbc5638ae9124d136633e8691068e13cc26c44df822e137a279cb1b030a2cac5678a2309c30c4c7cf44df881e2202058c0b101e913663478691068e2b1c58d867d15822b3c7358bb50e1511d665c88891c310d1e1a3815f11f10d1e23a8347124511d60b0892701e6103c48990e123a90d1e0b089271cd61c54377834711d23f8c467434788ea05844938e6b0e2a1bbc3868e9d0cfa24b431f834701ca0bcc07a8a550a9911d623a892e89af0fd431c447588ea1c54249c6ef1286233a23ac6650676058449386991cd62c6c491446d813a2f440fc8b9088cb15bc046822a88c732d40ff8dcc88a7305c0ff8c4483eb07d471144498c9203045d04261a166466413087ac8877381c6e682011c0107d61008dd4800b1b2400241a383ea068a21bc10b054d10ce2dd8bac884b16ec5dc40978b76025a055c5bb0155106e2dd90a8852f16ec14b43f78b7617b21dac5bb07690fd62dd8fc487d716ec30943e78b7640321e8c5bb12f50f0e2dd8946872316ec7e743778b760dda1c7c5bb244503be2dd80ee821716ec085438b8b7640aa1bdc5bb20ad0de62dd8fe886af16ec7c2434f8b7617d21a5c5bb0c210d062dd864a867b16ec76c43358b76) (ReplayFast.packedGroup 6 0x882285cf91043902ae2c180ab1f22075a055c6f90156160c20e8509084218b42ff40ab8df2160c20e899302da126c211844b0a1609241ee80ab158a48ca285c583009610744c9816d0a42142c211844b0b622b1401246f98b063e4420e8993093a0a0a376c49d0cc51b7605380248d5f2d445b5827716b51a5e5c58c1104ee2fa2338c5f9037e030412a46119cee05522c1c45508960eb422a844b0ff20eaa224c09d16ae07fc5e842f58d2e07fc357426186b60984060844905ea160a224c26122320d6436e86ed0181098617f86dd01820d6c34882610a4248e41ac83510f0211243f2426181820d6c36e82ff0ce21b741ad82ff01821a44308899304c22204051835919690aae1558e0a8ddb32d470082051ae51ba6005811a8dbb0d6484b865d05fe0aca1a9c3530cba1b72372c5cd1bb21b7c70a46e39dfa34d432b83d48dbf07e46be46dd86b60bfc348835905650d4e1ad835304551b6e68385cd1a051b661d681cb07551a5e34b8cc88d8739041018cc88a3f31dc6378201189912462d084910a3d1ae626685ec8d6b1ad405f841112cd1ade3a5807880cf116422a842300cd12ce2598e4285fb377471b820705f91ac6619820118750bf617e8ddc8d4b33ac35246af9aca32a41028de08d4f37dc72f81f91b4d1a9663f8c7d03f23212190c3211b591a5e65481f919291a562d085d51eb207b2160c2c11c7516be00d800d0169135e0bf8181001a3cba259c4b3040207e46d044b39ad2081c6f844918236002c50742d98b060b6218fc0ff068a1f4c37486eb0db61abc49840998132437c11541fb8c0a0c7a08cc0fd062e0d147e186e90dd612447ca86af023212ca017c1fb005d058e266816288df07ec6a7432d801e135a192d10b04550bae06a82ea841f11bc10740b183ae02c2117c00f06f1085619685ae8287050c10a40f5845e03d20dbc1b71cf908b6192822c8d2342ec11445e7851a42320b9c1730bce0c9a342c335094d1a0e00787468b7f44d42df4297815a0a5a1fbc30107ed0ed67b683b48cf70c2c32080e905da2c82119c6ff046519b622e89fc8b47204461a432b9a12035462841938656168c0c9866c8ce304c42c390ba87c32094423881c80cf019c012431b81660c6c1f0460d9b1218346b282071bcd18360fc82011b1d0e065c88bd1040e2f6a0fec381013a300c0fe8b9a898b32d40698d0888f3104c23c436386c6289223cc2eb184d0d8e468808f06c5104e06a8c80878709241f040178146005a1c6cb35166e129a1a1c4ff094d0cee2258e8c8647070474243098b2649f41ed80ad24010bde5368a690172237a162c60f0589079e2d083dc826f04dc0f3427597fa09d45cc42eb81a6305a166c33101760b32066c1cf0596230c18380cd11a107460e882eb1a7209d46a042eb84e6205a166c2eb059907961c68334814b12b4163402f805e021405286a70d4a1b0c3688e65098a0792175c2eb1b4609dc6c242eb84fe38f2166cd471a6609d46ac42b7881e104405f426583ee1cb2129c41923a907de20c8405156d076e168826483ab08d479141799bca392c1018cce826f053c25840cd826e05e406684a905d60c242358d9e819b05e417581370df212ac8da80cd03aa185c25d800f03ae076c0fb8849108a0f0c42184130cfe01b20fbc13702f2075c0ed81d50cfa255c05c8a1683ab05e417588f503ae04dc0bc830905d646d40ea81db068604e43a184a912ae28620edc1390612076c7b241d582720c2442781d503b71ba44398742819b05e409b80cd03b6075c09c830923ca1ba43c287430dc61d344ea41db82f219f405c8137236a05e418480cd05d6215c4ab8f9b14a505e60eb8257059a02fc12982b702f204dc09c830905d6212c0ed81f70cfa2252166c25303ae05e415b813704ae0bac42586850646225215bc1d7019a095c15b8179026e0bac33e8a5b0646274a15bc2b7026e0afc19d83370cfa05e215bc1790d1a04dc0bc83090676075c1588bbd1c05094e8da813682f304dc0bc81390612095c1758939105e212c38085ef0be63f5c50941f7859a1b94814417984ae287409b813902f104de17d81370cfa094a09bc1f7017204dc4f184e112ae2a2a129c1f7026e003c17588f503ae10648de815f0dda3eac735840f082a2a3453e880d14ed07de09b825705d60adc54981f704a62a420fbc68d019a095c515813706760adc0a480bf080a29fc32c841103ee29e42568b0c856f095c15b867d15210ade12b813703ae46f437587190cbe277c7eb91bf20822a1a129c4791042400a128c2f7110104de17d813683ab49741a1413784ae0754431923704ae075c8de86eb0d5e32ac54380fd05d603ac09b8253152646dc1288fbb1521094e07e84bb0c8619f42e18973077229fc40289de83ab0bac0ea825306861e14434867d056d07560ea867d062602e44f141d5862e0bac5be847301fa07545468fd301ca02e421c8a98856f02e4433425385d611cc07e907a819b03340eb415d82a21cfa066c2eb02ba0adc081893f019a094c17d867d13c503360ae830f15121ba40669091016e0bac3c28103127e094c20184150c1a0bec542460d93fe3a642078a0a82bb1834081825705d6057417d893f15250576321867d05f60524081830f04ae0bac49f8a891522277c37486eb011e057436d871914f219c455e8a7e8ce3)) (q (ReplayFast.packedGroup 6 0x127c16e8632814b1194119409f86b6005c1158233011a09cc0604061807a337a028c47d055d00d64f78aac804f09940fb80be802f005c0eb401b85620b1200bc6610cbe018400d809f05f6053c0a888dd014a0d3401382811f220c8c143825d002e014410191a51b52375462281a70069014664f87e9197a32ec60b803580a200d480740179f22005a052c25f0fae052410180a48293376c13b8dca802f32fc62c82ef002d027e0a7814b013d02966598cc304ee323204fc01b0cc2196432f809f05a2074204fc4ff02a20524151825b094e09fc256881480370bfc32f801b05f605dc04f867f0c7602940ae409f85f605dc31d81490cb20bec0bb84ff031e053c00d82ff0cbe018405284b1013e076c75e8e6882ef19840a88061004e006e17f81a30376198412b82fb02a2006c0e1817680370bec17f814f034606ec32f825703da07bc00d84db04d60b340e1c2ad02c9068e17f824e82ef0cc405d873e82970bec31d4143838e093a04fc2d109fe027a066c41d145d01860eb815100c203340e185f90cbe05dc15540cd8cc2197c0a180cd00c212c40d181d082870bfc11685df028616aa066c061019a068c11d862d058e09d40a5865905f60d0a11dc1a30bbe052c17f8e690cbe196417d80a50685068e2ef82ff0287072464d40cd80c2197c0d1865905f613fc11d406185fe0bec06681d7097612b434a81d700c2033433f8bbc80c3075c0a181c300c1050e33082a480c305440eb80cd05f60a64330814300c10a6625d84ad0cc21a543c940cd84ae0a9c2ef86990c6e075c17d84ad019a057614c8694819b0a9c0eb85f905f6198419b80cd02b90a9e17d82a70cc20cdc06682cf03ae070c3dd42cf854e19840eb879309fa17b403042a783ae19840a18337019a18c423a42a384b62e4c13fc27f05450a960a8822c85330cdc0668bee806300c427783cd0e4d09d613a8be484e72f741c082c884bf38a469f82771bf9070e0e1861284bb0a240d684d684772e4411d404d8bfa17dc0268326846b06b47a2421d845225dc119420b839e0b2c18388c306c505fe353817f0402081c6b741ff85e20bcc17b41df81aa04b40c041dd9dfa0f5455f418792ca103c4b041819bd21ac410381f9189d05fe69186a682f3183484c82f5177d05a693b852124f903464389088814725544ad409f85520b4a013c5ab02f20184013809f132a39dc0518ca904023322051c2030416378204fc02700c216ac04f80a3040636ac0d5818109963c0c0688cfe814732840d581811a3a05fa04fc027013e00ac1ae84e50b5605a428780511e4600d47c08281014632a4100855d046a07746648ccb09e6087466240a3804e027c05186ba813f01842d5809f0406082c6f1850b1bc1027e03085ab199a32a428582010d8500d636787170d961bd41cc8a370aee0e2a013c0610b56379c668816b03fe02147208e770a1626547248399004e0d7427480351ca240bc29081ab1a9a36fc02881870d96027c37a80e70ec9061e028850f02d63e04216828103be061c717821d84ba097c34e403583fe39042858e4909d217bc10e8621030205fc6a682a50996002401a84d70de60a043648f81033a36fa10ec39906ba05ac0d081ab1b7e143c05185310be617c43b286f30d9213240ef842c81471c7437a80a3146d081627484e709ca398a0a9c153040a2e0c13c8b94840b09bc1368b7e83ab2d5c5e882051721060e2b685610455054e5f38b9b04e62e1a074d1c113763a5204ec0550049026e238830d063d019e0338151083a019c10f809b01563b8c24d80e902a6080404e83d90c79054e04d81d517ed03a60ea8bea80cf02ac20e8ee30136019c24d83df11020f245b183c716d1026e330849f0136483a033c0e90cc2019a074c0e900ce127c90740e980ce026e2c3822080cf07540b68421083a108c22b845901d2054c02380f923f609a40a7814d024a019c76f82d5054d019e24f849d09361e0414c80190136019a0a9c21d02a610740558ee3059e087c0c185ed180213341008d4b01390b3e227821d82a603a40ea841d01563b8c210842308ae116410e81511c8a0fa4134809d054e080c0d58b6316a217d42138b6a82a703a420e80ab1dc6108c0a9840d1da649f40c1c507043d054e20e8423008e03e40a6812516d2035c5a640e983aa2fdc074814f01d2126c20e80ab1dc6054c1ef849d0306198c02380ab083a108c7a280f9049a12320c1c2cf01d3054c24f861102a6126c20e80ab1dc60f7c074821d089d03a60ea833b083a02ac77185f917e22d745a18b8517e60f341cc80e910e9054e0b6849f093a010c0a9922b02a20ba41728edf011a00640334153843e060c0a982cf8a421bb20c1c183013a087c021841d01563b8c167859708190b3e10f815104020b3a0c1c21f008605b476f808d0e4614a4266818300cd0b3e10f8043083a02ac7718597180107560ea821f03760d5412741d5837610740558ee30a56160c10e902f1cee188430985b10d2e1be424f849d09361084211845508ae11642258b630d5e0e345b28e45059e09a4144809d16be07545a94697883a02ac77184210846303434b8b4d081a303c134828907322ecc0d389628df3160c0dd821d02fe002c69784cd040607c404e45b18c421084211826b0ef61a5c35782030139160e20e8423089e011c79c452b8a56) (ReplayFast.packedGroup 6 0x192238c0170b3111b600b853488cb005c236414b802e052a231c0170c11116600b8600823f005c08f4231802e08c20f4c01703d1004e00b801285cf005c1734457802e194a228c0170c69113e00b9208885b005c328441b802e106a0a0c0170281007e00b801e884f005c6ff440d802e3602204c0171fbd0ed600b83b48803005c4fa43fd802e27321f8c017210d0fb600b896887d3005c3f84131802e04c21f2c01709e10f8e00b87b487bf005c64e4233802e08ca1eac0170b750f3600b8d428793005c82642fd802e0bf21dcc01722d10ec600b9178871b005c6c8438b802e2cea1bdc01717b90d8e00b90f4864b005c1924355802e1a4219ec01706790d4e00b8ca2869b005c5ce4343802e2eba19dc01719ad0c8600b8dc2863f005c6cc430d802e3352183c0171b810bfe00b8e0e85f7005c70a42f5802e31ca178c01719b50bbe00b8dc685d3005c60442e5802e359a170c017192d0b7e00b8d9482eb005c0ba42dd802e30e2115c01704550b6600b8bd085ab005c5e942d3802e2d1a168c0171691055600b81548453005c11442cf802e31ba166c0171c210b1e00b8db2858b005c6ba42b3802e306a157c01719ed0ab600b8c428557005c65b42a7802e314a152c01716ed0a8e00b8d1e8533005c6424295802e0ba2147c0171a010a0e00b8dea84ff005c6e74277802e312213ac0171851098600b8c5e84ab005c71f41df802e03041ad81df05b20d4a0efc35906b603040ef814986b20d6c06082550292161c32e82aa84ab005c3fb41df802e425c0a685ed0a0e13340f9814f016209f40bc40b1802e02c469e4179802e38020a8cc5904023112058c1511a7d026e302809a8153005c05880a90cae05e48bc869108da09820bcc0a90b1a0952057c0171d46035435240a9802e0d4c058822b02ea003c13a86930bb2029432a87b104ee032c05782fd015205940ef817884ef005c1dc85b302ba2e9213ac017045609561a9825484c3051c1ea4255977a02c2125c01704962c046a8424b849634cc1378d84849709e48624247802e0c0c17080ba834f005c93385348287005c6ce8e5d076e31ca040c01718e6306c2ad8fa280d3005c715405f86ae468a019c0171c260d6c00b8033010231c2019c0170066035c66c403384c2005c0198e5f00be175c79b405f802e0204638805f1b3600cc72f8d571bda01a46e28e5b02862ef400b80330bb2397a0a1c017034e19e435f86c91d8210b47298d2082670584036405f8376017a040c0170066397c2ec801704aa071c7204069802e00cc72f914118e2035c06a8cd90da63482019c24b002e0204019835b00d2093a040c0170066020466c813301ae31c402a83b11c8104ce00b82470103005c019821f1c2501a60dd8e4080bf093c10f4033802e01a46cd859b00be31c402a82610102092c1ad8d31038e09940a18d551cb639b401984eb0a1a1a8436387170a5e0e4c1ca807d007e3962040c0171c26005c0d08d9b180630141328e5b034a371478191571ec6148c1478289052a48bc0998175010244745018a4484cb0d6c2ef825480bf005c6cd826500be09d4720405f802e166c72d8e6d09d6017a13ac0171c26177c6ae4265802e384c13280171c82072412d4265802e384c6cd80690b36396c275835b049e09946f68ab31b8a06c47204265812616847cc424b802e384a034c0171c26005c1328d21049608446f68f4d0dae1b9c11f855f00d231c41f287611cb609d42e385a7080214446e24275802e01a4638824b04ca08446f68d211e9a1b5c373876104be396a132c35b002e01a4638814304c3005c720406980d2005c69080d518e1097e0e5825d86b6095212dc35b049d095e1c9917c8497005c123cd2101a63362116c4f902e508167ff90431d5907ae007832682a7053484b8017045a08142b185610aca07ac25b814702a60772116c017040a12dc2c282610692159c2bf84db1d7e3bf45de846c840b16142b285610afe08148248020840b16142bf83fa83d70fc41f681470811061e71c8187082a259a0e1c0171a15010e04680430aa6141c93b40a5845a029493b8630814b005c05281eb049e1a4c116814d040a1cbc1ed84b3038602ea102c017014a08b40f5814d00321cbc17e814301aa06020bfc017113a3272020c017045a029402092010c9e0bf40f580d50302050c1594041802e08b432685af03d6029412781a10bbe1764349868d0b8e01140208039075e327439781b124ee18c40bf832103020e6c102850d0a5e1c6c3838b1f0966034412380d507c6435417e4247847a27f44ec91b10b5108f618a8243047a16942ad8dae8477005c123422d802e05d493b85d503df005c33141eb802e07ac1ad823283d7005c0f5822d03dd07ae00b81ea845b0d5400b82b2814b005c05241f7802e08ac0f7c08d04e501fe01d807e83b716dc51e41a99ab606a44e48c36835306a41fe409d8072022404e41d79cf63d320e0c1c11d1d008e011837b16c1074626a84cf06f20a0a0d1c451209505de00b872e80ff11f403f415d8bee17f41934151840234da0a7ce171c5208046ed41498292425c04f41498182027c2c38017029e05240aa414f813e03042c3835b002e0d640aa8cdf001200f423190ff171d052e706824b1971027e1a980c105be030404f856706b6005c5a5916903aa0c620a4c4a50932)))) (q (q (ReplayFast.packedGroup 6 0x2640f1450d83e20f6a18cc64906310ee61bd822b0702163a0eac3550772075432543d18c7e0ae2198c107066a0f44198448d890e123423344c78ff2131c09a450b829a08ca1c2c38500211206240801081ff03fc7ee44ff9442493c49641fd839a07f204fc09f227d034604f80d0848f027c123420b813e082a051c09f014507fe04f81fe89e7027c45f42f7813e0bda013c09f004d0b2e04f82ca839f027c0e74285813e0a12278c09f152d13a604f8bc889c3027c77240bb813e02ea26fc09f228d133604f87ca809f027c02743e3813e0f8a25fc09f2039129e04f8e68894b027c52f448d813e25f2229c09f232910f604f8ea487db027c55443d3813e23c21c5c09f15610dde04f8aae869b027c5564343813e1f2219cc09f15710cde04f89ea8667027c5324315813e21b2189c09f14d90ba604f8a6285b7027c42c42bd813e29a215dc09f05790ae604f8698854b027c19b4253813e27c2127c09f11ed088e04f88f8840f027c46f41fd813e0aea0f8c09f067107a604f8acc83cf027c56441e5813e2b3a0d8c09f14dd066e04f829513da098c19c418f88a60e642464171813e0ae20b1c163093e1264252818d02e20f5c2c08f9106320d520b8c18d02e23e44119418d82c6051c2ee904302c505c60a381638b1a3e440b1816583ce05d20b1cf9102c6127424b865b0151058e04f83d707a601140c7816308aa108c20e80ab070207f40b8808d014a093c0128ff500ea3ec2055c41d01563b8a0b1c3d707a61a4c58684a7013e3e44065816305e623cc5bd820716d9058e04f8f9106f6093c0d080a508be171c1a6838b0bb202340f8855906b6058c0d981b10f71058e1a182a5031a0ba209cc09f049e0832099c3ed02330ebc008411780ee004204dd0490023046433f809b0022241a04dc011013604cc53a8117027205848da806c8273004409981190626058a099c67f0233046404d8a77022e0bb408c819b022e026c53b89e113fd026e04d8011022e0594483924f13f5026e0088133002204e404d8165120e02e40b1c67d15dd026e008811902ca2bc2008c1e9002219f40b1401183ca058c41186810272079448481170022026c46240118022235c0f2c11703ca088c20c813902c2499442142238022079442881e982c207a20f2c1e503d3106409c41e5822e00440f2924f03d20d144ed89d083d3045c9278011061e27420f2c1630d0e0b6c08b419b8232242a008c01102c7045c08c890b13fe493c20c813902c221f2008c09f0d02088c3408139033604e42e38253027202e425d867d0fce07a4573841d08fe03cc7eb804d002245444cb816303ca1a220f4c117027213844fe419b904602e433e887a82cb045c34981648327027c19941198336231408b8193030a1a3c09c406b80d604620cdc377022e0c540cd813303d20594036431586ee045c0cd8315027206140b28906862b045c349924f120d066e08b83150b3e1334335866f091210f426f8715097e04e43d2819a89bf1ccc08b44cd822e0c547f5437786ee058409c81930cca1a3420c815e86ef0ddc4708823022e0c2c320819305da19ec5908fbb12050dde26684df14ea216c2748377027113a6347819289bf0be408b44cd822e1a4c0c2813886ef26c44ec4193822e0ddc0c98693099a241c6868132899b045c1bb819302c2066c08b91c51a1a210a1bbc11712122c9c4fe41338d2604ca0cdc1170d26241c46291c50d1e242208bc09f06ee23bc0cd8139022e027c0cd884102710dde04f88ef033604e45308377154e4184255836715350dde04f819b12de04e20cdc09f11de0584435869315461a3c5528681154e180c0cd89e683d304e41bb81e91636137c48141e982ca07a21bbc1390d363e7a189c0b90271064e30e8193027246c4299831513b1064e04f866503261a620f4c09f0cca1a620b2c1930cfe1a340b241938c3a19fc0c9816502721a2c299419382ca04e405c890a8187030c0c9416582722bcc484840303d20594336870a82cb04fc3f38e6b081e2b9c1bb8ada8273027c0b2809f09d22bac09c8a731542241426684bb011e2b5c2c58ae5132227e404f8aa109d22bac18985f3126d13a604f8aa10cfa1334482413993f2027c482813912a62a82250c4a103dd139e05686dc899b13344fc44d7813e088a266cb2715d9106e04f8bbc83d3027c0f48adf02c221dc4808a9d249e27da0f4c901099a07a404f8a9d083629c48da8877229a46c456e8b1b15c1133605c8ae08837045c2078ad283d319f457140518c9210e476e80490bf6183c2a2805103d214e420d44ad8bd617941ef43ed86c60e6c25641f3846607cc11542e787da09ec1734491813e059201ac09f006a103c47d41018bde040215ac09f05690d6e34690ca86b30c4c18b8a250172492a0a4c149092219740984331823a05520efc4a302a90306198809f8182027c1ac835b03bd0d465a580a883bf0f3409b814d0293197411940c186a205240ef80c107b6074604686b903e1005e00b81d08997005c63644c9802e48fa139c01704e5066600b81988877005c21d414f802e053a224c017089112ce00b88008963005c372421d802e0872256c0170b45075600b81d48703005c1c0448d802e1ff223ec0170fc1060e00b818283fb005c0fe4475802e147a0c0c01703010b0600b82c08133005c04c4065802e) (q (ReplayFast.packedGroup 6 0x420a1c00300223b9c883818e8273315c1cb8e1c825f0f8c15c853706f104ae00c80ed846604c40b4863a814b0ec423286570115019628191071a6a2354259403d9616101457c4019807a02940328011082e105412d80bf0b1a06341ec85a1003202a2052c0650022102c20a803d07f6034433f8b09140a02945748910814b0194052803d8d26106a00cc1bf037a000c00c8475007a0e5c1008df2813305a40f640658132096c09580ed01520194097813902860eac226865a8287026409580ed0152096c032812f08b6196a09cc25b0a92106a097c44b08aa1b62032c065013104ae04c812b01db0194076412b813205942c6841a80df1a4c00183af009201bc87382f30069026620d869304b6026412d841b0d2600d4248807705e6000a093c021097a058408f84f300da049c1fc89131a1a013a093caf7011e246a08fc411080a2be443f804f121a34341f640ed84b606f40df83ae81cf12fc21b40cb869603b2064c8a7114602e44b540a585e60342051c64b00160a940a5409d890a0042044cdcd1a1238140eb8e088103145c28983f280570e640154069827e0a5201ecc77072e398200cc39b072a31d41008c4a8017002c16581ce801720b40cb81ce800f12a421540059c8e09541388e2c8007006400280030bbe001a001c03d0016000c7c88174800700f4002825b0342002c01980190b8e168400185d901120824034808081130b8406b82dc800706840d581bf000501a62ef85d900060cec1cd80690022412488e406981aa035c14c403d800a00f4032c18d08350106020853b06f101062608f2d06f100f67c880450c9e15bc005818101aa0bf2014d0430c3e0552005c00b0033106c002400b8bba0016002800b00320f5c280806714d60e0c23d841d001e176c01e86570cba1114562845b01160f9a00cc007001613dc00c800b000a0b5416c81470dc500662ed800b800a0194044800b07020dec00c400b800a3a2c0054019859208aa005cf91000d002636682328007000c0038065000a0114044800902da002c773899321ce11ec5888b808017001c00290970066171c1e28163042e0a9c16682c70e3e09fa004c00300ca001404481d3007a178411580090a5a02ca004c1d3000a00f41158065225200cc00380450c9e16b400482d305a21f8a004c2cd058e0edc1624005854e035c15540038bb21774349800904b600cc005839301ce002412d80330b8e035406b800305de0c841a982af081a172436080b30422006438d840f07f2028c1838707047a253a001c0d700060bc410f81428007035c0208003063e0cec014844104221afc002828280830edc360809d081e090c4a7400b8012096c09380108013001c2e3824d031a00240088ee70082002c02285dd0066047c1fe839b00d1010677390551fca0292004c007049a06340208009015f47d4065400980de002400580c90d260266581849080df264c90d8f090a0a0292020c007049a0634037899301320e0c8ff80408133264c05780990582035406982b281331ba490d406f82561774003824d031a00cc2ec80070b8e01bc04c8eb2825711ec1d9845b1e5a001c1ba8373083a09340c6859d016a0de404541278726061c20a83ff01663ffc4b640e7855a0b3c17a85c90d821c6c1e580050566084413b409d81aa035c04e80e700320a62073c4e5043e08440a18ab305c90276186821f05bd026606a80d7055e0a8c14c84e515660114900828e80df0ab417a8c0b04e901a604082dc80a70ae4023c64303dd00f60a3814d007a176c27b806f00d2027437184f70bb6011c3a980b3014e086c32e868f0132365c8808555248a014c74b409d808e0b62034c03d0bb601bc27b8147008e0b6437180b30d6a0fec03483a90742039a037c04705a900f6037803d098204bc248403d813a29ac00880470079039e01c8efd00fe197432b800f25360c04231834b0571027602382d500de00e40a681470ea602741d58ebb08c211541c381dd0d6e3bf4256812d001e049c0bb409d80de01f60a6814707ae01f4234407f97da1ada037c06f008e0b5416c807f00de01940d18f831c6501fe2608485092101f632e83c880df29ac00340538bb600e4029920480d31d4c03484271ebe18dc0bc406782a634d2029cb75090a44dc01c84f700a62f6426886570662427a029cb75090a44dc2a8800f020a0272023c25b044900f6166839505fd00ae17f83051c3d001e1d784cb0021000e12d820d043e32bc0018c87010e088467186cd19c213bc1ae855d02d60cec0c88ca5046e014c33486d50d3e1bdc01e8c1d027200ac0068047000e323c073827d04de0dac6728cc700de3ccc140818a807b087c19d8b6700ce00f47398ce504e209f46638ccf191e179c09584a500fe1ada001c25d0b8e087c3668191194a08846718ce109de0834657855d078e15ec39087250da21bdc2da8c1d007a01540cf807d19620e4c0018368833f087c1068caf0442338c2ae91eb19ca13b473f87210da219a40f18c868323096c10f8191198e0cec0cf8ce504fa333c647828920c6133c6b6419fa3d6067c1448cce83230cec138826f199e339411a8c8e8273096c10f833b027232bc1108ce31e1647ac26784e319ca09742e38e7f04fa09c43908ccf1ada331c36486d105120a041438ca5032233720f1c33b0586006466e40998456) (ReplayFast.packedGroup 6 0x11ec01e80ab0056000c00e8ea90d9a3cb41d98f83158a0574020821700aa4354044405588b60cd42b4404182da0cf200ecee70056068c4c9804b0a12473c0b68ee708f6010401e802b0006015400e8657094e000c113847b02da3cb41d983f70712036c012813d0b86025423c4057806a124202ac16d03de0de423d8f2c8083000c2fd84630c7100f64c98ee708f614240b68003044200f434685fb0cfa1a3c231812f0c7100f602585091e16000c11089931dce012c284816d005609340208ea903de190c01e82b88083000c0df821f02da015201fc681092100d64c98ee7009605b400186bd006a00fc10f81bb02b20cf201fc02b009602ac4c98ee7006a01048e7847b02da000c01f813502b2117c082802500ae139c09840578caa3ae201fc02b02da012c28480ab13263b9c35e8035239e137401f805588f62b1419e403f82461af40d691cf09ba010423d9283087200fc0a380570976190c8c68061158a0152030c3870c2a149202bc161015e0ae201fc003042e048c35e81ad239e137402085f708f64a0c0b69197007e08bc02ac16d02ba000c10b85f70872058414b826707b607c433f81db0cee033c1a380bf080602e458e403f88f6000c1c3803f052e143413340418cba473a01fc4bb0c2a119a01ec04103dd00d60798992805700ac01a89931dce01dc35e403580560494015812d005600fc2218073001e0cf401a91ff02ed00d6001802b007e110c039800f067a139c211833502420a5c053839f074a01dc0b0910916363f5c21a85f7007a134c01a82b9094e265c03f8267087a0ed201ac4d3084604840b0867f2046031c02a923d006a015c0279165068a0184201907d15f101864b991b1160d015e01a840f07f22c4c4b991b116310156090861b22c22fb43138bab113d00f60158fd70bee00fc22184351636003c0018073067a139c2118121052e0e9403b816122120134133803d0cfe07c4184815b0192103c453403d894e032c15c402b802600fc01e8f090a0a102401581ef24ee127424b8055215a05340334055802600fc01e8f090a0a0df41cf83a5005607bc24b849d24ee133c1ef8267008a114201ec02b221200fc02a80651d5214147f2842f073e00f48038491002a17ec2fb841d000612dc02b814700c23b4c7998619053a0ed2030c2bb079900f62fd8003014e10740078075004a0cd403084910caa1a1401e80e3021605c41e6403d8caa1a4c34085fb0bee107406f8467007a48f430d894b09a603a4861403d8d0217ec2fb800f04ce18640ae83bf00790196009802b03de49dc0378ed700ca01ea037c14d00ab004c015823300aa07bc93b864500de071c228406f802600ac0ba805503de125c93b8409083a324459e4055801e00fc7548fe50bf60554248833d073e128c340869300aa0fbc01e4067967a05d2032c01502fd01161469258807b049c08f803d07f22c72009ca5d073e00fc234802b22121974009800f000601141c7847b083a01845aa8f1f038e0a2c08580f5014e195c10e404588f63ed4007841d00060c041a48171056a01d40e3865700c2045406c802509ce0192009c47b1f6a10740228061026e004c54040659d7208a2022c00f00060e3c180847b0692019c20e801d00c22d543a58f1f0216124425e8681066a029c02286571d263ae41aa81b30b8214941fb83290536066c1058198805700fc00185090156264c773802b0442089c10c83d5038201d403240678bf60cb2032c003003a019425b84b9004101960018221044e13140b68045867a03bc04a86570d0900ae67a802b1dce0e7c01f8509132602ac88480450d9a01d432a80610bee1d64001821702da022c19a84e709221a0491480890ad238c4193851b1d5e10cc06f824703e2380a030c4b70921011667a802b132605348e7402b82623b9c4c9803f0a1205b436681c100ea0cf4077809309890066152829e8007006401580ed0006023400c802b04e60744001c02b003208ac00183230056006421d402b8006018400c802b03a9010e00c802b0296000a015cb4b000600ac03080a88057000c01c80b50032029403080038086000c0158019008a0d445a580670a0213dc0994045808a000c00c838104560dec1718003003208ac1bd8381063201160018019008a191c32b81f2808b010c001802b003208ec7ad8045015213dc03340458086000c00c8f5b076202a4232929b008a04ca021c0030032075411940038006010c032801900de127c24c8099208501be032804300de11c40aa406f8cae3c42001c64300ca0064021814903de000c2c3815480071a04001867d027e07fa021c065005600640378503220e34d4305847d0892159477e80a30cfa1a0402184792092024424880c7090a3e4487240a380de019400c802b220e11f422485031a6a3bf404cc13f014501be0328019026201bc049809880df019400c847880cb074484b85070032053c001827d029a02c2021c14300c900ae068806f003207dc03780430032000c0a8812b09fa14240fa802b0a1213f408c412b8bda0342021c0d100de010a068c06f0255026600c8233013204c2037c69300060bcc2c685db00de034401a83af21ce0e0a037c0190b1a054c00185db0cba16241738139009201bc1bf41538bb63e4400c8138829715340ea4139875e004409c83950736315209cc3af0272))) (q (q (ReplayFast.packedGroup 6 0x105408b4007801e001c06e80031fae03cc6bc847f1d0e17dc015812d016611b419e8ebf00e21af41e6404b8196012c003c007078a39ac38a86ef01a2036405c80e0800f000c00380e300ee024408081a681c729ec05c88e2800f039400386f114f5001e00180b3000d012e06e804b01b202e42078a7a81c30f3c4f1404b8006012a06eca8b01722392065c40f019502fe25e80d1017e2c6c33e80dc8197025425e80d1017e038446981090562032c520814d01ca239400388e281c3025433e80d11636038408482b10196183c07184e91f3e2202071c0770462137a070c4bd1636034405f80dd850a3e7c51440d1897a081c17b840f05d219f41b3409581a2004c04a868d10cd025616d80dd006a0344009867f012a21a206ec0d101b71a4c00940d18922034442e8099080a217a068c0d10d1e219a068c4bd011e207a065c48710c102fe06580bf01a20c3c065803501b63e7c54540db806a181483f8419002619fc49e8a8c81a300d447591c911c902fe05f803505023f5c0798d791586034420a806d01b3103c47140d1806a000c0658281061e100c05c84191506004c2e9867f000a064c12540cb806a1064060c68d002502fe05f80c1006902fe01a867f0d1a034420a80bf1532032c39a40d18d1a19fc01a886910ce02567fd883e800f1cec00385ef06ca0252065c035000619fc2078a7d00da0c6a064c67f002500d6064867d057a2a44473897313be0f3c8df86eb0e32032438285ef006903264738a9323c6032422e89de819324cc15e40c3870a0fca060c419002502fe188860708e6243c4e780ff214502ee0088fbd00dd02d61c283ee813f027c24640b1823609ca057c14703b902ae00183d080bf04ec02f40a782ae0982052c00307ed00a603b8028800f11ac00340a3840634b200bc003002d026600184d8812f000c1e1409580061162049c07707b9024600185908117000c15040838006165203fc00301e901ee001834880ef000c124407580060c02008c3b3002101ce1d5801080df0eb4008406d86da0042034c3710021019e2a4801080cb14ec008406186de004202ec5430021015e29b801080ab0e84008405187520042022c53f002100fe1d38010804f0e240084025870e0042011c4830021004e012803f0026008c01384bd03ca1a3c0f4860304a613cc00184d901860ce2012c1610049009e00180bf081e0ddc26c802680470114011815f00da004c9278a22808b004c011815f00da03f418b8d0d008a1a3c05f847317e901165938a2080471a0401284908027011400988e90446000c012806d05da2f2c02a40138026008c49640138cfa004a022c6810025008e01184af0026233c33282230f7e291c012806c8047004c001813f0c8612ec3c5867d25120cbc3408347125a0f6c00f8fdb017e01b41318faf1246107420384570b7e0a842c980230a3a10c407b804501cd004e0098057000601442f7805c80af057c0368223000623a427882ed0d1e0152028c061095e057c036805112463df43334051919e057c036892f0f16088c21c805100ad01860af806d044624bc18e83110c0e23a403085ef0bf6248c10782930d5612243a4406180060176150868f056e244a009c22302be01b44978003125a11dc30191b111d2192402e80bf00c207643118625124617bc2938457231249dc15086c5002647042234061844624bc249874080bb088c496892f1ff6233a02bc8a901ca044a02ac0bf1b7a3e6c24584ab01d6248c489804b816609240144047800615f2020c54b002100d60018249008d009601a8003017e0d1c012824901663ffc34440358cfa057a012c0bf02f602fc05c8346803b000c1bc801c800b0014347805680430d348dc8910800b001402b401d865207ba002c01d096e00144c9804b0a121b340dd82d71dce11ec055816d00563cb4562847906f20cf402080ee803b00ac4c98ee7009600d400282d70d9a06ec0d18003044e1a048e08693096e12f40b8847b015605b421280a702fa119c09d8aab019e01b4279812709fd006625e804f09f623b42298a98800b264c773847b0a1202ac0b68003007a00741ce80050d9a17dc2fd85490a7606bc1948327045e129c012821700aa119c02e8021094603842b9867300310086015816d1dce007400286cd0a9206bc29d8003132617dc1948509064e17ec1178025042e00f41ce805508f602ac253846700ba15a451e8061004209ac00a90d50655008614f861b0d020082030c9931dce11ec1ce80ab094e1334233405d827e0fc47a889ec80ab02ac2538509045e022c10b816d0096042c02a8141222201a202ac0ab094e022c025816d0216030402a4025932600142fd8ee7003a1b342a4850902da000c29d84a7045e17dc194803d009602ac015813108f23ae404b8b3d00c2017406e802480c3264c00285fb1dce007436685490a1205b4001853b094e08bc2fb803d065204c404b83270ae20aa405581af073a11ec23380190cea185c02ac0bb1c05006600c90ea800b007401e804b0a123b9c4c9816d0056000c8e786cd0a82152429d8379094e07bc1a4822704320ca423c805507d60d2c2f482b9000a05142e14005897a128c1f8820b0326001202ac04b0d9a150477385490a12264c0b6853b094e0de48e7847b01560e8c04180d9004a010604a8684803b05b44c9804b1dce) (ReplayFast.packedGroup 6 0x13b42ae803d078a1aa40234015802a005e32e800318a2319c00b821f041a306462380850aba00c463180058012001200bcc37002e0984014827900123aa46184017802e18b432e8018804b39bc062401998a2177c633802500260ae413085cb18d213840138c610032311a012c01318a206fc6c985cb18d1005e349801318a22d145a186810cba195463385cb18d2144c00b8f3b004a05d42b58d7a805331946318395023100962898024804f144c2b68025986e098413d80a7045a31aa00bc5d70ce10056635826104f630da008c11d0921003600982b708321fba004c035004a1a3400480770126128401486ac801301dc0078009002e022c041801d0c8e3c448668509004e0c92004c0250006002401a809704ae10b2004c0250006003403385df01660022006c0250d1a19fc2e3807700060f14006824d004e025c0498fff1cae01b40348061093612541dd83bd02e607ac2e285e3085a005434180f9013a004200ac00f002a017c15d819d00f200cc1c681a9014e1b042bc8d8c801b009433f80770006003401b85d30b8900de012807706b601b4456400980ee002404b4027800600da012c003016601dc821846d07ba128404b8257004a02742408490804b01dc00180b3012e0f74250904308da095c24d8025005214142ff85e3094e01246a984670d5a00fc3408205077a3ffc01380c7005d00fe00180770166410c236800f07ba0ef4250809704ae126c01280290a0a17fc2f184a70092354c2338027007d009603b8003001e02cc1ee8097208600a424d849507761284236834f0c5e18a40248257004a354c23340339b1e00cc1368e2e807f0d5c24840378422087c054402f8026105c2028411018600bc020825d083602441088071006e00fc0da81c91a36172c682823919f500de00984050822105c061802f0082106c03882110122097406a8037008601442e585cd047e37d2028cc7b0b9e31e2021c1b50392091463440418026101420b80c3005e104402080d5006e316c2e585cd18b2315c5a58043047e3112020c013080a105c061802f082200fc68a81c316e22dbc2e58d13169613dc67e80430b3e08e44a2816f0a323a040318ce9034201040fc81671a1e0f5c0278341015d010e5008043016500fe0178013007e172c2e68d110122349201fc02f0026349c2e78d15012234a201bc02f0026105c061841100b200dc01f800d1c4a2d2c03e8e2100a21d4c6be84b102ce06946dc81b70111014671081a10006089c0b38d7c807f004c12e81c70122393c2e78e4c806f097c0098417080a104401b803f00d60234028854d016101465ef803f1c422f8402a8051042e35f40b381a12242016c6dc82411c363824148812d0c6e07f2035cbdf17c237641158e81038a36e411b805a806f00fc5a5809105f638846ec808700d6089c6be816709ea00dc0d0836922421bcc6dc86d1046e0784176833680d70bec2a686de80b300bc00984170186104420285cb0b9a01645a5806b012201cc0dc81cd038a2b5450083e90165024620d822480e72d2c6ea823f00ee2802035cb4b018609743a9806b06c6375411f807181662802035cb4b0186448456a803514010166061805904ba003401f805b22420d7a02dca01029a051c8668d870772069a02cc059001a073470340598342106c0d981cb042237240488df4805f004c20b84050822106402d8059005e034c03985cb0b9a01ac671825f197d01ae061807104ba32f45ab8b59007e014427b806306c20cdc5008a0d129a05842648f5511920f8401d806b00f2284487d874a80e3068404a8cbd007e071465d8071192502560d0841b0366084c0e58ca5195e0246288912a80e7034c660825d038e334a017c01300b60164208802f1916345412e841b037a06840e58cf31a4e173c2758d2908de084c36d402f8026016c02c85cb0b9a00bc6928d1303960992017c0130b9a105c02d8059082200bc12e8d11098a04b431b82ba805f06840178d11007e07146878ce900e3000c0b3402f8342004c20d81b3037a084c0e586db19de321c0178cf880b7004c06b80d508263acc12e85cd190e072464140598026016c2e6805901a60bac60e825d0392306202cc0130b9a172c2088c27182630b4615825d0836084c11081b5034201646108c23005f08e4017405b983e034c6174059982a034c6124039820e00e2025c003049a004c20b8065008201742088419043e0844112814708da012c248834d140a244404e80bd03124a0c51f404b88da004c0b084b7079a05dc11680cd045e1a042b48a3d023d00e608284e680330c0c161844f000d0046013874b0021003606785e10025002e2618385240a01e41f7849b0e95001e003868f0016003400c4035800602ca003c4d7000d00663408034801700e401a801903620c4c0038207001624ea01cc0190626081c3498013097a023c1748099080a0cca00cc019096a003401a8019000e1a4c00991c51a1a2302015c0730056004200cc007001a00d447680fd0222006404c8a85100a2792006c007097a135a003c095000e058401a4007812a012c00680bf000d003604a804b000e183c158800d00b2016c91686e1013d003604a804b000e003c006812500720cd4001846d01a2103c47181850cfa29f2006c12500e2001c30782b1001e121c1f28e73079a3b4c006833c80e3)) (q (ReplayFast.packedGroup 5 0x240038417001a120401585270d1e10440278161080a000400780130616004405b80b5018612842cd85750ba228d2009c009062a0f4c8f4838a802300248d88fe71229003e004801907d900060048007082e1204015868f02c212dc024807500020074289800f0936026c08f400f800e144c28a8041213e003c06f911104d2007c08680c5005d003e0038061004a00ba000c04900f601d4019868f02c212dc26a842100a2010c0b880010bd207c402f4001800e002402480750066105c2408161096e029423380df021e1d2c73780290002005c06b80d5029a320a006c0070012106420b8411032a003474484b9070a003c01580310c5a18ac02b8045003a108423380fb092200440108039008d003e0038009082210641a6841700462c1c8e28a04800f0024003800f0182004c207891480270024007806900263fec35140138012003c064840f122d003e00480c100d20324007878501b6030406483590689003e207804e800f0024035806901b6003c2f78fd70026013400d80c9000e0be4589401b8212121c00d82b1007a00fc01a84c70a1605da026c5ef1fae004c00480db019203040038b130e1201b2009c0db124217cc0608928801f01ac03480c1001e002406d80c916262bf4009892911b223340f891b10066019c12c87d3087e07ea009c04d002501b600480db180d013600480db01922c9c58940138012036c653400f801201a400780db01922c4c59390031439003e06d800f019224aa007c00900d2036c4948911001e1994301800300da0bb40038ba707f22464009804d0dfa0942036c00901b6000c494866500d22444007806d000e2e9c1fc833f12321bac0098719009a20cc128406d80d2036c7b5892880d3036c03680c100d101b6036840f001203041c5406d8172002420783d280d7036c2484069849e00241a6808f03cd009e2e38026801b171c006402f8b8e00ba003c0ab000d014e2e3805280cf3d4c00340138026085400340638b8e489a030c07f000d007e00f800680bf1004003405b8b8e3d7202cc5c71e0901562e3841e80a314f40034049a4ee001a023c429000d010e1c8800680831924003403f8bbe004a01ec547002500de2e385bc806b176c0094033827e001a018c5c7057100b60e281cb046500a6240806e804f0fd428a854e8033155c43f40179b2e055200ac32f000d00061308c51002e31ac00180150442083410f8c67188e3064276855d010a00c4631827118ba0064000802d014230c42be87210d9a1b2436881a1037e06ac0518c6518820afc80782811f4d00660018c51002a087c60c822118ce0834623855d002e31ac042803118c6) (ReplayFast.packedGroup 4 0xc0038009082210640008161000a28fc4888a05000e0024208841902c2040c8df834c80031244003800900160004208868707162454443924f1411002e0038009000a1064208800b069a28fc4418a471409002e3408000800b00043408009000e000420c8417082206541c286430cfa2c1c0058967001a123c2dc80050056016c5ec8052801b0024003834d002a1acc488400b800e002420b8195070a124404e8997022e4a0c078841d0175001604e8490800300240038417082200340b0868f009e003c1c2800106861d7c3bf8d0d0fe500060028011245e00240038417001a1204015800b000a00b432e8000802300240038417001a1204015800b00ca0584347800f016a0efc00980c2800b001c0048417001a1204015800b00ca0584347800f000a02d406183bf006d00160038009082e00340148005090200ac005805d00ca0584347800f0022026c00984db00f6060c2b6801d039205d4754804a802700dc0034011800e002420b800d090200ac005805d00ca0584347800f096e126c1df83c1064e031473785e30001002e0048007082e120401581610d1e003c25b8063001601547908059004e0204094809a8017001c20b800b015a00ec0ef809b0a2600da005c007082e002c9028027016a13e427b84a0801f002408f80068003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25386 : (runProg 6 (evenMask 217) (s25386,get4 s25386 0) p25386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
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
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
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
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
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
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h28 h40 h64 h78 h79 h80 h87 h90 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s25386 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4676,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1104,(R Z5559 u87 87),Z1104,Z1104⟩,⟨(R u40 Z2057 40),Z6574,(R u40 Z2057 40),(R u40 Z2057 40)⟩,⟨Z2999,(R (R Z7643 u24 24) u28 28),Z2999,Z2999⟩⟩,⟨⟨(R Z192 u72 72),Z5030,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1360,Z5734,Z1360,Z1360⟩,⟨(R u107 Z2273 107),(R Z6889 u24 24),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨(R u43 Z525 43),(R Z5278 u79 79),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u126 (R u78 Z1565 78) 126),Z5825,(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u113 Z2554 113),Z7098,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3707⟩,⟨⟨(R Z931 u90 90),Z5448,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1781,Z6182,Z1781,Z1781⟩,⟨Z2763,(R Z7434 u28 28),Z2763,Z2763⟩,(R Z4228 u79 79)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4927 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1134,(R Z5581 u87 87),Z1134,Z1134⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6733,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7670 u24 24),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u8 Z260 8),(R Z5198 u79 79),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1408,Z5756,Z1408,Z1408⟩,⟨(R u109 Z2325 109),(R Z6949 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3325⟩,⟨⟨(R u80 Z596 80),(R Z5298 u79 79),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1587,Z5851,Z1587,Z1587⟩,⟨(R u113 Z2616 113),Z7141,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3810⟩,⟨⟨Z989,Z5474,Z989,Z989⟩,⟨Z1873,Z6332,Z1873,Z1873⟩,⟨Z2797,Z7464,Z2797,Z2797⟩,(R Z4382 u87 87)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4969 u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1165,Z5683,Z1165,Z1165⟩,⟨(R u43 Z2217 43),(R Z6796 u28 28),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u45 Z3121 45),(R Z7737 u28 28),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z5224 u79 79) u87 87),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1467,Z5775,Z1467,Z1467⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6979 u24 24),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3489⟩,⟨⟨(R u109 Z663 109),Z5321,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z5984 u24 24),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨Z2669,(R Z7236 u24 24),Z2669,Z2669⟩,Z3864⟩,⟨⟨Z1029,Z5499,Z1029,Z1029⟩,⟨(R u109 Z1931 109),Z6422,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2837 u87 87),Z7531,(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z4538⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5006,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1292,Z5708,Z1292,Z1292⟩,⟨(R u107 Z2238 107),(R Z6840 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 (R u126 Z3199 126) 128),Z7823,(R u128 (R u126 Z3199 126) 128),(R u128 (R u126 Z3199 126) 128)⟩⟩,⟨⟨(R u65 Z449 65),(R Z5259 u79 79),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1513,Z5799,Z1513,Z1513⟩,⟨(R u113 Z2521 113),Z7017,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3578⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z5382,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6072,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2708 113),(R Z7411 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4096⟩,⟨⟨Z1063,(R Z5538 u87 87),Z1063,Z1063⟩,⟨(R (R Z1995 u104 104) u110 110),(R Z6484 u24 24),(R (R Z1995 u104 104) u110 110),(R (R Z1995 u104 104) u110 110)⟩,⟨(R Z2889 u104 104),(R Z7588 u28 28),(R Z2889 u104 104),(R Z2889 u104 104)⟩,Z4592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4696,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,(R Z5563 u87 87),Z1114,Z1114⟩,⟨(R u40 Z2061 40),Z6592,(R u40 Z2061 40),(R u40 Z2061 40)⟩,⟨(R u107 Z3028 107),(R (R Z7649 u24 24) u28 28),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u65 Z221 65),Z5035,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1388,Z5739,Z1388,Z1388⟩,⟨(R u45 Z2300 45),Z6897,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 Z3297 128)⟩,⟨⟨(R u107 Z548 107),(R Z5282 u79 79),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1575,Z5831,Z1575,Z1575⟩,⟨(R u113 Z2558 113),(R (R Z7108 u24 24) u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3756⟩,⟨⟨Z936,Z5459,Z936,Z936⟩,⟨(R u107 Z1819 107),Z6204,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u126 Z2771 126),(R Z7444 u28 28),(R u126 Z2771 126),(R u126 Z2771 126)⟩,(R Z4236 u79 79)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4933 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1142,Z5657,Z1142,Z1142⟩,⟨Z2176,Z6739,Z2176,Z2176⟩,⟨(R u128 Z3079 128),(R Z7683 u24 24),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R u78 Z282 78),(R Z5204 u79 79),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1412,Z5761,Z1412,Z1412⟩,⟨(R u45 Z2330 45),(R Z6961 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3378⟩,⟨⟨(R u80 Z604 80),(R Z5304 u79 79),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1591,Z5857,Z1591,Z1591⟩,⟨Z2645,Z7167,Z2645,Z2645⟩,Z3817⟩,⟨⟨Z1005,Z5480,Z1005,Z1005⟩,⟨Z1883,(R Z6356 u24 24),Z1883,Z1883⟩,⟨Z2811,(R Z7489 u24 24),Z2811,Z2811⟩,(R Z4418 u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4973 u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1172 u24 24),Z5688,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u43 Z2224 43),Z6809,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7750 u28 28),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z5228 u79 79) u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1487,Z5780,Z1487,Z1487⟩,⟨(R u49 Z2505 49),(R Z6992 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3498⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z5326,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R u80 Z1657 80),Z5996,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨Z2673,Z7246,Z2673,Z2673⟩,Z3880⟩,⟨⟨Z1033,Z5505,Z1033,Z1033⟩,⟨(R u40 Z1956 40),Z6438,(R u40 Z1956 40),(R u40 Z1956 40)⟩,⟨Z2841,Z7557,Z2841,Z2841⟩,Z4558⟩⟩,⟨⟨⟨Z141,Z5011,Z141,Z141⟩,⟨(R Z1304 u90 90),Z5712,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2242,(R Z6845 u28 28),Z2242,Z2242⟩,(R Z3234 u64 64)⟩,⟨⟨(R u26 Z475 26),(R Z5264 u79 79),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1517,Z5807,Z1517,Z1517⟩,⟨(R u49 Z2525 49),(R Z7070 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5393,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,Z6086,Z1754,Z1754⟩,⟨(R u113 Z2718 113),Z7415,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4118⟩,⟨⟨Z1076,(R Z5543 u87 87),Z1076,Z1076⟩,⟨Z2035,Z6518,Z2035,Z2035⟩,⟨(R u113 Z2934 113),Z7597,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1124,(R Z5571 u87 87),Z1124,Z1124⟩,⟨(R u40 (R u8 Z2065 8) 40),Z6694,(R u40 (R u8 Z2065 8) 40),(R u40 (R u8 Z2065 8) 40)⟩,⟨(R u107 Z3037 107),(R Z7655 u24 24),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u65 Z231 65),Z5047,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1392,Z5744,Z1392,Z1392⟩,⟨(R u45 Z2311 45),Z6933,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u128 (R u126 Z3303 126) 128)⟩,⟨⟨Z565,(R Z5287 u79 79),Z565,Z565⟩,⟨Z1579,Z5839,Z1579,Z1579⟩,⟨(R u49 Z2588 49),(R Z7113 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3762⟩,⟨⟨Z962,Z5464,Z962,Z962⟩,⟨Z1833,(R Z6302 u24 24),Z1833,Z1833⟩,⟨Z2776,(R Z7450 u28 28),Z2776,Z2776⟩,(R Z4250 u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4947,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1146,Z5666,Z1146,Z1146⟩,⟨Z2197,(R Z6754 u28 28),Z2197,Z2197⟩,⟨(R u128 Z3091 128),(R Z7694 u28 28),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z292,(R Z5214 u79 79),Z292,Z292⟩,⟨Z1449,Z5765,Z1449,Z1449⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6967,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3437⟩,⟨⟨(R u80 Z610 80),(R Z5311 u79 79),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R (R Z1619 u79 79) u87 87),Z5867,(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨Z2652,Z7193,Z2652,Z2652⟩,Z3826⟩,⟨⟨Z1020,Z5488,Z1020,Z1020⟩,⟨Z1887,Z6384,Z1887,Z1887⟩,⟨Z2818,(R (R Z7502 u24 24) u28 28),Z2818,Z2818⟩,Z4487⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4993,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1249 u87 87),Z5694,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2229 107),(R (R Z6819 u24 24) u28 28),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3150 109),(R Z7764 u28 28),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z5234 u79 79) u87 87),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1497,Z5787,Z1497,Z1497⟩,⟨(R u113 Z2510 113),(R Z6997 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3517⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z5363,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u128 (R u80 Z1661 80) 128),Z6034,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨Z2677,Z7257,Z2677,Z2677⟩,Z3884⟩,⟨⟨Z1037,(R Z5523 u87 87),Z1037,Z1037⟩,⟨Z1975,(R Z6458 u24 24),Z1975,Z1975⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7570 u24 24),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z4570⟩⟩,⟨⟨⟨Z175,Z5018,Z175,Z175⟩,⟨(R u26 Z1314 26),Z5718,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2248 43),Z6852,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u128 Z3241 128)⟩,⟨⟨(R u78 Z496 78),(R Z5269 u79 79),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1524 26),Z5813,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u49 Z2529 49),Z7078,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5408,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1770,(R Z6124 u24 24),Z1770,Z1770⟩,⟨(R u113 Z2726 113),(R Z7423 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R (R Z4200 u79 79) u87 87)⟩,⟨⟨(R Z1091 u87 87),(R Z5547 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z2046 u104 104),(R Z6542 u28 28),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u26 Z2950 26),Z7608,(R u26 Z2950 26),(R u26 Z2950 26)⟩,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4726,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1128,(R Z5576 u87 87),Z1128,Z1128⟩,⟨(R u40 (R u8 Z2069 8) 40),(R Z6721 u28 28),(R u40 (R u8 Z2069 8) 40),(R u40 (R u8 Z2069 8) 40)⟩,⟨(R u107 Z3045 107),(R Z7663 u24 24),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u65 Z239 65),Z5053,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1397,Z5751,Z1397,Z1397⟩,⟨(R u109 Z2321 109),Z6938,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 Z3315 128)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5293 u79 79),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1583,Z5844,Z1583,Z1583⟩,⟨(R u113 Z2605 113),(R Z7129 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3773⟩,⟨⟨(R Z983 u87 87),Z5469,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1853,(R Z6312 u28 28),Z1853,Z1853⟩,⟨Z2783,Z7456,Z2783,Z2783⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4962,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1161,Z5671,Z1161,Z1161⟩,⟨(R Z2204 u110 110),Z6784,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3102,Z7703,Z3102,Z3102⟩⟩,⟨⟨(R u8 Z302 8),(R Z5218 u79 79),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R Z1462 u90 90),Z5770,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6974 u24 24),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3464⟩,⟨⟨(R u45 Z634 45),Z5317,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1623 u79 79) u87 87),Z5972,(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨Z2663,(R Z7227 u24 24),Z2663,Z2663⟩,Z3859⟩,⟨⟨Z1025,Z5494,Z1025,Z1025⟩,⟨(R u109 Z1918 109),Z6406,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2830,(R Z7509 u24 24),Z2830,Z2830⟩,Z4520⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5002,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,Z5699,Z1254,Z1254⟩,⟨(R u107 Z2234 107),(R Z6825 u24 24),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 (R u126 Z3188 126) 128),Z7778,(R u128 (R u126 Z3188 126) 128),(R u128 (R u126 Z3188 126) 128)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5253 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1506,Z5792,Z1506,Z1506⟩,⟨(R u113 Z2514 113),Z7005,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3540⟩,⟨⟨(R Z747 u16 16),Z5376,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u128 (R u80 Z1670 80) 128),(R Z6056 u24 24),(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨Z2681,Z7270,Z2681,Z2681⟩,(R Z4056 u79 79)⟩,⟨⟨Z1042,(R Z5533 u87 87),Z1042,Z1042⟩,⟨(R (R Z1990 u104 104) u110 110),(R Z6476 u24 24),(R (R Z1990 u104 104) u110 110),(R (R Z1990 u104 104) u110 110)⟩,⟨(R u128 Z2875 128),(R Z7575 u24 24),(R u128 Z2875 128),(R u128 Z2875 128)⟩,Z4578⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5025,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u26 Z1324 26),Z5727,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2269 107),Z6875,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3252⟩,⟨⟨(R Z509 u90 90),(R Z5273 u79 79),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u126 Z1554 126),Z5820,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u113 Z2550 113),Z7090,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3639⟩,⟨⟨Z906,(R Z5421 u87 87),Z906,Z906⟩,⟨Z1775,Z6138,Z1775,Z1775⟩,⟨(R Z2756 u62 62),(R Z7429 u24 24),(R Z2756 u62 62),(R Z2756 u62 62)⟩,(R Z4214 u79 79)⟩,⟨⟨Z1100,(R Z5554 u87 87),Z1100,Z1100⟩,⟨(R u40 (R u8 Z2053 8) 40),(R Z6560 u28 28),(R u40 (R u8 Z2053 8) 40),(R u40 (R u8 Z2053 8) 40)⟩,⟨(R u126 Z2983 126),(R (R Z7633 u24 24) u28 28),(R u126 Z2983 126),(R u126 Z2983 126)⟩,Z4660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4690,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1105,(R Z5560 u87 87),Z1105,Z1105⟩,⟨(R u40 (R u8 Z2058 8) 40),Z6586,(R u40 (R u8 Z2058 8) 40),(R u40 (R u8 Z2058 8) 40)⟩,⟨(R u43 Z3005 43),(R (R Z7644 u24 24) u28 28),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z193 u72 72),Z5031,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1383 u28 28),Z5735,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2276 107),(R Z6891 u28 28),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u128 (R u126 Z3294 126) 128)⟩,⟨⟨(R u43 Z531 43),(R Z5279 u79 79),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1572,Z5827,Z1572,Z1572⟩,⟨(R u113 Z2555 113),Z7102,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3708⟩,⟨⟨Z932,Z5450,Z932,Z932⟩,⟨Z1782,Z6190,Z1782,Z1782⟩,⟨Z2764,Z7435,Z2764,Z2764⟩,(R Z4230 u79 79)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4928 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1135,(R Z5583 u87 87),Z1135,Z1135⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6734,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7678 u24 24),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u8 Z263 8),(R Z5200 u79 79),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1409,Z5757,Z1409,Z1409⟩,⟨(R u109 Z2326 109),Z6950,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3328⟩,⟨⟨(R u80 Z597 80),(R Z5299 u79 79),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1588,Z5853,Z1588,Z1588⟩,⟨(R u113 Z2617 113),Z7149,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3811⟩,⟨⟨Z992,Z5475,Z992,Z992⟩,⟨Z1877,Z6334,Z1877,Z1877⟩,⟨Z2807,Z7466,Z2807,Z2807⟩,(R Z4402 u87 87)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4970 u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1166,Z5684,Z1166,Z1166⟩,⟨(R u43 Z2218 43),Z6797,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7738 u28 28),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z320,(R (R Z5225 u79 79) u87 87),Z320,Z320⟩,⟨Z1468,Z5776,Z1468,Z1468⟩,⟨(R u49 Z2490 49),(R Z6980 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3491⟩,⟨⟨(R u109 Z664 109),Z5322,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z5990 u28 28),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨Z2670,(R Z7238 u28 28),Z2670,Z2670⟩,Z3866⟩,⟨⟨Z1030,Z5500,Z1030,Z1030⟩,⟨Z1939,Z6430,Z1939,Z1939⟩,⟨(R Z2838 u87 87),Z7534,(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z4540⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5007,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1293,Z5709,Z1293,Z1293⟩,⟨(R u107 Z2239 107),(R Z6841 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 (R Z3209 u110 110) 126),Z7828,(R u126 (R Z3209 u110 110) 126),(R u126 (R Z3209 u110 110) 126)⟩⟩,⟨⟨Z455,(R Z5260 u79 79),Z455,Z455⟩,⟨Z1514,Z5801,Z1514,Z1514⟩,⟨Z2522,Z7027,Z2522,Z2522⟩,Z3589⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z5384,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6074,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2712 113),Z7412,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4102⟩,⟨⟨Z1064,(R Z5539 u87 87),Z1064,Z1064⟩,⟨Z1996,(R Z6494 u28 28),Z1996,Z1996⟩,⟨(R u113 Z2921 113),(R Z7590 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4698,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1115,(R Z5565 u87 87),Z1115,Z1115⟩,⟨(R u40 (R u8 Z2062 8) 40),Z6594,(R u40 (R u8 Z2062 8) 40),(R u40 (R u8 Z2062 8) 40)⟩,⟨(R u107 Z3031 107),(R (R Z7650 u24 24) u28 28),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u65 Z225 65),Z5038,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1389,Z5740,Z1389,Z1389⟩,⟨(R u45 Z2301 45),Z6898,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 Z3298 128)⟩,⟨⟨(R u107 Z554 107),(R Z5284 u79 79),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1576,Z5832,Z1576,Z1576⟩,⟨Z2575,(R Z7109 u24 24),Z2575,Z2575⟩,Z3758⟩,⟨⟨Z957,Z5460,Z957,Z957⟩,⟨(R u107 Z1827 107),Z6218,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2772,(R Z7445 u28 28),Z2772,Z2772⟩,(R Z4238 u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4934 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1143,Z5658,Z1143,Z1143⟩,⟨Z2177,Z6743,Z2177,Z2177⟩,⟨(R u128 Z3083 128),(R Z7688 u28 28),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z283,(R (R Z5208 u79 79) u87 87),Z283,Z283⟩,⟨Z1445,Z5762,Z1445,Z1445⟩,⟨(R u45 Z2331 45),Z6962,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3432⟩,⟨⟨Z605,(R Z5306 u79 79),Z605,Z605⟩,⟨Z1592,Z5859,Z1592,Z1592⟩,⟨Z2646,(R Z7190 u24 24),Z2646,Z2646⟩,Z3818⟩,⟨⟨Z1016,Z5483,Z1016,Z1016⟩,⟨(R Z1884 u104 104),(R Z6364 u28 28),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2812,(R Z7491 u28 28),Z2812,Z2812⟩,Z4474⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4974 u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1238,Z5690,Z1238,Z1238⟩,⟨(R u107 Z2226 107),Z6811,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3143 109),(R Z7759 u28 28),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R (R Z5229 u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1489,Z5782,Z1489,Z1489⟩,⟨(R u113 Z2506 113),(R Z6993 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3500⟩,⟨⟨(R u78 Z703 78),(R Z5329 u87 87),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u128 Z1658 128),Z6012,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨Z2674,(R Z7248 u28 28),Z2674,Z2674⟩,Z3881⟩,⟨⟨Z1034,Z5507,Z1034,Z1034⟩,⟨(R u40 Z1959 40),Z6442,(R u40 Z1959 40),(R u40 Z1959 40)⟩,⟨(R u40 Z2843 40),(R Z7567 u24 24),(R u40 Z2843 40),(R u40 Z2843 40)⟩,Z4564⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5012,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1305 u90 90),Z5713,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2243 43),(R Z6846 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u78 Z486 78),(R Z5265 u79 79),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1519,Z5808,Z1519,Z1519⟩,⟨(R u49 Z2526 49),Z7073,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5394,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1755,Z6094,Z1755,Z1755⟩,⟨(R u113 Z2719 113),Z7418,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4120⟩,⟨⟨Z1077,(R Z5544 u87 87),Z1077,Z1077⟩,⟨Z2038,(R Z6534 u28 28),Z2038,Z2038⟩,⟨(R u113 Z2937 113),Z7600,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1125,(R Z5572 u87 87),Z1125,Z1125⟩,⟨(R u40 Z2066 40),Z6713,(R u40 Z2066 40),(R u40 Z2066 40)⟩,⟨(R u107 Z3041 107),(R Z7656 u24 24),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u65 Z232 65),Z5048,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1393,Z5746,Z1393,Z1393⟩,⟨(R u45 Z2312 45),(R Z6934 u24 24),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5288 u79 79),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1580,Z5840,Z1580,Z1580⟩,⟨(R u113 Z2602 113),(R Z7114 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3763⟩,⟨⟨Z970,Z5465,Z970,Z970⟩,⟨Z1837,(R Z6304 u24 24),Z1837,Z1837⟩,⟨(R u126 Z2777 126),(R Z7451 u28 28),(R u126 Z2777 126),(R u126 Z2777 126)⟩,(R Z4252 u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4952 u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1147,Z5667,Z1147,Z1147⟩,⟨Z2201,Z6780,Z2201,Z2201⟩,⟨Z3093,(R Z7695 u28 28),Z3093,Z3093⟩⟩,⟨⟨(R u78 Z293 78),(R Z5215 u79 79),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1459,Z5767,Z1459,Z1459⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6971 u24 24),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3460⟩,⟨⟨Z611,(R Z5313 u87 87),Z611,Z611⟩,⟨(R Z1620 u87 87),Z5870,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨Z2660,Z7194,Z2660,Z2660⟩,Z3830⟩,⟨⟨Z1021,Z5489,Z1021,Z1021⟩,⟨(R Z1888 u104 104),Z6386,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2819,(R Z7503 u24 24),Z2819,Z2819⟩,Z4494⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4997,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5695,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u107 Z2230 107),(R Z6820 u24 24),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3151 109),Z7772,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),(R Z5247 u79 79),(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1500,Z5789,Z1500,Z1500⟩,⟨(R u113 Z2511 113),(R Z6998 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3519⟩,⟨⟨(R u78 Z714 78),Z5368,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u128 (R u80 Z1667 80) 128),Z6046,(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,⟨Z2678,Z7258,Z2678,Z2678⟩,Z3885⟩,⟨⟨Z1038,(R Z5527 u87 87),Z1038,Z1038⟩,⟨Z1976,(R Z6460 u24 24),Z1976,Z1976⟩,⟨Z2867,(R Z7571 u24 24),Z2867,Z2867⟩,Z4571⟩⟩,⟨⟨⟨Z176,Z5020,Z176,Z176⟩,⟨(R u26 Z1315 26),Z5720,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2249 43),Z6853,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u78 Z498 78),(R Z5270 u79 79),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1530 26),Z5815,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2531 49),Z7079,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5409,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1771,(R Z6130 u28 28),Z1771,Z1771⟩,⟨Z2731,(R (R Z7424 u24 24) u28 28),Z2731,Z2731⟩,(R Z4206 u79 79)⟩,⟨⟨Z1093,(R Z5548 u87 87),Z1093,Z1093⟩,⟨(R Z2047 u104 104),(R Z6550 u28 28),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u26 Z2962 26),Z7613,(R u26 Z2962 26),(R u26 Z2962 26)⟩,Z4638⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4922 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1131,(R Z5577 u87 87),Z1131,Z1131⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6722,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3047,(R Z7664 u24 24),Z3047,Z3047⟩⟩,⟨⟨Z244,Z5055,Z244,Z244⟩,⟨Z1398,Z5753,Z1398,Z1398⟩,⟨(R u109 Z2322 109),Z6941,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3319⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5294 u79 79),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1584,Z5846,Z1584,Z1584⟩,⟨(R u113 Z2612 113),(R Z7134 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3793⟩,⟨⟨(R Z984 u87 87),Z5470,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u40 Z1856 40),Z6314,(R u40 Z1856 40),(R u40 Z1856 40)⟩,⟨Z2787,Z7457,Z2787,Z2787⟩,Z4352⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4963,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1162,Z5675,Z1162,Z1162⟩,⟨(R Z2206 u110 110),Z6789,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3105,Z7708,Z3105,Z3105⟩⟩,⟨⟨(R u8 Z305 8),(R Z5219 u79 79),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1464,Z5771,Z1464,Z1464⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6975 u24 24),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3465⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5318,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1625,Z5976,Z1625,Z1625⟩,⟨Z2664,(R (R Z7228 u24 24) u28 28),Z2664,Z2664⟩,Z3860⟩,⟨⟨Z1026,Z5495,Z1026,Z1026⟩,⟨(R u109 Z1924 109),(R Z6410 u28 28),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2834,(R Z7522 u28 28),Z2834,Z2834⟩,Z4528⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5003,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1255 26),Z5701,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2235 107),(R Z6826 u24 24),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3189 126),Z7787,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z5254 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1507,Z5793,Z1507,Z1507⟩,⟨(R u113 Z2515 113),Z7006,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3572⟩,⟨⟨(R Z748 u16 16),Z5377,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u128 (R u80 Z1671 80) 128),Z6058,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u49 Z2682 49),(R Z7399 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4078⟩,⟨⟨Z1044,(R Z5534 u87 87),Z1044,Z1044⟩,⟨(R (R Z1991 u104 104) u110 110),(R Z6478 u24 24),(R (R Z1991 u104 104) u110 110),(R (R Z1991 u104 104) u110 110)⟩,⟨(R u128 Z2877 128),(R Z7576 u24 24),(R u128 Z2877 128),(R u128 Z2877 128)⟩,Z4580⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5026,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u26 Z1325 26),Z5729,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2270 107),Z6878,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3263⟩,⟨⟨Z512,(R Z5274 u79 79),Z512,Z512⟩,⟨(R u126 (R u78 Z1555 78) 126),Z5822,(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R u113 Z2551 113),Z7091,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3641⟩,⟨⟨Z921,(R Z5426 u87 87),Z921,Z921⟩,⟨Z1777,Z6156,Z1777,Z1777⟩,⟨Z2757,(R Z7430 u24 24),Z2757,Z2757⟩,(R Z4216 u79 79)⟩,⟨⟨Z1101,(R Z5555 u87 87),Z1101,Z1101⟩,⟨(R u40 Z2054 40),(R Z6562 u28 28),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u126 Z2984 126),(R Z7634 u24 24),(R u126 Z2984 126),(R u126 Z2984 126)⟩,Z4664⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4692,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1112,(R Z5561 u87 87),Z1112,Z1112⟩,⟨(R u40 (R u8 Z2059 8) 40),Z6588,(R u40 (R u8 Z2059 8) 40),(R u40 (R u8 Z2059 8) 40)⟩,⟨(R u43 Z3009 43),(R (R Z7647 u24 24) u28 28),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u1 Z200 1),Z5032,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1385 u28 28),Z5737,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2277 107),Z6892,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u128 Z3295 128)⟩,⟨⟨(R u107 Z542 107),(R Z5280 u79 79),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1573,Z5828,Z1573,Z1573⟩,⟨(R u113 Z2556 113),Z7103,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3715⟩,⟨⟨(R Z933 u90 90),Z5451,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u107 Z1815 107),(R Z6194 u28 28),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u126 Z2768 126),Z7436,(R u126 Z2768 126),(R u126 Z2768 126)⟩,(R Z4232 u79 79)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4930 u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1137,(R Z5585 u87 87),Z1137,Z1137⟩,⟨Z2155,Z6735,Z2155,Z2155⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7679 u24 24),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R Z272 u14 14),(R Z5201 u79 79),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1410,Z5758,Z1410,Z1410⟩,⟨(R u109 Z2327 109),Z6954,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3372⟩,⟨⟨(R u80 Z602 80),(R Z5302 u79 79),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1589,Z5854,Z1589,Z1589⟩,⟨Z2626,Z7163,Z2626,Z2626⟩,Z3813⟩,⟨⟨Z993,Z5476,Z993,Z993⟩,⟨Z1878,Z6342,Z1878,Z1878⟩,⟨Z2808,Z7479,Z2808,Z2808⟩,(R Z4404 u87 87)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4971 u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1167,Z5686,Z1167,Z1167⟩,⟨(R u43 Z2221 43),(R Z6806 u24 24),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7739 u28 28),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R (R Z5226 u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1471,Z5778,Z1471,Z1471⟩,⟨(R u49 Z2491 49),(R Z6982 u28 28),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3495⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z5323,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),(R Z5992 u28 28),(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64)⟩,⟨Z2671,Z7239,Z2671,Z2671⟩,Z3868⟩,⟨⟨Z1031,Z5502,Z1031,Z1031⟩,⟨Z1943,Z6434,Z1943,Z1943⟩,⟨(R Z2839 u87 87),Z7535,(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z4542⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5008,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1301 u90 90),Z5710,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2240 107),(R Z6843 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3211⟩,⟨⟨Z459,(R Z5262 u79 79),Z459,Z459⟩,⟨Z1515,Z5802,Z1515,Z1515⟩,⟨(R u49 Z2523 49),Z7029,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3591⟩,⟨⟨(R u80 (R (R Z828 u72 72) u79 79) 80),Z5385,(R u80 (R (R Z828 u72 72) u79 79) 80),(R u80 (R (R Z828 u72 72) u79 79) 80)⟩,⟨Z1731,Z6082,Z1731,Z1731⟩,⟨(R u113 Z2713 113),(R Z7413 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4104⟩,⟨⟨Z1065,(R Z5541 u87 87),Z1065,Z1065⟩,⟨(R u40 Z2006 40),(R Z6496 u28 28),(R u40 Z2006 40),(R u40 Z2006 40)⟩,⟨(R u113 Z2924 113),(R Z7592 u28 28),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4700,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1122,(R Z5567 u87 87),Z1122,Z1122⟩,⟨(R u40 Z2063 40),Z6638,(R u40 Z2063 40),(R u40 Z2063 40)⟩,⟨(R u107 Z3033 107),(R Z7652 u24 24),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u65 Z226 65),Z5043,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1390,Z5742,Z1390,Z1390⟩,⟨(R u45 Z2309 45),(R Z6905 u24 24),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨(R u107 Z558 107),(R Z5285 u79 79),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1577,Z5834,Z1577,Z1577⟩,⟨(R u49 Z2576 49),(R Z7110 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3759⟩,⟨⟨Z959,Z5461,Z959,Z959⟩,⟨(R u107 Z1828 107),Z6296,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u126 Z2774 126),(R Z7448 u28 28),(R u126 Z2774 126),(R u126 Z2774 126)⟩,(R Z4240 u79 79)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4936 u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1144,Z5662,Z1144,Z1144⟩,⟨Z2178,Z6744,Z2178,Z2178⟩,⟨(R u128 Z3089 128),(R Z7689 u28 28),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u78 Z290 78),(R Z5212 u79 79),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1447,Z5763,Z1447,Z1447⟩,⟨(R u45 Z2334 45),Z6963,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3433⟩,⟨⟨(R u80 Z608 80),(R Z5307 u79 79),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1599,Z5863,Z1599,Z1599⟩,⟨Z2648,Z7191,Z2648,Z2648⟩,Z3820⟩,⟨⟨Z1017,Z5485,Z1017,Z1017⟩,⟨(R Z1885 u104 104),Z6366,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2815,Z7492,Z2815,Z2815⟩,Z4476⟩⟩,⟨⟨⟨Z87,(R Z4975 u87 87),Z87,Z87⟩,⟨Z1240,Z5692,Z1240,Z1240⟩,⟨(R u107 Z2227 107),Z6813,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3145 109),(R Z7760 u28 28),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R (R Z5230 u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1490,Z5783,Z1490,Z1490⟩,⟨(R u113 Z2507 113),(R Z6994 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3501⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z5333 u87 87),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u80 Z1659 80),Z6014,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨Z2675,(R Z7253 u28 28),Z2675,Z2675⟩,Z3882⟩,⟨⟨Z1035,(R Z5521 u87 87),Z1035,Z1035⟩,⟨Z1962,(R (R Z6454 u24 24) u28 28),Z1962,Z1962⟩,⟨(R u40 Z2846 40),(R (R Z7568 u24 24) u28 28),(R u40 Z2846 40),(R u40 Z2846 40)⟩,Z4566⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5013,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u26 Z1312 26),Z5714,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2245 43),Z6849,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3236 u64 64)⟩,⟨⟨Z489,(R Z5267 u79 79),Z489,Z489⟩,⟨(R u26 Z1520 26),Z5810,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u49 Z2527 49),Z7074,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5398,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1768,Z6112,Z1768,Z1768⟩,⟨(R u113 Z2720 113),Z7419,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4190 u79 79)⟩,⟨⟨(R Z1089 u87 87),(R Z5545 u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z2043 u104 104),(R Z6538 u28 28),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2942,Z7601,Z2942,Z2942⟩,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4712,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1126,(R Z5573 u87 87),Z1126,Z1126⟩,⟨(R u40 (R u8 Z2067 8) 40),Z6718,(R u40 (R u8 Z2067 8) 40),(R u40 (R u8 Z2067 8) 40)⟩,⟨(R u107 Z3042 107),(R Z7657 u24 24),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u65 Z233 65),Z5050,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1394,Z5747,Z1394,Z1394⟩,⟨(R u109 Z2319 109),(R Z6936 u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 (R u126 Z3305 126) 128)⟩,⟨⟨(R Z587 u16 16),(R Z5289 u79 79),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1581,Z5842,Z1581,Z1581⟩,⟨(R u113 Z2603 113),(R Z7115 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3764⟩,⟨⟨Z971,Z5466,Z971,Z971⟩,⟨(R u40 Z1849 40),Z6306,(R u40 Z1849 40),(R u40 Z1849 40)⟩,⟨(R u126 Z2778 126),Z7453,(R u126 Z2778 126),(R u126 Z2778 126)⟩,Z4254⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4956,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1159,Z5668,Z1159,Z1159⟩,⟨(R Z2202 u110 110),(R Z6781 u24 24),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u128 Z3095 128),Z7697,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R Z296 u72 72),(R Z5216 u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1460 u90 90),Z5768,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6972 u24 24) u28 28),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3462⟩,⟨⟨Z615,Z5315,Z615,Z615⟩,⟨(R Z1621 u79 79),Z5954,(R Z1621 u79 79),(R Z1621 u79 79)⟩,⟨Z2661,Z7200,Z2661,Z2661⟩,Z3854⟩,⟨⟨Z1022,Z5491,Z1022,Z1022⟩,⟨(R Z1889 u104 104),(R Z6402 u24 24),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2821,(R Z7507 u24 24),Z2821,Z2821⟩,Z4496⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4998,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5697,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u107 Z2232 107),(R Z6822 u24 24),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u128 (R u126 Z3185 126) 128),Z7773,(R u128 (R u126 Z3185 126) 128),(R u128 (R u126 Z3185 126) 128)⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),(R Z5248 u79 79),(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨Z1503,Z5790,Z1503,Z1503⟩,⟨(R u113 Z2512 113),Z7001,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3521⟩,⟨⟨(R (R u78 Z722 78) u110 110),Z5374,(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨(R u80 Z1668 80),Z6050,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨Z2679,Z7261,Z2679,Z2679⟩,Z3886⟩,⟨⟨Z1039,(R Z5531 u87 87),Z1039,Z1039⟩,⟨Z1979,(R Z6462 u24 24),Z1979,Z1979⟩,⟨(R u128 Z2871 128),(R Z7573 u24 24),(R u128 Z2871 128),(R u128 Z2871 128)⟩,Z4572⟩⟩,⟨⟨⟨Z177,Z5021,Z177,Z177⟩,⟨(R u26 Z1316 26),Z5721,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2250 43),Z6865,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u128 Z3244 128)⟩,⟨⟨Z500,(R Z5271 u79 79),Z500,Z500⟩,⟨(R u78 Z1548 78),Z5818,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u49 Z2532 49),(R Z7083 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3633⟩,⟨⟨Z883,Z5411,Z883,Z883⟩,⟨Z1772,(R Z6132 u28 28),Z1772,Z1772⟩,⟨Z2734,(R Z7425 u24 24),Z2734,Z2734⟩,(R Z4208 u79 79)⟩,⟨⟨(R Z1094 u87 87),(R Z5550 u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2048,(R Z6552 u28 28),Z2048,Z2048⟩,⟨(R u126 Z2973 126),Z7623,(R u126 Z2973 126),(R u126 Z2973 126)⟩,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4923 u79 79) u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1132,(R Z5578 u87 87),Z1132,Z1132⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6726,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3052,(R Z7668 u24 24),Z3052,Z3052⟩⟩,⟨⟨Z247,(R Z5193 u79 79),Z247,Z247⟩,⟨Z1399,Z5754,Z1399,Z1399⟩,⟨(R u109 Z2323 109),Z6942,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3321⟩,⟨⟨(R u80 Z592 80),(R Z5295 u79 79),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1585,Z5847,Z1585,Z1585⟩,⟨(R u113 Z2613 113),Z7137,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3794⟩,⟨⟨(R Z985 u87 87),Z5472,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1866,Z6316,Z1866,Z1866⟩,⟨Z2795,Z7458,Z2795,Z2795⟩,Z4358⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4965,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1163,Z5676,Z1163,Z1163⟩,⟨(R u43 Z2213 43),Z6793,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3117 45),Z7710,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u8 Z308 8),(R Z5221 u79 79),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1465 u90 90),Z5773,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨Z2435,(R Z6977 u24 24),Z2435,Z2435⟩,Z3467⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5319,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u28 28),Z5978,(R (R (R Z1646 u16 16) u24 24) u28 28),(R (R (R Z1646 u16 16) u24 24) u28 28)⟩,⟨Z2666,(R Z7229 u24 24),Z2666,Z2666⟩,Z3861⟩,⟨⟨Z1027,Z5496,Z1027,Z1027⟩,⟨(R u109 Z1925 109),Z6414,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2835 u87 87),(R Z7526 u28 28),(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z4534⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5004,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u26 Z1257 26),Z5702,(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R u107 Z2236 107),(R Z6829 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 (R u126 Z3195 126) 128),Z7788,(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩,⟨⟨(R u65 Z443 65),(R Z5257 u79 79),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1509,Z5796,Z1509,Z1509⟩,⟨(R u113 Z2516 113),Z7011,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3574⟩,⟨⟨(R Z749 u16 16),Z5378,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6062 u28 28),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2688 49),(R Z7401 u28 28),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4082⟩,⟨⟨Z1045,(R Z5536 u87 87),Z1045,Z1045⟩,⟨(R (R Z1993 u104 104) u110 110),(R Z6480 u24 24),(R (R Z1993 u104 104) u110 110),(R (R Z1993 u104 104) u110 110)⟩,⟨(R u128 Z2881 128),Z7584,(R u128 Z2881 128),(R u128 Z2881 128)⟩,Z4586⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5028,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u26 Z1326 26),Z5731,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2271 107),Z6886,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u128 (R u126 Z3291 126) 128)⟩,⟨⟨(R u43 Z519 43),(R Z5276 u79 79),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u126 Z1560 126),Z5823,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u113 Z2552 113),(R Z7095 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3671⟩,⟨⟨Z922,(R Z5428 u87 87),Z922,Z922⟩,⟨Z1779,Z6160,Z1779,Z1779⟩,⟨(R Z2759 u62 62),(R Z7431 u24 24),(R Z2759 u62 62),(R Z2759 u62 62)⟩,(R Z4220 u79 79)⟩,⟨⟨Z1102,(R Z5556 u87 87),Z1102,Z1102⟩,⟨(R u40 Z2055 40),(R Z6564 u28 28),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u126 Z2989 126),(R Z7639 u24 24),(R u126 Z2989 126),(R u126 Z2989 126)⟩,Z4672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4694,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1113,(R Z5562 u87 87),Z1113,Z1113⟩,⟨(R u40 Z2060 40),Z6590,(R u40 Z2060 40),(R u40 Z2060 40)⟩,⟨(R u43 Z3018 43),(R (R Z7648 u24 24) u28 28),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u1 Z206 1),Z5033,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1387,Z5738,Z1387,Z1387⟩,⟨(R u107 Z2278 107),Z6896,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u128 Z3296 128)⟩,⟨⟨(R u107 Z547 107),(R Z5281 u79 79),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1574,Z5829,Z1574,Z1574⟩,⟨(R u113 Z2557 113),Z7104,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3735⟩,⟨⟨(R Z934 u90 90),Z5453,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1818 107),Z6198,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u126 Z2769 126),Z7442,(R u126 Z2769 126),(R u126 Z2769 126)⟩,(R Z4234 u79 79)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4932 u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1140,Z5653,Z1140,Z1140⟩,⟨Z2175,(R Z6736 u24 24),Z2175,Z2175⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7682 u24 24),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z281 78),(R Z5203 u79 79),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1411,Z5760,Z1411,Z1411⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6959 u24 24),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3375⟩,⟨⟨(R u80 Z603 80),(R Z5303 u79 79),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1590,Z5856,Z1590,Z1590⟩,⟨Z2628,Z7164,Z2628,Z2628⟩,Z3816⟩,⟨⟨Z999,Z5478,Z999,Z999⟩,⟨Z1879,Z6350,Z1879,Z1879⟩,⟨Z2810,Z7483,Z2810,Z2810⟩,(R Z4410 u87 87)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4972 u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1168,Z5687,Z1168,Z1168⟩,⟨(R u43 Z2223 43),(R Z6808 u28 28),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7746 u28 28),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R Z5227 u79 79) u87 87),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1477,Z5779,Z1477,Z1477⟩,⟨(R u49 Z2495 49),Z6987,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3496⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z5324,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64),Z5994,(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64)⟩,⟨Z2672,Z7240,Z2672,Z2672⟩,Z3875⟩,⟨⟨Z1032,Z5503,Z1032,Z1032⟩,⟨(R u40 Z1955 40),Z6436,(R u40 Z1955 40),(R u40 Z1955 40)⟩,⟨Z2840,Z7536,Z2840,Z2840⟩,Z4550⟩⟩,⟨⟨⟨Z139,Z5009,Z139,Z139⟩,⟨(R Z1302 u90 90),Z5711,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2241 107),(R Z6844 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u26 Z469 26),(R Z5263 u79 79),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1516,Z5804,Z1516,Z1516⟩,⟨(R u49 Z2524 49),Z7069,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5392,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1742,Z6084,Z1742,Z1742⟩,⟨(R u113 Z2714 113),Z7414,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4106⟩,⟨⟨Z1067,(R Z5542 u87 87),Z1067,Z1067⟩,⟨Z2022,Z6498,Z2022,Z2022⟩,⟨(R u113 Z2928 113),(R Z7593 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4706,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1123,(R Z5569 u87 87),Z1123,Z1123⟩,⟨(R u40 (R u8 Z2064 8) 40),Z6674,(R u40 (R u8 Z2064 8) 40),(R u40 (R u8 Z2064 8) 40)⟩,⟨(R u107 Z3035 107),(R Z7653 u24 24),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u65 Z227 65),Z5046,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1391,Z5743,Z1391,Z1391⟩,⟨(R u45 Z2310 45),Z6912,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨(R Z559 u79 79),(R Z5286 u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1578,Z5836,Z1578,Z1578⟩,⟨(R u49 Z2579 49),(R Z7111 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3760⟩,⟨⟨Z960,Z5463,Z960,Z960⟩,⟨(R u107 Z1830 107),Z6298,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u126 Z2775 126),(R Z7449 u28 28),(R u126 Z2775 126),(R u126 Z2775 126)⟩,(R Z4242 u79 79)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4937,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1145,Z5665,Z1145,Z1145⟩,⟨Z2195,Z6745,Z2195,Z2195⟩,⟨(R u128 Z3090 128),(R Z7693 u28 28),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u78 Z291 78),(R Z5213 u79 79),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1448,Z5764,Z1448,Z1448⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6966,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3434⟩,⟨⟨(R u80 Z609 80),(R Z5309 u79 79),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1611,Z5865,Z1611,Z1611⟩,⟨Z2651,(R Z7192 u28 28),Z2651,Z2651⟩,Z3825⟩,⟨⟨Z1019,Z5487,Z1019,Z1019⟩,⟨(R Z1886 u104 104),Z6368,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2816,Z7497,Z2816,Z2816⟩,Z4485⟩⟩,⟨⟨⟨Z88,(R Z4978 u87 87),Z88,Z88⟩,⟨(R (R Z1248 u72 72) u87 87),Z5693,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u107 Z2228 107),Z6814,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3147 109),(R Z7763 u28 28),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z5231 u79 79) u87 87),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1493,Z5785,Z1493,Z1493⟩,⟨(R u113 Z2508 113),(R Z6996 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3506⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z5335 u87 87),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u128 Z1660 128),Z6032,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨Z2676,(R Z7255 u28 28),Z2676,Z2676⟩,Z3883⟩,⟨⟨Z1036,(R Z5522 u87 87),Z1036,Z1036⟩,⟨Z1968,(R (R Z6456 u24 24) u28 28),Z1968,Z1968⟩,⟨(R u40 Z2852 40),(R Z7569 u24 24),(R u40 Z2852 40),(R u40 Z2852 40)⟩,Z4569⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5017,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u26 Z1313 26),Z5716,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2246 43),Z6851,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3237⟩,⟨⟨(R u78 Z492 78),(R Z5268 u79 79),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1521,Z5811,Z1521,Z1521⟩,⟨(R u49 Z2528 49),Z7077,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5403,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1769,(R Z6122 u24 24),Z1769,Z1769⟩,⟨(R u113 Z2725 113),Z7420,(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R (R Z4198 u79 79) u87 87)⟩,⟨⟨(R Z1090 u87 87),(R Z5546 u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z2044 u104 104),(R Z6540 u28 28),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2946,Z7602,Z2946,Z2946⟩,Z4630⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4720,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1127,(R Z5574 u87 87),Z1127,Z1127⟩,⟨(R u40 (R u8 Z2068 8) 40),(R Z6719 u24 24),(R u40 (R u8 Z2068 8) 40),(R u40 (R u8 Z2068 8) 40)⟩,⟨(R u107 Z3044 107),(R Z7658 u24 24),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u65 Z237 65),Z5051,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1395,Z5749,Z1395,Z1395⟩,⟨(R u109 Z2320 109),Z6937,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5291 u79 79),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1582,Z5843,Z1582,Z1582⟩,⟨(R u113 Z2604 113),Z7120,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3765⟩,⟨⟨Z982,Z5468,Z982,Z982⟩,⟨(R u40 Z1850 40),(R Z6310 u28 28),(R u40 Z1850 40),(R u40 Z1850 40)⟩,⟨(R u126 Z2780 126),Z7454,(R u126 Z2780 126),(R u126 Z2780 126)⟩,Z4310⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4961,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1160,Z5669,Z1160,Z1160⟩,⟨(R Z2203 u110 110),(R Z6783 u28 28),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u128 Z3096 128),Z7701,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z300,(R Z5217 u79 79),Z300,Z300⟩,⟨(R Z1461 u90 90),Z5769,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6973 u24 24),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3463⟩,⟨⟨Z618,Z5316,Z618,Z618⟩,⟨(R (R Z1622 u79 79) u87 87),Z5956,(R (R Z1622 u79 79) u87 87),(R (R Z1622 u79 79) u87 87)⟩,⟨Z2662,(R Z7215 u24 24),Z2662,Z2662⟩,Z3858⟩,⟨⟨Z1023,Z5493,Z1023,Z1023⟩,⟨(R u45 Z1892 45),(R Z6404 u24 24),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2827,(R Z7508 u24 24),Z2827,Z2827⟩,Z4514⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4999,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1253 u72 72),Z5698,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u107 Z2233 107),(R Z6824 u24 24),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u128 (R u126 Z3186 126) 128),Z7777,(R u128 (R u126 Z3186 126) 128),(R u128 (R u126 Z3186 126) 128)⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),(R Z5249 u79 79),(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨Z1505,Z5791,Z1505,Z1505⟩,⟨(R u113 Z2513 113),Z7004,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3525⟩,⟨⟨(R Z746 u16 16),Z5375,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u128 Z1669 128),(R Z6054 u24 24),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨Z2680,Z7263,Z2680,Z2680⟩,(R Z4054 u79 79)⟩,⟨⟨Z1040,(R Z5532 u87 87),Z1040,Z1040⟩,⟨Z1988,(R Z6464 u24 24),Z1988,Z1988⟩,⟨Z2873,(R Z7574 u24 24),Z2873,Z2873⟩,Z4576⟩⟩,⟨⟨⟨Z187,Z5022,Z187,Z187⟩,⟨(R u26 Z1317 26),Z5724,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2252 43),Z6874,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u78 Z503 78),(R Z5272 u79 79),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u78 Z1553 78),Z5819,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u113 Z2549 113),Z7086,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3635⟩,⟨⟨(R u26 Z894 26),(R Z5420 u87 87),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1774,Z6136,Z1774,Z1774⟩,⟨Z2750,(R Z7426 u24 24),Z2750,Z2750⟩,(R Z4210 u79 79)⟩,⟨⟨Z1095,(R Z5552 u87 87),Z1095,Z1095⟩,⟨(R u40 Z2051 40),(R Z6554 u28 28),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨(R u126 Z2978 126),Z7627,(R u126 Z2978 126),(R u126 Z2978 126)⟩,Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4926 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1133,(R Z5580 u87 87),Z1133,Z1133⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6728,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3073 u64 64),(R Z7669 u24 24),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u8 Z251 8),(R (R Z5194 u79 79) u87 87),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1407,Z5755,Z1407,Z1407⟩,⟨(R u109 Z2324 109),(R Z6947 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3322⟩,⟨⟨Z593,(R Z5297 u79 79),Z593,Z593⟩,⟨Z1586,Z5849,Z1586,Z1586⟩,⟨(R u113 Z2614 113),Z7140,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3800⟩,⟨⟨Z986,Z5473,Z986,Z986⟩,⟨Z1867,Z6320,Z1867,Z1867⟩,⟨Z2796,Z7459,Z2796,Z2796⟩,(R Z4378 u87 87)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4968 u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1164,Z5682,Z1164,Z1164⟩,⟨(R u43 Z2214 43),(R Z6794 u24 24),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3119 45),(R Z7733 u28 28),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z5223 u79 79) u87 87),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1466,Z5774,Z1466,Z1466⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6978 u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3488⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5320,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R (R Z1647 u24 24) u28 28) u64 64),(R Z5982 u24 24),(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64)⟩,⟨Z2668,(R Z7234 u24 24),Z2668,Z2668⟩,Z3863⟩,⟨⟨Z1028,Z5498,Z1028,Z1028⟩,⟨(R u109 Z1930 109),Z6416,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2836 u87 87),(R Z7527 u28 28),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z4536⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5005,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1258 26),Z5704,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u107 Z2237 107),(R Z6839 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 (R u126 Z3197 126) 128),Z7791,(R u128 (R u126 Z3197 126) 128),(R u128 (R u126 Z3197 126) 128)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5258 u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1510,Z5797,Z1510,Z1510⟩,⟨(R u113 Z2517 113),Z7012,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3575⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z5381,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6070,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2694 49),Z7402,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4090⟩,⟨⟨Z1046,(R Z5537 u87 87),Z1046,Z1046⟩,⟨(R Z1994 u110 110),(R Z6482 u24 24),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R u128 Z2884 128),Z7585,(R u128 Z2884 128),(R u128 Z2884 128)⟩,Z4588⟩⟩,⟨⟨⟨Z191,Z5029,Z191,Z191⟩,⟨(R u26 Z1327 26),Z5733,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2272 107),Z6888,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨(R u43 Z522 43),(R Z5277 u79 79),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u126 (R u78 Z1561 78) 126),Z5824,(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨(R u113 Z2553 113),(R Z7097 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3684⟩,⟨⟨(R Z930 u90 90),(R Z5430 u87 87),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1780,Z6174,Z1780,Z1780⟩,⟨(R u126 Z2762 126),(R Z7432 u24 24),(R u126 Z2762 126),(R u126 Z2762 126)⟩,(R Z4222 u79 79)⟩,⟨⟨Z1103,(R Z5558 u87 87),Z1103,Z1103⟩,⟨(R u40 (R u8 Z2056 8) 40),Z6572,(R u40 (R u8 Z2056 8) 40),(R u40 (R u8 Z2056 8) 40)⟩,⟨(R Z2996 u90 90),(R Z7641 u24 24),(R Z2996 u90 90),(R Z2996 u90 90)⟩,Z4674⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25386 ok25386)
